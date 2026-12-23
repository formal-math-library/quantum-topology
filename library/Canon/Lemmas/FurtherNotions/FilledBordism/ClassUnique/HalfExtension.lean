import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.LeftCancellation
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.Port.Manifold.LocalExtremum

/-!
# Diffeomorphisms of halves extend to immersions near them

Two submanifolds cross the same hyperplane transversally, and a diffeomorphism between compact parts
of their halves on one side of it is the identity near the ends.  It extends to a map of the whole
first submanifold that keeps the sides of the hyperplane and is an immersion on the half.

## Main results

* `FurtherNotions.exists_extension_nhds`: the extension near a point of the hyperplane.
* `FurtherNotions.exists_extension_of_immersions`: the extension for two embeddings of a manifold with
  corners.
* `FurtherNotions.exists_extension_of_diffeomorph`: the extension for a diffeomorphism of two manifolds
  with corners that are embedded in the space.
-/

open Filter Function HigherBord Manifold Module Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- At every point of a manifold with corners some vector points strictly inwards: each function
with a minimum there and a nonzero differential grows in its direction. -/
theorem exists_forall_mfderiv_pos (x : M) : ∃ v : TangentSpace I x, ∀ p : M → ℝ,
    MDifferentiableAt I 𝓘(ℝ, ℝ) p x → (∀ y, p x ≤ p y) → mfderiv I 𝓘(ℝ, ℝ) p x ≠ 0 →
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) p x v := by
  obtain ⟨u, hu⟩ := I.nonempty_interior
  set u₀ := extChartAt I x x with hu₀
  have hu₀r : u₀ ∈ range I := mem_range_self _
  refine ⟨u - u₀, fun p hp hmin hne => ?_⟩
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) p x
  have hD : HasFDerivWithinAt (p ∘ (extChartAt I x).symm) D (range I) u₀ := hp.hasMFDerivAt.2
  have hloc : IsLocalMinOn (p ∘ (extChartAt I x).symm) (range I) u₀ := by
    refine Eventually.of_forall fun y => ?_
    change p ((extChartAt I x).symm u₀) ≤ _
    rw [extChartAt_to_inv]
    exact hmin _
  have hnonneg (z : E) (hz : z ∈ range I) : 0 ≤ D (z - u₀) :=
    hloc.hasFDerivWithinAt_nonneg hD (sub_mem_posTangentConeAt_of_segment_subset
      (I.convex_range.segment_subset hu₀r hz))
  change 0 < D (u - u₀)
  refine (hnonneg u (interior_subset hu)).lt_of_ne' fun h0 => hne ?_
  -- a linear function with a minimum at an interior point is zero
  have hmin' : IsLocalMin (fun z => D (z - u₀)) u := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hu] with z hz
    rw [h0]
    exact hnonneg z hz
  exact hmin'.hasFDerivAt_eq_zero (D.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u₀))

section Embedded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
  {N : Set V}

/-- The tangent vectors of a submanifold are the images of those of a manifold of the same dimension
that is immersed in it. -/
theorem exists_mfderiv_eq_of_mem_tangentSpace (hdim : finrank ℝ E = d) (hN : IsSubmanifold d N)
    {j : M → V} {w : M} (hj : MDifferentiableAt I 𝓘(ℝ, V) j w) (hjN : ∀ᶠ y in 𝓝 w, j y ∈ N)
    (hd : Injective (mfderiv I 𝓘(ℝ, V) j w)) {v : V} (hv : v ∈ tangentSpace N (j w)) :
    ∃ u, mfderiv I 𝓘(ℝ, V) j w u = v := by
  let D : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) j w
  obtain ⟨c, F, -, hF⟩ := hN (j w) hjN.self_of_nhds
  have hle : D.toLinearMap.range ≤ tangentSpace N (j w) := by
    rw [tangentSpace_eq_ker hF hjN.self_of_nhds]
    rintro _ ⟨u, rfl⟩
    obtain ⟨hFs, -, U, hU, hwU, hFU⟩ := hF
    have h : F ∘ j =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hj.continuousAt.preimage_mem_nhds (hU.mem_nhds hwU), hjN] with y hy hy'
      exact (hFU.le ⟨hy', hy⟩).1
    have h' := h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Fin c → ℝ))
    rw [mfderiv_const, mfderiv_comp w (hFs.contMDiff.mdifferentiable (by simp) _) hj,
      mfderiv_eq_fderiv] at h'
    exact DFunLike.congr_fun h' u
  have hrank : finrank ℝ D.toLinearMap.range = finrank ℝ (tangentSpace N (j w)) := by
    rw [finrank_tangentSpace hN hjN.self_of_nhds]
    exact (LinearMap.finrank_range_of_inj (f := D.toLinearMap) hd).trans hdim
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank).ge hv

/-- A linear function that does not vanish on the tangent space has no critical point on a manifold
of the same dimension that is immersed in the submanifold. -/
theorem mfderiv_comp_ne_zero (hdim : finrank ℝ E = d) (hN : IsSubmanifold d N)
    {j : M → V} {w : M} (hj : MDifferentiableAt I 𝓘(ℝ, V) j w) (hjN : ∀ᶠ y in 𝓝 w, j y ∈ N)
    (hd : Injective (mfderiv I 𝓘(ℝ, V) j w)) {L : V →L[ℝ] ℝ}
    (hL : ∃ v ∈ tangentSpace N (j w), L v ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => L (j y)) w ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := hL
  obtain ⟨u, rfl⟩ := exists_mfderiv_eq_of_mem_tangentSpace hdim hN hj hjN hd hv
  exact fun h => hv0 (DFunLike.congr_fun
    ((L.hasMFDerivAt.comp w hj.hasMFDerivAt).mfderiv.symm.trans h) u)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- An immersion with values in a submanifold of the same dimension is smooth with invertible
differentials as a map to the submanifold. -/
theorem contMDiff_isInvertible_mfderiv_of_val (hdim : finrank ℝ E = d)
    (hι : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, V) (Subtype.val : N → V) x)) {i : M → N}
    (hi : ContMDiff I 𝓘(ℝ, V) ∞ fun w => (i w : V))
    (hid : ∀ w, Injective (mfderiv I 𝓘(ℝ, V) (fun w => (i w : V)) w)) :
    ContMDiff I (𝓡 d) ∞ i ∧ ∀ w, (mfderiv I (𝓡 d) i w).IsInvertible := by
  have h : ContMDiff I (𝓡 d) ∞ i := fun w => contMDiffAt_of_comp_eq_of_injective_mfderiv hι hi
    (continuous_induced_rng.2 hi.continuous) (fun _ => rfl) (hιd _)
  refine ⟨h, fun w => isInvertible_of_injective_of_finrank_eq (E := E)
    (E' := EuclideanSpace ℝ (Fin d)) (fun u v huv => hid w ?_)
    (hdim.trans finrank_euclideanSpace_fin.symm)⟩
  have h' : mfderiv I 𝓘(ℝ, V) (fun w => (i w : V)) w =
      (mfderiv (𝓡 d) 𝓘(ℝ, V) (Subtype.val : N → V) (i w)).comp (mfderiv I (𝓡 d) i w) :=
    mfderiv_comp w (hι.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))
  rw [h']
  exact congrArg (mfderiv (𝓡 d) 𝓘(ℝ, V) (Subtype.val : N → V) (i w)) huv

end Embedded

section Compact

variable [IsManifold I ∞ M] [CompactSpace M] [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] {i : M → N}

/-- Maps to a compact part of a manifold that is embedded in it with invertible differentials. -/
theorem contMDiffOn_of_comp_isInvertible {E'' K'' X : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace K''] {J : ModelWithCorners ℝ E'' K''}
    [TopologicalSpace X] [ChartedSpace K'' X] [IsManifold J ∞ X]
    (hi : ContMDiff I 𝓘(ℝ, E') ∞ i) (hinj : Injective i)
    (hd : ∀ w, (mfderiv I 𝓘(ℝ, E') i w).IsInvertible) {h : X → M} {O : Set X} (hO : IsOpen O)
    (hh : ContMDiffOn J 𝓘(ℝ, E') ∞ (i ∘ h) O) : ContMDiffOn J I ∞ h O :=
  contMDiffOn_of_comp_left hO isOpen_univ hi.contMDiffOn (fun y _ => hd y)
    ((hi.continuous.isClosedEmbedding hinj).isInducing.continuousOn_iff.2 hh.continuousOn)
    (mapsTo_univ _ _) hh

/-- The differential of a function vanishes at a minimum that is mapped to the interior of the
image under such an embedding. -/
theorem mfderiv_eq_zero_of_forall_le_of_mem_nhds (hi : ContMDiff I 𝓘(ℝ, E') ∞ i)
    (hinj : Injective i) (hd : ∀ w, (mfderiv I 𝓘(ℝ, E') i w).IsInvertible) {w : M}
    (hw : range i ∈ 𝓝 (i w)) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hmin : ∀ y, p w ≤ p y) :
    mfderiv I 𝓘(ℝ, ℝ) p w = 0 := by
  have : Nonempty M := ⟨w⟩
  have hwO : i w ∈ interior (range i) := mem_interior_iff_mem_nhds.2 hw
  have h : ContMDiffOn 𝓘(ℝ, E') I ∞ (invFun i) (interior (range i)) :=
    contMDiffOn_of_comp_isInvertible hi hinj hd isOpen_interior
      (contMDiffOn_id.congr fun x hx => invFun_eq (mem_range.1 (interior_subset hx)))
  have hpi : p = (p ∘ invFun i) ∘ i := by
    rw [comp_assoc, invFun_comp hinj, comp_id]
  have h0 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℝ) (p ∘ invFun i) (i w) = 0 :=
    IsLocalMin.mfderiv_eq_zero' (.of_forall fun y => by
      rw [comp_apply, leftInverse_invFun hinj]
      exact hmin _)
  rw [hpi, mfderiv_comp w ((hp.comp_contMDiffOn h).contMDiffAt (isOpen_interior.mem_nhds hwO)
    |>.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)), h0]
  rfl

end Compact

section Local

variable [IsManifold I ∞ M] [CompactSpace M] [CompleteSpace E] {m : ℕ} {N : Type*}
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] {i : M → N} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A smooth map of a compact part of a manifold extends near each boundary point so that the
further points go to the other side of a hyperplane. -/
theorem exists_extension_nhds (hi : ContMDiff I (𝓡 (m + 1)) ∞ i) (hinj : Injective i)
    (hd : ∀ w, (mfderiv I (𝓡 (m + 1)) i w).IsInvertible) {r : N → ℝ}
    (hr : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ r)
    (hreg : ∀ x, r x = 0 → Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) r x)) {w : M}
    (hw : r (i w) = 0) {U : Set N} (hU : U ∈ 𝓝 (i w)) (hUr : ∀ x ∈ U, 0 ≤ r x → x ∈ range i)
    (hir : ∀ y, 0 ≤ r (i y)) {φ : M → V} (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) {L : V →L[ℝ] ℝ}
    (hL : ∀ y, r (i y) = 0 → L (φ y) = 0) {v : TangentSpace I w}
    (hv : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) (r ∘ i) w v) (hvφ : 0 < L (mfderiv I 𝓘(ℝ, V) φ w v)) :
    ∃ U ∈ 𝓝 (i w), ∃ g : N → V, ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ g U ∧
      ∀ x ∈ U, (∀ y, i y = x → g x = φ y) ∧ (r x < 0 → L (g x) < 0) := by
  have : Nonempty M := ⟨w⟩
  obtain ⟨c, hwc, hc⟩ := exists_subdomainChart_superlevel hr (K := {x | 0 ≤ r x})
    (fun _ => Iff.rfl) hreg hw
  set e := c.toFlat
  obtain ⟨U₀, hU₀U, hU₀, hwU₀⟩ := mem_nhds_iff.1 hU
  let ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let T : Set (EuclideanSpace ℝ (Fin (m + 1))) := e.target ∩ e.symm ⁻¹' U₀
  have hT : IsOpen T := e.symm.isOpen_inter_preimage hU₀
  have hwT : e (i w) ∈ T := ⟨e.map_source hwc, by rwa [mem_preimage, e.left_inv hwc]⟩
  -- the map in the chart is smooth on the half-space
  have hlift {u} (hu : u ∈ T) (h0 : 0 ≤ ℓ u) : i (invFun i (e.symm u)) = e.symm u :=
    invFun_eq (mem_range.1 (hUr _ (hU₀U hu.2) (by
      rw [← hc _ (e.map_target hu.1), e.right_inv hu.1]
      exact h0)))
  have hh : ContMDiffOn (𝓡∂ (m + 1)) I ∞
      (fun z : EuclideanHalfSpace (m + 1) => invFun i (e.symm z.1)) (Subtype.val ⁻¹' T) :=
    contMDiffOn_of_comp_isInvertible hi hinj hd (hT.preimage continuous_subtype_val)
      ((c.contMDiffOn_symm.comp (𝓡∂ (m + 1)).contMDiff.contMDiffOn fun z hz => hz.1).congr
        fun z hz => hlift hz z.2)
  have hsymm {u} (hu : 0 ≤ ℓ u) : ((𝓡∂ (m + 1)).symm u).1 = u :=
    (𝓡∂ (m + 1)).right_inv ((range_modelWithCornersEuclideanHalfSpace (m + 1)).ge hu)
  have hf : ContDiffOn ℝ ∞ (fun u => φ (invFun i (e.symm u))) (T ∩ {u | 0 ≤ ℓ u}) := by
    refine contMDiffOn_iff_contDiffOn.1 (((hφ.comp_contMDiffOn hh).comp
      ((𝓡∂ (m + 1)).contMDiffOn_symm.mono (t := T ∩ {u | 0 ≤ ℓ u}) fun u hu =>
        (range_modelWithCornersEuclideanHalfSpace (m + 1)).ge hu.2) fun u hu => ?_).congr
          fun u hu => ?_)
    · rw [mem_preimage, mem_preimage, hsymm hu.2]
      exact hu.1
    · simp only [comp_apply, hsymm hu.2]
  obtain ⟨G, O, hO, hwO, hG, hGf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ
    (e := EuclideanSpace.single 0 1) (by simp [ℓ]) (a := 0) hf (hT.mem_nhds hwT)
  have hGd {u} (hu : u ∈ O) : HasFDerivAt G (fderiv ℝ G u) u :=
    ((hG.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hGi {y} (hy : i y ∈ e.source) (hyO : e (i y) ∈ O) : G (e (i y)) = φ y := by
    rw [hGf _ hyO ((hir y).trans_eq (hc _ hy).symm), e.left_inv hy, leftInverse_invFun hinj]
  -- the chart carries `v` to a direction in which the extension crosses the hyperplane
  have hei : HasMFDerivAt I (𝓡 (m + 1)) (e ∘ i) w (mfderiv I (𝓡 (m + 1)) (e ∘ i) w) :=
    (((c.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hwc)).comp w
      hi.contMDiffAt).mdifferentiableAt (by simp)).hasMFDerivAt
  let t : EuclideanSpace ℝ (Fin (m + 1)) := mfderiv I (𝓡 (m + 1)) (e ∘ i) w v
  have hsrc : ∀ᶠ y in 𝓝 w, i y ∈ e.source :=
    hi.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hwc)
  have hℓt : 0 < ℓ t := by
    have h := (ℓ.hasMFDerivAt.comp w hei).congr_of_eventuallyEq (f₁ := r ∘ i)
      (hsrc.mono fun y hy => (hc _ hy).symm)
    rw [h.mfderiv] at hv
    exact hv
  have hGt : 0 < L (fderiv ℝ G (e (i w)) t) := by
    have h := ((hGd hwO).hasMFDerivAt.comp w hei).congr_of_eventuallyEq (f₁ := φ) (by
      filter_upwards [hsrc, hei.continuousAt.preimage_mem_nhds (hO.mem_nhds hwO)] with y hy hyO
      exact (hGi hy hyO).symm)
    rw [h.mfderiv] at hvφ
    exact hvφ
  have hpos : ∀ᶠ u in 𝓝 (e (i w)), 0 < L (fderiv ℝ G u t) := by
    refine ContinuousAt.eventually_lt continuousAt_const ?_ hGt
    exact L.continuous.continuousAt.comp (((hG.continuousOn_fderiv_of_isOpen hO
      (by simp)).continuousAt (hO.mem_nhds hwO)).clm_apply continuousAt_const)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hO.mem_nhds hwO) (hT.mem_nhds hwT)) hpos)
  -- the projection to the hyperplane along this direction
  let P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun u => u - (ℓ u / ℓ t) • t
  have hP : Continuous P := by fun_prop
  have hPw : P (e (i w)) = e (i w) := by
    have h : ℓ (e (i w)) = 0 := (hc _ hwc).trans hw
    simp [P, h]
  refine ⟨e.source ∩ e ⁻¹' (Metric.ball (e (i w)) ε ∩ P ⁻¹' Metric.ball (e (i w)) ε),
    (e.isOpen_inter_preimage (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hP))).mem_nhds
      ⟨hwc, Metric.mem_ball_self hε, by simp [hPw, hε]⟩, G ∘ e,
    (contMDiffOn_iff_contDiffOn.2 hG).comp (c.contMDiffOn.mono inter_subset_left)
      fun x hx => (hB hx.2.1).1.1, fun x hx => ⟨fun y hy => ?_, fun h0 => ?_⟩⟩
  · subst hy
    exact hGi hx.1 (hB hx.2.1).1.1
  · set u := e x
    have hu0 : ℓ u < 0 := (hc _ hx.1).trans_lt h0
    have hPu : ℓ (P u) = 0 := by simp [P, hℓt.ne']
    have h₀ : L (G (P u)) = 0 := by
      have hPT := (hB hx.2.2).1.2
      rw [hGf _ (hB hx.2.2).1.1 hPu.ge]
      refine hL _ ?_
      rw [hlift hPT hPu.ge, ← hc _ (e.map_target hPT.1), e.right_inv hPT.1]
      exact hPu
    obtain ⟨z, hz, h⟩ := domain_mvt (f := fun u => L (G u)) (f' := fun u => L.comp (fderiv ℝ G u))
      (fun u hu => (L.hasFDerivAt.comp u (hGd (hB hu).1.1)).hasFDerivWithinAt)
      (convex_ball (e (i w)) ε) hx.2.1 hx.2.2
    have hz' : 0 < L (fderiv ℝ G z t) :=
      (hB ((convex_ball (e (i w)) ε).segment_subset hx.2.1 hx.2.2 hz)).2
    have h₁ : P u - u = (-(ℓ u / ℓ t)) • t := by simp [P]
    rw [h₀, h₁, map_smul, smul_eq_mul] at h
    have h₂ : 0 < -(ℓ u / ℓ t) * L (fderiv ℝ G z t) :=
      mul_pos (neg_pos.2 (div_neg_of_neg_of_pos hu0 hℓt)) hz'
    have h₃ : 0 - L (G u) = -(ℓ u / ℓ t) * L (fderiv ℝ G z t) := h
    change L (G u) < 0
    linarith

end Local

section Extension

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {N N' : Set V} {L H : V →L[ℝ] ℝ} {a b δ : ℝ} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [CompactSpace M]

/-- Two embeddings of a compact manifold with corners onto parts of the halves of two submanifolds
that agree near the ends differ by a map of the whole first submanifold that is an immersion on its
half and keeps the sides of the hyperplane. -/
theorem exists_extension_of_immersions (hdim : finrank ℝ E = m + 1) (hN : IsSubmanifold (m + 1) N)
    (hN' : IsSubmanifold (m + 1) N')
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0)
    (hL' : ∀ y ∈ N', L y = 0 → ∃ v ∈ tangentSpace N' y, L v ≠ 0) (hδ : 0 < δ)
    {j : M → V} (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) j x))
    (hjr : range j = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a b})
    {φ : M → V} (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφi : Injective φ)
    (hφd : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) φ x))
    (hφr : range φ = {y | y ∈ N' ∧ 0 ≤ L y ∧ H y ∈ Icc a b})
    (hends : ∀ w, H (j w) < a + δ ∨ b - δ < H (j w) → φ w = j w)
    (hends' : ∀ w, H (φ w) < a + δ ∨ b - δ < H (φ w) → φ w = j w)
    {O : Set V} (hO : IsOpen O) (hOc : Convex ℝ O) (hjO : range j ⊆ O) (hφO : range φ ⊆ O)
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) ∞ N]
    (hι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x)) :
    ∃ f : N → V, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ f ∧
      (∀ (w : M) (x : N), j w = x → f x = φ w) ∧
      (∀ x : N, 0 ≤ L x → H x ∉ Icc a b → f x = x) ∧
      (∀ x : N, L x < 0 → L (f x) < 0) ∧
      (∀ x : N, (x : V) ∉ O → f x = x) ∧ (∀ x : N, (x : V) ∈ O → f x ∈ O) ∧
      (∀ x : N, 0 ≤ L x → Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x)) ∧
      ∀ x : N, L x = 0 → L (f x) = 0 ∧
        ∃ v, 0 < L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x v) ∧
          0 < L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x v) := by
  have hjm (w : M) : j w ∈ N ∧ 0 ≤ L (j w) ∧ H (j w) ∈ Icc a b := hjr.subset ⟨w, rfl⟩
  have hφm (w : M) : φ w ∈ N' ∧ 0 ≤ L (φ w) ∧ H (φ w) ∈ Icc a b := hφr.subset ⟨w, rfl⟩
  let i : M → N := fun w => ⟨j w, (hjm w).1⟩
  obtain ⟨hi, hid⟩ := contMDiff_isInvertible_mfderiv_of_val hdim hι hιd (i := i) hj hjd
  have hii : Injective i := fun _ _ h => hji (congrArg Subtype.val h)
  have hreg (x : N) (hx : L x = 0) :
      Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (fun x : N => L x) x) := by
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (fun x : N => L x) x
    exact D.toLinearMap.surjective (ContinuousLinearMap.coe_injective.ne <|
      mfderiv_comp_ne_zero finrank_euclideanSpace_fin hN (hι.mdifferentiableAt (by simp))
        (.of_forall Subtype.prop) (hιd x) (hL x x.2 hx))
  have hjne (w : M) (hw : L (j w) = 0) : mfderiv I 𝓘(ℝ, ℝ) (fun w => L (j w)) w ≠ 0 :=
    mfderiv_comp_ne_zero hdim hN (hj.mdifferentiableAt (by simp)) (.of_forall fun w => (hjm w).1)
      (hjd w) (hL _ (hjm w).1 hw)
  have hφne (w : M) (hw : L (φ w) = 0) : mfderiv I 𝓘(ℝ, ℝ) (fun w => L (φ w)) w ≠ 0 :=
    mfderiv_comp_ne_zero hdim hN' (hφ.mdifferentiableAt (by simp)) (.of_forall fun w => (hφm w).1)
      (hφd w) (hL' _ (hφm w).1 hw)
  -- the second embedding has the same points on the hyperplane
  have hzero (w : M) (hw : L (j w) = 0) : L (φ w) = 0 := by
    by_contra h
    have hH := mt (hends' w) fun h' => h (h' ▸ hw)
    rw [not_or, not_lt, not_lt] at hH
    obtain ⟨_, _, hι', hιd', -⟩ := exists_chartedSpace_of_isSubmanifold
      (IsEmbedding.subtypeVal (p := (· ∈ N'))) (by rwa [Subtype.range_coe])
    let i' : M → N' := fun w => ⟨φ w, (hφm w).1⟩
    obtain ⟨hi', hid'⟩ := contMDiff_isInvertible_mfderiv_of_val hdim hι' hιd' (i := i') hφ hφd
    refine hjne w hw (mfderiv_eq_zero_of_forall_le_of_mem_nhds hi'
      (fun _ _ h => hφi (congrArg Subtype.val h)) hid' ?_ (L.contMDiff.comp hj)
      fun y => hw.trans_le (hjm y).2.1)
    have hopen : IsOpen {y : N' | 0 < L y ∧ a < H y ∧ H y < b} :=
      (isOpen_Ioi.preimage (L.continuous.comp continuous_subtype_val)).inter
        (isOpen_Ioo.preimage (H.continuous.comp continuous_subtype_val))
    filter_upwards [hopen.mem_nhds ⟨(hφm w).2.1.lt_of_ne' h, by linarith, by linarith⟩] with y hy
    obtain ⟨w', hw'⟩ := hφr.ge ⟨y.2, hy.1.le, hy.2.1.le, hy.2.2.le⟩
    exact ⟨w', Subtype.ext hw'⟩
  have hinward (w : M) (hw : L (j w) = 0) : ∃ v : TangentSpace I w,
      0 < L (mfderiv I 𝓘(ℝ, V) j w v) ∧ 0 < L (mfderiv I 𝓘(ℝ, V) φ w v) := by
    obtain ⟨v, hv⟩ := exists_forall_mfderiv_pos (I := I) w
    have hj' := hv _ ((L.contMDiff.comp hj).mdifferentiableAt (by simp))
      (fun y => hw.trans_le (hjm y).2.1) (hjne w hw)
    have hφ' := hv _ ((L.contMDiff.comp hφ).mdifferentiableAt (by simp))
      (fun y => (hzero w hw).trans_le (hφm y).2.1) (hφne w (hzero w hw))
    rw [(L.hasMFDerivAt.comp w (hj.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at hj'
    rw [(L.hasMFDerivAt.comp w (hφ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at hφ'
    exact ⟨v, hj', hφ'⟩
  have hloc (w : M) (ha : a < H (j w)) (hb : H (j w) < b) : ∃ U ∈ 𝓝 (i w), ∃ g : N → V,
      ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ g U ∧
        ∀ x ∈ U, (∀ y, i y = x → g x = φ y) ∧ (L x < 0 → L (g x) < 0) := by
    have hHo : IsOpen {x : N | a < H x ∧ H x < b} :=
      isOpen_Ioo.preimage (H.continuous.comp continuous_subtype_val)
    have hr (x : N) (hx : a < H x ∧ H x < b) (h0 : 0 ≤ L x) : x ∈ range i := by
      obtain ⟨y, hy⟩ := hjr.ge ⟨x.2, h0, hx.1.le, hx.2.le⟩
      exact ⟨y, Subtype.ext hy⟩
    obtain h0 | h0 := (hjm w).2.1.eq_or_lt
    · obtain ⟨v, hv, hv'⟩ := hinward w h0.symm
      refine exists_extension_nhds hi hii hid (r := fun x => L x) (L.contMDiff.comp hι) hreg h0.symm
        (hHo.mem_nhds ⟨ha, hb⟩) hr (fun y => (hjm y).2.1) hφ hzero (hv.trans_eq ?_) hv'
      exact (DFunLike.congr_fun
        (L.hasMFDerivAt.comp w (hj.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v).symm
    · have : Nonempty M := ⟨w⟩
      have hLo : IsOpen {x : N | 0 < L x} := isOpen_lt (by fun_prop) (by fun_prop)
      refine ⟨_, (hHo.inter hLo).mem_nhds ⟨⟨ha, hb⟩, h0⟩, φ ∘ invFun i, hφ.comp_contMDiffOn
        (contMDiffOn_of_comp_isInvertible hi hii hid (hHo.inter hLo)
          (contMDiffOn_id.congr fun x hx => invFun_eq (mem_range.1 (hr x hx.1 (le_of_lt hx.2))))),
        fun x hx => ⟨?_, fun h => absurd h (le_of_lt hx.2).not_gt⟩⟩
      rintro y rfl
      rw [comp_apply, leftInverse_invFun hii]
  -- the local extensions are patched, the conditions being convex
  let t : N → Set V := fun x => {y | (∀ w, i w = x → y = φ w) ∧ (H x ∉ Icc a b → y = x) ∧
    (L x < 0 → L y < 0) ∧ ((x : V) ∉ O → y = x) ∧ ((x : V) ∈ O → y ∈ O)}
  have ht (x) : Convex ℝ (t x) := by
    intro y hy z hz p q hp hq hpq
    refine ⟨fun w hw => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => hOc (hy.2.2.2.2 h) (hz.2.2.2.2 h) hp hq hpq⟩
    · rw [hy.1 w hw, hz.1 w hw, ← add_smul, hpq, one_smul]
    · rw [hy.2.1 h, hz.2.1 h, ← add_smul, hpq, one_smul]
    · exact convex_halfSpace_lt L.toLinearMap.isLinear 0 (hy.2.2.1 h) (hz.2.2.1 h) hp hq hpq
    · rw [hy.2.2.2.1 h, hz.2.2.2.1 h, ← add_smul, hpq, one_smul]
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) N
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (𝓡 (m + 1)) ht
    fun x => by
      by_cases hx0 : L x < 0
      · refine ⟨{x | L x < 0}, (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hx0, Subtype.val,
          hι.contMDiffOn, fun y hy => ⟨?_, fun _ => rfl, fun h => h, fun _ => rfl, fun h => h⟩⟩
        rintro w rfl
        exact absurd (hjm w).2.1 hy.not_ge
      by_cases hxH : H x < a + δ ∨ b - δ < H x
      · refine ⟨{x | H x < a + δ ∨ b - δ < H x}, ((isOpen_Iio.union isOpen_Ioi).preimage
          (H.continuous.comp continuous_subtype_val)).mem_nhds hxH, Subtype.val, hι.contMDiffOn,
          fun y hy => ⟨?_, fun _ => rfl, fun h => h, fun _ => rfl, fun h => h⟩⟩
        rintro w rfl
        exact (hends w hy).symm
      rw [not_or, not_lt, not_lt] at hxH
      obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, not_lt.1 hx0, by linarith, by linarith⟩
      obtain rfl : i w = x := Subtype.ext hw
      obtain ⟨U, hU, g, hg, hgU⟩ := hloc w (by linarith [hxH.1]) (by linarith [hxH.2])
      have hgO : g (i w) ∈ O := by
        rw [(hgU _ (mem_of_mem_nhds hU)).1 w rfl]
        exact hφO ⟨w, rfl⟩
      have hH : H (i w) ∈ Ioo a b := ⟨by linarith [hxH.1], by linarith [hxH.2]⟩
      refine ⟨U ∩ ({y | H y ∈ Ioo a b} ∩ (Subtype.val ⁻¹' O ∩ g ⁻¹' O)), inter_mem hU (inter_mem
        ((isOpen_Ioo.preimage (H.continuous.comp continuous_subtype_val)).mem_nhds hH) (inter_mem
          ((hO.preimage continuous_subtype_val).mem_nhds (hjO ⟨w, rfl⟩))
          ((hg.continuousOn.continuousAt hU).preimage_mem_nhds (hO.mem_nhds hgO)))), g,
        hg.mono inter_subset_left, fun y hy => ⟨(hgU y hy.1).1,
          fun h => absurd (Ioo_subset_Icc_self hy.2.1) h, (hgU y hy.1).2,
          fun h => absurd hy.2.2.1 h, fun _ => hy.2.2.2⟩⟩
  have hfi : f ∘ i = φ := funext fun w => (hf (i w)).1 w rfl
  have hfφ (w : M) : mfderiv I 𝓘(ℝ, V) φ w =
      (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f (i w)).comp (mfderiv I (𝓡 (m + 1)) i w) := by
    rw [← hfi]
    exact mfderiv_comp w (f.contMDiff.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hιj (w : M) : mfderiv I 𝓘(ℝ, V) j w = (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V)
      (i w)).comp (mfderiv I (𝓡 (m + 1)) i w) :=
    mfderiv_comp w (hι.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hout (x : N) (hx : H x ∉ Icc a b) : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x =
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x := by
    refine EventuallyEq.mfderiv_eq ?_
    filter_upwards [(isClosed_Icc.preimage (H.continuous.comp
      continuous_subtype_val)).isOpen_compl.mem_nhds hx] with y hy using (hf y).2.1 hy
  refine ⟨f, f.contMDiff, fun w x hw => (hf x).1 w (Subtype.ext hw), fun x _ => (hf x).2.1,
    fun x => (hf x).2.2.1, fun x => (hf x).2.2.2.1, fun x => (hf x).2.2.2.2, fun x hx => ?_,
    fun x hx => ?_⟩
  · by_cases hxH : H x ∈ Icc a b
    · obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, hx, hxH⟩
      obtain rfl : i w = x := Subtype.ext hw
      obtain ⟨A, hA⟩ := hid w
      have hφA (u) : mfderiv I 𝓘(ℝ, V) φ w (A.symm u) = mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f (i w) u := by
        rw [hfφ, ← hA]
        exact congrArg (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f (i w)) (A.apply_symm_apply u)
      exact fun u v huv => A.symm.injective (hφd w ((hφA u).trans (huv.trans (hφA v).symm)))
    · rw [hout x hxH]
      exact hιd x
  · by_cases hxH : H x ∈ Icc a b
    · obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, hx.ge, hxH⟩
      obtain rfl : i w = x := Subtype.ext hw
      obtain ⟨v, hv, hv'⟩ := hinward w hx
      rw [hιj] at hv
      rw [hfφ] at hv'
      refine ⟨?_, mfderiv I (𝓡 (m + 1)) i w v, hv, hv'⟩
      rw [(hf _).1 w rfl]
      exact hzero w hx
    · obtain ⟨u, hu⟩ := hreg x hx (1 : ℝ)
      have hu' : 0 < L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x u) :=
        one_pos.trans_eq (hu.symm.trans (DFunLike.congr_fun (L.hasMFDerivAt.comp x
          (hι.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv u))
      refine ⟨?_, u, hu', ?_⟩
      · rw [(hf x).2.1 hxH]
        exact hx
      · rw [hout x hxH]
        exact hu'

/-- A diffeomorphism between compact parts of the halves of two submanifolds that is the identity
near the ends extends to a map of the whole first submanifold that is an immersion on its half and
keeps the sides of the hyperplane. -/
theorem exists_extension_of_diffeomorph (hN : IsSubmanifold (m + 1) N)
    (hN' : IsSubmanifold (m + 1) N')
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0)
    (hL' : ∀ y ∈ N', L y = 0 → ∃ v ∈ tangentSpace N' y, L v ≠ 0) (hδ : 0 < δ)
    {W W' : Bordism.CornerPiece} [CompactSpace W.carrier] (hW : finrank ℝ W.vectorSpace = m + 1)
    {j : W.carrier → V} (hj : ContMDiff W.modelWithCorners 𝓘(ℝ, V) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv W.modelWithCorners 𝓘(ℝ, V) j x))
    (hjr : range j = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a b})
    {j' : W'.carrier → V} (hj' : ContMDiff W'.modelWithCorners 𝓘(ℝ, V) ∞ j') (hji' : Injective j')
    (hjd' : ∀ x, Injective (mfderiv W'.modelWithCorners 𝓘(ℝ, V) j' x))
    (hjr' : range j' = {y | y ∈ N' ∧ 0 ≤ L y ∧ H y ∈ Icc a b})
    (e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W'.modelWithCorners⟯ W'.carrier)
    (hends : ∀ w, H (j w) < a + δ ∨ b - δ < H (j w) → j' (e w) = j w)
    (hends' : ∀ w, H (j' (e w)) < a + δ ∨ b - δ < H (j' (e w)) → j' (e w) = j w)
    {O : Set V} (hO : IsOpen O) (hOc : Convex ℝ O) (hjO : range j ⊆ O) (hjO' : range j' ⊆ O)
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) ∞ N]
    (hι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x)) :
    ∃ f : N → V, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ f ∧
      (∀ (w : W.carrier) (x : N), j w = x → f x = j' (e w)) ∧
      (∀ x : N, 0 ≤ L x → H x ∉ Icc a b → f x = x) ∧
      (∀ x : N, L x < 0 → L (f x) < 0) ∧
      (∀ x : N, (x : V) ∉ O → f x = x) ∧ (∀ x : N, (x : V) ∈ O → f x ∈ O) ∧
      (∀ x : N, 0 ≤ L x → Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x)) ∧
      ∀ x : N, L x = 0 → L (f x) = 0 ∧
        ∃ v, 0 < L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x v) ∧
          0 < L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x v) := by
  have hr : range (j' ∘ e) = range j' := e.surjective.range_comp j'
  refine exists_extension_of_immersions hW hN hN' hL hL' hδ hj hji hjd hjr (φ := j' ∘ e)
    (hj'.comp e.contMDiff) (hji'.comp e.injective) (fun x => ?_) (hr.trans hjr') hends hends' hO hOc
    hjO (hr.trans_subset hjO') hι hιd
  rw [mfderiv_comp x (hj'.mdifferentiableAt (by simp)) (e.contMDiff.mdifferentiableAt (by simp))]
  exact (hjd' _).comp (e.mfderivToContinuousLinearEquiv (by simp) x).injective

end Extension

end FurtherNotions
