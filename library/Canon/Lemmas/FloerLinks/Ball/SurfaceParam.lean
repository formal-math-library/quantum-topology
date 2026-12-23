/-
Oriented surfaces of four-space given by local parametrisations.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PlaneFrames

/-!
# Oriented surfaces given by local parametrisations

A compact subset of four-space with a set of edge points and a set of positive pairs of vectors
is an oriented surface with boundary as soon as it is, near each of its points, the image of a
half-plane under an immersion of the plane which carries the positive pairs of the plane onto the
given ones.  Conversely an embedded oriented surface has such parametrisations, and an immersion
of the plane which runs along part of one, with one positive pair, has positive pairs near by.

## Main definitions and results

* `FloerLinks.LinkedBall.positivePairs`: the positive pairs of an oriented parametrised
  surface.
* `FloerLinks.LinkedBall.IsSurfaceParam`: a local parametrisation.
* `FloerLinks.LinkedBall.eventually_mem_positivePairs_iff`: positive pairs along an immersion.
* `FloerLinks.LinkedBall.exists_param_of_surface`: the parametrisations of a surface.
* `FloerLinks.LinkedBall.exists_surface_of_params`: the surface of the parametrisations.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The determinant of two vectors of the plane. -/
def planeDet (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

section Pairs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The positive pairs of the surface parametrised by `j`. -/
def positivePairs (oS : Manifold.Orientation (𝓡∂ 2) S) (j : S → E4) : Set (E4 × E4 × E4) :=
  {q | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      q = (j s, (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s (b 0) : E4),
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s (b 1) : E4))}

end Pairs

/-- The map `e` of the open set `D` of the plane parametrises `F` near the image of its half with
nonnegative first coordinate, `C` being the image of the edge and `P` the positive pairs. -/
structure IsSurfaceParam (F C : Set E4) (P : Set (E4 × E4 × E4)) (D : Set E2) (e : E2 → E4) :
    Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ e D
  /-- The map is an immersion. -/
  injective : ∀ q ∈ D, Injective (fderiv ℝ e q)
  /-- The half of every open part of the domain goes onto a relatively open part of `F`. -/
  image : ∀ D' ⊆ D, IsOpen D' → ∃ U : Set E4, IsOpen U ∧ e '' (D' ∩ {q | 0 ≤ q 0}) = F ∩ U
  /-- The edge goes to `C`. -/
  mem_edge : ∀ q ∈ D, 0 ≤ q 0 → (e q ∈ C ↔ q 0 = 0)
  /-- The positive pairs are the images of those of the plane. -/
  mem_pairs : ∀ q ∈ D, 0 ≤ q 0 → ∀ u v, ((e q, u, v) ∈ P ↔
    ∃ a b, 0 < planeDet a b ∧ u = fderiv ℝ e q a ∧ v = fderiv ℝ e q b)

/-- A parametrisation restricts to an open subset of its domain. -/
theorem IsSurfaceParam.mono {F C : Set E4} {P : Set (E4 × E4 × E4)} {D D' : Set E2} {e : E2 → E4}
    (h : IsSurfaceParam F C P D e) (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsSurfaceParam F C P D' e :=
  ⟨hD', h.contDiffOn.mono hsub, fun q hq => h.injective q (hsub hq),
    fun D'' h'' => h.image D'' (h''.trans hsub), fun q hq => h.mem_edge q (hsub hq),
    fun q hq => h.mem_pairs q (hsub hq)⟩

/-- A parametrisation of a set parametrises every set which agrees with it near the image. -/
theorem IsSurfaceParam.of_inter {F F' C C' : Set E4} {P P' : Set (E4 × E4 × E4)} {D : Set E2}
    {e : E2 → E4} (h : IsSurfaceParam F C P D e) {O : Set E4} (hO : IsOpen O)
    (hF : F ∩ O = F' ∩ O) (hC : C ∩ O = C' ∩ O)
    (hP : ∀ x ∈ O, ∀ u v, (x, u, v) ∈ P ↔ (x, u, v) ∈ P') :
    IsSurfaceParam F' C' P' (D ∩ e ⁻¹' O) e := by
  have hD : IsOpen (D ∩ e ⁻¹' O) :=
    h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hO
  have h' := h.mono hD inter_subset_left
  refine ⟨hD, h'.contDiffOn, h'.injective, fun D' hD' hD'o => ?_, fun q hq hq0 => ?_,
    fun q hq hq0 u v => ?_⟩
  · obtain ⟨U, hU, hUe⟩ := h'.image D' hD' hD'o
    refine ⟨U ∩ O, hU.inter hO, ?_⟩
    have hsub : e '' (D' ∩ {q | 0 ≤ q 0}) ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hD' hq.1).2
    rw [← inter_eq_left.2 hsub, hUe, inter_assoc, inter_comm U O, ← inter_assoc, hF, inter_assoc]
  · rw [← h'.mem_edge q hq hq0]
    exact ⟨fun hx => (hC.ge ⟨hx, hq.2⟩).1, fun hx => (hC.le ⟨hx, hq.2⟩).1⟩
  · rw [← hP _ hq.2]
    exact h'.mem_pairs q hq hq0 u v

/-- An immersion of the plane has a smooth left inverse near a point. -/
theorem exists_left_inverse_immersion {D : Set E2} {e : E2 → E4} {q₀ : E2} (hD : IsOpen D)
    (hq₀ : q₀ ∈ D) (he : ContDiffOn ℝ ∞ e D) (hinj : Injective (fderiv ℝ e q₀)) :
    ∃ (W : Set E4) (ρ : E4 → E2) (D₁ : Set E2), IsOpen W ∧ ContDiffOn ℝ ∞ ρ W ∧ IsOpen D₁ ∧
      q₀ ∈ D₁ ∧ D₁ ⊆ D ∧ ∀ q ∈ D₁, e q ∈ W ∧ ρ (e q) = q := by
  obtain ⟨q, -, L, Θ, V, hV, haV, hVD, hΘ, -, hval⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) hD hq₀ he hinj
  refine ⟨Θ.source, fun y => (L.symm (Θ y)).1, V, Θ.open_source,
    contDiff_fst.comp_contDiffOn (L.symm.contDiff.comp_contDiffOn hΘ), hV, haV, hVD,
    fun z hz => ⟨(hval z hz).1, ?_⟩⟩
  show (L.symm (Θ (e z))).1 = z
  rw [(hval z hz).2, L.symm_apply_apply]

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S → E4}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Coordinates of a surface through an immersion of the plane have bijective differentials, and
the differential of the surface is that of the immersion after theirs. -/
theorem mfderiv_coordinate (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) {O : Set S}
    (hO : IsOpen O)
    {D : Set E2} {e : E2 → E4} (hD : IsOpen D) (he : ContDiffOn ℝ ∞ e D) {c : S → E2}
    (hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c O) (hcD : ∀ z ∈ O, c z ∈ D)
    (hec : ∀ z ∈ O, e (c z) = j z) {z : S} (hz : z ∈ O) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡 2) c z) ∧ ∀ v, (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j z v : E4) =
      fderiv ℝ e (c z) (mfderiv (𝓡∂ 2) (𝓡 2) c z v) := by
  have hcd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) c z :=
    (hc.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E4) e (c z) :=
    ((he.contDiffAt (hD.mem_nhds (hcD z hz))).differentiableAt (by simp)).mdifferentiableAt
  have hchain : ∀ v, (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j z v : E4) =
      fderiv ℝ e (c z) (mfderiv (𝓡∂ 2) (𝓡 2) c z v) := fun v => by
    have heq : e ∘ c =ᶠ[𝓝 z] j := eventually_of_mem (hO.mem_nhds hz) hec
    have h := DFunLike.congr_fun ((heq.mfderiv_eq).symm.trans (mfderiv_comp z hed hcd)) v
    rw [mfderiv_eq_fderiv] at h
    exact h
  refine ⟨?_, hchain⟩
  have hi : Injective (mfderiv (𝓡∂ 2) (𝓡 2) c z) := fun v w e' => hd z (by
    show (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j z v : E4) = (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j z w : E4)
    rw [hchain, hchain, e'])
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (show E2 →ₗ[ℝ] E2 from (mfderiv (𝓡∂ 2) (𝓡 2) c z).toLinearMap))).1 hi⟩

/-- The orientation of an open part of a surface given by coordinates in the plane. -/
theorem exists_coordinate_orientation
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) {O : TopologicalSpace.Opens S}
    {D : Set E2} {e : E2 → E4} (hD : IsOpen D) (he : ContDiffOn ℝ ∞ e D) {c : S → E2}
    (hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c O) (hcD : ∀ z ∈ O, c z ∈ D)
    (hec : ∀ z ∈ O, e (c z) = j z) :
    ∃ oc : Manifold.Orientation (𝓡∂ 2) O, ∀ z : O,
      (∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (z : S)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (z : S))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oc.toFun z) ↔
          0 < planeDet (mfderiv (𝓡∂ 2) (𝓡 2) c z (b 0)) (mfderiv (𝓡∂ 2) (𝓡 2) c z (b 1))) ∧
      ∀ a a', 0 < planeDet a a' → ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (z : S)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (z : S))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oc.toFun z) ∧
          mfderiv (𝓡∂ 2) (𝓡 2) c z (b 0) = a ∧ mfderiv (𝓡∂ 2) (𝓡 2) c z (b 1) = a' := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hs : ContMDiff (𝓡∂ 2) (𝓡 2) 1 fun z : O => c z := fun z =>
    (((hc.contMDiffAt (O.2.mem_nhds z.2)).of_le (by simp)).comp z (contMDiff_subtype_val z))
  have hval : ∀ z : O, mfderiv (𝓡∂ 2) (𝓡 2) (fun w : O => c w) z =
      mfderiv (𝓡∂ 2) (𝓡 2) c (z : S) := fun z => by
    rw [show (fun w : O => c w) = c ∘ Subtype.val from rfl, mfderiv_comp z
      ((hc.contMDiffAt (O.2.mem_nhds z.2)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero)]
    exact ContinuousLinearMap.ext fun v => congrArg (mfderiv (𝓡∂ 2) (𝓡 2) c (z : S))
      (DFunLike.congr_fun (mfderiv_opens_subtype_val O z) v)
  have hb : ∀ z : O, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (fun w : O => c w) z) := fun z => by
    rw [hval z]
    exact (mfderiv_coordinate hd O.2 hD he hc hcD hec z.2).1
  refine ⟨(Orientation.euclidean 2).comap _ hs hb, fun z => ⟨fun b => ?_, fun a a' h => ?_⟩⟩
  · have h := Orientation.comap_plane_basis_iff hs hb z b
    simp only [mvfderiv, hval] at h
    exact h
  · obtain ⟨b, h1, h2, h3⟩ := Orientation.exists_comap_plane_basis hs hb z h
    simp only [mvfderiv, hval] at h2 h3
    exact ⟨b, h1, h2, h3⟩

/-- Where the orientation of a surface is that of coordinates through an immersion, the positive
pairs are the images of those of the plane. -/
theorem mem_positivePairs_iff (oS : Manifold.Orientation (𝓡∂ 2) S)
    (hi : Injective j)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) {O : TopologicalSpace.Opens S}
    {D : Set E2} {e : E2 → E4} (hD : IsOpen D) (he : ContDiffOn ℝ ∞ e D) {c : S → E2}
    (hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c O) (hcD : ∀ z ∈ O, c z ∈ D)
    (hec : ∀ z ∈ O, e (c z) = j z) (z : O)
    (h : ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (z : S)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (z : S))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun z) ↔
        0 < planeDet (mfderiv (𝓡∂ 2) (𝓡 2) c z (b 0)) (mfderiv (𝓡∂ 2) (𝓡 2) c z (b 1)))
    (h' : ∀ a a', 0 < planeDet a a' → ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (z : S)),
      mfderiv (𝓡∂ 2) (𝓡 2) c z (b 0) = a ∧ mfderiv (𝓡∂ 2) (𝓡 2) c z (b 1) = a')
    (u v : E4) : (j z, u, v) ∈ positivePairs oS j ↔
      ∃ a b, 0 < planeDet a b ∧ u = fderiv ℝ e (c z) a ∧ v = fderiv ℝ e (c z) b := by
  have hchain := (mfderiv_coordinate hd O.2 hD he hc hcD hec z.2).2
  constructor
  · rintro ⟨s, b, hb, hq⟩
    obtain rfl : (z : S) = s := hi (congrArg Prod.fst hq)
    exact ⟨_, _, (h b).1 hb, (congrArg (fun p : E4 × E4 × E4 => p.2.1) hq).trans (hchain _),
      (congrArg (fun p : E4 × E4 × E4 => p.2.2) hq).trans (hchain _)⟩
  · rintro ⟨a, a', hdet, rfl, rfl⟩
    obtain ⟨b, h0, h1⟩ := h' a a' hdet
    refine ⟨z, b, (h b).2 (by rw [h0, h1]; exact hdet), ?_⟩
    rw [hchain, hchain, h0, h1]
    rfl

variable [CompactSpace S]

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- An injective continuous map of a compact surface carries open sets to relatively open sets. -/
theorem exists_isOpen_range_inter (hj : Continuous j) (hi : Injective j) {V : Set S}
    (hV : IsOpen V) : ∃ U : Set E4, IsOpen U ∧ j '' V = range j ∩ U := by
  obtain ⟨U, hU, hUV⟩ := (hj.isClosedEmbedding hi).isInducing.isOpen_iff.1 hV
  exact ⟨U, hU, by rw [← hUV, image_preimage_eq_inter_range, inter_comm]⟩

/-- **Positive pairs along an immersion.**  An immersion of the plane which on a set `H` runs
onto a neighbourhood of a point in a surface, and there carries one positive pair to a positive
pair, carries the positive pairs to the positive ones at all points of `H` near by. -/
theorem eventually_mem_positivePairs_iff (oS : Manifold.Orientation (𝓡∂ 2) S)
    (hj : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ j) (hi : Injective j)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) {D : Set E2} {e : E2 → E4} {q₀ : E2}
    (hD : IsOpen D) (hq₀ : q₀ ∈ D) (he : ContDiffOn ℝ ∞ e D)
    (hinj : Injective (fderiv ℝ e q₀)) {H : Set E2} (hH : q₀ ∈ H)
    (hmem : ∀ᶠ q in 𝓝[H] q₀, e q ∈ range j)
    (hcov : ∀ D' : Set E2, IsOpen D' → q₀ ∈ D' →
      ∀ᶠ x in 𝓝 (e q₀), x ∈ range j → x ∈ e '' (D' ∩ H))
    (hpos : ∃ a b, 0 < planeDet a b ∧
      (e q₀, fderiv ℝ e q₀ a, fderiv ℝ e q₀ b) ∈ positivePairs oS j) :
    ∀ᶠ q in 𝓝[H] q₀, ∀ u v, ((e q, u, v) ∈ positivePairs oS j ↔
      ∃ a b, 0 < planeDet a b ∧ u = fderiv ℝ e q a ∧ v = fderiv ℝ e q b) := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W, ρ, D₁, hW, hρ, hD₁, hq₁, hD₁D, hρe⟩ := exists_left_inverse_immersion hD hq₀ he hinj
  obtain ⟨s₀, hs₀⟩ : e q₀ ∈ range j := hmem.self_of_nhdsWithin hH
  let O : TopologicalSpace.Opens S :=
    ⟨interior {s | j s ∈ e '' (D₁ ∩ H)}, isOpen_interior⟩
  have hs₀O : s₀ ∈ O := mem_interior_iff_mem_nhds.2 (by
    filter_upwards [hj.continuous.continuousAt.eventually
      (hs₀.symm ▸ hcov D₁ hD₁ hq₁)] with s hs using hs (mem_range_self s))
  have hO : ∀ z ∈ O, ∃ q ∈ D₁ ∩ H, e q = j z := fun z hz =>
    interior_subset (s := {s | j s ∈ e '' (D₁ ∩ H)}) hz
  let c : S → E2 := fun s => ρ (j s)
  have hcval : ∀ z ∈ O, ∀ q ∈ D₁, e q = j z → c z = q := fun z _ q hq h => by
    show ρ (j z) = q
    rw [← h, (hρe q hq).2]
  have hcD : ∀ z ∈ O, c z ∈ D := fun z hz => by
    obtain ⟨q, hq, h⟩ := hO z hz
    rw [hcval z hz q hq.1 h]
    exact hD₁D hq.1
  have hec : ∀ z ∈ O, e (c z) = j z := fun z hz => by
    obtain ⟨q, hq, h⟩ := hO z hz
    rw [hcval z hz q hq.1 h, h]
  have hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c O := by
    refine hρ.contMDiffOn.comp hj.contMDiffOn fun z hz => ?_
    obtain ⟨q, hq, h⟩ := hO z hz
    show j z ∈ W
    rw [← h]
    exact (hρe q hq.1).1
  obtain ⟨oc, hoc⟩ := exists_coordinate_orientation hd hD he hc hcD hec
  -- the two orientations agree at the point
  have h₀ : (oS.restrictOpens O).toFun ⟨s₀, hs₀O⟩ = oc.toFun ⟨s₀, hs₀O⟩ := by
    obtain ⟨a, b, hdet, s, B, hB, hq⟩ := hpos
    rw [← hs₀] at hq
    obtain rfl : s₀ = s := hi (congrArg Prod.fst hq)
    replace hq := And.intro (congrArg (fun p : E4 × E4 × E4 => p.2.1) hq)
      (congrArg (fun p : E4 × E4 × E4 => p.2.2) hq)
    have hc₀ : c s₀ = q₀ := hcval s₀ hs₀O q₀ hq₁ hs₀.symm
    have hchain := (mfderiv_coordinate hd O.2 hD he hc hcD hec hs₀O).2
    rw [hchain, hchain, hc₀] at hq
    have e1 := hinj hq.1
    have e2 := hinj hq.2
    refine (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s₀)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))).injective ?_
    exact hB.symm.trans (((hoc ⟨s₀, hs₀O⟩).1 B).2 (by rw [e1, e2] at hdet; exact hdet))
  -- and so near it
  have hev := Orientation.eventually_eq_of_eq h₀
  obtain ⟨T, hT, hTo, hsT⟩ := eventually_nhds_iff.1 hev
  obtain ⟨U, hU, hUT⟩ := exists_isOpen_range_inter hj.continuous hi
    (O.2.isOpenMap_subtype_val T hTo)
  have hqU : e q₀ ∈ U := by
    have h : j s₀ ∈ range j ∩ U := hUT ▸ ⟨s₀, ⟨⟨s₀, hs₀O⟩, hsT, rfl⟩, rfl⟩
    exact hs₀ ▸ h.2
  filter_upwards [hmem, nhdsWithin_le_nhds (hD₁.mem_nhds hq₁), nhdsWithin_le_nhds
    ((he.continuousOn.continuousAt (hD.mem_nhds hq₀)).preimage_mem_nhds (hU.mem_nhds hqU))]
    with q hqr hqD hqU u v
  obtain ⟨-, ⟨z, hzT, rfl⟩, hz⟩ : e q ∈ j '' (Subtype.val '' T) := hUT.ge ⟨hqr, hqU⟩
  have hzo : (oS.toFun z : _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) (z : S)) _) =
      oc.toFun z := hT z hzT
  rw [← hz, ← hcval z z.2 q hqD hz.symm]
  refine mem_positivePairs_iff oS hi hd hD he hc hcD hec z (fun b => ?_) (fun a a' h => ?_) u v
  · rw [hzo]
    exact (hoc z).1 b
  · obtain ⟨b, -, hb⟩ := (hoc z).2 a a' h
    exact ⟨b, hb⟩

/-- **The parametrisations of a surface.** -/
theorem exists_param_of_surface (oS : Manifold.Orientation (𝓡∂ 2) S)
    (hj : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ j) (hi : Injective j)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) (s₀ : S) :
    ∃ (D : Set E2) (e : E2 → E4) (q₀ : E2), q₀ ∈ D ∧ 0 ≤ q₀ 0 ∧ e q₀ = j s₀ ∧
      IsSurfaceParam (range j) (j '' (𝓡∂ 2).boundary S) (positivePairs oS j) D e := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  set ψ := extChartAt (𝓡∂ 2) s₀ with hψ
  set a := ψ s₀ with ha
  set k : E2 → E4 := j ∘ ψ.symm with hk
  have hrange : range (𝓡∂ 2) = {y : E2 | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace 2
  have hks : ContDiffOn ℝ ∞ k ψ.target :=
    contMDiffOn_iff_contDiffOn.1 (hj.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀))
  obtain ⟨N₀, hN₀, haN₀, hN₀t⟩ :=
    mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) s₀)
  rw [hrange] at hN₀t
  obtain ⟨g, O, hO, haO, hgs, hgk⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := k) (x := a)
    (hks.mono hN₀t) (hN₀.mem_nhds haN₀)
  have hat : a ∈ ψ.target := mem_extChartAt_target s₀
  have ha0 : 0 ≤ a 0 := by
    have h := extChartAt_target_subset_range s₀ hat
    rwa [hrange] at h
  have hga : g a = j s₀ := by
    rw [hgk a haO ha0]
    exact congrArg j (ψ.left_inv (mem_extChartAt_source s₀))
  have hgd : ∀ w, fderiv ℝ g a w = (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s₀ w : E4) := by
    intro w
    have h2 : fderivWithin ℝ k (range (𝓡∂ 2)) a = fderiv ℝ g a := by
      rw [← ((hgs.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).fderivWithin
        ((𝓡∂ 2).uniqueDiffOn a (by rwa [hrange]))]
      refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds haO), self_mem_nhdsWithin] with y hy hyr
        rw [hrange] at hyr
        exact (hgk y hy hyr).symm
      · exact (hgk a haO ha0).symm
    rw [← h2]
    have h := hj.mdifferentiableAt (x := s₀) (by simp)
    rw [h.mfderiv]
    rfl
  have hginj : Injective (fderiv ℝ g a) := fun v w e => hd s₀ (by
    show (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s₀ v : E4) = (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s₀ w : E4)
    rw [← hgd, ← hgd, e])
  -- a positive basis at the point fixes the side
  let std : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let B : Basis (Fin 2) ℝ E2 := std.adjustToOrientation
    (_root_.Orientation.reindex ℝ E2 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      (oS.toFun s₀))
  have hBo : B.orientation = _root_.Orientation.reindex ℝ E2
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s₀) :=
    std.orientation_adjustToOrientation _
  have hBdet : planeDet (B 0) (B 1) ≠ 0 := by
    have h := (std.isUnit_det B).ne_zero
    rw [Basis.det_apply, Matrix.det_fin_two] at h
    simp [Basis.toMatrix_apply, std] at h
    intro h0
    exact h (by rw [planeDet] at h0; linarith)
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * planeDet (B 0) (B 1) := by
    rcases lt_or_gt_of_ne hBdet with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  let A : E2 →L[ℝ] E2 := (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (σ • EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)
  have hA0 : ∀ q, A q 0 = q 0 := fun q => by simp [A]
  have hA1 : ∀ q, A q 1 = σ * q 1 := fun q => by simp [A]
  have hAA : ∀ q, A (A q) = q := fun q => PiLp.ext fun i => by
    fin_cases i
    · exact (hA0 _).trans (hA0 q)
    · show A (A q) 1 = q 1
      rw [hA1, hA1, ← mul_assoc, hσ, one_mul]
  have hAinj : Injective A := LeftInverse.injective hAA
  set e : E2 → E4 := g ∘ A with he
  set q₀ : E2 := A a with hq₀
  have hAq₀ : A q₀ = a := hAA a
  -- the domain
  set N : Set E2 := (O ∩ (fderiv ℝ g) ⁻¹' {L | Injective L}) ∩ N₀ with hN
  have hNo : IsOpen N := ((hgs.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
    ContinuousLinearMap.isOpen_injective).inter hN₀
  have haN : a ∈ N := ⟨⟨haO, hginj⟩, haN₀⟩
  set D : Set E2 := A ⁻¹' N with hD
  have hDo : IsOpen D := hNo.preimage A.continuous
  have hes : ContDiffOn ℝ ∞ e D := hgs.comp A.contDiff.contDiffOn fun q hq => hq.1.1
  have hed : ∀ q ∈ D, ∀ v, fderiv ℝ e q v = fderiv ℝ g (A q) (A v) := fun q hq v => by
    rw [he, fderiv_comp q ((hgs.contDiffAt (hO.mem_nhds hq.1.1)).differentiableAt (by simp))
      A.differentiableAt, A.fderiv]
    rfl
  have heinj : ∀ q ∈ D, Injective (fderiv ℝ e q) := fun q hq v w h => by
    rw [hed q hq, hed q hq] at h
    exact hAinj (hq.1.2 h)
  -- a point of the half of the domain is a point of the surface in the chart
  have hchart : ∀ q ∈ D, 0 ≤ q 0 → A q ∈ ψ.target ∧ e q = j (ψ.symm (A q)) := fun q hq h0 => by
    have h0' : (0 : ℝ) ≤ A q 0 := by rwa [hA0]
    exact ⟨hN₀t ⟨hq.2, h0'⟩, hgk (A q) hq.1.1 h0'⟩
  have himg : ∀ D' ⊆ D, IsOpen D' →
      ∃ U : Set E4, IsOpen U ∧ e '' (D' ∩ {q | 0 ≤ q 0}) = range j ∩ U := by
    intro D' hD' hD'o
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_range_inter hj.continuous hi
      ((continuousOn_extChartAt (I := 𝓡∂ 2) s₀).isOpen_inter_preimage
        (isOpen_extChartAt_source s₀)
        (hD'o.preimage A.continuous))
    refine ⟨U, hU, hUe ▸ ?_⟩
    ext x
    constructor
    · rintro ⟨q, ⟨hq, h0⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hchart q (hD' hq) h0
      refine ⟨ψ.symm (A q), ⟨ψ.map_target h1, ?_⟩, h2.symm⟩
      show A (ψ (ψ.symm (A q))) ∈ D'
      rw [ψ.right_inv h1, hAA]
      exact hq
    · rintro ⟨z, ⟨hz, hzD⟩, rfl⟩
      have h0 : (0 : ℝ) ≤ A (ψ z) 0 := by
        rw [hA0]
        have h := extChartAt_target_subset_range s₀ (ψ.map_source hz)
        rwa [hrange] at h
      refine ⟨A (ψ z), ⟨hzD, h0⟩, ?_⟩
      rw [(hchart _ (hD' hzD) h0).2, hAA, ψ.left_inv hz]
  have hedge : ∀ q ∈ D, 0 ≤ q 0 → (e q ∈ j '' (𝓡∂ 2).boundary S ↔ q 0 = 0) := by
    intro q hq h0
    obtain ⟨h1, h2⟩ := hchart q hq h0
    rw [h2, hi.mem_set_image]
    set z := ψ.symm (A q) with hz
    have hzs : z ∈ (chartAt (EuclideanHalfSpace 2) s₀).source := by
      rw [← extChartAt_source (I := 𝓡∂ 2)]
      exact ψ.map_target h1
    show (𝓡∂ 2).IsBoundaryPoint z ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ s₀) hzs]
    rw [show (chartAt (EuclideanHalfSpace 2) s₀).extend (𝓡∂ 2) z = A q from ψ.right_inv h1]
    have hI : (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) s₀ z) = A q := ψ.right_inv h1
    have hint : A q ∈ interior ((chartAt (EuclideanHalfSpace 2) s₀).extend (𝓡∂ 2)).target ↔
        A q ∈ interior (range (𝓡∂ 2)) :=
      ⟨fun h => interior_mono (extChartAt_target_subset_range s₀) h, fun h =>
        hI ▸ OpenPartialHomeomorph.mem_interior_extend_target _
          ((chartAt (EuclideanHalfSpace 2) s₀).map_source hzs) (hI.symm ▸ h)⟩
    rw [hint, interior_range_modelWithCornersEuclideanHalfSpace]
    show ¬ 0 < A q 0 ↔ q 0 = 0
    rw [hA0, not_lt]
    exact ⟨fun h => le_antisymm h h0, fun h => h.le⟩
  have hq₀D : q₀ ∈ D := show A q₀ ∈ N from hAq₀ ▸ haN
  have hq₀0 : 0 ≤ q₀ 0 := by rw [hq₀, hA0]; exact ha0
  have heq₀ : e q₀ = j s₀ := (congrArg g hAq₀).trans hga
  -- positive pairs near the point
  have hev := eventually_mem_positivePairs_iff oS hj hi hd hDo hq₀D hes (heinj q₀ hq₀D)
    (H := {q | 0 ≤ q 0}) hq₀0
    (eventually_of_mem (inter_mem_nhdsWithin _ (hDo.mem_nhds hq₀D)) fun q hq =>
      ⟨_, (hchart q hq.2 hq.1).2.symm⟩)
    (fun D' hD' hq' => by
      obtain ⟨U, hU, hUe⟩ := himg (D' ∩ D) inter_subset_right (hD'.inter hDo)
      have hqU : e q₀ ∈ U := (hUe.le ⟨q₀, ⟨⟨hq', hq₀D⟩, hq₀0⟩, rfl⟩).2
      filter_upwards [hU.mem_nhds hqU] with x hx hxr
      obtain ⟨q, hq, rfl⟩ := hUe.ge ⟨hxr, hx⟩
      exact ⟨q, ⟨hq.1.1, hq.2⟩, rfl⟩)
    ⟨A (B 0), A (B 1), by
      simp only [planeDet, hA0, hA1]
      rw [planeDet] at hσd
      linarith, s₀, B, hBo, by
      rw [heq₀, hed q₀ hq₀D, hed q₀ hq₀D, hAq₀, hAA, hAA]
      exact Prod.ext rfl (Prod.ext (hgd _) (hgd _))⟩
  obtain ⟨D₂, hD₂, hq₂, hD₂e⟩ := mem_nhdsWithin.1 hev
  exact ⟨D ∩ D₂, e, q₀, ⟨hq₀D, hq₂⟩, hq₀0, heq₀, hDo.inter hD₂,
    hes.mono inter_subset_left, fun q hq => heinj q hq.1,
    fun D' hD' => himg D' (hD'.trans inter_subset_left), fun q hq => hedge q hq.1,
    fun q hq h0 => hD₂e ⟨hq.2, h0⟩⟩

end Surface

/-- **The surface of local parametrisations.**  A compact set which has local parametrisations at
all its points is the image of an embedded oriented surface with boundary, with the given edge
points and positive pairs. -/
theorem exists_surface_of_params {F C : Set E4} {P : Set (E4 × E4 × E4)} (hF : IsCompact F)
    (hC : C ⊆ F) (hP : ∀ q ∈ P, q.1 ∈ F)
    (h : ∀ x ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q₀ : E2), q₀ ∈ D ∧ 0 ≤ q₀ 0 ∧ e q₀ = x ∧
      IsSurfaceParam F C P D e) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (oS : Manifold.Orientation (𝓡∂ 2) S) (ι : S → E4),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ ι ∧ Injective ι ∧
      (∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι s)) ∧ range ι = F ∧
      ι '' (𝓡∂ 2).boundary S = C ∧ positivePairs oS ι = P := by
  let L : E4 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set F' : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := L '' F with hF'
  let π : ℝ × ℝ →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hπ0 : ∀ p, π p 0 = p.1 := fun p => by simp [π]
  have hπ1 : ∀ p, π p 1 = p.2 := fun p => by simp [π]
  have hπinj : Injective π := fun p p' e =>
    Prod.ext (by rw [← hπ0, e, hπ0]) (by rw [← hπ1, e, hπ1])
  have hFmem : ∀ x : F', L.symm x ∈ F := fun x => by
    obtain ⟨y, hy, e⟩ := x.2
    rw [← e, L.symm_apply_apply]
    exact hy
  choose D e q₀ hq₀ hq₀0 heq hpar using fun x : F' => h (L.symm x) (hFmem x)
  have hchart : ∀ x : F', ∃ d : HalfPlaneChart Knot.flatPlaneIncl Knot.flatPlaneProj F' x,
      (Knot.flatPlaneProj (d.toFlat x) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ L '' C) ∧
      ∀ y ∈ F', y ∈ d.toFlat.source → π (d.toFlat y 0, d.toFlat y 1) ∈ D x ∧
        e x (π (d.toFlat y 0, d.toFlat y 1)) = L.symm y := by
    intro x
    have hπq : π (q₀ x 0, q₀ x 1) = q₀ x := PiLp.ext fun i => by
      fin_cases i
      · exact hπ0 _
      · exact hπ1 _
    have hDo : IsOpen (π ⁻¹' D x) := (hpar x).isOpen.preimage π.continuous
    have hGd : ∀ p ∈ π ⁻¹' D x, ∀ v,
        fderiv ℝ (fun p => L (e x (π p))) p v = L (fderiv ℝ (e x) (π p) (π v)) := fun p hp v => by
      have h1 := (((hpar x).contDiffOn.contDiffAt
        ((hpar x).isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun p => L (e x (π p))) _ p :=
        L.hasFDerivAt.comp p (h1.comp p π.hasFDerivAt)
      rw [h2.fderiv]
      rfl
    obtain ⟨d, hd0, hdG⟩ := Knot.exists_halfPlaneChart_of_param (F := F') hDo
      (p₀ := (q₀ x 0, q₀ x 1)) (G := fun p => L (e x (π p)))
      (show π _ ∈ D x by rw [hπq]; exact hq₀ x) (hq₀0 x)
      (L.contDiff.comp_contDiffOn ((hpar x).contDiffOn.comp π.contDiff.contDiffOn fun _ hp => hp))
      (fun v w hvw => by
        have hp : π (q₀ x 0, q₀ x 1) ∈ D x := by rw [hπq]; exact hq₀ x
        rw [hGd _ hp, hGd _ hp] at hvw
        exact hπinj ((hpar x).injective _ hp (L.injective hvw)))
      (fun D' hD' hD'o => by
        obtain ⟨U, hU, hUe⟩ := (hpar x).image
          ((fun q : E2 => (q 0, q 1)) ⁻¹' D') (fun q hq => by
            have hm : π (q 0, q 1) ∈ D x := hD' hq
            rwa [show π (q 0, q 1) = q from PiLp.ext fun i => by
              fin_cases i
              · exact hπ0 _
              · exact hπ1 _] at hm)
          (hD'o.preimage (by fun_prop))
        refine ⟨L.symm ⁻¹' U, hU.preimage L.symm.continuous, ?_⟩
        ext y
        constructor
        · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
          have hm : e x (π p) ∈ F ∩ U := hUe.le ⟨π p, ⟨show (π p 0, π p 1) ∈ D' by
            rwa [hπ0, hπ1], show (0 : ℝ) ≤ π p 0 by rw [hπ0]; exact hp0⟩, rfl⟩
          exact ⟨mem_image_of_mem L hm.1, by simpa using hm.2⟩
        · rintro ⟨⟨z, hz, rfl⟩, hzU⟩
          obtain ⟨q, ⟨hq, hq0⟩, rfl⟩ := hUe.ge ⟨hz, by simpa using hzU⟩
          exact ⟨(q 0, q 1), ⟨hq, hq0⟩, congrArg L (congrArg (e x) (PiLp.ext fun i => by
            fin_cases i
            · exact hπ0 _
            · exact hπ1 _))⟩)
      (x := x) (by rw [hπq, heq x, L.apply_symm_apply])
    refine ⟨d, ?_, fun y hy hys => ?_⟩
    · rw [hd0, ← (hpar x).mem_edge _ (hq₀ x) (hq₀0 x), heq x]
      constructor
      · exact fun hx => ⟨_, hx, L.apply_symm_apply _⟩
      · rintro ⟨z, hz, hze⟩
        rwa [← hze, L.symm_apply_apply]
    · obtain ⟨h1, h2⟩ := hdG y hy hys
      exact ⟨h1, (L.symm_apply_apply _).symm.trans (congrArg L.symm h2)⟩
  choose d hdC hdG using hchart
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := Manifold.exists_chartedSpace_of_halfPlaneChart
    (C := L '' C) fun x : F' => ⟨d x, hdC x⟩
  let := cs
  have hm' : IsManifold (𝓡∂ 2) ∞ F' := hm
  have : IsManifold (𝓡∂ 2) 1 F' := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace F' := isCompact_iff_compactSpace.1 (hF.image L.continuous)
  let ι : F' → E4 := fun x => L.symm x.1
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞
      (Subtype.val : F' → EuclideanSpace ℝ (Fin 3) × ℝ) := hsd.contMDiff
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ ι := L.symm.contDiff.contMDiff.comp hval
  have hιi : Injective ι := fun x y h => Subtype.ext (L.symm.injective h)
  have hιd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι s) := fun s v w h => by
    refine hinj s (L.symm.injective ?_)
    have hc := mfderiv_comp s (g := L.symm) L.symm.differentiableAt.mdifferentiableAt
      ((hval s).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, L.symm.fderiv] at hc
    exact (DFunLike.congr_fun hc v).symm.trans (h.trans (DFunLike.congr_fun hc w))
  -- the coordinates
  let O : F' → TopologicalSpace.Opens F' := fun x =>
    ⟨{z | z.1 ∈ (d x).toFlat.source}, (d x).toFlat.open_source.preimage continuous_subtype_val⟩
  let c : F' → F' → E2 := fun x z => π ((d x).toFlat z 0, (d x).toFlat z 1)
  have hc : ∀ x, ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ (c x) (O x) := fun x => by
    have h1 : ContDiffOn ℝ ∞ (fun y => π ((d x).toFlat y 0, (d x).toFlat y 1))
        (d x).toFlat.source :=
      π.contDiff.comp_contDiffOn
        (((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (d x).contDiffOn).prodMk
        ((EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (d x).contDiffOn))
    exact h1.contMDiffOn.comp hval.contMDiffOn fun z hz => hz
  have hcD : ∀ x, ∀ z ∈ O x, c x z ∈ D x ∧ e x (c x z) = ι z := fun x z hz => hdG x z z.2 hz
  have hc0 : ∀ x, ∀ z ∈ O x, 0 ≤ c x z 0 := fun x z hz => by
    show 0 ≤ π _ 0
    rw [hπ0, ← Knot.flatPlaneProj_apply_zero]
    exact ((d x).apply_mem z.2 hz).2
  choose oc hoc using fun x => exists_coordinate_orientation hιd (O := O x) (hpar x).isOpen
    (hpar x).contDiffOn (hc x) (fun z hz => (hcD x z hz).1) (fun z hz => (hcD x z hz).2)
  have hchain : ∀ x, ∀ z ∈ O x, ∀ v, (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι z v : E4) =
      fderiv ℝ (e x) (c x z) (mfderiv (𝓡∂ 2) (𝓡 2) (c x) z v) := fun x z hz =>
    (mfderiv_coordinate hιd (O x).2 (hpar x).isOpen (hpar x).contDiffOn (hc x)
      (fun z hz => (hcD x z hz).1) (fun z hz => (hcD x z hz).2) hz).2
  -- the positive bases of the coordinates are those of the pairs
  have hbasis : ∀ x (z : O x) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (z : F'))),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (z : F'))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) ((oc x).toFun z) ↔
        (ι z, (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι z (b 0) : E4),
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι z (b 1) : E4)) ∈ P := by
    intro x z b
    rw [(hoc x z).1 b, hchain x z z.2, hchain x z z.2]
    have key := fun u v => (hpar x).mem_pairs _ (hcD x z z.2).1 (hc0 x z z.2) u v
    simp only [(hcD x z z.2).2] at key
    refine Iff.trans ⟨fun h => ⟨_, _, h, rfl, rfl⟩, ?_⟩ (key _ _).symm
    rintro ⟨a, a', h, ha, ha'⟩
    rwa [(hpar x).injective _ (hcD x z z.2).1 ha, (hpar x).injective _ (hcD x z z.2).1 ha']
  have hself : ∀ x : F', x ∈ O x := fun x => (d x).mem_source
  have hagree : ∀ x (z : O x), ((oc x).toFun z : _root_.Orientation ℝ
      (TangentSpace (𝓡∂ 2) (z : F')) _) = (oc z).toFun ⟨z, hself z⟩ := by
    intro x z
    obtain ⟨b, hb, -, -⟩ := (hoc x z).2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (by simp [planeDet])
    refine (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (z : F'))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))).injective ?_
    exact hb.symm.trans ((hbasis z ⟨z, hself z⟩ b).2 ((hbasis x z b).1 hb))
  let oS : Manifold.Orientation (𝓡∂ 2) F' :=
    { toFun := fun x => (oc x).toFun ⟨x, hself x⟩
      locally_const := fun x₀ => by
        rw [← (O x₀).2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x₀, hself x₀⟩,
          Filter.eventually_map]
        filter_upwards [(oc x₀).locally_const ⟨x₀, hself x₀⟩] with z hz
        obtain ⟨A, hA, hAo⟩ := hz
        refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun
          (tangentCoordChange_opens (I := 𝓡∂ 2) (O x₀) z ⟨x₀, hself x₀⟩) v), ?_⟩
        exact (congrArg (_root_.Orientation.map (Fin (finrank ℝ E2)) A)
          (hagree x₀ z).symm).trans hAo }
  refine ⟨F', inferInstance, inferInstance, inferInstance, cs, hm', oS, ι, hι, hιi, hιd,
    ?_, ?_, ?_⟩
  · rw [show ι = L.symm ∘ Subtype.val from rfl, range_comp, Subtype.range_coe, hF', image_image]
    simp
  · rw [hbd, show ι = L.symm ∘ Subtype.val from rfl, image_comp, Subtype.image_preimage_coe,
      inter_eq_right.2 (image_mono hC), image_image]
    simp
  · ext q
    constructor
    · rintro ⟨z, b, hb, rfl⟩
      exact (hbasis z ⟨z, hself z⟩ b).1 hb
    · intro hq
      let z : F' := ⟨L q.1, mem_image_of_mem L (hP q hq)⟩
      have hz : ι z = q.1 := L.symm_apply_apply _
      have hmem : (ι z, q.2.1, q.2.2) ∈ P := by rw [hz]; exact hq
      rw [← (hcD z z (hself z)).2,
        (hpar z).mem_pairs _ (hcD z z (hself z)).1 (hc0 z z (hself z))] at hmem
      obtain ⟨a, a', hdet, hu, hv⟩ := hmem
      obtain ⟨b, hb, hb0, hb1⟩ := (hoc z ⟨z, hself z⟩).2 a a' hdet
      refine ⟨z, b, hb, Prod.ext hz.symm (Prod.ext ?_ ?_)⟩
      · show q.2.1 = _
        rw [hchain z z (hself z), hu]
        exact congrArg _ hb0.symm
      · show q.2.2 = (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) ι z (b 1) : E4)
        rw [hchain z z (hself z), hv]
        exact congrArg _ hb1.symm

end FloerLinks.LinkedBall

end
