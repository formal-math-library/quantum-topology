/-
A surface near a transverse crossing as a graph with a field.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.GraphShear
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.LinearAlgebra.Complex.Orientation

/-!
# Surfaces as graphs near transverse crossings

Let `q : ℂ × ℂ → W` be an injective local diffeomorphism and `h` a map of `W` that vanishes on
`q (0, w)`.  Near an interior point where `h` vanishes and has injective differential along it, a
surface is the graph of a function of the first coordinate, its field is a field along the graph
nowhere tangent to it, and the bases `1, ± i` of the coordinate, with one sign, are positive.

## Main results

* `Lasagna.exists_sign_orientation_complex`: the sign of a local parametrisation by `ℂ`.
* `Lasagna.exists_graph_of_transverse`: the graph.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Bundle

noncomputable section

namespace Lasagna

/-- Reindexing twice the image of the orientation of a reindexed basis of a plane. -/
theorem orientation_reindex_map_reindex {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (L : U ≃ₗ[ℝ] V) (B : Basis (Fin 2) ℝ U) {n m : ℕ} (h₁ : 2 = n)
    (h₂ : n = m) (h₃ : m = 2) :
    _root_.Orientation.reindex ℝ V (finCongr h₃) (_root_.Orientation.reindex ℝ V (finCongr h₂)
      (_root_.Orientation.map (Fin n) L (B.reindex (finCongr h₁)).orientation)) =
      (B.map L).orientation := by
  subst h₁
  subst h₂
  simp [finCongr_refl, _root_.Orientation.reindex_refl, Basis.orientation_map]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Near a point where a map of `ℂ` to an oriented surface is immersive the images of `1, i`, or
near the point always those of `1, -i`, are positive. -/
theorem exists_sign_orientation_complex (oS : Manifold.Orientation (𝓡∂ 2) S) {σ : ℂ → S} {ξ₀ : ℂ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) 1 σ ξ₀)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ ξ₀)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ ξ in 𝓝 ξ₀,
      ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (σ ξ)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (σ ξ))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun (σ ξ)) ∧
        b 0 = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ ξ (1 : ℂ) ∧
        b 1 = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ ξ ((ε : ℂ) * Complex.I) := by
  let oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
  -- the image of `1, i` where the map keeps an orientation
  have key : ∀ (o : Manifold.Orientation (𝓡∂ 2) S) (ξ : ℂ), oC.PreservesAt o σ ξ →
      ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (σ ξ)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (σ ξ))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun (σ ξ)) ∧
        b 0 = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ ξ (1 : ℂ) ∧
        b 1 = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ ξ Complex.I := by
    rintro o ξ ⟨A, hA, hAo⟩
    let A' : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    refine ⟨Complex.basisOneI.map A', ?_, ?_, ?_⟩
    · rw [← hAo]
      exact (orientation_reindex_map_reindex A' Complex.basisOneI
        Complex.finrank_real_complex.symm A.finrank_eq
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
    · exact (hA _).trans (congrArg _ (by simp [Complex.coe_basisOneI]))
    · exact (hA _).trans (congrArg _ (by simp [Complex.coe_basisOneI]))
  rcases Manifold.Orientation.preservesAt_or_neg oC oS hbij with h | h
  · refine ⟨1, Or.inl rfl, (h.eventually hσ).mono fun ξ hξ => ?_⟩
    simpa using key oS ξ hξ
  · refine ⟨-1, Or.inr rfl, (h.eventually hσ).mono fun ξ hξ => ?_⟩
    obtain ⟨b, hb, hb0, hb1⟩ := key _ ξ hξ
    refine ⟨b.unitsSMul (Function.update 1 1 (-1)), ?_, ?_, ?_⟩
    · rw [Basis.orientation_neg_single, hb]
      show -(_root_.Orientation.reindex ℝ _ _ (-oS.toFun (σ ξ))) = _
      rw [_root_.Orientation.reindex_neg]
      exact @neg_neg (Module.Ray ℝ (AlternatingMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (Fin 2))) _ _
    · simp [Basis.unitsSMul_apply, hb0]
    · simp [Basis.unitsSMul_apply, hb1]
      exact (map_neg _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {q : ℂ × ℂ → W}

omit [IsManifold I ∞ W] [T2Space W] in
/-- The inverse of an injective local diffeomorphism is smooth on the image. -/
theorem contMDiffAt_invFun_of_isLocalDiffeomorph (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ q)
    (hqi : Injective q) {y : W} (hy : y ∈ range q) :
    ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (invFun q) y := by
  obtain ⟨z, rfl⟩ := hy
  refine (hq z).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hq z).localInverse_eventuallyEq_right] with x hx
  exact (congrArg (invFun q) hx.symm).trans (leftInverse_invFun hqi _)

omit [IsManifold I ∞ W] [T2Space W] in
/-- The differentials of an injective local diffeomorphism and of its inverse compose to the
identity. -/
theorem tangentMap_tangentMap_invFun (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ q)
    (hqi : Injective q) {v : TangentBundle I W} (hv : v.proj ∈ range q) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) I q (tangentMap I 𝓘(ℝ, ℂ × ℂ) (invFun q) v) = v := by
  have hev : q ∘ invFun q =ᶠ[𝓝 v.proj] id := by
    filter_upwards [hq.isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds hv] with x hx
    exact invFun_eq hx
  rw [← tangentMap_comp_at v ((hq.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiffAt_invFun_of_isLocalDiffeomorph hq hqi hv).mdifferentiableAt (by simp))]
  refine TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
  show mfderiv I I (q ∘ invFun q) v.proj v.2 = v.2
  rw [hev.mfderiv_eq, mfderiv_id]
  rfl

variable [CompactSpace S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The surface near a transverse crossing.** -/
theorem exists_graph_of_transverse (oS : Manifold.Orientation (𝓡∂ 2) S) {j : S → W}
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hji : Injective j) {ν : S → TangentBundle I W}
    (hν : ContMDiff (𝓡∂ 2) I.tangent ∞ ν) (hνp : ∀ x, (ν x).proj = j x)
    (hνt : ∀ x (a : TangentSpace (𝓡∂ 2) x), ν x ≠ ⟨j x, mfderiv (𝓡∂ 2) I j x a⟩)
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ q) (hqi : Injective q) {h : W → F}
    (hh : ContMDiff I 𝓘(ℝ, F) ∞ h) (hhq : ∀ p, h (q p) = 0 ↔ p.1 = 0) {s : S}
    (hs : (𝓡∂ 2).IsInteriorPoint s) (hsq : j s ∈ range q) (hs0 : h (j s) = 0)
    (hd : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, F) (fun x => h (j x)) s)) {N : Set W} (hN : IsOpen N)
    (hsN : j s ∈ N) :
    ∃ (V : Set ℂ) (O : Set (ℂ × ℂ)) (z : ℂ → ℂ) (μ : ℂ → ℂ × ℂ) (σ : ℂ → S) (ε : ℝ),
      IsOpen V ∧ (0 : ℂ) ∈ V ∧ IsOpen O ∧ ((0 : ℂ), z 0) ∈ O ∧ O ⊆ q ⁻¹' N ∧ σ 0 = s ∧
      ContDiffOn ℝ ∞ z V ∧ ContDiffOn ℝ ∞ μ V ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ x, ∀ p ∈ O, j x = q p → p.1 ∈ V ∧ p.2 = z p.1 ∧ x = σ p.1) ∧
      ∀ ξ ∈ V, j (σ ξ) = q (ξ, z ξ) ∧
        ν (σ ξ) = tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, z ξ), μ ξ⟩ ∧
        Manifold.graphNormalPart z ξ (μ ξ) ≠ 0 ∧
        ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (σ ξ)),
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (σ ξ))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun (σ ξ)) ∧
          (⟨j (σ ξ), mfderiv (𝓡∂ 2) I j (σ ξ) (b 0)⟩ : TangentBundle I W) =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, z ξ), ((1, fderiv ℝ z ξ 1) : ℂ × ℂ)⟩ ∧
          (⟨j (σ ξ), mfderiv (𝓡∂ 2) I j (σ ξ) (b 1)⟩ : TangentBundle I W) =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, z ξ),
              (((ε : ℂ) * Complex.I, fderiv ℝ z ξ ((ε : ℂ) * Complex.I)) : ℂ × ℂ)⟩ := by
  set k : S → ℂ × ℂ := invFun q ∘ j
  set D : Set S := j ⁻¹' range q
  have hDo : IsOpen D := hq.isLocalHomeomorph.isOpenMap.isOpen_range.preimage hj.continuous
  have hk : ∀ x ∈ D, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ k x := fun x hx =>
    (contMDiffAt_invFun_of_isLocalDiffeomorph hq hqi hx).comp x (hj x)
  have hqk : ∀ x ∈ D, q (k x) = j x := fun x hx => invFun_eq hx
  have hks : (k s).1 = 0 := (hhq _).1 (by rw [hqk s hsq, hs0])
  -- the first coordinate along the surface has bijective differential
  set f : S → ℂ := fun x => (k x).1
  set dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) k s with hdk
  have hkd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) k s dk :=
    ((hk s hsq).mdifferentiableAt (by simp)).hasMFDerivAt
  have hfd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f s ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.comp s hkd
  have hinj : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hhd : DifferentiableAt ℝ (h ∘ q) (k s) :=
      mdifferentiableAt_iff_differentiableAt.1
        ((hh.comp hq.contMDiff _).mdifferentiableAt (by simp))
    have hline : HasFDerivAt (fun w : ℂ => ((0 : ℂ), w)) (ContinuousLinearMap.inr ℝ ℂ ℂ) (k s).2 :=
      (ContinuousLinearMap.inr ℝ ℂ ℂ).hasFDerivAt
    have hks' : k s = ((0 : ℂ), (k s).2) := Prod.ext hks rfl
    have h0 := DFunLike.congr_fun ((HasFDerivAt.comp (k s).2 (hks' ▸ hhd.hasFDerivAt :
      HasFDerivAt (h ∘ q) (fderiv ℝ (h ∘ q) (k s)) ((0 : ℂ), (k s).2)) hline).unique
        ((hasFDerivAt_const (0 : F) (k s).2).congr_of_eventuallyEq
          (Eventually.of_forall fun w => (hhq ((0 : ℂ), w)).2 rfl))) (dk a).2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply] at h0
    rw [show ((0 : ℂ), (dk a).2) = dk a from Prod.ext ha.symm rfl] at h0
    have hev : (fun x => h (j x)) =ᶠ[𝓝 s] (h ∘ q) ∘ k := by
      filter_upwards [hDo.mem_nhds hsq] with x hx
      simp [hqk x hx]
    rw [injective_iff_map_eq_zero] at hd
    refine hd a ?_
    rw [((hhd.hasFDerivAt.hasMFDerivAt.comp s hkd).congr_of_eventuallyEq hev).mfderiv]
    exact h0
  have hbij : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s) := by
    rw [hfd.mfderiv]
    refine ⟨hinj, ?_⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk).toLinearMap) ?_).1 hinj
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  obtain ⟨Φ, hsΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (n := ∞) (by simp) hs (f := f) (by
      filter_upwards [hDo.mem_nhds hsq] with x hx
      exact (ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt.comp x (hk x hx)) hbij
  have hσf : ∀ ξ ∈ Φ.target, f (Φ.symm ξ) = ξ := fun ξ hξ =>
    (hΦ (Φ.map_target hξ)).trans (Φ.right_inv hξ)
  have hfΦ : Φ s = 0 := (hΦ hsΦ).symm.trans hks
  have hσ0 : Φ.symm 0 = s := hfΦ ▸ Φ.left_inv hsΦ
  have hσd : ∀ ξ ∈ Φ.target, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Φ.symm ξ := fun ξ hξ =>
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hξ)
  have h0t : (0 : ℂ) ∈ Φ.target := hfΦ ▸ Φ.map_source hsΦ
  have hσbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ.symm 0) :=
    ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (⟨Φ.symm, h0t, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Φ.symm 0)
        (by simp))).bijective
  obtain ⟨ε, hε, hpos⟩ := exists_sign_orientation_complex oS ((hσd 0 h0t).of_le (by simp)) hσbij
  obtain ⟨P, hP, hPo, hP0⟩ := eventually_nhds_iff.1 hpos
  set V : Set ℂ := (Φ.target ∩ Φ.symm ⁻¹' D) ∩ P
  have hVo : IsOpen V :=
    (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hDo).inter hPo
  have h0V : (0 : ℂ) ∈ V := ⟨⟨h0t, by rw [mem_preimage, hσ0]; exact hsq⟩, hP0⟩
  set z : ℂ → ℂ := fun ξ => (k (Φ.symm ξ)).2
  have hkσ : ∀ ξ ∈ V, k (Φ.symm ξ) = (ξ, z ξ) := fun ξ hξ => Prod.ext (hσf ξ hξ.1.1) rfl
  have hjσ : ∀ ξ ∈ V, j (Φ.symm ξ) = q (ξ, z ξ) := fun ξ hξ => by
    rw [← hkσ ξ hξ, hqk _ hξ.1.2]
  have hz : ContDiffOn ℝ ∞ z V := fun ξ hξ =>
    (contMDiffAt_iff_contDiffAt.1 ((ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp ξ
      ((hk _ hξ.1.2).comp ξ (hσd ξ hξ.1.1)))).contDiffWithinAt
  have hqd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) I q p := fun p =>
    (hq.contMDiff p).mdifferentiableAt (by simp)
  -- the differential along the surface
  have htan : ∀ ξ ∈ V, ∀ a : ℂ,
      (⟨j (Φ.symm ξ), mfderiv (𝓡∂ 2) I j (Φ.symm ξ) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ.symm ξ a)⟩ :
        TangentBundle I W) =
        tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, z ξ), ((a, fderiv ℝ z ξ a) : ℂ × ℂ)⟩ := by
    intro ξ hξ a
    have hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun w : ℂ => (w, z w)) ξ
        ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ z ξ)) :=
      ((hasFDerivAt_id ξ).prodMk ((hz.contDiffAt (hVo.mem_nhds hξ)).differentiableAt
        (by simp)).hasFDerivAt).hasMFDerivAt
    have hev : j ∘ Φ.symm =ᶠ[𝓝 ξ] q ∘ fun w => (w, z w) := by
      filter_upwards [hVo.mem_nhds hξ] with w hw
      exact hjσ w hw
    refine TotalSpace.ext (hjσ ξ hξ) (heq_of_eq ?_)
    have hc := (((hj _).mdifferentiableAt (by simp)).hasMFDerivAt.comp ξ
      ((hσd ξ hξ.1.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq, ((hqd _).hasMFDerivAt.comp ξ hg).mfderiv] at hc
    exact (DFunLike.congr_fun hc a).symm
  set μ : ℂ → ℂ × ℂ := fun ξ => (tangentMap I 𝓘(ℝ, ℂ × ℂ) (invFun q) (ν (Φ.symm ξ))).2
  have hνq : ∀ ξ ∈ V, ν (Φ.symm ξ) = tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, z ξ), μ ξ⟩ := by
    intro ξ hξ
    refine (tangentMap_tangentMap_invFun hq hqi (v := ν (Φ.symm ξ))
      (by rw [hνp]; exact hξ.1.2)).symm.trans (congrArg _ (TotalSpace.ext ?_ HEq.rfl))
    exact (congrArg (invFun q) (hνp _)).trans (hkσ ξ hξ)
  have hμ : ContDiffOn ℝ ∞ μ V := by
    intro ξ hξ
    have hy : (ν (Φ.symm ξ)).proj ∈ range q := by rw [hνp]; exact hξ.1.2
    have hT : ContMDiffAt I.tangent 𝓘(ℝ, ℂ × ℂ).tangent ∞ (tangentMap I 𝓘(ℝ, ℂ × ℂ) (invFun q))
        (ν (Φ.symm ξ)) := by
      have hRo := hq.isLocalHomeomorph.isOpenMap.isOpen_range
      have hRp : IsOpen (TotalSpace.proj ⁻¹' range q : Set (TangentBundle I W)) :=
        hRo.preimage (FiberBundle.continuous_proj E (TangentSpace I))
      have hinv : ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ (invFun q) (range q) := fun y hy =>
        (contMDiffAt_invFun_of_isLocalDiffeomorph hq hqi hy).contMDiffWithinAt
      refine ((hinv.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hRo.uniqueMDiffOn).congr
        fun v hv => ?_).contMDiffAt (hRp.mem_nhds hy)
      exact (tangentMapWithin_eq_tangentMap (hRo.uniqueMDiffWithinAt hv)
        ((contMDiffAt_invFun_of_isLocalDiffeomorph hq hqi hv).mdifferentiableAt (by simp))).symm
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiff_snd_tangentBundle_modelSpace (ℂ × ℂ)
      𝓘(ℝ, ℂ × ℂ)).contMDiffAt.comp ξ (hT.comp ξ ((hν _).comp ξ (hσd ξ hξ.1.1))))).contDiffWithinAt
  set U : Set S := Φ.source ∩ Φ ⁻¹' V
  have hUo : IsOpen U := Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hVo
  have hsU : s ∈ U := ⟨hsΦ, by rw [mem_preimage, hfΦ]; exact h0V⟩
  refine ⟨V, q ⁻¹' (N ∩ (j '' Uᶜ)ᶜ), z, μ, Φ.symm, ε, hVo, h0V,
    (hN.inter (hUo.isClosed_compl.isCompact.image hj.continuous).isClosed.isOpen_compl).preimage
      hq.contMDiff.continuous, ?_, fun p hp => hp.1, hσ0, hz, hμ, hε, fun x p hp hxp => ?_,
    fun ξ hξ => ⟨hjσ ξ hξ, hνq ξ hξ, fun h0 => ?_, ?_⟩⟩
  · have hq0 : q (0, z 0) = j s := by rw [← hjσ 0 h0V, hσ0]
    exact ⟨by rw [hq0]; exact hsN, fun ⟨x, hx, hxe⟩ => hx ((hji (hxe.trans hq0)) ▸ hsU)⟩
  · have hxU : x ∈ U := by_contra fun h => hp.2 ⟨x, h, hxp⟩
    have hkx : k x = p := (congrArg (invFun q) hxp).trans (leftInverse_invFun hqi p)
    have hp1 : p.1 = Φ x := (congrArg Prod.fst hkx).symm.trans (hΦ hxU.1)
    have hσp : Φ.symm p.1 = x := by rw [hp1]; exact Φ.left_inv hxU.1
    exact ⟨hp1 ▸ hxU.2, (congrArg Prod.snd hkx).symm.trans (congrArg (fun y => (k y).2) hσp.symm),
      hσp.symm⟩
  · obtain ⟨a, ha⟩ := (Manifold.graphNormalPart_eq_zero_iff z ξ (μ ξ)).1 h0
    refine hνt (Φ.symm ξ) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ.symm ξ a) ?_
    rw [hνq ξ hξ, ha]
    exact (htan ξ hξ a).symm
  · obtain ⟨b, hb, hb0, hb1⟩ := hP ξ hξ.2
    exact ⟨b, hb, by rw [hb0]; exact htan ξ hξ _, by rw [hb1]; exact htan ξ hξ _⟩

end Lasagna

end
