import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The manifold structure of a submanifold

A topological space embedded in a finite-dimensional vector space with a submanifold as its image,
in the sense of local equations, is a smooth manifold, the charts being restrictions of linear maps.

## Main results

* `HigherBord.exists_flatChart`: local coordinates of a submanifold that are linear.
* `HigherBord.exists_chartedSpace_of_isSubmanifold`: the smooth structure.
* `HigherBord.contMDiffWithinAt_of_comp`: a map to an embedded manifold is smooth when it is smooth
  as a map to the vector space.
-/

open Set Function Topology

open scoped Manifold ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- Near a point of a submanifold a linear map restricts to coordinates, with a smooth inverse. -/
theorem exists_flatChart {M : Set E} (hM : IsSubmanifold d M) {x : E} (hx : x ∈ M) :
    ∃ (A : E →L[ℝ] EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin d) → E) (O : Set E)
      (T : Set (EuclideanSpace ℝ (Fin d))), IsOpen O ∧ IsOpen T ∧ x ∈ O ∧ ContDiffOn ℝ ∞ s T ∧
        (∀ y ∈ M ∩ O, A y ∈ T ∧ s (A y) = y) ∧ ∀ z ∈ T, s z ∈ M ∩ O ∧ A (s z) = z := by
  obtain ⟨c, F, hcd, hF, hsurj, U, hU, hxU, hMU⟩ := hM x hx
  set L : E →L[ℝ] Fin c → ℝ := fderiv ℝ F x with hL
  have hker : Module.finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ)) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] Fin c → ℝ)
    have h2 : Module.finrank ℝ (LinearMap.range (L : E →ₗ[ℝ] Fin c → ℝ)) = c := by
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨P, hP⟩ := (LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ)).exists_isCompl.elim fun q hq =>
    (⟨Submodule.projectionOnto _ q hq, Submodule.projectionOnto_apply_left hq⟩ :
      ∃ P : E →ₗ[ℝ] LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ), ∀ v : LinearMap.ker _, P v = v)
  let ε : LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (hker.trans finrank_euclideanSpace_fin.symm)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toContinuousLinearMap (ε.toLinearMap ∘ₗ P)
  have hinj : Injective (A.prod L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : A v = 0 := congrArg Prod.fst hv
    have h2 : L v = 0 := congrArg Prod.snd hv
    have h3 : P v = 0 := ε.map_eq_zero_iff.1 h1
    have h4 := hP ⟨v, h2⟩
    rw [h3] at h4
    exact (congrArg Subtype.val h4).symm
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × (Fin c → ℝ)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × (Fin c → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq ((A.prod L : E →L[ℝ] _) : E →ₗ[ℝ] _) hinj
      hdim).toContinuousLinearEquiv
  let Φ : E → EuclideanSpace ℝ (Fin d) × (Fin c → ℝ) := fun y => (A y, F y)
  have hΦ : ContDiff ℝ ∞ Φ := A.contDiff.prodMk hF
  have hder : ∀ y, HasFDerivAt Φ (A.prod (fderiv ℝ F y)) y := fun y =>
    A.hasFDerivAt.prodMk (hF.differentiable (by simp) y).hasFDerivAt
  have hΦx : HasFDerivAt Φ (e : E →L[ℝ] EuclideanSpace ℝ (Fin d) × (Fin c → ℝ)) x := hder x
  let h₀ := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hΦx (by simp)
  have hx₀ : x ∈ h₀.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hΦx (by simp)
  let V : Set E := {y | A.prod (fderiv ℝ F y) ∈
    range ((↑) : (E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × (Fin c → ℝ)) → E →L[ℝ] _)} ∩ U
  have hV : IsOpen V := by
    refine IsOpen.inter ?_ hU
    refine ContinuousLinearEquiv.isOpen.preimage ?_
    have := (hF.continuous_fderiv (by simp))
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk this)
  have hxV : x ∈ V := ⟨⟨e, rfl⟩, hxU⟩
  let h := h₀.restrOpen V hV
  have hsrc : h.source = h₀.source ∩ V := rfl
  have hcoe : ∀ y, h y = (A y, F y) := fun y => rfl
  have hsymm : ∀ z ∈ h.target, ContDiffAt ℝ ∞ h.symm z := by
    intro z hz
    obtain ⟨e', he'⟩ := (h.map_target hz).2.1
    exact h.contDiffAt_symm hz (f₀' := e') (he' ▸ hder _) hΦ.contDiffAt
  refine ⟨A, fun z => h.symm (z, 0), h.source, (fun z => (z, (0 : Fin c → ℝ))) ⁻¹' h.target,
    h.open_source, h.open_target.preimage (by fun_prop), ⟨hx₀, hxV⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hsymm _ hz).comp z (contDiff_id.prodMk contDiff_const).contDiffAt).contDiffWithinAt
  · rintro y ⟨hyM, hy⟩
    have hF0 : F y = 0 := by
      have : y ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hyM, hy.2.2⟩
      exact this.1
    have hh : h y = (A y, 0) := by rw [hcoe, hF0]
    refine ⟨?_, ?_⟩
    · show (A y, (0 : Fin c → ℝ)) ∈ h.target
      rw [← hh]
      exact h.map_source hy
    · show h.symm (A y, 0) = y
      rw [← hh]
      exact h.left_inv hy
  · intro z hz
    have hm := h.map_target hz
    have hr := h.right_inv hz
    rw [hcoe] at hr
    refine ⟨⟨?_, hm⟩, congrArg Prod.fst hr⟩
    have : h.symm (z, 0) ∈ M ∩ U := hMU ▸ ⟨congrArg Prod.snd hr, hm.2.2⟩
    exact this.1

variable {X : Type*} [TopologicalSpace X] {ι : X → E}

/-- Near a point of a space embedded as a submanifold a linear map restricts to a chart. -/
theorem exists_linearChart (hι : IsEmbedding ι) (h : IsSubmanifold d (range ι)) (x : X) :
    ∃ (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)))
      (A : E →L[ℝ] EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin d) → E),
      x ∈ e.source ∧ (∀ y, e y = A (ι y)) ∧ ContDiffOn ℝ ∞ s e.target ∧
        ∀ z ∈ e.target, ι (e.symm z) = s z := by
  obtain ⟨A, s, O, T, hO, hT, hxO, hs, hM, hz⟩ := exists_flatChart h ⟨x, rfl⟩
  have hex : ∀ z : T, ∃ y, ι y = s z := fun z => (hz z z.2).1.1
  choose g hg using hex
  classical
  let e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun y => A (ι y)
      invFun := fun z => if hz : z ∈ T then g ⟨z, hz⟩ else x
      source := ι ⁻¹' O
      target := T
      map_source' := fun y hy => (hM _ ⟨⟨y, rfl⟩, hy⟩).1
      map_target' := fun z hzT => by
        simp only [dif_pos hzT, mem_preimage, hg]
        exact (hz z hzT).1.2
      left_inv' := fun y hy => by
        have h1 := hM _ ⟨⟨y, rfl⟩, hy⟩
        simp only [dif_pos h1.1]
        exact hι.injective ((hg _).trans h1.2)
      right_inv' := fun z hzT => by
        simp only [dif_pos hzT, hg]
        exact (hz z hzT).2
      open_source := hO.preimage hι.continuous
      open_target := hT
      continuousOn_toFun := (A.continuous.comp hι.continuous).continuousOn
      continuousOn_invFun := by
        refine hι.isInducing.continuousOn_iff.2 (hs.continuousOn.congr fun z hzT => ?_)
        simp only [comp_apply, dif_pos hzT, hg] }
  refine ⟨e, A, s, hxO, fun y => rfl, hs, fun z hzT => ?_⟩
  show ι (if hz : z ∈ T then g ⟨z, hz⟩ else x) = s z
  rw [dif_pos hzT, hg]

/-- **A space embedded as a submanifold is a smooth manifold.**  The charts are restrictions of
linear maps, so that a map to the space is smooth when it is so as a map to the vector space, and
the embedding is smooth with the tangent spaces as images of its differentials. -/
theorem exists_chartedSpace_of_isSubmanifold (hι : IsEmbedding ι)
    (h : IsSubmanifold d (range ι)) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) X, IsManifold (𝓡 d) ∞ X ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ ι ∧
      (∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x)) ∧
      (∀ x v, v ∈ tangentSpace (range ι) (ι x) ↔ ∃ w, mfderiv (𝓡 d) 𝓘(ℝ, E) ι x w = v) ∧
      ∀ x, ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ y, chartAt (EuclideanSpace ℝ (Fin d)) x y = A (ι y) := by
  choose e A s hx hA hs hes using exists_linearChart hι h
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have hman : IsManifold (𝓡 d) ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => A y (s x z)) (e x).target :=
      (A y).contDiff.comp_contDiffOn (hs x)
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
      preimage_id, range_id, inter_univ]
    refine (h1.mono fun z hz => ?_).congr fun z hz => ?_
    · exact ((e x).symm.trans_source (e y) ▸ hz).1
    · have hz' : z ∈ (e x).target := ((e x).symm.trans_source (e y) ▸ hz).1
      show e y ((e x).symm z) = A y (s x z)
      rw [hA, hes x z hz']
  have hsm : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ ι := by
    intro x
    have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (e x) x :=
      (contMDiffOn_chart (I := 𝓡 d) (n := ∞) (x := x)).contMDiffAt
        ((e x).open_source.mem_nhds (hx x))
    have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (s x) (e x x) :=
      ((hs x).contDiffAt ((e x).open_target.mem_nhds ((e x).map_source (hx x)))).contMDiffAt
    refine (h2.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [(e x).open_source.mem_nhds (hx x)] with y hy
    rw [comp_apply, ← hes x _ ((e x).map_source hy), (e x).left_inv hy]
  have hdι : ∀ x, HasMFDerivAt (𝓡 d) 𝓘(ℝ, E) ι x (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x) := fun x =>
    (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
  have hinj : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x) := by
    intro x v w hvw
    have h1 : mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (extChartAt (𝓡 d) x) x =
        (A x).comp (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x) := by
      have h2 : (extChartAt (𝓡 d) x : X → EuclideanSpace ℝ (Fin d)) = A x ∘ ι :=
        funext fun y => hA x y
      rw [h2]
      exact ((A x).hasMFDerivAt.comp x (hdι x)).mfderiv
    obtain ⟨B, hB⟩ :=
      isInvertible_mfderiv_extChartAt (I := 𝓡 d) (mem_extChartAt_source (I := 𝓡 d) x)
    refine B.injective ?_
    have h3 : ∀ u, B u = A x (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x u) := fun u =>
      congrArg (fun L => L u) (hB.trans h1)
    rw [h3, h3, hvw]
  refine ⟨cs, hman, hsm, hinj, fun x v => ?_, fun x => ⟨A x, hA x⟩⟩
  obtain ⟨c, F, hcd, hF⟩ := h (ι x) ⟨x, rfl⟩
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ, E) ι x
  have hle : LinearMap.range D.toLinearMap ≤ tangentSpace (range ι) (ι x) := by
    rintro _ ⟨w, rfl⟩
    rw [tangentSpace_eq_ker hF ⟨x, rfl⟩]
    obtain ⟨hFs, -, U, hU, hxU, hMU⟩ := hF
    have h1 : HasMFDerivAt (𝓡 d) 𝓘(ℝ, Fin c → ℝ) (F ∘ ι) x
        ((fderiv ℝ F (ι x)).comp (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x)) :=
      (hFs.differentiable (by simp) (ι x)).hasFDerivAt.hasMFDerivAt.comp x (hdι x)
    have h2 : F ∘ ι =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hU.preimage hι.continuous).mem_nhds hxU] with y hy
      have : ι y ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨⟨y, rfl⟩, hy⟩
      exact this.1
    have h3 := h1.mfderiv.symm.trans h2.mfderiv_eq
    rw [mfderiv_const] at h3
    exact congrArg (fun L => L w) h3
  have hdim : Module.finrank ℝ (LinearMap.range D.toLinearMap) =
      Module.finrank ℝ (tangentSpace (range ι) (ι x)) := by
    rw [finrank_tangentSpace h ⟨x, rfl⟩]
    exact (LinearMap.finrank_range_of_inj (f := D.toLinearMap) (hinj x)).trans
      finrank_euclideanSpace_fin
  rw [← Submodule.eq_of_le_of_finrank_eq hle hdim]
  exact Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- A map to a manifold embedded in a vector space, with charts that extend to smooth maps of the
vector space, is smooth when it is smooth as a map to the vector space. -/
theorem contMDiffWithinAt_of_comp [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E' H} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] {f : Z → X}
    {s : Set Z} {z : Z} (hι : IsEmbedding ι)
    (hA : ∀ x, ∃ A : E → EuclideanSpace ℝ (Fin d), ContDiff ℝ ∞ A ∧
      ∀ y, chartAt (EuclideanSpace ℝ (Fin d)) x y = A (ι y))
    (hf : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ (ι ∘ f) s z) : ContMDiffWithinAt I (𝓡 d) ∞ f s z := by
  refine contMDiffWithinAt_iff_target.2
    ⟨hι.isInducing.continuousWithinAt_iff.2 hf.continuousWithinAt, ?_⟩
  obtain ⟨A, hAs, hA⟩ := hA (f z)
  exact (hAs.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hf).congr (fun y _ => hA (f y))
    (hA (f z))

end HigherBord
