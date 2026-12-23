/-
Smooth forms on sets with corner parametrisations.
-/
import Canon.Lemmas.Jacobi.Compactification.Slice
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension

/-!
# Smooth forms on manifolds with corners inside a vector space

A closed set of a vector space with corner parametrisations is a manifold with corners.  Its smooth
forms are the restrictions of the smooth forms on the vector space.

## Main results

* `Jacobi.Compactification.exists_contDiff_pullback_val_eq`: every smooth form is a restriction.
* `Jacobi.Compactification.isSmoothForm_iff_exists_pullback_val`: the smooth forms are the
  restrictions.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace Jacobi.Compactification

variable {n k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
  (S : ∀ z : C, CornerSlice n C (z : V))

/-- The coordinates about a point, after the inclusion, have the derivative of the chart. -/
theorem fderiv_comp_mfderiv_corner_val (a c : C) (h : (c : V) ∈ (S a).O)
    (v : EuclideanSpace ℝ (Fin n)) :
    letI := cornerChartedSpace S
    letI := isManifold_cornerChartedSpace S
    tangentCoordChange (modelWithCornersEuclideanQuadrant n) a c c
      (fderiv ℝ (S a).g c (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V)
        (Subtype.val : C → V) c v)) = v := by
  let := cornerChartedSpace S
  let := isManifold_cornerChartedSpace S
  set I := modelWithCornersEuclideanQuadrant n
  have hsrc : c ∈ (chartAt (EuclideanQuadrant n) a).source := h
  have hg : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (S a).g c :=
    (((S a).contDiffOn_g.contDiffAt ((S a).isOpen_O.mem_nhds h)).differentiableAt
      (by simp)).mdifferentiableAt
  have hv : MDifferentiableAt I 𝓘(ℝ, V) (Subtype.val : C → V) c :=
    (contMDiff_corner_val S c).mdifferentiableAt (by simp)
  have he : (S a).g ∘ (Subtype.val : C → V) =ᶠ[𝓝 c] extChartAt I a := by
    filter_upwards [((S a).isOpen_O.preimage continuous_subtype_val).mem_nhds h] with z hz
    exact (extChartAt_corner_apply S a hz).symm
  have h1 := mfderiv_comp c hg hv
  rw [he.mfderiv_eq, mfderiv_extChartAt_eq_tangentCoordChange hsrc, mfderiv_eq_fderiv] at h1
  have h2 := DFunLike.congr_fun h1 v
  refine (congrArg _ h2.symm).trans ?_
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source c, by rwa [extChartAt_source]⟩,
    mem_extChartAt_source c⟩).trans (tangentCoordChange_self (mem_extChartAt_source c))

/-- Near a point a smooth form is the restriction of a smooth form on the vector space. -/
theorem exists_contDiffOn_pullback_val_eq
    (η : (z : C) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : letI := cornerChartedSpace S
      letI := isManifold_cornerChartedSpace S
      IsSmoothForm (modelWithCornersEuclideanQuadrant n) (M := C) η) (a : C) :
    ∃ (O : Set V) (Θ : V → V [⋀^Fin k]→L[ℝ] ℝ), IsOpen O ∧ (a : V) ∈ O ∧ ContDiffOn ℝ ∞ Θ O ∧
      ∀ c : C, (c : V) ∈ O →
        letI := cornerChartedSpace S
        η c = pullback (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) (Subtype.val : C → V) Θ c := by
  let := cornerChartedSpace S
  let := isManifold_cornerChartedSpace S
  set I := modelWithCornersEuclideanQuadrant n
  obtain ⟨hU, hpos⟩ := (S a).g_mem a ⟨a.2, (S a).mem_O⟩
  -- the form in the chart extends
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have htarget : ∀ w ∈ (S a).U, (∀ i, 0 ≤ w i) → w ∈ (extChartAt I a).target := by
    intro w hw h0
    refine ⟨I.target_eq ▸ mem_range_model_iff.2 h0, ?_⟩
    show (I.symm w).1 ∈ (S a).U
    rwa [show (I.symm w).1 = w from I.right_inv (mem_range_model_iff.2 h0)]
  have hr : ContDiff ℝ ∞ fun q : (Fin n → ℝ) × (Fin 0 → ℝ) => e.symm q.1 :=
    e.symm.contDiff.comp contDiff_fst
  obtain ⟨W, Ω, hW, haW, hWU, hΩ, -, hΩη⟩ :=
    QuantisationTheory.BVBFV.exists_contDiff_eqOn_orthant_nhds ((S a).isOpen_U.preimage hr.continuous)
      (f := fun q : (Fin n → ℝ) × (Fin 0 → ℝ) => formInChartB I a (M := C) η (e.symm q.1))
      ((hη a).comp hr.contDiffOn fun q hq => htarget _ hq.1 hq.2) (x₀ := (e ((S a).g a), 0))
      (by simpa using hU)
  let i : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) × (Fin 0 → ℝ) := fun z => (e z, 0)
  have hi : ContDiff ℝ ∞ i := e.contDiff.prodMk contDiff_const
  let O : Set V := (S a).O ∩ (S a).g ⁻¹' (i ⁻¹' W)
  have hO : IsOpen O := (S a).contDiffOn_g.continuousOn.isOpen_inter_preimage (S a).isOpen_O
    (hW.preimage hi.continuous)
  refine ⟨O, fun z => (Ω (i ((S a).g z))).compContinuousLinearMap (fderiv ℝ (S a).g z), hO,
    ⟨(S a).mem_O, haW⟩, ?_, fun c hc => ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((hΩ.comp hi).comp_contDiffOn ((S a).contDiffOn_g.mono inter_subset_left)).prodMk
        (((S a).contDiffOn_g.fderiv_of_isOpen (S a).isOpen_O (by simp)).mono inter_subset_left))
  · have hg := (S a).g_mem c ⟨c.2, hc.1⟩
    have hsym : (extChartAt I a).symm ((S a).g c) = c := Subtype.ext
      ((coe_extChartAt_corner_symm S a hg.1 hg.2).trans ((S a).e_g c ⟨c.2, hc.1⟩))
    have h1 : Ω (i ((S a).g c)) = formInChartB I a (M := C) η ((S a).g c) :=
      (hΩη ⟨hc.2, hg.2⟩).trans (by simp [i])
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h2 : pullback I 𝓘(ℝ, V) (Subtype.val : C → V)
        (fun z => (Ω (i ((S a).g z))).compContinuousLinearMap (fderiv ℝ (S a).g z)) c v =
        formInChartB I a (M := C) η ((S a).g c) fun j => fderiv ℝ (S a).g c
          (mfderiv I 𝓘(ℝ, V) (Subtype.val : C → V) c (v j)) := by
      rw [← h1]
      rfl
    refine Eq.trans ?_ h2.symm
    have h3 : ∀ (c' : C) (_ : c' = c) (u : Fin k → EuclideanSpace ℝ (Fin n)),
        η c' (fun j => tangentCoordChange I a c' c' (u j)) =
          η c fun j => tangentCoordChange I a c c (u j) := by
      rintro _ rfl u
      rfl
    refine Eq.trans ?_ (h3 _ hsym _).symm
    exact congrArg (η c) (funext fun j => (fderiv_comp_mfderiv_corner_val S a c hc.1 (v j)).symm)

/-- **Every smooth form is a restriction.**  A smooth form on a closed set with corner
parametrisations is the restriction of a smooth form on the vector space. -/
theorem exists_contDiff_pullback_val_eq [FiniteDimensional ℝ V] (hC : IsClosed C)
    (η : (z : C) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : letI := cornerChartedSpace S
      letI := isManifold_cornerChartedSpace S
      IsSmoothForm (modelWithCornersEuclideanQuadrant n) (M := C) η) :
    ∃ Θ : V → V [⋀^Fin k]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      letI := cornerChartedSpace S
      η = pullback (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) (Subtype.val : C → V) Θ := by
  let := cornerChartedSpace S
  set I := modelWithCornersEuclideanQuadrant n
  let d : C → EuclideanSpace ℝ (Fin n) →L[ℝ] V := mfderiv I 𝓘(ℝ, V) (Subtype.val : C → V)
  let t : V → Set (V [⋀^Fin k]→L[ℝ] ℝ) := fun z =>
    {Λ | ∀ h : z ∈ C, ∀ v, η ⟨z, h⟩ v = Λ fun j => d ⟨z, h⟩ (v j)}
  have hconv : ∀ z, Convex ℝ (t z) := fun z Λ h Λ' h' a b _ _ hab hz v => by
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ← h hz v, ← h' hz v, ← add_smul, hab, one_smul]
  obtain ⟨Θ, hΘ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, V)) (n := (⊤ : ℕ∞))
    hconv fun z => by
      by_cases hz : z ∈ C
      · obtain ⟨O, Θ, hO, hzO, hΘ, hΘη⟩ := exists_contDiffOn_pullback_val_eq S η hη ⟨z, hz⟩
        exact ⟨O, hO.mem_nhds hzO, Θ, hΘ.contMDiffOn, fun y hy hyC v =>
          DFunLike.congr_fun (hΘη ⟨y, hyC⟩ hy) v⟩
      · exact ⟨Cᶜ, hC.isOpen_compl.mem_nhds hz, fun _ => 0, contMDiffOn_const,
          fun y hy h => absurd h hy⟩
  exact ⟨Θ, Θ.contMDiff.contDiff, funext fun c => ContinuousAlternatingMap.ext fun v =>
    hΘ c c.2 v⟩

/-- **The smooth forms are the restrictions.**  On a closed set with corner parametrisations a form
is smooth exactly when it is the restriction of a smooth form on the vector space. -/
theorem isSmoothForm_iff_exists_pullback_val [FiniteDimensional ℝ V] (hC : IsClosed C)
    (η : (z : C) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    letI := cornerChartedSpace S
    letI := isManifold_cornerChartedSpace S
    IsSmoothForm (modelWithCornersEuclideanQuadrant n) (M := C) η ↔
      ∃ Θ : V → V [⋀^Fin k]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
        η = pullback (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) (Subtype.val : C → V) Θ := by
  let := cornerChartedSpace S
  let := isManifold_cornerChartedSpace S
  refine ⟨exists_contDiff_pullback_val_eq S hC η, ?_⟩
  rintro ⟨Θ, hΘ, rfl⟩
  exact IsSmoothForm.pullback ((isSmoothForm_self_iff Θ).2 hΘ) (contMDiff_corner_val S)

end Jacobi.Compactification
