/-
Hitchin's connection has scalar curvature where flat sections pass through all vectors.
-/
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.PlaneCurvature
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.ConnectionForm
import Canon.Lemmas.QuantisationTheory.HitchinCurvature

/-!
# The curvature of Hitchin's connection

Through every non-zero vector of the Verlinde bundle passes a smooth section that is covariantly
constant in the projectivised bundle.  On such a section the curvature is the differential of its
connection form.  As the curvature is a tensor, it is one scalar two-form on all sections.

## Main results

* `FurtherNotions.ProjectiveFlatness.hasScalarCurvature`: the curvature is a scalar two-form.
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherNotions.ProjectiveFlatness

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The differential of a one-form of the coordinates of Teichmüller space, as a two-form on the
velocities of paths of markings. -/
def coordDifferential (C : TeichmullerCoordinates g N)
    (a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ]
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℂ :=
  have hadd : ∀ v w, C.dcoord h (v + w) = C.dcoord h v + C.dcoord h w := fun v w => by
    simpa using C.dcoord_smul_add_smul h 1 1 v w
  have hsmul : ∀ (b : ℝ) v, C.dcoord h (b • v) = b • C.dcoord h v := fun b v => by
    simpa using C.dcoord_smul_add_smul h b 0 v 0
  LinearMap.mk₂ ℝ (fun v w => fderiv ℝ a (C.coord h) (C.dcoord h v) (C.dcoord h w) -
      fderiv ℝ a (C.coord h) (C.dcoord h w) (C.dcoord h v))
    (fun v v' w => by
      simp only [hadd, map_add, add_apply]
      ring)
    (fun b v w => by
      simp only [hsmul, map_smul, smul_apply, smul_sub])
    (fun v w w' => by
      simp only [hadd, map_add, add_apply]
      ring)
    fun b v w => by
      simp only [hsmul, map_smul, smul_apply, smul_sub]

section Family

variable (C : TeichmullerCoordinates g N) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
  (hΓ : IsSmoothMarkingFamily Γ) (z : ℝ × ℝ)

include hΓ

/-- The coordinates of a smooth family of markings are smooth in the parameters. -/
theorem contDiff_coord_comp : ContDiff ℝ ∞ fun z : ℝ × ℝ => C.coord (Γ z.1 z.2) :=
  C.contDiff_coord (fun z : ℝ × ℝ => (hΓ.1 z.1).1 z.2) hΓ.2.2

/-- The derivative of the coordinates of a family of markings in the first parameter. -/
theorem dcoord_fst : C.dcoord (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1) =
    fderiv ℝ (fun z : ℝ × ℝ => C.coord (Γ z.1 z.2)) z (1, 0) :=
  (C.hasDerivAt_coord (hΓ.2.1 z.2) z.1).unique (HasFDerivAt.comp_hasDerivAt (f := fun σ => (σ, z.2))
    z.1 ((contDiff_coord_comp C hΓ).differentiable (by simp) z).hasFDerivAt
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)))

/-- The derivative of the coordinates of a family of markings in the second parameter. -/
theorem dcoord_snd : C.dcoord (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2) =
    fderiv ℝ (fun z : ℝ × ℝ => C.coord (Γ z.1 z.2)) z (0, 1) :=
  (C.hasDerivAt_coord (hΓ.1 z.1) z.2).unique (HasFDerivAt.comp_hasDerivAt (f := fun τ => (z.1, τ))
    z.2 ((contDiff_coord_comp C hΓ).differentiable (by simp) z).hasFDerivAt
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)))

end Family

/-- **The curvature on a smooth flat section** is the differential of its connection form. -/
theorem planeCurvature_eq_smul (C : TeichmullerCoordinates g N)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S)
    {a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ} (ha : ContDiff ℝ ∞ a)
    (haS : ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ) p, HasDerivAt (fun τ => S (c τ) p)
      (u (c t) (markingVelocity c t) (S (c t)) p +
        a (C.coord (c t)) (C.dcoord (c t) (markingVelocity c t)) * S (c t) p) t)
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ) (z : ℝ × ℝ) :
    planeCurvature (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
        (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (fun z => S (Γ z.1 z.2)) z =
      coordDifferential C a (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)
        (markingVelocity (Γ z.1) z.2) • S (Γ z.1 z.2) := by
  have h₁ := dcoord_fst C hΓ
  have h₂ := dcoord_snd C hΓ
  have hys := contDiff_coord_comp C hΓ
  set y : ℝ × ℝ → EuclideanSpace ℝ (Fin N) := fun z => C.coord (Γ z.1 z.2)
  have hSs : ∀ p, ContDiff ℝ ∞ fun z : ℝ × ℝ => S (Γ z.1 z.2) p := fun p =>
    QuantisationTheory.contDiff_section hS hΓ p
  have hSd : ∀ p, Differentiable ℝ fun z : ℝ × ℝ => S (Γ z.1 z.2) p := fun p =>
    (hSs p).differentiable (by simp)
  have hyd : ∀ z, HasFDerivAt y (fderiv ℝ y z) z := fun z =>
    (hys.differentiable (by simp) z).hasFDerivAt
  have e₁ : planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0)
      (fun z => S (Γ z.1 z.2)) = fun z => a (y z) (fderiv ℝ y z (1, 0)) • S (Γ z.1 z.2) := by
    funext z p
    have h := (hasDerivAt_slice₁ (hSd p) z.1 z.2).unique (haS _ (hΓ.2.1 z.2) z.1 p)
    rw [planeDeriv, h, h₁, add_sub_cancel_left]
    rfl
  have e₂ : planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1)
      (fun z => S (Γ z.1 z.2)) = fun z => a (y z) (fderiv ℝ y z (0, 1)) • S (Γ z.1 z.2) := by
    funext z p
    have h := (hasDerivAt_slice₂ (hSd p) z.1 z.2).unique (haS _ (hΓ.1 z.1) z.2 p)
    rw [planeDeriv, h, h₂, add_sub_cancel_left]
    rfl
  have hyv : ∀ v, ContDiff ℝ ∞ fun z => fderiv ℝ y z v := fun v =>
    (hys.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hb : ∀ v, Differentiable ℝ fun z => a (y z) (fderiv ℝ y z v) := fun v =>
    ((ha.comp hys).clm_apply (hyv v)).differentiable (by simp)
  have hbd : ∀ v v', fderiv ℝ (fun z => a (y z) (fderiv ℝ y z v)) z v' =
      fderiv ℝ a (y z) (fderiv ℝ y z v') (fderiv ℝ y z v) +
        a (y z) (fderiv ℝ (fun z => fderiv ℝ y z v) z v') := fun v v' => by
    have h := ((HasFDerivAt.comp z (ha.differentiable (by simp) (y z)).hasFDerivAt
      (hyd z)).clm_apply ((hyv v).differentiable (by simp) z).hasFDerivAt).fderiv
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v') h).trans ?_
    simp [add_comm]
  rw [planeCurvature, e₁, e₂, planeDeriv_smul (hb _) hSd, planeDeriv_smul (hb _) hSd, Pi.add_apply,
    Pi.add_apply, e₁, e₂, hbd, hbd, fderiv_fderiv_comm hys (0, 1) (1, 0)]
  simp only [coordDifferential, LinearMap.mk₂_apply, h₁, h₂]
  module

/-- The commutator of the covariant derivatives of a family of sections over a family of markings is
that of a connection over the plane. -/
theorem covDerivAlong_sub_eq {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    {S : ℝ × ℝ → IrrTotal Q → ℂ} (hS : ∀ p, Differentiable ℝ fun z => S z p)
    (h₁ : ∀ p, Differentiable ℝ fun z => planeDeriv (fun z => u (Γ z.1 z.2)
      (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) S z p)
    (h₂ : ∀ p, Differentiable ℝ fun z => planeDeriv (fun z => u (Γ z.1 z.2)
      (markingVelocity (Γ z.1) z.2)) (0, 1) S z p) (z : ℝ × ℝ) :
    covDerivAlong markingVelocity u (fun σ => Γ σ z.2)
          (fun σ => covDerivAlong markingVelocity u (Γ σ) (fun τ => S (σ, τ)) z.2) z.1 -
        covDerivAlong markingVelocity u (Γ z.1)
          (fun τ => covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => S (σ, τ)) z.1) z.2 =
      planeCurvature (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
        (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) S z := by
  have e₁ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => G (σ, τ)) σ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) G
          (σ, τ) := fun hG σ τ => funext fun p =>
    congrArg (· - _) (hasDerivAt_slice₁ (hG p) σ τ).deriv
  have e₂ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (Γ σ) (fun τ => G (σ, τ)) τ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1) G (σ, τ) :=
    fun hG σ τ => funext fun p => congrArg (· - _) (hasDerivAt_slice₂ (hG p) σ τ).deriv
  rw [planeCurvature, ← e₁ h₂, ← e₂ h₁]
  simp only [e₁ hS, e₂ hS]

/-- **The curvature over a family of markings is a tensor**: at a point it is a linear map on the
values of the families of holomorphic sections. -/
theorem exists_curvature_eq (hu : Q.IsConnectionForm k u)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hfr : HasSmoothFrames Q k) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (z : ℝ × ℝ) :
    ∃ Φ : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ S : ℝ × ℝ → IrrTotal Q → ℂ,
      (∀ p, ContDiff ℝ ∞ fun z => S z p) →
      (∀ z, S z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2)) →
        covDerivAlong markingVelocity u (fun σ => Γ σ z.2)
              (fun σ => covDerivAlong markingVelocity u (Γ σ) (fun τ => S (σ, τ)) z.2) z.1 -
            covDerivAlong markingVelocity u (Γ z.1)
              (fun τ => covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => S (σ, τ)) z.1)
              z.2 = Φ (S z) ∧
          planeCurvature (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
            (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) S z = Φ (S z) := by
  have H := isPlaneConnection hu hJ hfr hΓ
  obtain ⟨Φ, hΦ⟩ := exists_planeCurvature_eq H z
  refine ⟨Φ, fun S hS hSV => ?_⟩
  have hSm := isSmoothPlaneFamily_of_mem hu hJ hfr hΓ hS hSV
  have hd : ∀ v p, ContDiff ℝ ∞ fun z => fderiv ℝ (fun z => S z p) z v :=
    fun v p => ((hS p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h := hΦ _ hSm hSV
  exact ⟨(covDerivAlong_sub_eq (fun p => (hS p).differentiable (by simp))
    (fun p => ((hd _ p).sub (H.contDiff₁ _ hSm hSV p)).differentiable (by simp))
    (fun p => ((hd _ p).sub (H.contDiff₂ _ hSm hSV p)).differentiable (by simp)) z).trans h, h⟩

/-- **Hitchin's connection is projectively flat**: where smooth flat sections pass through every
vector, its curvature is a scalar two-form times the identity. -/
theorem hasScalarCurvature (hu : Q.IsConnectionForm k u)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hfr : HasSmoothFrames Q k) (C : TeichmullerCoordinates g N)
    (hT : HasSmoothFlatSections Q k u) : Q.HasScalarCurvature k u := by
  refine ⟨preservesVerlindeBundle hu hJ hfr, ?_⟩
  have key : ∀ {Γ} (hΓ : IsSmoothMarkingFamily Γ) (z : ℝ × ℝ),
      ∃ Φ : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ S, Q.IsSmoothVerlindeSection k S →
        curvatureOnFamily markingVelocity u Γ S z.1 z.2 = Φ (S (Γ z.1 z.2)) ∧
        planeCurvature (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
          (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (fun z => S (Γ z.1 z.2)) z =
            Φ (S (Γ z.1 z.2)) := fun {Γ} hΓ z =>
    (exists_curvature_eq hu hJ hfr hΓ z).imp fun Φ hΦ S hS =>
      hΦ (fun z => S (Γ z.1 z.2)) (QuantisationTheory.contDiff_section hS hΓ) fun _ => hS.1 _ _
  by_cases hne : ∃ h hh, ∃ s ∈ Q.verlindeFibre k h hh, s ≠ 0
  · obtain ⟨h₀, hh₀, s₀, hs₀, hne⟩ := hne
    obtain ⟨S₀, hS₀, hf₀, -⟩ := exists_smooth_isFlatSection hu hJ hfr C hT hh₀ hs₀ hne
    obtain ⟨a, ha, haS⟩ := exists_connectionForm hu C hS₀ hf₀
    refine ⟨coordDifferential C a, fun h v => sub_self _, fun Γ hΓ => ?_, fun Γ hΓ S hS σ τ p => ?_⟩
    · have hy := contDiff_coord_comp C hΓ
      have hyv : ∀ v, ContDiff ℝ ∞ fun z =>
          fderiv ℝ (fun z : ℝ × ℝ => C.coord (Γ z.1 z.2)) z v := fun v =>
        (hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have ha' := (ha.fderiv_right (m := ∞) (by simp)).comp hy
      simp only [coordDifferential, LinearMap.mk₂_apply, dcoord_fst C hΓ, dcoord_snd C hΓ]
      exact ((ha'.clm_apply (hyv _)).clm_apply (hyv _)).sub
        ((ha'.clm_apply (hyv _)).clm_apply (hyv _))
    · obtain ⟨Φ, hΦ⟩ := key hΓ (σ, τ)
      refine (congrFun ((hΦ S hS).1.trans (eq_smul_of_forall_exists
        (V := Q.verlindeFibre k (Γ σ τ) ((hΓ.1 σ).1 τ)) (fun s hs hs0 => ?_)
        (hf₀.1 _ ((hΓ.1 σ).1 τ)).1 (hf₀.1 _ ((hΓ.1 σ).1 τ)).2
        ((hΦ S₀ hS₀).2.symm.trans (planeCurvature_eq_smul C hS₀ ha haS hΓ (σ, τ)))
        (hS.1 _ _))) p)
      obtain ⟨T, hT', hTf, rfl⟩ := exists_smooth_isFlatSection hu hJ hfr C hT
        ((hΓ.1 σ).1 τ) hs hs0
      obtain ⟨b, hb, hbT⟩ := exists_connectionForm hu C hT' hTf
      exact ⟨_, (hΦ T hT').2.symm.trans (planeCurvature_eq_smul C hT' hb hbT hΓ (σ, τ))⟩
  · push Not at hne
    refine ⟨0, fun _ _ => rfl, fun _ _ => contDiff_const, fun Γ hΓ S hS σ τ p => ?_⟩
    obtain ⟨Φ, hΦ⟩ := key hΓ (σ, τ)
    have h0 : S (Γ σ τ) = 0 := hne _ ((hΓ.1 σ).1 τ) _ (hS.1 _ _)
    have h := congrFun (hΦ S hS).1 p
    simp only [h0, map_zero, Pi.zero_apply] at h ⊢
    rw [h, mul_zero]

end FurtherNotions.ProjectiveFlatness

end
