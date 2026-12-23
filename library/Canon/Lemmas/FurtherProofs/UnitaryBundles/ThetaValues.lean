/-
The determinant of a flat bundle in terms of the values of its sections on the half-plane.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaSections
import Canon.Lemmas.FurtherProofs.LaszloTheta.SectionCovectors
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarRows

/-!
# Determinants of flat bundles

The sections of a flat bundle are sections on the upper half-plane.  The bundle has an invertible
determinant for given covectors exactly if the equations of the covectors have no solution, and the
determinants for two systems of covectors differ by the determinant of a map between their
equations.

## Main statements

* `UnitaryBundles.Cover.IsFlatAt.exists_isThetaFrame_iff`
* `UnitaryBundles.Cover.IsFlatAt.theta_eq_det_mul`
-/

noncomputable section

open TensorProduct UpperHalfPlane FlatConnection LaszloTheta QuantumRep.SUn
open FurtherProofs.LaszloSection LowDimensionalTopology.TwistedHodge
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open BundleQuotient (Setting)
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {T : TwoChartTorsor A C ℂ} {ρ : RelatorGroup g →* K}
  {D : Setting C A} {l l' : Fin (D.r * D.e) → Fin D.r → ℂ} {x : Fin (D.r * D.e) → ℍ}

/-- The sections and their values at the marked points, on the half-plane. -/
theorem Cover.IsFlatAt.exists_values (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ}
    (hU : U.IsPointed d) (hx : ∀ i, ∃ hz : x i ∉ U.D₀, U.v₀ ⟨x i, hz⟩ = D.x i)
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) :
    ∃ (p : Fin (D.r * D.e) → T.P₀ →ₐ[ℂ] ℂ) (e : T.sections D.c D.m ≃ₗ[ℂ]
      polarSections (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat),
      (∀ i a, p i (algebraMap _ T.P₀ ((1 : ℂ) ⊗ₜ[ℂ] a)) = D.x i a) ∧
        ∀ y i s, (e y).1 (x i) (D.σ s) = p i ((y.1.1 : Fin D.n → T.P₀) s) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le D.m_nonneg
  have hd : (D.m * d).toNat = m * d := by rw [hm, ← Nat.cast_mul, Int.toNat_natCast]
  obtain ⟨s, e, hs, he⟩ := hT.exists_sections hg hh hU D.isComatrix D.isSelfPairing m
  choose hz hxz using hx
  rw [hd, hm]
  exact ⟨fun i => s ⟨x i, hz i⟩, e, fun i a => (hs _ a).trans (by rw [hxz]), fun y i s =>
    he y ⟨x i, hz i⟩ s⟩

/-- **The determinant is that of the values of sections.** -/
theorem Cover.IsFlatAt.exists_isThetaFrame_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ}
    (hU : U.IsPointed d) (hx : ∀ i, ∃ hz : x i ∉ U.D₀, U.v₀ ⟨x i, hz⟩ = D.x i)
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) :
    (∃ w, D.IsThetaFrame l T w) ↔ (sectionEquations (mirrorMarking h) (multipliers ι D.c ρ)
      (D.m * d).toNat x l).ker = ⊥ := by
  obtain ⟨p, e, hp, he⟩ := hT.exists_values hg hh hU hx
  rw [Setting.exists_isThetaFrame_iff hp, LinearMap.ker_eq_bot']
  have hu (u : Fin D.r → T.sections D.c D.m) (i s) :
      sectionEquations (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat x l
        (fun t => e (u t)) i (D.σ s) = ∑ t, l i t * p i ((u t).1.1.1 s) := by
    rw [sectionEquations_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => congrArg (l i t * ·) (he _ _ _)
  refine ⟨fun H v hv => ?_, fun H u h0 => ?_⟩
  · have h1 := H (fun t => e.symm (v t)) fun i s => by
      rw [← hu]
      simp only [LinearEquiv.apply_symm_apply]
      exact congrFun (congrFun hv i) _
    exact funext fun t => e.symm.map_eq_zero_iff.1 (congrFun h1 t)
  · have h1 := H (fun t => e (u t)) (funext fun i => funext fun s => by
      obtain ⟨s, rfl⟩ := D.σ.surjective s
      exact (hu u i s).trans (h0 i s))
    exact funext fun t => e.map_eq_zero_iff.1 (congrFun h1 t)

/-- **The ratio of two determinants** is the determinant of a map between the equations. -/
theorem Cover.IsFlatAt.theta_eq_det_mul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ}
    (hU : U.IsPointed d) (hx : ∀ i, ∃ hz : x i ∉ U.D₀, U.v₀ ⟨x i, hz⟩ = D.x i)
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) {w} (hw : D.IsThetaFrame l T w) {G₀ G₁}
    (hG : T.IsGram D.σ w G₀ G₁) {B : Module.End ℂ (Fin (D.r * D.e) → Fin D.n → ℂ)}
    (hB : B ∘ₗ sectionEquations (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat x l =
      sectionEquations (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat x l') :
    D.theta l' l G₀ = B.det * D.theta l l G₀ := by
  obtain ⟨p, e, hp, he⟩ := hT.exists_values hg hh hU hx
  obtain ⟨ε, s, hθ⟩ := D.exists_map_theta_eq hG (f := RingHom.id ℂ)
    (y := fun i => (p i : T.P₀ →+* ℂ)) (Setting.apply_algebraMap_eq_eval hp)
  let v (q : Fin D.r × Fin D.a) : Fin D.r → polarSections (mirrorMarking h) (multipliers ι D.c ρ)
      (D.m * d).toNat := Pi.single q.1 (e ⟨w q.2, hw.isFrame.mem q.2⟩)
  -- the basis of values
  let κ : Fin (D.r * D.e) × Fin D.n ≃ Fin D.r × Fin D.a :=
    ((Equiv.refl _).prodCongr D.σ.symm).trans ε.symm
  let E : Module.Basis (Fin D.r × Fin D.a) ℂ (Fin (D.r * D.e) → Fin D.n → ℂ) :=
    ((Pi.basisFun ℂ (Fin (D.r * D.e) × Fin D.n)).map
      (LinearEquiv.curry ℂ ℂ (Fin (D.r * D.e)) (Fin D.n))).reindex κ
  have hE (l : Fin (D.r * D.e) → Fin D.r → ℂ) : E.det (fun q => sectionEquations (mirrorMarking h)
      (multipliers ι D.c ρ) (D.m * d).toNat x l (v q)) =
        ((D.valueMatrix (RingHom.id ℂ) (fun i => (p i : T.P₀ →+* ℂ)) w l).submatrix id ε).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext q q'
    have h1 : E.toMatrix (fun q => sectionEquations (mirrorMarking h) (multipliers ι D.c ρ)
        (D.m * d).toNat x l (v q)) q' q = sectionEquations (mirrorMarking h) (multipliers ι D.c ρ)
          (D.m * d).toNat x l (v q) (ε q').1 (D.σ (ε q').2) := rfl
    rw [Matrix.transpose_apply, h1, sectionEquations_apply, Finset.sum_apply,
      Finset.sum_eq_single q.1 (fun t _ ht => ?_) (fun ht => (ht (Finset.mem_univ _)).elim)]
    · simp only [v, Pi.single_eq_same, Pi.smul_apply, he]
      rfl
    · simp only [v, Pi.single_eq_of_ne ht]
      exact mul_zero _
  have h1 := E.det_comp B fun q => sectionEquations (mirrorMarking h) (multipliers ι D.c ρ)
    (D.m * d).toNat x l (v q)
  have h2 : (B ∘ fun q => sectionEquations (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat
      x l (v q)) = fun q => sectionEquations (mirrorMarking h) (multipliers ι D.c ρ) (D.m * d).toNat
        x l' (v q) := funext fun q => LinearMap.congr_fun hB (v q)
  rw [h2, hE, hE] at h1
  have h3 := hθ l' l
  have h4 := hθ l l
  rw [RingHom.id_apply] at h3 h4
  rw [h3, h4, h1]
  ring

end UnitaryBundles
