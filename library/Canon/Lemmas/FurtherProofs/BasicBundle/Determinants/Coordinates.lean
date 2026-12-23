/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Corner
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.CornerComplex

/-!
# The determinant of the complex of two charts

A complex of two charts of a curve, whose sections have coordinates in the functions on the overlap,
is the corner of its transition matrix.  If the expansion of that matrix is the product of a word of
unipotent matrices, the complex has a free resolution with the determinant of the word.

## Main results

* `DetCohomology.Square.IsQuis.exists_res`: resolutions along quasi-isomorphisms.
* `BasicBundle.Theta.exists_res_of_coordinates`.
-/

noncomputable section

open PowerSeries TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {P₀ P₁ Q₀ Q₁ : Type v} [AddCommGroup P₀] [AddCommGroup P₁]
  [AddCommGroup Q₀] [AddCommGroup Q₁] [Module R P₀] [Module R P₁] [Module R Q₀] [Module R Q₁]
  {e : P₀ →ₗ[R] P₁} {e' : Q₀ →ₗ[R] Q₁}

/-- A resolution of the target of a quasi-isomorphism gives one of the source with the same
determinant. -/
theorem Square.IsQuis.exists_res {χ : Square e e'} (hχ : χ.IsQuis) (b : Res e') :
    ∃ a : Res e, a.1.cx.squareDet = b.1.cx.squareDet := by
  obtain ⟨a, f, h, hf, hdet⟩ := exists_push_eq hχ b
  have h1 := TwoTerm.Hom.squareDet_eq (Approx.isQuis_of_isLift (a.push hχ).2 b.2 hf)
  rw [hdet, one_mul] at h1
  exact ⟨a, h1⟩

end DetCohomology

namespace BasicBundle.Theta

variable {C : TwoChartCurve ℂ} (E : C.Disc) {N : Submodule ℂ C.A}
  (hN : IsCompl N (Subalgebra.toSubmodule C.i₁.range)) {q : ℕ → ℂ⟦X⟧}
  (hq : ∀ n : ℕ, ∃ c ∈ N, E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ))

include hN hq in
/-- **The determinant of the complex of two charts**, from coordinates of its sections. -/
theorem exists_res_of_coordinates {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R']
    (σ : R ≃+* R') {n : ℕ} {g : Matrix (Fin n) (Fin n) (R ⊗[ℂ] C.A)} (hg : IsUnit g)
    {M₀ M₁ M : Type} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M] [Module R' M₀]
    [Module R' M₁] [Module R' M] (d : M₀ × M₁ →ₗ[R'] M) (x₀ : M₀ →+ (Fin n → R ⊗[ℂ] C.A))
    (x₁ : M₁ →+ (Fin n → R ⊗[ℂ] C.A)) (x : M ≃+ (Fin n → R ⊗[ℂ] C.A))
    (hx₀ : ∀ r m, x₀ (σ r • m) = r • x₀ m) (hx₁ : ∀ r m, x₁ (σ r • m) = r • x₁ m)
    (hx : ∀ r m, x (σ r • m) = r • x m)
    (h₀ : Function.Injective x₀) (h₁ : Function.Injective x₁)
    (h₀' : ∀ v, v ∈ Set.range x₀ ↔ ∀ i, v i ∈ LinearMap.range (N.subtype.lTensor R))
    (h₁' : ∀ v, v ∈ Set.range x₁ ↔ ∀ i, v i ∈ LinearMap.range (C.i₁.toLinearMap.lTensor R))
    (hd : ∀ m, x (d m) = g.mulVec (x₁ m.2) - x₀ m.1)
    {p : ℕ} {w : List (Matrix (Fin n) (Fin n) (LaurentSeries R))ˣ}
    (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix (Fin n) (Fin n)
      (LaurentSeries R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries R)) i j).orderTop)
    (hw' : ∀ a ∈ w, ∃ wt : Fin n → ℕ, ∀ i j, (((a⁻¹ : (Matrix (Fin n) (Fin n)
      (LaurentSeries R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries R)) - 1) i j ≠ 0 → wt j < wt i)
    (hgw : g.map (LaurentSeries.expand E.exp R) = (w.map Units.val).prod) {δ : R}
    (hδ : HasDet (twistedCorner q p w) δ) :
    ∃ b : DetCohomology.Res d, b.1.cx.squareDet = σ δ := by
  let : Module R M₀ := Module.compHom M₀ (σ : R →+* R')
  let : Module R M₁ := Module.compHom M₁ (σ : R →+* R')
  let : Module R M := Module.compHom M (σ : R →+* R')
  obtain ⟨g, rfl⟩ := hg
  let d' : M₀ × M₁ →ₗ[R] M := { d with map_smul' := fun r m => d.map_smul (σ r) m }
  let y₀ : M₀ →ₗ[R] Fin n → R ⊗[ℂ] C.A := { x₀ with map_smul' := hx₀ }
  let y₁ : M₁ →ₗ[R] Fin n → R ⊗[ℂ] C.A := { x₁ with map_smul' := hx₁ }
  let y : M ≃ₗ[R] (Fin n → R ⊗[ℂ] C.A) := { x with map_smul' := hx }
  obtain ⟨χ, hχ⟩ := exists_isQuis_corner E hN hq g d' y₀ y₁ y h₀ h₀' h₁ h₁' hd
  obtain ⟨b, hb⟩ : ∃ b : DetCohomology.Res (corner q ((g : Matrix (Fin n) (Fin n)
      (R ⊗[ℂ] C.A)).map (LaurentSeries.expand E.exp R))), b.1.cx.squareDet = δ := by
    rw [hgw, show (w.map Units.val).prod = _ from (map_list_prod (Units.coeHom _) w).symm]
    exact exists_res_corner hw hw' hδ
  obtain ⟨a, ha⟩ := hχ.exists_res b
  have hid (P : Type) [AddCommGroup P] [Module R' P] :
      letI := Module.compHom P (σ : R →+* R')
      (σ : R →+* R').IsBaseChangeMap (AddMonoidHom.id P) :=
    letI := Module.compHom P (σ : R →+* R')
    { map_smul := fun _ _ => rfl
      existsUnique := fun Q _ _ v hv =>
        ⟨{ v with map_smul' := σ.surjective.forall.2 hv }, fun _ => rfl,
          fun w' hw' => LinearMap.ext hw'⟩ }
  have : Module.Projective R M := .of_equiv y.symm
  exact ⟨⟨_, DetCohomology.Approx.isQuis_mapAlong (hid (M₀ × M₁)) (hid M) (fun _ => rfl) a.2⟩,
    (DetCohomology.TwoTerm.squareDet_map _ _).trans (congrArg σ (ha.trans hb))⟩

end BasicBundle.Theta
