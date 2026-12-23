/-
Localised families of matrices as representations.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Gauss
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Large
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.CentreTransport

/-!
# Localised families as representations

A family of matrices with the relations of a quiver and invertible factors is a homomorphism from
`D_q(Mat(Q, d))°`, which takes the quantum moment map to the moment matrices of the family.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {B : Type*} [Ring B] [Algebra k B] {G : Q.MatrixFamily d B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- **A localised family is a homomorphism** from the localised algebra of the quiver. -/
theorem exists_algHom_of_isLocalizedFamily [Fintype Q.I₁] (h : IsLocalizedFamily q G Gs Gt) :
    ∃ π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
      (∀ x, (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map π = G x) ∧
        ∀ v, momentValue π v = momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v := by
  have hu : ∀ x, IsUnit (factorQDet q G x) := fun x => by
    have h' := fun e => (isUnit_factors_iff h.toIsQuiverFamily e).1
      ⟨isUnit_iff_exists.2 ⟨_, h.source_mul e, h.mul_source e⟩,
        isUnit_iff_exists.2 ⟨_, h.target_mul e, h.mul_target e⟩⟩
    rcases x with e | e
    exacts [(h' e).1, (h' e).2]
  let π := DetLocalizedQuantumQuiverAlgebra.lift G h.toIsQuiverFamily hu
  have hπ : ∀ x, (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map π = G x := fun x =>
    Matrix.ext fun i j => DetLocalizedQuantumQuiverAlgebra.lift_gen G h.toIsQuiverFamily hu x i j
  have hG : (fun x => (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map π) = G := funext hπ
  have h' := (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q)
    (d := d)).map π
  rw [hG] at h'
  refine ⟨π, hπ, fun v => ?_⟩
  rw [momentValue, DetLocalizedQuantumQuiverAlgebra.momentMap_eq, map_momentProduct, hG]
  congr 1
  · exact funext fun e => left_inv_eq_right_inv (h'.mul_source e) (h.source_mul e)
  · exact funext fun e => left_inv_eq_right_inv (h'.mul_target e) (h.target_mul e)

/-- An element that commutes with the images of the generators commutes with all images. -/
theorem commute_apply_of_forall (π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B) {z : B}
    (hz : ∀ x i j, Commute z (π (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j)))
    (a : DetLocalizedQuantumQuiverAlgebra q Q d) : Commute z (π a) := by
  obtain ⟨a, rfl⟩ := (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).surjective a
  refine commute_apply_of_gen (π.comp
    (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom) (fun x i j => ?_) a
  exact (congrArg π
    (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j)).symm ▸ hz x i j

/-- The lower bound for the dimensions, for homomorphisms from the localised algebra. -/
theorem HasLargeModules.le_finrank {k : Type} [Field k] {q : kˣ} {ℓ : ℕ} [Fintype Q.I₁]
    (h : HasLargeModules ℓ q Q d) {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Nontrivial W] (π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] Module.End k W)
    (hc : ∀ v, HasCorners (momentValue π v)) :
    ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W :=
  h W _ _ _ (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen.map π) fun v => by
    have e := hc v
    rwa [momentValue, DetLocalizedQuantumQuiverAlgebra.momentMap_eq, map_momentProduct] at e

end FurtherTheory.QuiverAzumaya

end
