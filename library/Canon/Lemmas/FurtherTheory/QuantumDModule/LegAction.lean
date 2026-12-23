/-
The relations of the elliptic double and actions by conjugation.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.EntrywiseAction
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix

/-!
# Relations between two matrices and the universal R-matrix

Let a ribbon Hopf algebra `U` act on the entries of a matrix `a` over `End V` and of a matrix `b`
over `End W` by conjugation.  Then the action respects the fusion relation
`a₁ R₁₂ b₂ = R₁₂ c` (`fusion_legs`) and the cross relation `R₂₁ a₁ R₁₂ b₂ = b₂ R₂₁ a₁ R₂₁⁻¹`
(`cross_legs`).
-/

universe u v

open TensorProduct WithConv Coalgebra Hopf

noncomputable section

namespace FurtherTheory

section Legs

variable {k V W T D : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Ring T] [Algebra k T] [Ring D] [Algebra k D] (π : T →ₐ[k] D)

/-- The endomorphisms of `V` as endomorphisms of `V ⊗ W`. -/
private abbrev left (k V W : Type*) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] : Module.End k V →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.includeLeft (S := k))

/-- The endomorphisms of `W` as endomorphisms of `V ⊗ W`. -/
private abbrev right (k V W : Type*) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] : Module.End k W →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp Algebra.TensorProduct.includeRight

private theorem commute_left_right (f : Module.End k V) (g : Module.End k W) :
    Commute (left k V W f) (right k V W g) :=
  TensorProduct.ext' fun v w => by simp [Module.endTensorEndAlgHom_apply]

private theorem commute_firstLeg (a : Module.End k V ⊗[k] T) (g : Module.End k W) :
    Commute (Algebra.TensorProduct.map (AlgHom.id k _) π (firstLeg k V W T a))
      (right k V W g ⊗ₜ[k] (1 : D)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f t => exact (commute_left_right f g).tmul ((Commute.one_right (π t)))
  | add a b ha hb => simpa only [map_add] using ha.add_left hb

private theorem commute_secondLeg (b : Module.End k W ⊗[k] T) (f : Module.End k V) :
    Commute (Algebra.TensorProduct.map (AlgHom.id k _) π (secondLeg k V W T b))
      (left k V W f ⊗ₜ[k] (1 : D)) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul g t => exact (commute_left_right f g).symm.tmul (Commute.one_right (π t))
  | add a b ha hb => simpa only [map_add] using ha.add_left hb

end Legs

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {T D : Type*} [Ring T] [Algebra k T] [Ring D] [Algebra k D]
  {θ : T →ₐ[k] WithConv (U →ₗ[k] D)} {π : T →ₐ[k] D} {V W : Hopf.FDRep k U} (hV : 𝓡.category V)
  (hW : 𝓡.category W)

private theorem commute_reps (x y : U) :
    Commute ((left k V.V W.V).comp V.ρ x) ((right k V.V W.V).comp W.ρ y) :=
  commute_left_right (V.ρ x) (W.ρ y)

private theorem lift_left_right (t : U ⊗[k] U) :
    Algebra.TensorProduct.lift ((left k V.V W.V).comp V.ρ) ((right k V.V W.V).comp W.ρ)
        commute_reps t =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.lift_tmul]
    exact TensorProduct.ext' fun v w => by simp [Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `R₂₁⁻¹ Δ(x) = Δᵒᵖ(x) R₂₁⁻¹` on a tensor product of two modules. -/
theorem rMatrixSwap_inv_comul (x : U) :
    (𝓡.rMatrixSwap V W hV hW)⁻¹.val * tensorRep V.ρ W.ρ x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (comul x))) *
          (𝓡.rMatrixSwap V W hV hW)⁻¹.val := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, 𝓡.rMatrixSwap_comul V W hV hW, mul_assoc,
    Units.mul_inv, mul_one]

/-- The action of `U` by conjugation on the entries of two matrices respects the fusion relation
`a₁ R₁₂ b₂ = R₁₂ c`. -/
theorem fusion_legs {a : Module.End k V.V ⊗[k] T} {b : Module.End k W.V ⊗[k] T}
    {c : Module.End k (V.V ⊗[k] W.V) ⊗[k] T} (ha : IsConjugated θ π V.ρ a)
    (hb : IsConjugated θ π W.ρ b) (hc : IsConjugated θ π (V.tensor W).ρ c)
    (hrel : Algebra.TensorProduct.map (AlgHom.id k _) π
        (firstLeg k V.V W.V T a * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V T b) =
      Algebra.TensorProduct.map (AlgHom.id k _) π ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * c)) :
    entrywise _ θ (firstLeg k V.V W.V T a * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V T b) =
      entrywise _ θ ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * c) :=
  IsConjugated.fusion commute_reps (ha.map (left k V.V W.V))
    (hb.map (right k V.V W.V)) hc (fun _ => commute_firstLeg π a _)
    (fun _ => commute_secondLeg π b _) (fun x => (lift_left_right _).symm)
    (fun x => by rw [lift_left_right, lift_left_right]; exact 𝓡.rMatrix_mul_tensorRep V W hV hW x)
    hrel

/-- The action of `U` by conjugation on the entries of two matrices respects the cross relation
`R₂₁ a₁ R₁₂ b₂ = b₂ R₂₁ a₁ S₁₂`, for `S` such as `R₂₁⁻¹`. -/
theorem cross_legs {a : Module.End k V.V ⊗[k] T} {b : Module.End k W.V ⊗[k] T}
    {S : Module.End k (V.V ⊗[k] W.V)} (ha : IsConjugated θ π V.ρ a) (hb : IsConjugated θ π W.ρ b)
    (hS : ∀ x, S * tensorRep V.ρ W.ρ x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (comul x))) * S)
    (hrel : Algebra.TensorProduct.map (AlgHom.id k _) π
        ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V T a *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V T b) =
      Algebra.TensorProduct.map (AlgHom.id k _) π
        (secondLeg k V.V W.V T b * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V T a * S ⊗ₜ[k] 1)) :
    entrywise _ θ ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V T a *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V T b) =
      entrywise _ θ (secondLeg k V.V W.V T b * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V T a * S ⊗ₜ[k] 1) :=
  IsConjugated.cross commute_reps (ha.map (left k V.V W.V))
    (hb.map (right k V.V W.V)) (fun _ => commute_firstLeg π a _)
    (fun _ => commute_secondLeg π b _)
    (fun x => by rw [lift_left_right, lift_left_right]; exact 𝓡.rMatrix_mul_tensorRep V W hV hW x)
    (fun x => by rw [lift_left_right, lift_left_right]; exact 𝓡.rMatrixSwap_comul V W hV hW x)
    (fun x => by rw [lift_left_right, lift_left_right]; exact hS x) hrel

end FurtherTheory
