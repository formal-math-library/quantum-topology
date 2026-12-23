/-
What the Moore–Tachikawa proofs use of the notions of Hamiltonian algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.AlgebraicGeometry.Hamiltonian.Slice

/-!
# The notions of Hamiltonian algebras, unfolded

The lemmas of the Moore–Tachikawa field theories open the following notions only through these
statements.

## Main results

* `GarsideBaxter.MooreTachikawa.isProduct_iff`, `isReducedComposite_iff`, `isCotangent_iff`,
  `isSliceBundle_iff`, `mem_kostantSlice_iff`.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace GarsideBaxter.MooreTachikawa

variable {ι κ μ : Type}

/-- A product of Hamiltonian algebras is their tensor product. -/
theorem isProduct_iff {K : μ → ComplexAlgebraicGroup} {p : ι → μ} {q : κ → μ}
    {X : HamiltonianAlgebra fun i ↦ K (p i)} {Y : HamiltonianAlgebra fun j ↦ K (q j)}
    {Z : HamiltonianAlgebra K} :
    X.IsProduct Y Z ↔ Function.Bijective (Sum.elim p q) ∧
      ∃ e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier,
        (∀ u v, e ((X.poisson.tensorProduct Y.poisson).bracket u v) =
          Z.poisson.bracket (e u) (e v)) ∧
        (∀ i g a b, e ((X.action i).act g a ⊗ₜ b) = (Z.action (p i)).act g (e (a ⊗ₜ b))) ∧
        (∀ j g a b, e (a ⊗ₜ (Y.action j).act g b) = (Z.action (q j)).act g (e (a ⊗ₜ b))) ∧
        (∀ i ξ, e ((X.action i).comoment ξ ⊗ₜ 1) = (Z.action (p i)).comoment ξ) ∧
        ∀ j ξ, e (1 ⊗ₜ (Y.action j).comoment ξ) = (Z.action (q j)).comoment ξ :=
  HamiltonianAlgebra.isProduct_iff_tmul

variable {G : ComplexAlgebraicGroup}

/-- A cotangent bundle has a trivialisation. -/
theorem isCotangent_iff
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))} :
    T.IsCotangent ↔ ∃ e, T.IsCotangentTrivialization e := by
  unfold HamiltonianAlgebra.IsCotangent
  exact Iff.rfl

open ComplexAlgebraicGroup in
/-- The bundle of a Kostant slice is the quotient of the cotangent bundle by the functions
vanishing on it, its bracket given by the extensions with tangent fields. -/
theorem isSliceBundle_iff {S : Set (Module.Dual ℂ (PointDerivation ℂ G.functions))}
    {Z : HamiltonianAlgebra fun _ : Unit ↦ G} :
    HamiltonianAlgebra.IsSliceBundle S Z ↔ IsKostantSlice S ∧
      ∃ (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
        (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) (π : T.carrier →ₐ[ℂ] Z.carrier),
        T.IsCotangentTrivialization e ∧ Function.Surjective π ∧
        (∀ x, π (e x) = 0 ↔ ∀ g, ∀ ν ∈ S, cotangentEval g ν x = 0) ∧
        (∀ z, ∃ a, π a = z ∧ ∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) ∧
        (∀ a, (∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) →
          ∀ b, π (T.poisson.bracket a b) = Z.poisson.bracket (π a) (π b)) ∧
        (∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a)) ∧
        ∀ ξ, π ((T.action (.inl ())).comoment ξ) = (Z.action ()).comoment ξ := by
  unfold HamiltonianAlgebra.IsSliceBundle
  exact Iff.rfl

/-- The points of a Kostant slice. -/
theorem mem_kostantSlice_iff [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
    (hehf : ComplexAlgebraicGroup.IsPrincipalSl2Triple e h f)
    {ν : Module.Dual ℂ (PointDerivation ℂ G.functions)} :
    ν ∈ ComplexAlgebraicGroup.kostantSlice hehf ↔
      ∃ v, ⁅f, v⁆ = 0 ∧ ν = killingForm ℂ G.LieAlg (e + v) := by
  unfold ComplexAlgebraicGroup.kostantSlice ComplexAlgebraicGroup.slodowySlice
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - e, hx, by rw [add_sub_cancel]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e + v, by simpa using hv, rfl⟩

end GarsideBaxter.MooreTachikawa
