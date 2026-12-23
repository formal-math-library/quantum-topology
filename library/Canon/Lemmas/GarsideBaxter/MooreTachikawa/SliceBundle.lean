/-
Bundles over a slice as quotients of the cotangent bundle.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticQuotient
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Bundles over a slice

A map from the functions on `T*G` onto an algebra `B` whose kernel is that of `G × S`, stable
under left translation and with tangent representatives, makes `B` the bundle over a Kostant slice
`S`.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_isSliceBundle`: the bundle and its coordinates.
-/

noncomputable section

open ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
  {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} {B : Type} [CommRing B] [Algebra ℂ B]

/-- The image of `T*G` in `B` is the bundle over `S`, with action, moment map and bracket read
off from representatives in `T*G`. -/
theorem exists_isSliceBundle (hT : T.IsCotangentTrivialization e) {ρ : T.carrier →ₐ[ℂ] B}
    (hρ : Function.Surjective ρ) {S : Set (Module.Dual ℂ G.LieAlg)} (hK : IsKostantSlice S)
    (hS : ∀ x, ρ (e x) = 0 ↔ ∀ g, ∀ ν ∈ S, cotangentEval g ν x = 0)
    (hstable : ∀ g, ∀ x ∈ RingHom.ker ρ, (T.action (.inl ())).act g x ∈ RingHom.ker ρ)
    (htan : ∀ z, ∃ a, a - z ∈ RingHom.ker ρ ∧
      ∀ i ∈ RingHom.ker ρ, T.poisson.bracket a i ∈ RingHom.ker ρ) :
    ∃ (Z : HamiltonianAlgebra fun _ : Unit ↦ G) (ε : Z.carrier ≃ₐ[ℂ] B),
      HamiltonianAlgebra.IsSliceBundle S Z ∧
      (∀ g a, (Z.action ()).act g (ε.symm (ρ a)) =
        ε.symm (ρ ((T.action (.inl ())).act g a))) ∧
      (∀ ξ, ε ((Z.action ()).comoment ξ) = ρ ((T.action (.inl ())).comoment ξ)) ∧
      ∀ a, (∀ i ∈ RingHom.ker ρ, T.poisson.bracket a i ∈ RingHom.ker ρ) → ∀ z,
        Z.poisson.bracket (ε.symm (ρ a)) (ε.symm (ρ z)) = ε.symm (ρ (T.poisson.bracket a z)) := by
  obtain ⟨Q, d, hQ, hact, hμ⟩ :=
    HamiltonianAction.exists_restriction (G := G) (T.action (.inl ())) _ hstable htan
  let ε : (T.carrier ⧸ RingHom.ker ρ) ≃ₐ[ℂ] B := Ideal.quotientKerAlgEquivOfSurjective hρ
  have hε : ∀ a, ε.symm (ρ a) = Ideal.Quotient.mk (RingHom.ker ρ) a := fun a ↦
    ε.symm_apply_eq.2 rfl
  let Z : HamiltonianAlgebra fun _ : Unit ↦ G :=
    { carrier := T.carrier ⧸ RingHom.ker ρ
      poisson := Q
      action := fun _ ↦ d
      act_comm := fun i j h ↦ absurd (Subsingleton.elim i j) h
      act_comoment := fun i j h ↦ absurd (Subsingleton.elim i j) h }
  refine ⟨Z, ε, isSliceBundle_iff.2 ⟨hK, T, e, Ideal.Quotient.mkₐ ℂ (RingHom.ker ρ), hT,
    Ideal.Quotient.mkₐ_surjective ℂ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun x ↦ (Ideal.Quotient.eq_zero_iff_mem.trans RingHom.mem_ker).trans (hS x)
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha, ha'⟩ := htan y
    exact ⟨a, Ideal.Quotient.eq.2 ha, fun i hi ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (ha' i (Ideal.Quotient.eq_zero_iff_mem.1 hi))⟩
  · exact fun a ha ↦ hQ a fun i hi ↦
      Ideal.Quotient.eq_zero_iff_mem.1 (ha i (Ideal.Quotient.eq_zero_iff_mem.2 hi))
  · exact fun g a ↦ (hact g a).symm
  · exact fun ξ ↦ (hμ ξ).symm
  · intro g a
    rw [hε, hε]
    exact hact g a
  · exact fun ξ ↦ congrArg ε (hμ ξ)
  · intro a ha z
    rw [hε, hε, hε]
    exact (hQ a ha z).symm

end GarsideBaxter.MooreTachikawa
