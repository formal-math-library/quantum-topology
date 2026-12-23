/-
The pairing of the classical quotients of types B, C, D given by a vector representation.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.ClassicalPresented
import Canon.Lemmas.Hopf.FRT.DualPairingHopf
import Canon.Lemmas.Hopf.FRT.DualityInputs
import Canon.Lemmas.Hopf.FRT.Separation
import Canon.Lemmas.Hopf.TensorPowerCoefficient

/-!
# The pairing with the classical quotient of types B, C, D

Let the gauged coefficients of a representation of a Hopf algebra satisfy the relations of the
braiding, the cup, the cap and, in types B and D, the top form. Then the representation intertwines
the standard matrix and its coefficients are the values of exactly one Hopf pairing with the
classical quotient, whose values form the span of the coefficients of the tensor powers.

## Main results

* `ClassicalSeries.exists_hopfPairing`.
* `ClassicalSeries.intertwine_rMatrix`.
-/

open scoped TensorProduct

open Finset Matrix Bialgebra.FRT Coalgebra WithConv
open Bialgebra (IsComatrix)

universe u

noncomputable section

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A) {n : ℕ} {t : kˣ}
  {U : Type u} [Ring U] [HopfAlgebra k U]
  {π : U →ₐ[k] Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
  {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)
include hS hd

/-- A representation whose gauged coefficients are intertwined by the braiding intertwines the two
coproducts by the standard matrix. -/
theorem intertwine_rMatrix
    (hX : Intertwines (rescale (S.gauge n t) (coordFun π)) d.braidWord) (x : U) :
    let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) => LinearMap.mul' k k ∘ₗ TensorProduct.map
      (Matrix.entryLinearMap k k a.1 b.1 ∘ₗ π.toLinearMap)
      (Matrix.entryLinearMap k k a.2 b.2 ∘ₗ π.toLinearMap)
    S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
      Matrix.of (fun a b => pair a b (TensorProduct.comm k _ _ (comul x))) * S.rMatrix n t :=
  intertwine_of_isRTT ((isRTT_iff_gauge hS hd _).2 hX) x

variable (hn : S.minParam ≤ n) (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
  {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f)
  (hne : S.formParity = 1 → ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0)
  (hrel : ∀ a b m, ClassicalRel d f a b m → Intertwines (rescale (S.gauge n t) (coordFun π)) m)
  {O : Type u} [Ring O] [HopfAlgebra k O] (e : S.CoordinateAlgebra n t ≃ₐ[k] O)
  (he : ∀ i j, comul (R := k) (e (CoordinateAlgebra.gen S n t i j)) =
      ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[k] e (CoordinateAlgebra.gen S n t l j) ∧
    counit (R := k) (e (CoordinateAlgebra.gen S n t i j)) = if i = j then 1 else 0)
include hn ht hf hne hrel he

/-- The classical quotient has exactly one Hopf pairing with the coefficients of the
representation as values on the generators, with values the span of the coefficients of the
tensor powers, inside the finite dual. -/
theorem exists_hopfPairing :
    ∃ P : U →ₗ[k] O →ₗ[k] k, HopfAlgebra.IsHopfPairing P ∧
      (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
      (∀ P' : U →ₗ[k] O →ₗ[k] k, HopfAlgebra.IsHopfPairing P' →
        (∀ x i j, P' x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) → P' = P) ∧
      (∀ a, P.flip a ∈ Algebra.restrictedDual k U) ∧
      LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
  obtain ⟨φ, hφ⟩ := (isPresented_coordinateAlgebra hS hd hn ht hf hne).exists_hom
    (rescale (S.gauge n t) (coordFun π)) fun a b m hm => hrel a b m hm
  have hφ' : ∀ i j, φ (CoordinateAlgebra.gen S n t i j) = coordFun π i j := fun i j => by
    have h := congrFun (congrFun (congrArg (rescale fun a => (S.gauge n t a)⁻¹)
      (Matrix.ext hφ : (rescale (S.gauge n t) (CoordinateAlgebra.gen S n t)).map φ = _)) i) j
    rwa [map_rescale, rescale_inv_rescale (S.gauge_ne_zero n t),
      rescale_inv_rescale (S.gauge_ne_zero n t), Matrix.map_apply] at h
  let T : Matrix (Fin (S.dim n)) (Fin (S.dim n)) O :=
    Matrix.of fun i j => e (CoordinateAlgebra.gen S n t i j)
  obtain ⟨P, hP⟩ := exists_isDualPairing (T := T) (ρ := π) (φ.comp e.symm.toAlgHom) fun i j => by
    simpa [T] using hφ' i j
  have hT : IsComatrix (k := k) T := ⟨fun i j => (he i j).1, fun i j => (he i j).2⟩
  have hgen : Algebra.adjoin k (Set.range fun p : Fin (S.dim n) × Fin (S.dim n) => T p.1 p.2) = ⊤ :=
    adjoin_range_equiv_gen e
  have hspan : LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
    rw [Bialgebra.tensorPowerCoefficientSpan_eq_span_entries]
    have hw : ∀ a I J, P.flip (wordMatrix T a I J) =
        Matrix.entryLinearMap k k I J ∘ₗ (wordRep π a).toLinearMap := fun a I J =>
      LinearMap.ext fun x => congrFun (congrFun (hP.wordMatrix_map x a) I) J
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨N, hN⟩ := exists_mem_span_monomials hgen z
      induction hN using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        exact Submodule.subset_span ⟨_, _, _, hw _ _ _⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · rintro _ ⟨a, I, J, rfl⟩
      exact ⟨wordMatrix T a I J, hw a I J⟩
  exact ⟨P, hP.isHopfPairing hT hgen, hP.apply_gen,
    fun P' hP' hv => hP.hopfPairing_unique hgen hP' hv, hP.flip_mem_restrictedDual hT hgen, hspan⟩

end ClassicalSeries
