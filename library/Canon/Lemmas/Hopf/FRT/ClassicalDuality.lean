/-
The duality of the classical quotients of types B, C and D with the quantum groups.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalPairing
import Canon.Lemmas.Hopf.FRT.ClassicalPairingBCD
import Canon.Lemmas.Hopf.FRT.ClassicalSemisimple
import Canon.Lemmas.Hopf.FRT.ClassicalVectorRepBCD
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.Hopf.FRT.YangBaxterBCD

/-!
# The duality for types B, C and D

Over a field with `2 ≠ 0` and at a parameter that is no root of unity the classical quotient of
type `B`, `C` or `D` is a Hopf algebra, and the coefficients of the vector representation give the
one Hopf pairing of it with the quantum group. The pairing separates the points of the quotient and
its image is the span of the coefficients of the tensor powers.

## Main results

* `ClassicalSeries.exists_separating_pairing`: the duality.
-/

open scoped TensorProduct

open Finset Matrix QuantumGroup Coalgebra Bialgebra.FRT BMW.Datum

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}

/-- **Duality for types B, C and D.**  The classical quotient is a Hopf algebra in separating
Hopf pairing with the quantum group by the coefficients of the vector representation, with the
coefficients of the tensor powers as image. -/
theorem exists_separating_pairing (hS : S ≠ A) (hn : S.minParam ≤ n) (h2 : (2 : k) ≠ 0)
    (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1) :
    (S ≠ C → ∃! D, S.IsQuantumDeterminant n t D) ∧
    ∃ (O : HopfAlgCat.{u} k) (e : S.CoordinateAlgebra n t ≃ₐ[k] O),
      (∀ i j, comul (R := k) (e (CoordinateAlgebra.gen S n t i j)) =
          ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[k] e (CoordinateAlgebra.gen S n t l j) ∧
        counit (R := k) (e (CoordinateAlgebra.gen S n t i j)) = if i = j then 1 else 0) ∧
      ∃ (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
          Matrix (Fin (S.dim n)) (Fin (S.dim n)) k)
        (P : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[k] O →ₗ[k] k),
        S.IsVectorRepresentation n t π ∧
        (let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
            LinearMap.mul' k k ∘ₗ TensorProduct.map
              (Matrix.entryLinearMap k k a.1 b.1 ∘ₗ π.toLinearMap)
              (Matrix.entryLinearMap k k a.2 b.2 ∘ₗ π.toLinearMap)
         ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
           Matrix.of (fun a b => pair a b (TensorProduct.comm k _ _ (comul x))) *
             S.rMatrix n t) ∧
        HopfAlgebra.IsHopfPairing P ∧
        (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
        (∀ P' : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[k] O →ₗ[k] k,
          HopfAlgebra.IsHopfPairing P' →
            (∀ x i j, P' x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) → P' = P) ∧
        (∀ a, (∀ x, P x a = 0) → a = 0) ∧
        (∀ a, P.flip a ∈ Algebra.restrictedDual k
          (Uq k t (RootDatum.rootLattice (S.cartanDatum n)))) ∧
        LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
  have hq : (t ^ S.scale) ^ 2 ≠ 1 := ht 2 two_pos
  have ht4 : t ^ 4 ≠ 1 := fun h => ht 4 (by norm_num) (by rw [pow_right_comm, h, one_pow])
  obtain ⟨d, hd⟩ := exists_isVector hS hq
  obtain ⟨π, hπ, -⟩ := exists_isVectorRepresentation hS hn ht4
  obtain ⟨O, e, he⟩ := exists_hopfAlgCat hS hd hn ht
  obtain ⟨f, hf, hne⟩ : ∃ f, d.KillsRelations (S.dim n) f ∧ (S.formParity = 1 →
      ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0) := by
    by_cases hC : S.formParity = 1
    · obtain ⟨f, _, J₀, hf, hne, -⟩ := exists_topValues hS hn ht hd hC
      exact ⟨f, hf, fun _ => ⟨J₀, hne⟩⟩
    · exact ⟨fun _ => 0, fun x y _ u v => by simp, fun h => absurd h hC⟩
  have hrel := fun a b m (hm : ClassicalRel d f a b m) =>
    IsVectorRepresentation.intertwines_classicalRel hS hn hd hπ ht hf hm
  obtain ⟨P, hP, hv, huniq, hres, hrange⟩ :=
    exists_hopfPairing hS hd hn ht hf hne hrel e he
  refine ⟨fun hC => existsUnique_quantumDeterminant hS hn ht hd ((ne_C_iff hS).1 hC), O, e, he,
    π, P, hπ, intertwine_rMatrix hS hd (hrel _ _ _ (.metric .braid)), hP, hv, huniq,
    fun a ha => ?_, hres, hrange⟩
  let ρ := rescaleRep (S.gauge_ne_zero n t) π
  exact hopfPairing_separates hS hd hn ht h2 hπ (ρ := ρ) (fun _ => rfl) hf hne hrel
    (exists_intertwines_mul_ne_zero hS hn h2 ht ρ) (mem_span_wordRep hS hn h2 ht ρ) e hP hv ha

end ClassicalSeries
