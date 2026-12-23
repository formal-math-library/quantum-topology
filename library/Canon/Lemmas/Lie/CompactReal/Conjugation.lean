/-
The compact conjugation of a Lie algebra with Chevalley generators.
-/
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.Lie.Split.GraphHom
import Canon.Lemmas.Lie.Split.FiniteType
import Mathlib.Data.Complex.Basic

/-!
# The compact conjugation

A complex Lie algebra with Chevalley generators `h i`, `e i`, `f i` has a conjugate-linear
involution that respects brackets and takes `e i` to `-f i`: it is the homomorphism to the
conjugate Lie algebra given on the generators.

## Main results

* `LieAlgebra.Basis.exists_cartanDatum`: the matrix of the generators is that of a Cartan datum of
  finite type.
* `LieAlgebra.Basis.exists_compactConjugation`: the conjugation.
-/

namespace LieAlgebra.Basis

open QuantumGroup

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H)

/-- The off-diagonal entries of the matrix of Chevalley generators are not positive: `f j` is
primitive of weight `-A j i` for the `i`-th `sl₂`-triple. -/
theorem A_nonpos {i j : ι} (hij : i ≠ j) : b.A j i ≤ 0 := by
  have P : (b.sl2 i).HasPrimitiveVectorWith (b.f j) ((-b.A j i : ℤ) : ℂ) :=
    { ne_zero := (b.sl2 j).f_ne_zero
      lie_h := by rw [b.lie_h_f j i, Int.cast_smul_eq_zsmul]
      lie_e := b.lie_e_f_ne i j hij }
  obtain ⟨n, hn⟩ := P.exists_nat
  have h1 : -b.A j i = (n : ℤ) := Int.cast_injective (by rw [hn, Int.cast_natCast])
  omega

/-- The matrix of Chevalley generators is that of a Cartan datum of finite type. -/
theorem exists_cartanDatum :
    ∃ C : CartanDatum ι, (∀ i j, b.A i j = C.cartan j i) ∧ C.IsFiniteType := by
  obtain ⟨d, hd, hsymm⟩ := b.exists_symmetrizer
  let C : CartanDatum ι :=
    { cartan := Matrix.of fun i j => b.A j i
      d := d
      cartan_diag := fun i => b.A_diag_eq_two_of_field i
      cartan_nonpos := fun i j hij => b.A_nonpos hij
      d_pos := hd
      symm := hsymm }
  exact ⟨C, fun i j => rfl, b.isFiniteType_of_field C fun i j => rfl⟩

/-- The conjugate of a complex Lie algebra: the same Lie ring, with the conjugate action of the
scalars. -/
def Conjugate (L : Type*) : Type _ := L

instance : LieRing (Conjugate L) := inferInstanceAs (LieRing L)

instance : Module ℂ (Conjugate L) := Module.compHom L (starRingEnd ℂ)

instance : LieAlgebra ℂ (Conjugate L) :=
  { (inferInstance : Module ℂ (Conjugate L)) with
    lie_smul := fun t x y => (show ∀ (c : ℂ) (u v : L), ⁅u, c • v⁆ = c • ⁅u, v⁆ from fun c u v => _root_.lie_smul c u v) (starRingEnd ℂ t) x y }

/-- The identity, as a conjugate-linear equivalence with the conjugate Lie algebra. -/
def toConjugate : L ≃ₛₗ[starRingEnd ℂ] Conjugate L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' t x := show t • x = starRingEnd ℂ (starRingEnd ℂ t) • x by
    rw [starRingEnd_self_apply]

instance : FiniteDimensional ℂ (Conjugate L) :=
  Module.Finite.of_surjective (σ := starRingEnd ℂ) toConjugate.toLinearMap
    toConjugate.surjective

/-- **The compact conjugation.**  A conjugate-linear involution that respects brackets and takes
`h i`, `e i`, `f i` to `-h i`, `-f i`, `-e i`. -/
theorem exists_compactConjugation :
    ∃ τ : L →ₛₗ[starRingEnd ℂ] L, (∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ i, τ (b.h i) = -b.h i) ∧ (∀ i, τ (b.e i) = -b.f i) ∧ ∀ i, τ (b.f i) = -b.e i := by
  classical
  obtain ⟨C, hb, hC⟩ := b.exists_cartanDatum
  have hh : ∀ i, ⁅toConjugate (-b.f i), toConjugate (-b.e i)⁆ = toConjugate (-b.h i) := fun i => by
    show ⁅-b.f i, -b.e i⁆ = -b.h i
    rw [lie_neg, neg_lie, neg_neg, ← lie_skew, (b.sl2 i).lie_e_f]
  obtain ⟨φ, he, hf⟩ := LieAlgebra.Basis.exists_lieHom_of_relations (L' := Conjugate L) b
    (e' := fun i => toConjugate (-b.f i)) (f' := fun i => toConjugate (-b.e i)) C hb hC
    (fun i j => by
      rw [hh, hh]
      show ⁅-b.h i, -b.h j⁆ = 0
      rw [lie_neg, neg_lie, b.lie_h_h, neg_zero, neg_zero])
    (fun i j => by
      rw [hh]
      show ⁅-b.h j, -b.f i⁆ = b.A i j • -b.f i
      rw [lie_neg, neg_lie, b.lie_h_f, neg_neg, neg_smul, smul_neg])
    (fun i j => by
      rw [hh]
      show ⁅-b.h j, -b.e i⁆ = -b.A i j • -b.e i
      rw [lie_neg, neg_lie, b.lie_h_e, neg_neg, neg_smul, smul_neg, neg_neg])
    fun i j hij => by
      show ⁅-b.f i, -b.e j⁆ = 0
      rw [lie_neg, neg_lie, neg_neg, ← lie_skew, b.lie_e_f_ne j i (Ne.symm hij), neg_zero]
  let τ : L →ₛₗ[starRingEnd ℂ] L :=
    { toFun := fun x => toConjugate.symm (φ x)
      map_add' := fun x y => by simp
      map_smul' := fun t x => by
        rw [map_smul]
        rfl }
  have hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆ := fun x y => LieHom.map_lie φ x y
  have hte : ∀ i, τ (b.e i) = -b.f i := he
  have htf : ∀ i, τ (b.f i) = -b.e i := hf
  refine ⟨τ, hlie, fun x => ?_, fun i => ?_, hte, htf⟩
  · let φ₂ : L →ₗ⁅ℂ⁆ L :=
      { toFun := fun x => τ (τ x)
        map_add' := fun x y => by simp
        map_smul' := fun t x => by simp [LinearMap.map_smulₛₗ]
        map_lie' := fun {x y} => by rw [hlie, hlie] }
    have h2 : φ₂ = LieHom.id := b.lieHom_ext
      (fun i => show τ (τ (b.e i)) = b.e i by rw [hte, map_neg, htf, neg_neg])
      fun i => show τ (τ (b.f i)) = b.f i by rw [htf, map_neg, hte, neg_neg]
    exact LieHom.congr_fun h2 x
  · rw [← (b.sl2 i).lie_e_f, hlie, hte, htf, lie_neg, neg_lie, neg_neg, ← lie_skew]

end LieAlgebra.Basis
