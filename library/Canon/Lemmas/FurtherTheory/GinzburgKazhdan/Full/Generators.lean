/-
Equivariant families of maps to a simple representation, independent at the principal nilpotent.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Cartan.Roots
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Transpose
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Main

/-!
# Equivariant families of maps to a simple representation

Let `ψ` be an extremal linear form on a simple representation `M` of a connected semisimple group.
For independent linear forms of the weight of `ψ` on a representation `V` there are as many
equivariant families of maps `A` from `V` to `M`, with parameters in the Lie algebra, whose
composites with `ψ` at the principal nilpotent element are independent.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.exists_equivariant_linearIndependent`: the
  families.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LieAlgebra LieModule Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- **Generators.** There are as many equivariant families of maps from `V` to a simple
representation `M` with an extremal form `ψ` as independent forms of the weight of `ψ` on `V`, and
their composites with `ψ` at the principal nilpotent element are independent. -/
theorem IsPrincipalFrame.exists_equivariant_linearIndependent {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [IsKilling k (PointDerivation k H)] {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
    [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R}
    {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)} {e : PointDerivation k H}
    (hF : IsPrincipalFrame F b y e) {V M : FDComod k H} [Simple M] {ψ : Dual k M} (hψ0 : ψ ≠ 0)
    (hψ : ∀ u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1), ∀ v,
      ψ (M.lieAction u v) = 0) {m : Dual k (PointDerivation k (AddMonoidAlgebra k X))}
    (hm : ∀ z v, ψ (M.lieAction (PointDerivation.map φ z) v) = m z * ψ v) {r : ℕ}
    {a : Fin r → Dual k V} (ha : LinearIndependent k a)
    (ham : ∀ j z v, a j (V.lieAction (PointDerivation.map φ z) v) = m z * a j v) :
    ∃ (n : Fin r → ℕ)
      (A : ∀ j, MultilinearMap k (fun _ : Fin (n j) ↦ PointDerivation k H) (V →ₗ[k] M)),
      (∀ j, IsEquivariantFamily (A j)) ∧ LinearIndependent k fun j ↦ ψ ∘ₗ A j fun _ ↦ e := by
  have := isCartanSubalgebra_torusSubalgebra F
  have : IsIrreducible k (PointDerivation k H) M := isIrreducible_of_simple M
  have : IsIrreducible k (PointDerivation k H) (Dual k M) := isIrreducible_dual
  obtain ⟨c, hc, hec⟩ := hF.exists_rootSpace_eq_sum
  -- the weight of the linear form
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ψ v₀ = 1 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hψ0
    exact ⟨(ψ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  let κ : Dual k (torusSubalgebra φ) :=
    -(ψ ∘ₗ (M.lieAction.toLinearMap ∘ₗ (torusSubalgebra φ).toSubmodule.subtype).flip v₀)
  have hκ (z) : κ (torusElement φ z) = -m z := by
    change -ψ (M.lieAction (PointDerivation.map φ z) v₀) = -m z
    rw [hm, hv₀, mul_one]
  obtain ⟨n, Φ, hΦ, hli⟩ := GinzburgKazhdan.Generation.exists_equivariant_linearIndependent
    (b := liftBase F b) (v := ψ) (κ := κ) hψ0
    (fun α hα x hx ↦ LinearMap.ext fun v ↦ by
      change -ψ (M.lieAction x v) = 0
      rw [hψ x (hF.mem_lowerPart_of_mem_rootSpace hα hx), neg_zero])
    (fun h ↦ LinearMap.ext fun v ↦ by
      obtain ⟨z, rfl⟩ := exists_torusElement_eq h
      change -ψ (M.lieAction (PointDerivation.map φ z) v) = κ (torusElement φ z) * ψ v
      rw [hκ, hm, neg_mul]) ha
    (fun j h ↦ LinearMap.ext fun v ↦ by
      obtain ⟨z, rfl⟩ := exists_torusElement_eq h
      change -a j (V.lieAction (PointDerivation.map φ z) v) = κ (torusElement φ z) * a j v
      rw [hκ, ham, neg_mul]) hc hec
  refine ⟨n, fun j ↦ untranspose.compMultilinearMap (Φ j),
    fun j ↦ isEquivariantFamily_untranspose (hΦ j), ?_⟩
  rwa [show (fun j ↦ ψ ∘ₗ untranspose.compMultilinearMap (Φ j) fun _ ↦ e) =
    fun j ↦ Φ j (fun _ ↦ e) ψ from funext fun j ↦ LinearMap.ext fun v ↦ apply_untranspose _ ψ v]

end FurtherTheory.KostantSection
