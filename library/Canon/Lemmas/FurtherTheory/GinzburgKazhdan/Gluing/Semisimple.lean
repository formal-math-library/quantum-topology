/-
Representations of a semisimple group and their lattices as sums of simple ones.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Stage

/-!
# Simple summands

A finite-dimensional representation of a connected semisimple group is a finite direct sum of simple
ones.  Maps of representations give maps of their lattices over the centraliser algebra, so the
lattice of a representation is the direct sum of the lattices of its simple summands.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.Lattice.map`: the map of lattices of a map of representations.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_simple_summands`: the summands of a representation.
* `FurtherTheory.GinzburgKazhdan.Lattice.exists_simple_summands`: the summands of a lattice.
-/

noncomputable section

open CategoryTheory HopfAlgebra TensorProduct

universe u

namespace FurtherTheory.GinzburgKazhdan

/-- **Complete reducibility.** A representation of a connected semisimple group is a finite direct
sum of simple ones. -/
theorem exists_simple_summands {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.HasTrivialRadical k (PointDerivation k H)] (V : FDComod k H) :
    ∃ (n : ℕ) (Z : Fin n → FDComod k H) (i : ∀ l, Z l ⟶ V) (p : ∀ l, V ⟶ Z l),
      (∀ l, Simple (Z l)) ∧ (∀ l, i l ≫ p l = 𝟙 (Z l)) ∧ ∑ l, p l ≫ i l = 𝟙 V := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨n, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := hH.isSemisimple_comod.isSemisimpleObject V
  refine ⟨n, Z, fun l ↦ b.ι l ≫ e.inv, fun l ↦ e.hom ≫ b.π l, hZ, fun l ↦ by simp, ?_⟩
  have h : ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [h, Limits.IsBilimit.total hb, Category.id_comp, e.hom_inv_id]

namespace Lattice

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)}
  (hS : HasAbelianCentralisers S) {V W : FDComod ℂ G.functions}

/-- The linear extension of a map of representations acts pointwise. -/
theorem value_lift_const (f : V ⟶ W) (s : S) (z : Lattice hS V) :
    value hS W s (lift hS (const hS W ∘ₗ FDComod.Hom.toLinearMap f) z) =
      FDComod.Hom.toLinearMap f (value hS V s z) := by
  induction z using induction with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | smul_const r v =>
    rw [map_smul, lift_const, value_smul, value_smul, LinearMap.comp_apply, value_const,
      value_const, map_smul]

/-- The map of lattices of a map of representations. -/
def map (f : V ⟶ W) : Lattice hS V →ₗ[CentraliserAlgebra S] Lattice hS W where
  toFun := lift hS (const hS W ∘ₗ FDComod.Hom.toLinearMap f)
  map_add' := map_add _
  map_smul' x z := by
    rw [RingHom.id_apply]
    induction x using SymmetricAlgebra.induction generalizing z with
    | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
    | add x y hx hy => rw [add_smul, add_smul, map_add, hx, hy]
    | mul x y hx hy => rw [mul_smul, mul_smul, hx, hy]
    | ι x =>
      refine ext_value fun s ↦ ?_
      rw [value_lift_const, value_ι_smul, value_ι_smul, value_lift_const]
      exact FDComod.lieAction_comm_of_mem_homSubmodule V W f.2 _ _

variable {hS} in
/-- The map of lattices acts pointwise. -/
@[simp]
theorem value_map (f : V ⟶ W) (s : S) (z : Lattice hS V) :
    value hS W s (map hS f z) = FDComod.Hom.toLinearMap f (value hS V s z) :=
  value_lift_const hS f s z

variable [ConnectedSpace (PrimeSpectrum G.functions)] [LieAlgebra.IsSemisimple ℂ G.LieAlg]

/-- The lattice of a representation is the direct sum of lattices of simple representations. -/
theorem exists_simple_summands (V : FDComod ℂ G.functions) :
    ∃ (n : ℕ) (Z : Fin n → FDComod ℂ G.functions)
      (i : ∀ l, Lattice hS (Z l) →ₗ[CentraliserAlgebra S] Lattice hS V)
      (p : ∀ l, Lattice hS V →ₗ[CentraliserAlgebra S] Lattice hS (Z l)),
      (∀ l, Simple (Z l)) ∧ (∀ l, p l ∘ₗ i l = LinearMap.id) ∧
        ∑ l, i l ∘ₗ p l = LinearMap.id := by
  obtain ⟨n, Z, i, p, hZ, hip, hpi⟩ := GinzburgKazhdan.exists_simple_summands V
  refine ⟨n, Z, fun l ↦ map hS (i l), fun l ↦ map hS (p l), hZ, fun l ↦ ?_, ?_⟩
  · refine LinearMap.ext fun z ↦ ext_value fun s ↦ ?_
    rw [LinearMap.comp_apply, value_map, value_map, ← LinearMap.comp_apply,
      ← FDComod.toLinearMap_comp, hip]
    rfl
  · refine LinearMap.ext fun z ↦ ext_value fun s ↦ ?_
    have h := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hpi) (value hS V s z)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply, FDComod.toLinearMap_id] at h
    rw [LinearMap.sum_apply, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h
    rw [LinearMap.comp_apply, value_map, value_map, FDComod.toLinearMap_comp, LinearMap.comp_apply]

end Lattice

end FurtherTheory.GinzburgKazhdan
