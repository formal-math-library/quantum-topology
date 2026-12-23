/-
Tensor products of irreducible modules of Lie algebras in characteristic zero.
-/
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Chevalley's theorem for Lie algebras

Over an algebraically closed field of characteristic zero the tensor product of two
finite-dimensional irreducible modules of a Lie algebra is completely reducible: the solvable
radical of the image of the Lie algebra acts on each factor by scalars, so it is the centre,
acts on the tensor product by scalars, and Weyl's theorem applies to the derived algebra.

## Main results

* `LieModule.exists_lie_eq_smul_of_mem_radical`: the radical acts by scalars on an irreducible
  module.
* `LieModule.exists_isCompl_lieSubmodule_tensor`: complete reducibility of the tensor product.
-/

open scoped TensorProduct

namespace LieModule

open LieAlgebra

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section

variable {g : Type*} [LieRing g] [LieAlgebra k g] [Module.Finite k g]
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] [LieRingModule g V]
  [LieModule k g V] [LieModule.IsIrreducible k g V]

/-- The solvable radical of a Lie algebra acts by scalars on an irreducible finite-dimensional
module. -/
theorem exists_lie_eq_smul_of_mem_radical :
    ∃ χ : (radical k g) → k, ∀ (x : radical k g) (v : V), ⁅(x : g), v⁆ = χ x • v := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible k g V
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable (k := k) (L := radical k g) (V := V)
  let S : LieSubmodule k g V := weightSpaceOfIsLieTower k V (χ : radical k g → k)
  have : Nontrivial S := hχ
  refine ⟨χ, fun x v => ?_⟩
  have htop : S = ⊤ := LieSubmodule.eq_top_of_isIrreducible k g V S
  have hv : v ∈ S := htop ▸ LieSubmodule.mem_top v
  exact (mem_weightSpace _ _).1 hv x

end

variable {L : Type*} [LieRing L] [LieAlgebra k L]
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] [LieRingModule L V]
  [LieModule k L V] [LieModule.IsIrreducible k L V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W] [LieRingModule L W]
  [LieModule k L W] [LieModule.IsIrreducible k L W]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Chevalley's theorem**: every submodule of the tensor product of two irreducible
finite-dimensional modules of a Lie algebra over an algebraically closed field of characteristic
zero has a complement. -/
theorem exists_isCompl_lieSubmodule_tensor (N : LieSubmodule k L (V ⊗[k] W)) :
    ∃ N' : LieSubmodule k L (V ⊗[k] W), IsCompl N N' := by
  -- the image of `L` in the endomorphisms of the two factors
  let Φ : L →ₗ⁅k⁆ Module.End k V × Module.End k W := (toEnd k L V).prod (toEnd k L W)
  let g := Φ.range
  have : Module.Finite k g :=
    inferInstanceAs (Module.Finite k (g : Submodule k (Module.End k V × Module.End k W)))
  let π₁ : g →ₗ⁅k⁆ Module.End k V := (LieHom.fst k _ _).comp g.incl
  let π₂ : g →ₗ⁅k⁆ Module.End k W := (LieHom.snd k _ _).comp g.incl
  let _ : LieRingModule g V := LieRingModule.compLieHom V π₁
  let _ : LieModule k g V := LieModule.compLieHom V π₁
  let _ : LieRingModule g W := LieRingModule.compLieHom W π₂
  let _ : LieModule k g W := LieModule.compLieHom W π₂
  -- lifts to `L` do not change the action
  have hV : ∀ (x : L) (v : V), ⁅Φ.rangeRestrict x, v⁆ = ⁅x, v⁆ := fun _ _ => rfl
  have hW : ∀ (x : L) (w : W), ⁅Φ.rangeRestrict x, w⁆ = ⁅x, w⁆ := fun _ _ => rfl
  have hVW : ∀ (x : L) (t : V ⊗[k] W), ⁅Φ.rangeRestrict x, t⁆ = ⁅x, t⁆ := by
    intro x t
    induction t with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right, hV, hW]
    | add a b ha hb => rw [lie_add, lie_add, ha, hb]
  have : LieModule.IsIrreducible k g V := by
    have := LieModule.nontrivial_of_isIrreducible k L V
    refine .mk fun M hM => ?_
    let M' : LieSubmodule k L V :=
      { (M : Submodule k V) with lie_mem := fun {x v} hv => hV x v ▸ M.lie_mem hv }
    have : Nontrivial M' := (LieSubmodule.nontrivial_iff_ne_bot k g (N := M)).2 hM
    exact LieSubmodule.toSubmodule_injective (congrArg LieSubmodule.toSubmodule
      (LieSubmodule.eq_top_of_isIrreducible k L V M') :)
  have : LieModule.IsIrreducible k g W := by
    have := LieModule.nontrivial_of_isIrreducible k L W
    refine .mk fun M hM => ?_
    let M' : LieSubmodule k L W :=
      { (M : Submodule k W) with lie_mem := fun {x v} hv => hW x v ▸ M.lie_mem hv }
    have : Nontrivial M' := (LieSubmodule.nontrivial_iff_ne_bot k g (N := M)).2 hM
    exact LieSubmodule.toSubmodule_injective (congrArg LieSubmodule.toSubmodule
      (LieSubmodule.eq_top_of_isIrreducible k L W M') :)
  obtain ⟨χ, hχ⟩ := exists_lie_eq_smul_of_mem_radical (k := k) (g := g) (V := V)
  obtain ⟨ψ, hψ⟩ := exists_lie_eq_smul_of_mem_radical (k := k) (g := g) (V := W)
  -- so the radical is the centre
  have hrad : radical k g = center k g := by
    refine le_antisymm (fun x hx => (LieModule.mem_maxTrivSubmodule k g g x).2 fun y => ?_) ?_
    · apply Subtype.ext
      apply Prod.ext
      · refine LinearMap.ext fun v => ?_
        have h₁ : ∀ u : V, π₁ x u = χ ⟨x, hx⟩ • u := hχ ⟨x, hx⟩
        change π₁ y (π₁ x v) - π₁ x (π₁ y v) = 0
        rw [h₁, h₁, map_smul, sub_self]
      · refine LinearMap.ext fun w => ?_
        have h₂ : ∀ u : W, π₂ x u = ψ ⟨x, hx⟩ • u := hψ ⟨x, hx⟩
        change π₂ y (π₂ x w) - π₂ x (π₂ y w) = 0
        rw [h₂, h₂, map_smul, sub_self]
    · exact center_le_radical k g
  have hsc : ∀ z ∈ center k g, ∃ c : k, ∀ t : V ⊗[k] W, ⁅z, t⁆ = c • t := by
    intro z hz
    rw [← hrad] at hz
    refine ⟨χ ⟨z, hz⟩ + ψ ⟨z, hz⟩, fun t => ?_⟩
    induction t with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.LieModule.lie_tmul_right, hχ ⟨z, hz⟩, hψ ⟨z, hz⟩, add_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    | add a b ha hb => rw [lie_add, ha, hb, smul_add]
  let s := derivedSeries k g 1
  have : HasTrivialRadical k s := hasTrivialRadical_derivedSeries_of_radical_eq_center hrad
  have : Module.Finite k s := inferInstanceAs (Module.Finite k (s : Submodule k g))
  let Ns : LieSubmodule k s (V ⊗[k] W) :=
    { (N : Submodule k (V ⊗[k] W)) with
      lie_mem := fun {x t} ht => by
        obtain ⟨l, hl⟩ := Φ.surjective_rangeRestrict (x : g)
        change ⁅(x : g), t⁆ ∈ N
        rw [← hl, hVW]
        exact N.lie_mem ht }
  obtain ⟨Ns', hNs'⟩ := IsKilling.exists_isCompl_lieSubmodule k s Ns
  have hstable : ∀ (x : L) (t : V ⊗[k] W), t ∈ Ns' → ⁅x, t⁆ ∈ Ns' := by
    intro x t ht
    have htop : Φ.rangeRestrict x ∈ center k g ⊔ s :=
      (isCompl_center_derivedSeries_of_radical_eq_center hrad).sup_eq_top ▸ LieSubmodule.mem_top _
    obtain ⟨z, hz, y, hy, hxy⟩ := (LieSubmodule.mem_sup _ _ _).1 htop
    obtain ⟨c, hc⟩ := hsc z hz
    rw [← hVW, ← hxy, add_lie, hc]
    exact add_mem (Ns'.smul_mem c ht) (Ns'.lie_mem (x := (⟨y, hy⟩ : s)) ht)
  refine ⟨{ (Ns' : Submodule k (V ⊗[k] W)) with lie_mem := fun {x t} ht => hstable x t ht }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hNs' ⊢
  exact hNs'

end LieModule
