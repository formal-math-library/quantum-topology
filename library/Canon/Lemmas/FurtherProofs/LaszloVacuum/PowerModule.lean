/-
Finite powers of a module of affine `sl_N`.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.LoopWords
import Canon.Lemmas.ConformalBlock.Sugawara.Loops

/-!
# Powers of a level module

The families of vectors of a module of level `ℓ`, with the action on each member, form a module of
level `ℓ`.  A family of linear forms on the module is one linear form on the power.

## Main definitions

* `LaszloVacuum.powerModule`: the power.
* `LaszloVacuum.jointForm`: the sum of the linear forms of a family.
-/

noncomputable section

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {N : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ι : Type*)

/-- The families of vectors of a level module, with the action on each member. -/
def powerModule (ρ : LevelModule hκ hκs ℓ V) : LevelModule hκ hκs ℓ (ι → V) :=
  ⟨{ toFun := fun X => (ρ.toLieHom X).compLeft ι
     map_add' := fun X Y => LinearMap.ext fun w => funext fun i => by simp
     map_smul' := fun a X => LinearMap.ext fun w => funext fun i => by simp
     map_lie' := fun {X Y} => LinearMap.ext fun w => funext fun i => by
      simp [LieRing.of_associative_ring_bracket] },
    LinearMap.ext fun w => funext fun i => by
      change ρ.toLieHom (center hκ hκs) (w i) = _
      rw [ρ.map_center]
      rfl⟩

variable {ι} {ρ : LevelModule hκ hκs ℓ V}

@[simp]
theorem powerModule_apply (X : AffineLaurent κ hκ hκs) (w : ι → V) (i : ι) :
    (powerModule ι ρ).toLieHom X w i = ρ.toLieHom X (w i) :=
  rfl

theorem powerModule_pow_apply (X : AffineLaurent κ hκ hκs) (k : ℕ) (w : ι → V) (i : ι) :
    ((powerModule ι ρ).toLieHom X ^ k) w i = (ρ.toLieHom X ^ k) (w i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, powerModule_apply, ih]

section Finite

variable [Fintype ι]

/-- Finite powers of smooth modules are smooth. -/
theorem isSmoothModule_powerModule (hρ : IsSmoothModule ρ) :
    IsSmoothModule (powerModule ι ρ) := by
  intro w
  choose m hm using fun i => hρ (w i)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  exact ⟨M, fun c x hc => funext fun i =>
    hm i c x fun k hk => hc k (hk.trans_le (hM (Set.mem_range_self i)))⟩

/-- The root loops are locally nilpotent on finite powers if they are so on the module. -/
theorem exists_powerModule_pow_eq_zero {X : AffineLaurent κ hκ hκs}
    (h : ∀ v, ∃ k, (ρ.toLieHom X ^ k) v = 0) (w : ι → V) :
    ∃ k, ((powerModule ι ρ).toLieHom X ^ k) w = 0 := by
  choose m hm using fun i => h (w i)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  refine ⟨M, funext fun i => ?_⟩
  rw [powerModule_pow_apply]
  exact End.pow_map_zero_of_le (hM (Set.mem_range_self i)) (hm i)

variable (hnil : ∀ (i j : Fin N) (h : i ≠ j) (m : ℤ) (v : V),
  ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) v = 0)

/-- Words act on each member of a family. -/
theorem wordFlow_powerModule (a : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ)) (w : ι → V)
    (r : ι) : wordFlow (ρ := powerModule ι ρ)
      (fun i j h m => exists_powerModule_pow_eq_zero (hnil i j h m)) a w r =
        wordFlow hnil a (w r) := by
  induction a with
  | nil => rfl
  | cons f a ih =>
    rw [wordFlow, wordFlow, End.mul_apply, End.mul_apply, ← ih]
    set w' := wordFlow (ρ := powerModule ι ρ)
      (fun i j h m => exists_powerModule_pow_eq_zero (hnil i j h m)) a w
    obtain ⟨k, hk⟩ := exists_powerModule_pow_eq_zero (hnil f.1.1.1 f.1.1.2 f.1.2 f.2.1) w'
    rw [flow_apply _ _ hk, flow_apply _ _ ((powerModule_pow_apply _ k w' r).symm.trans
      (congrFun hk r)), Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, powerModule_pow_apply]

/-- The linear form on families that a family of linear forms gives. -/
def jointForm (φ : ι → Dual ℂ V) : Dual ℂ (ι → V) :=
  ∑ r, φ r ∘ₗ LinearMap.proj r

theorem jointForm_apply (φ : ι → Dual ℂ V) (w : ι → V) : jointForm φ w = ∑ r, φ r (w r) := by
  simp [jointForm]

theorem jointForm_wordFlow_single [DecidableEq ι] (φ : ι → Dual ℂ V)
    (a : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ)) (r : ι) (v : V) :
    jointForm φ (wordFlow (ρ := powerModule ι ρ)
      (fun i j h m => exists_powerModule_pow_eq_zero (hnil i j h m)) a (Pi.single r v)) =
        φ r (wordFlow hnil a v) := by
  rw [jointForm_apply, Finset.sum_eq_single r]
  · rw [wordFlow_powerModule hnil, Pi.single_eq_same]
  · intro s _ hs
    rw [wordFlow_powerModule hnil, Pi.single_eq_of_ne hs, map_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ r) h

end Finite

end LaszloVacuum

end
