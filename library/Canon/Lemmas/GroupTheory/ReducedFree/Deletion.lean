/-
Deleting and renaming the letters of a reduced free group.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Kernel
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Deleting and renaming the letters of a reduced free group

The reduced free group is functorial in the set of letters, and a family of elements of a group
each of which commutes with all its conjugates extends to it.  Two classes are equal exactly when
their Magnus coefficients at the words without repeated letters agree, and they agree modulo the
normal closure of the letter `x` exactly when this holds at the words without `x`; that normal
closure is the kernel of deleting `x`.

## Main results

* `ReducedFreeGroup.mk_eq_mk_iff`, `ReducedFreeGroup.mk_eq_mk_of_lowerCentralSeries`.
* `ReducedFreeGroup.inv_mul_mem_reducedNormal_iff`.
* `ReducedFreeGroup.lift`, `ReducedFreeGroup.map`, `ReducedFreeGroup.delete`,
  `ReducedFreeGroup.ker_delete`.
* `ReducedFreeGroup.equivInt`: one letter gives the integers.
-/

open scoped commutatorElement

namespace ReducedFreeGroup

open FreeGroup

variable {X Y G : Type*} [Group G]

/-- Every class has a representative. -/
theorem exists_mk_eq (a : ReducedFreeGroup X) : ∃ g, mk X g = a :=
  QuotientGroup.mk_surjective a

/-- The kernel of the projection. -/
theorem mk_eq_one_iff {g : FreeGroup X} :
    mk X g = 1 ↔ g ∈ Subgroup.normalClosure (reducedRelators X) :=
  QuotientGroup.eq_one_iff g

/-- Two classes are equal exactly when the coefficients at words without repeated letters
agree. -/
theorem mk_eq_mk_iff [Fintype X] {g h : FreeGroup X} :
    mk X g = mk X h ↔ ∀ v : List X, v.Nodup →
      magnusSubwordCoeff v g = magnusSubwordCoeff v h := by
  rw [← inv_mul_eq_one, ← _root_.map_inv, ← _root_.map_mul, mk_eq_one_iff,
    normalClosure_reducedRelators_eq, mem_nodupTrivial_iff]
  have key : ∀ v : List X, v ≠ [] → magnusSubwordCoeff v h =
      magnusSubwordCoeff v g + (∑ i ∈ Finset.Ico 1 v.length,
        magnusSubwordCoeff (v.take i) g * magnusSubwordCoeff (v.drop i) (g⁻¹ * h)) +
      magnusSubwordCoeff v (g⁻¹ * h) := by
    intro v hv
    obtain ⟨n, hn⟩ : ∃ n, v.length = n + 1 :=
      ⟨v.length - 1, (Nat.succ_pred (by simpa using hv)).symm⟩
    have e := magnusCoeff_mul v g (g⁻¹ * h)
    rw [mul_inv_cancel_left, hn, Finset.range_eq_Ico, Finset.sum_Ico_succ_top (Nat.zero_le _),
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), List.take_zero, List.drop_zero,
      magnusCoeff_nil, ← hn, List.take_length, List.drop_length, magnusCoeff_nil] at e
    rw [e, zero_add, Nat.succ_eq_add_one, ← hn]
    ring
  constructor
  · intro H v hv
    rcases eq_or_ne v [] with rfl | hv0
    · rw [magnusCoeff_nil, magnusCoeff_nil]
    · rw [key v hv0, H v hv hv0, Finset.sum_eq_zero, add_zero, add_zero]
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [H _ (hv.sublist (List.drop_sublist _ _)) (by simp; omega), mul_zero]
  · intro H v
    induction hl : v.length using Nat.strong_induction_on generalizing v with
    | _ l ih =>
      intro hv hv0
      have e := key v hv0
      rw [← H v hv, Finset.sum_eq_zero] at e
      · linarith
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [ih _ (by simp only [List.length_drop]; omega) _ rfl (hv.sublist (List.drop_sublist _ _))
          (by simp; omega), mul_zero]

/-- Words that agree modulo a deep term of the lower central series have the same class. -/
theorem mk_eq_mk_of_lowerCentralSeries [Fintype X] {n : ℕ} (hn : Fintype.card X ≤ n)
    {g h : FreeGroup X} (H : g⁻¹ * h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n) :
    mk X g = mk X h := by
  rw [← inv_mul_eq_one, ← _root_.map_inv, ← _root_.map_mul, mk_eq_one_iff]
  exact lowerCentralSeries_le_reducedRelators hn H

/-- Two classes agree modulo the normal closure of the letter `x` exactly when their coefficients
at the words without repeated letters that avoid `x` agree. -/
theorem inv_mul_mem_reducedNormal_iff [Fintype X] {x : X} {g h : FreeGroup X} :
    (mk X g)⁻¹ * mk X h ∈ reducedNormal x ↔
      ∀ v : List X, v.Nodup → x ∉ v → magnusSubwordCoeff v g = magnusSubwordCoeff v h := by
  classical
  rw [← _root_.map_inv, ← _root_.map_mul]
  constructor
  · rintro ⟨z, hz, e⟩ v hv hx
    have e' : mk X (g * z) = mk X h := by
      rw [_root_.map_mul]
      change mk X g * (z : ReducedFreeGroup X) = _
      rw [show (z : ReducedFreeGroup X) = mk X (g⁻¹ * h) from e, _root_.map_mul, _root_.map_inv,
        mul_inv_cancel_left]
    rw [← mk_eq_mk_iff.1 e' v hv]
    exact magnusSubwordCoeff_eq_of_inv_mul_mem (by simpa using hz) hx
  · intro H
    refine ⟨(killLetter x (g⁻¹ * h))⁻¹ * (g⁻¹ * h), killLetter_inv_mul_mem x _, ?_⟩
    change mk X _ = mk X _
    have : mk X (killLetter x g) = mk X (killLetter x h) := mk_eq_mk_iff.2 fun v hv => by
      by_cases hx : x ∈ v
      · have hmem : ∀ y : FreeGroup X, y ∈ Subgroup.closure (of '' Set.univ) := fun y => by
          simp [FreeGroup.closure_range_of]
        rw [magnusSubwordCoeff_eq_zero_of_mem_closure (killLetter_mem_closure (hmem g))
            (fun h => h.2 rfl) hx,
          magnusSubwordCoeff_eq_zero_of_mem_closure (killLetter_mem_closure (hmem h))
            (fun h => h.2 rfl) hx]
      · rw [magnusSubwordCoeff_eq_of_inv_mul_mem (killLetter_inv_mul_mem x g) hx,
          magnusSubwordCoeff_eq_of_inv_mul_mem (killLetter_inv_mul_mem x h) hx, H v hv hx]
    simp [_root_.map_mul, _root_.map_inv, this]

/-- A family in a group, each of whose members commutes with all its conjugates by products of
the family, extends to the reduced free group. -/
def lift (f : X → G) (hf : ∀ i g, Commute (f i)
    (FreeGroup.lift f g * f i * (FreeGroup.lift f g)⁻¹)) : ReducedFreeGroup X →* G :=
  QuotientGroup.lift _ (FreeGroup.lift f) <| Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨⟨i, g⟩, rfl⟩
    simpa [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      using hf i g

/-- The value of the extension on a class. -/
theorem lift_mk (f : X → G) (hf : ∀ i g, Commute (f i)
    (FreeGroup.lift f g * f i * (FreeGroup.lift f g)⁻¹)) (g : FreeGroup X) :
    lift f hf (mk X g) = FreeGroup.lift f g :=
  rfl

/-- Homomorphisms from a reduced free group are determined on the generators. -/
theorem hom_ext {φ ψ : ReducedFreeGroup X →* G}
    (h : ∀ i, φ (mk X (of i)) = ψ (mk X (of i))) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ h)

/-- A generator commutes with all its conjugates. -/
theorem commute_conj (i : X) (a : ReducedFreeGroup X) :
    Commute (mk X (of i)) (a * mk X (of i) * a⁻¹) :=
  reducedNormal_commute (mk_of_mem_reducedNormal i)
    ((reducedNormal_normal i).conj_mem _ (mk_of_mem_reducedNormal i) a)

/-- The homomorphism induced by a map of letters. -/
def map (f : X → Y) : ReducedFreeGroup X →* ReducedFreeGroup Y :=
  lift (fun i => mk Y (of (f i))) fun i _ => commute_conj (f i) _

/-- The induced homomorphism on a generator. -/
theorem map_mk_of (f : X → Y) (i : X) : map f (mk X (of i)) = mk Y (of (f i)) := by
  rw [map, lift_mk, lift_apply_of]

/-- Deleting a letter: the `k`-th generator goes to `1`, the others keep their order. -/
def delete {n : ℕ} (k : Fin (n + 1)) :
    ReducedFreeGroup (Fin (n + 1)) →* ReducedFreeGroup (Fin n) :=
  lift (Fin.insertNth (α := fun _ => ReducedFreeGroup (Fin n)) k 1 fun i => mk _ (of i))
    fun i g => by
      induction i using Fin.succAboveCases k with
      | x => simp
      | p j => simpa using commute_conj j _

/-- The deleted generator dies. -/
theorem delete_self {n : ℕ} (k : Fin (n + 1)) : delete k (mk _ (of k)) = 1 := by
  rw [delete, lift_mk, lift_apply_of, Fin.insertNth_apply_same]

/-- The other generators keep their order. -/
theorem delete_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    delete k (mk _ (of (k.succAbove j))) = mk _ (of j) := by
  rw [delete, lift_mk, lift_apply_of, Fin.insertNth_apply_succAbove]

/-- Adjoining the letter and deleting it again gives the identity. -/
theorem delete_map_succAbove {n : ℕ} (k : Fin (n + 1)) (a : ReducedFreeGroup (Fin n)) :
    delete k (map k.succAbove a) = a := by
  have : (delete k).comp (map k.succAbove) = MonoidHom.id _ := hom_ext fun j => by
    simp [map_mk_of, delete_succAbove]
  exact DFunLike.congr_fun this a

/-- The kernel of deleting a letter is its normal closure. -/
theorem ker_delete {n : ℕ} (k : Fin (n + 1)) : (delete k).ker = reducedNormal k := by
  refine le_antisymm (fun a ha => ?_) ?_
  · have : (QuotientGroup.mk' (reducedNormal k)).comp ((map k.succAbove).comp (delete k)) =
        QuotientGroup.mk' (reducedNormal k) := hom_ext fun i => by
      induction i using Fin.succAboveCases k with
      | x =>
        simp only [MonoidHom.comp_apply, delete_self, _root_.map_one]
        exact ((QuotientGroup.eq_one_iff _).2 (mk_of_mem_reducedNormal k)).symm
      | p j => simp [delete_succAbove, map_mk_of]
    have h1 := DFunLike.congr_fun this a
    simp only [MonoidHom.comp_apply, MonoidHom.mem_ker.1 ha, _root_.map_one] at h1
    exact (QuotientGroup.eq_one_iff _).1 h1.symm
  · rintro _ ⟨z, hz, rfl⟩
    have : Subgroup.normalClosure {of k} ≤ ((delete k).comp (mk _)).ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (delete_self k))
    exact this hz

/-- The reduced free group on one letter is infinite cyclic. -/
noncomputable def equivInt : ReducedFreeGroup (Fin 1) ≃* Multiplicative ℤ :=
  let φ : ReducedFreeGroup (Fin 1) →* Multiplicative ℤ :=
    lift (fun _ => Multiplicative.ofAdd 1) fun _ _ => mul_comm _ _
  let ψ : Multiplicative ℤ →* ReducedFreeGroup (Fin 1) :=
    zpowersHom _ (mk _ (of 0))
  have h0 : φ (mk _ (of 0)) = Multiplicative.ofAdd 1 := (lift_mk _ _ _).trans lift_apply_of
  MonoidHom.toMulEquiv φ ψ
    (hom_ext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [ψ, h0, zpowersHom_apply])
    (MonoidHom.ext_mint <| by simp [ψ, h0, zpowersHom_apply])

end ReducedFreeGroup
