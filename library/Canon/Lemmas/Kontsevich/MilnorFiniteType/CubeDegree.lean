/-
Degrees of functions on the vertices of a cube, and of their germs along a filter.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Degrees of functions on a cube

A function on the vertices of the cube `Fin k → Bool` has degree at most `d` when it is a
combination of functions each of which depends on at most `d` coordinates. Degrees add on
products, and the alternating sum of a function of degree less than `k` over the cube vanishes:
this is how an invariant is shown to be of finite type. A family of such functions indexed by
a parameter has degree at most `d` along a filter when it is eventually equal to one function of
degree at most `d`.

## Main definitions and results

* `CubeFunction.degreeLE`: the functions of degree at most `d`.
* `CubeFunction.evDegreeLE`: the families that are eventually one such function.
* `CubeFunction.sum_alternating_eq_zero`: the alternating sum vanishes below the dimension.
-/

open Filter

namespace CubeFunction

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The functions on the cube that are combinations of functions depending on at most `d`
coordinates. -/
def degreeLE (k : ℕ) (R : Type*) [CommRing R] (d : ℕ) : Submodule R ((Fin k → Bool) → R) :=
  Submodule.span R {f | ∃ S : Finset (Fin k), S.card ≤ d ∧ DependsOn f (S : Set (Fin k))}

/-- The degree filtration is monotone. -/
theorem degreeLE_mono {d e : ℕ} (h : d ≤ e) : degreeLE k R d ≤ degreeLE k R e :=
  Submodule.span_mono fun _ ⟨S, hS, hf⟩ => ⟨S, hS.trans h, hf⟩

/-- A constant function has degree at most every number. -/
theorem const_mem_degreeLE (c : R) (d : ℕ) : (fun _ => c) ∈ degreeLE k R d :=
  Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩

/-- A function of one coordinate has degree at most one. -/
theorem coord_mem_degreeLE (j : Fin k) (g : Bool → R) : (fun ε => g (ε j)) ∈ degreeLE k R 1 :=
  Submodule.subset_span ⟨{j}, by simp, fun x y h => congrArg g (h j (by simp))⟩

/-- Degrees add on products. -/
theorem mul_mem_degreeLE {d e : ℕ} {f g : (Fin k → Bool) → R} (hf : f ∈ degreeLE k R d)
    (hg : g ∈ degreeLE k R e) : f * g ∈ degreeLE k R (d + e) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨S, hS, hxS⟩ := hx
      obtain ⟨S', hS', hyS⟩ := hy
      refine Submodule.subset_span ⟨S ∪ S', (Finset.card_union_le S S').trans (by omega),
        fun a b h => ?_⟩
      simp only [Pi.mul_apply]
      rw [hxS fun i hi => h i (by simp [Finset.mem_coe.1 hi]),
        hyS fun i hi => h i (by simp [Finset.mem_coe.1 hi])]
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- The alternating sum over the cube, with the parity of the number of `false` coordinates, of
a function of degree less than the dimension vanishes. -/
theorem sum_alternating_eq_zero {d : ℕ} (hd : d < k) {f : (Fin k → Bool) → R}
    (hf : f ∈ degreeLE k R d) :
    ∑ ε : Fin k → Bool, (-1 : R) ^ (Finset.univ.filter fun j => ε j = false).card * f ε = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (fun j _ => h j : (Finset.univ : Finset (Fin k)) ⊆ S)
      simp at this
      omega
    refine Finset.sum_involution (fun ε _ => Function.update ε j (!ε j)) (fun ε _ => ?_)
      (fun ε _ _ h => by simpa using congrFun h j) (fun _ _ => Finset.mem_univ _)
      (fun ε _ => by funext i; by_cases hi : i = j <;> simp [hi])
    have hx' : x (Function.update ε j (!ε j)) = x ε := hxS fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hi) hj) _ _
    have hfilter : ∀ η : Fin k → Bool, (Finset.univ.filter fun i => η i = false).card =
        ((Finset.univ.erase j).filter fun i => η i = false).card +
          if η j = false then 1 else 0 := fun η => by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j), Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have herase : ((Finset.univ.erase j).filter fun i => Function.update ε j (!ε j) i = false) =
        ((Finset.univ.erase j).filter fun i => ε i = false) :=
      Finset.filter_congr fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hx', hfilter, hfilter (Function.update ε j (!ε j)), herase, Function.update_self]
    cases ε j <;> simp [pow_succ]
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, hz, add_zero]
  | smul c y _ hy =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [← Finset.mul_sum, hy, mul_zero]

variable {Z : Type*} {l : Filter Z}

/-- The families of functions on the cube that are, eventually along `l`, one function of degree
at most `d`. -/
def evDegreeLE (l : Filter Z) (k : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (Z → (Fin k → Bool) → R) where
  carrier := {F | ∃ f ∈ degreeLE k R d, ∀ᶠ z in l, F z = f}
  zero_mem' := ⟨0, zero_mem _, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro F G ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
    exact ⟨f + g, add_mem hf hg, by filter_upwards [hF, hG] with z h h'; simp [h, h']⟩
  smul_mem' := by
    rintro c F ⟨f, hf, hF⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, by filter_upwards [hF] with z h; simp [h]⟩

/-- The filtration of the families is monotone. -/
theorem evDegreeLE_mono {d e : ℕ} (h : d ≤ e) : evDegreeLE l k R d ≤ evDegreeLE l k R e :=
  fun _ ⟨f, hf, hF⟩ => ⟨f, degreeLE_mono h hf, hF⟩

/-- A constant family of functions of degree at most `d` has degree at most `d`. -/
theorem evDegreeLE_of_mem {d : ℕ} {f : (Fin k → Bool) → R} (hf : f ∈ degreeLE k R d) :
    (fun _ : Z => f) ∈ evDegreeLE l k R d :=
  ⟨f, hf, Eventually.of_forall fun _ => rfl⟩

/-- A family of degree at most `d` may be changed off an eventual set. -/
theorem evDegreeLE_congr {d : ℕ} {F G : Z → (Fin k → Bool) → R} (h : ∀ᶠ z in l, F z = G z)
    (hF : F ∈ evDegreeLE l k R d) : G ∈ evDegreeLE l k R d := by
  obtain ⟨f, hf, hF⟩ := hF
  exact ⟨f, hf, by filter_upwards [h, hF] with z h h'; rw [← h, h']⟩

/-- Degrees add on products of families. -/
theorem mul_mem_evDegreeLE {d e : ℕ} {F G : Z → (Fin k → Bool) → R}
    (hF : F ∈ evDegreeLE l k R d) (hG : G ∈ evDegreeLE l k R e) :
    F * G ∈ evDegreeLE l k R (d + e) := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨g, hg, hG⟩ := hG
  exact ⟨f * g, mul_mem_degreeLE hf hg, by filter_upwards [hF, hG] with z h h'; simp [h, h']⟩

/-- A family that is chosen by one coordinate between two families of degree at most `d` has
degree at most `d + 1`. -/
theorem ite_mem_evDegreeLE {d : ℕ} (j : Fin k) {F G : Z → (Fin k → Bool) → R}
    (hF : F ∈ evDegreeLE l k R d) (hG : G ∈ evDegreeLE l k R d) :
    (fun z ε => if ε j then F z ε else G z ε) ∈ evDegreeLE l k R (d + 1) := by
  have h : ∀ g : Bool → R, (fun (_ : Z) (ε : Fin k → Bool) => g (ε j)) ∈ evDegreeLE l k R 1 :=
    fun g => evDegreeLE_of_mem (coord_mem_degreeLE j g)
  have h1 := add_mem (mul_mem_evDegreeLE hF (h fun b => if b then 1 else 0))
    (mul_mem_evDegreeLE hG (h fun b => if b then 0 else 1))
  refine evDegreeLE_congr (Eventually.of_forall fun z => ?_) h1
  funext ε
  cases hε : ε j <;> simp [hε]

end CubeFunction
