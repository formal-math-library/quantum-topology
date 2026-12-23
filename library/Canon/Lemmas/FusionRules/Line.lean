import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The line of a proposition

For a field `k` and a proposition `p` the submodule `FusionRules.Line k p` of `k` is `k` if `p`
holds and zero otherwise. Families of such lines are the Hom spaces of the pointed fusion
categories: for a group `G` the space of morphisms from `x` to the tensor product of a list `l`
of elements is `Line k (x = l.prod)`. This file has the maps between such lines and their tensor
products that such a family needs.

## Main definitions

* `FusionRules.Line k p`, its vector `Line.unit k p` (which is `1` if `p` holds), the equivalences
  `Line.congr : Line k p ≃ₗ[k] Line k q` for `p ↔ q` and `Line.equivSelf : Line k p ≃ₗ[k] k`
  for true `p`.
* `FusionRules.Line.sumTensor`, `FusionRules.Line.sumTensor₃`: the equivalences
  `Line k r ≃ₗ[k] ⨁ i, Line k (p i) ⊗ Line k (q i)` and
  `Line k r ≃ₗ[k] ⨁ i, (Line k (p i) ⊗ Line k (q i)) ⊗ Line k (s i)` when exactly one index `i₀` has
  `q i₀` (and `s i₀`), and `r ↔ p i₀`.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

/-- The submodule of a field `k` that is `k` if `p` holds and zero otherwise. -/
def Line (k : Type*) [Field k] (p : Prop) : Submodule k k where
  carrier := {c | ¬p → c = 0}
  add_mem' := fun ha hb hp => by rw [ha hp, hb hp, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c a ha hp => by rw [ha hp, smul_zero]

namespace Line

variable {k : Type*} [Field k] {p q r : Prop}

/-- A scalar `c` lies in `Line k p` exactly when `c = 0` whenever `p` fails. -/
theorem mem_iff {c : k} : c ∈ Line k p ↔ (¬p → c = 0) := Iff.rfl

/-- The scalar that a vector of `Line k p` is. -/
abbrev val (p : Prop) (v : Line k p) : k := v

/-- If `p` fails, every vector of `Line k p` is the scalar `0`. -/
theorem coe_eq_zero (h : ¬p) (v : Line k p) : (v : k) = 0 := v.2 h

/-- If `p` fails, every vector of `Line k p` is zero. -/
theorem eq_zero (h : ¬p) (v : Line k p) : v = 0 := Subtype.ext (v.2 h)

/-- If `p` fails, `Line k p` has one element only. -/
theorem subsingleton (h : ¬p) : Subsingleton (Line k p) :=
  ⟨fun v w => by rw [eq_zero h v, eq_zero h w]⟩

open Classical in
/-- The vector `1` of `Line k p` if `p` holds, and `0` otherwise. -/
noncomputable def unit (k : Type*) [Field k] (p : Prop) : Line k p :=
  ⟨if p then 1 else 0, fun h => if_neg h⟩

open Classical in
/-- The vector `unit k p` is the scalar `1` if `p` holds, and `0` otherwise. -/
theorem coe_unit (p : Prop) : (unit k p : k) = if p then 1 else 0 := rfl

/-- If `p` holds, the vector `unit k p` is the scalar `1`. -/
theorem coe_unit_of (h : p) : (unit k p : k) = 1 := by rw [coe_unit, if_pos h]

/-- If `p` fails, the vector `unit k p` is zero. -/
theorem unit_of_not (h : ¬p) : unit k p = 0 := eq_zero h _

/-- Every vector of `Line k p` is a multiple of `unit k p`. -/
theorem eq_smul_unit (v : Line k p) : v = (v : k) • unit k p := by
  by_cases h : p
  · exact Subtype.ext (by simp [coe_unit_of h])
  · rw [eq_zero h v, unit_of_not h, smul_zero]

/-- If `p` holds, `val p` sends `unit k p` to `1`. -/
theorem val_unit_of (h : p) : val p (unit k p) = 1 := coe_unit_of h

/-- The map `val p` commutes with multiplication by a scalar. -/
theorem val_smul (c : k) (v : Line k p) : val p (c • v) = c * val p v := rfl

/-- Two multiples of a tensor of units agree if the scalars agree when the units are not zero. -/
theorem smul_tmul_unit_congr {a b : k} (h : p → q → a = b) :
    a • (unit k p ⊗ₜ[k] unit k q) = b • (unit k p ⊗ₜ[k] unit k q) := by
  by_cases hp : p
  · by_cases hq : q
    · rw [h hp hq]
    · rw [unit_of_not hq, TensorProduct.tmul_zero, smul_zero, smul_zero]
  · rw [unit_of_not hp, TensorProduct.zero_tmul, smul_zero, smul_zero]

/-- Two multiples of a tensor of three units agree if the scalars agree when the units are not
zero. -/
theorem smul_tmul_tmul_unit_congr {s : Prop} {a b : k} (h : p → q → s → a = b) :
    a • ((unit k p ⊗ₜ[k] unit k q) ⊗ₜ[k] unit k s) =
      b • ((unit k p ⊗ₜ[k] unit k q) ⊗ₜ[k] unit k s) := by
  by_cases hs : s
  · rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul' b,
      smul_tmul_unit_congr fun hp hq => h hp hq hs]
  · rw [unit_of_not hs, TensorProduct.tmul_zero, smul_zero, smul_zero]

/-- Two multiples of a tensor of three units agree if the scalars agree when the units are not
zero. -/
theorem smul_tmul_tmul_unit_congr' {s : Prop} {a b : k} (h : p → q → s → a = b) :
    a • (unit k p ⊗ₜ[k] (unit k q ⊗ₜ[k] unit k s)) =
      b • (unit k p ⊗ₜ[k] (unit k q ⊗ₜ[k] unit k s)) := by
  by_cases hp : p
  · rw [← TensorProduct.tmul_smul a, ← TensorProduct.tmul_smul b,
      smul_tmul_unit_congr fun hq hs => h hp hq hs]
  · rw [unit_of_not hp, TensorProduct.zero_tmul, smul_zero, smul_zero]

/-- The lines of two equivalent propositions are the same. -/
def congr (h : p ↔ q) : Line k p ≃ₗ[k] Line k q where
  toFun v := ⟨v, fun hq => v.2 fun hp => hq (h.1 hp)⟩
  invFun v := ⟨v, fun hp => v.2 fun hq => hp (h.2 hq)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification `congr h` of the lines of two equivalent propositions does not change the
scalar that a vector is. -/
@[simp]
theorem coe_congr (h : p ↔ q) (v : Line k p) : (congr h v : k) = v := rfl

/-- The identification `congr h` sends `unit k p` to `unit k q`. -/
theorem congr_unit (h : p ↔ q) : congr h (unit k p) = unit k q := by
  by_cases hp : p
  · exact Subtype.ext (by rw [coe_congr, coe_unit_of hp, coe_unit_of (h.1 hp)])
  · rw [unit_of_not hp, unit_of_not fun hq => hp (h.2 hq), map_zero]

/-- The line of a true proposition is `k`. -/
def equivSelf (h : p) : Line k p ≃ₗ[k] k where
  toFun v := v
  invFun c := ⟨c, fun hn => absurd h hn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a true proposition `p`, the inverse of `equivSelf h` sends `1` to `unit k p`. -/
theorem equivSelf_symm_one (h : p) : (equivSelf h).symm 1 = unit k p :=
  Subtype.ext (coe_unit_of h).symm

open Classical in
/-- The dimension of `Line k p` is `1` if `p` holds, and `0` otherwise. -/
theorem finrank_eq (p : Prop) : Module.finrank k (Line k p) = if p then 1 else 0 := by
  by_cases h : p
  · rw [if_pos h, (equivSelf (k := k) h).finrank_eq, Module.finrank_self]
  · have := subsingleton (k := k) h
    rw [if_neg h, Module.finrank_zero_of_subsingleton]

/-- The module `Line k p` is nontrivial exactly when `p` holds. -/
theorem nontrivial_iff : Nontrivial (Line k p) ↔ p := by
  refine ⟨fun h => by_contra fun hp => ?_, fun h => (equivSelf (k := k) h).toEquiv.nontrivial⟩
  exact not_subsingleton _ (subsingleton (k := k) hp)

/-- If `p` fails, the tensor product `Line k p ⊗[k] M` has one element only. -/
theorem tmul_subsingleton_left (h : ¬p) (M : Type*) [AddCommGroup M] [Module k M] :
    Subsingleton (Line k p ⊗[k] M) := by
  have := subsingleton (k := k) h
  infer_instance

/-- If `p` fails, the tensor product `M ⊗[k] Line k p` has one element only. -/
theorem tmul_subsingleton_right (h : ¬p) (M : Type*) [AddCommGroup M] [Module k M] :
    Subsingleton (M ⊗[k] Line k p) := by
  have := subsingleton (k := k) h
  infer_instance

/-- A direct sum all of whose summands but the one at `i₀` are zero is the summand at `i₀`. -/
def lofEquiv {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (i₀ : ι) (h : ∀ i, i ≠ i₀ → Subsingleton (M i)) :
    M i₀ ≃ₗ[k] ⨁ i, M i :=
  LinearEquiv.ofLinearMap (DirectSum.lof k ι M i₀) (DirectSum.component k ι M i₀)
    (LinearMap.ext fun t => DirectSum.ext_component k fun i => by
      by_cases hi : i = i₀
      · subst hi
        simp [DirectSum.component.lof_self]
      · have := h i hi
        exact Subsingleton.elim _ _)
    (LinearMap.ext fun v => by simp)

/-- The equivalence `lofEquiv M i₀ h` is the inclusion `DirectSum.lof` of the summand at `i₀`. -/
theorem lofEquiv_apply {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (i₀ : ι) (h : ∀ i, i ≠ i₀ → Subsingleton (M i)) (v : M i₀) :
    lofEquiv (k := k) M i₀ h v = DirectSum.lof k ι M i₀ v := rfl

variable {ι : Type*} [DecidableEq ι]

/-- The equivalence `Line k r ≃ₗ[k] ⨁ i, Line k (p i) ⊗ Line k (q i)` when `q` holds at the index
`i₀` only and `r` is equivalent to `p i₀`: a vector `v` goes to `v ⊗ 1` in the summand at
`i₀`. -/
noncomputable def sumTensor (r : Prop) (p q : ι → Prop) (i₀ : ι) (hq : ∀ i, q i ↔ i = i₀)
    (hr : r ↔ p i₀) : Line k r ≃ₗ[k] ⨁ i, Line k (p i) ⊗[k] Line k (q i) :=
  (congr hr ≪≫ₗ (TensorProduct.rid k (Line k (p i₀))).symm ≪≫ₗ
      LinearEquiv.lTensor (Line k (p i₀)) (equivSelf ((hq i₀).2 rfl)).symm) ≪≫ₗ
    lofEquiv (fun i => Line k (p i) ⊗[k] Line k (q i)) i₀
      fun i hi => tmul_subsingleton_right (fun h => hi ((hq i).1 h)) _

/-- At an index `i` where `q` holds, `sumTensor r p q i₀ hq hr` sends a vector `v` to `v ⊗ₜ unit k
(q i)` in the summand at `i`. -/
theorem sumTensor_apply {r : Prop} {p q : ι → Prop} {i₀ : ι} (hq : ∀ i, q i ↔ i = i₀)
    (hr : r ↔ p i₀) (i : ι) (hi : q i) (hri : r ↔ p i) (v : Line k r) :
    sumTensor r p q i₀ hq hr v =
      DirectSum.lof k ι (fun i => Line k (p i) ⊗[k] Line k (q i)) i
        (congr hri v ⊗ₜ unit k (q i)) := by
  obtain rfl := (hq i).1 hi
  simp [sumTensor, lofEquiv_apply, equivSelf_symm_one]

/-- The component at `i` of `sumTensor r p q i₀ hq hr v` is the scalar `v` times the tensor of the
unit vectors of `Line k (p i)` and `Line k (q i)`. -/
theorem component_sumTensor {r : Prop} {p q : ι → Prop} {i₀ : ι} (hq : ∀ i, q i ↔ i = i₀)
    (hr : r ↔ p i₀) (i : ι) (v : Line k r) :
    DirectSum.component k ι (fun i => Line k (p i) ⊗[k] Line k (q i)) i
        (sumTensor r p q i₀ hq hr v) =
      (v : k) • (unit k (p i) ⊗ₜ[k] unit k (q i)) := by
  rw [sumTensor_apply hq hr i₀ ((hq i₀).2 rfl) hr]
  by_cases hi : i = i₀
  · subst hi
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] unit k (q i)) (eq_smul_unit (congr hr v))
  · rw [DirectSum.component.of, dif_neg (Ne.symm hi),
      unit_of_not (p := q i) fun h => hi ((hq i).1 h), TensorProduct.tmul_zero, smul_zero]

/-- The equivalence `Line k r ≃ₗ[k] ⨁ i, (Line k (p i) ⊗ Line k (q i)) ⊗ Line k (s i)` when `q`
and `s` both hold at the index `i₀` only and `r` is equivalent to `p i₀`: a vector `v` goes to
`(v ⊗ 1) ⊗ 1` in the summand at `i₀`. -/
noncomputable def sumTensor₃ (r : Prop) (p q s : ι → Prop) (i₀ : ι)
    (hqs : ∀ i, q i ∧ s i ↔ i = i₀) (hr : r ↔ p i₀) :
    Line k r ≃ₗ[k] ⨁ i, (Line k (p i) ⊗[k] Line k (q i)) ⊗[k] Line k (s i) :=
  (congr hr ≪≫ₗ (TensorProduct.rid k (Line k (p i₀))).symm ≪≫ₗ
      LinearEquiv.lTensor (Line k (p i₀)) (equivSelf ((hqs i₀).2 rfl).1).symm ≪≫ₗ
      (TensorProduct.rid k (Line k (p i₀) ⊗[k] Line k (q i₀))).symm ≪≫ₗ
      LinearEquiv.lTensor (Line k (p i₀) ⊗[k] Line k (q i₀))
        (equivSelf ((hqs i₀).2 rfl).2).symm) ≪≫ₗ
    lofEquiv (fun i => (Line k (p i) ⊗[k] Line k (q i)) ⊗[k] Line k (s i)) i₀ fun i hi => by
      by_cases hq : q i
      · exact tmul_subsingleton_right (fun hs => hi ((hqs i).1 ⟨hq, hs⟩)) _
      · have := tmul_subsingleton_right (k := k) hq (Line k (p i))
        infer_instance

/-- The component at `i` of `sumTensor₃ r p q s i₀ hqs hr v` is the scalar `v` times the tensor of
the unit vectors of `Line k (p i)`, `Line k (q i)` and `Line k (s i)`. -/
theorem component_sumTensor₃ {r : Prop} {p q s : ι → Prop} {i₀ : ι}
    (hqs : ∀ i, q i ∧ s i ↔ i = i₀) (hr : r ↔ p i₀) (i : ι) (v : Line k r) :
    DirectSum.component k ι (fun i => (Line k (p i) ⊗[k] Line k (q i)) ⊗[k] Line k (s i)) i
        (sumTensor₃ r p q s i₀ hqs hr v) =
      (v : k) • ((unit k (p i) ⊗ₜ[k] unit k (q i)) ⊗ₜ[k] unit k (s i)) := by
  have h : sumTensor₃ r p q s i₀ hqs hr v =
      DirectSum.lof k ι (fun i => (Line k (p i) ⊗[k] Line k (q i)) ⊗[k] Line k (s i)) i₀
        ((congr hr v ⊗ₜ unit k (q i₀)) ⊗ₜ unit k (s i₀)) := by
    simp [sumTensor₃, lofEquiv_apply, equivSelf_symm_one]
  rw [h]
  by_cases hi : i = i₀
  · subst hi
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact congrArg (fun w => (w ⊗ₜ[k] unit k (q i)) ⊗ₜ[k] unit k (s i)) (eq_smul_unit (congr hr v))
  · rw [DirectSum.component.of, dif_neg (Ne.symm hi)]
    by_cases hq : q i
    · rw [unit_of_not (p := s i) fun hs => hi ((hqs i).1 ⟨hq, hs⟩), TensorProduct.tmul_zero,
        smul_zero]
    · rw [unit_of_not hq, TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero]

end Line

/-- Two equal vectors of a family of spaces indexed by pairs are the same vector, once the space
of the first is read as the space of the second. -/
theorem cast_eq_of_sigma_eq {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    {s t : Σ (a : α) (b : β a), γ a b} (h : s = t) (e : γ s.1 s.2.1 = γ t.1 t.2.1) :
    cast e s.2.2 = t.2.2 := by
  subst h
  rfl

end FusionRules
