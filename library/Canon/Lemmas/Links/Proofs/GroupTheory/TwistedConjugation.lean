import Canon.Lemmas.Quantum.Lattice.TwoDim.Cocycle
import Canon.Published.GroupTheory.ActionUpToInner
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Linarith

/-!
# Twisted conjugations and actions up to inner automorphisms

Let `R` be a subgroup of a group `𝔾`, let `W g` be elements of `𝔾`, one for each element `g` of a
group `G`, and let `u g h` be elements of `R`.  `TwistedConjugation.IsTwisting R W u` says that the
conjugations `x ↦ (W g)⁻¹ * x * W g` map `R` to itself and compose up to conjugation with `u g h`.
If the elements `W g` normalise `R`, these conjugations are automorphisms of `R`, and the condition
is `Published.GroupTheory.IsActionUpToInner` for them.  They compose in the opposite order, so it is
the opposite group of `G` that acts.  In the same way the obstructions
`TwistedConjugation.IsObstruction` and `Published.GroupTheory.IsObstruction` agree, up to an inverse
that comes from the opposite order.  Conversely, every action up to inner automorphisms on a group
`N` comes from elements of the holomorph of `N`, which normalise `N`.

If an element `W g` does not normalise `R`, the conjugation may map `R` to a proper subgroup of `R`.
Then it is no automorphism.  We give an example.

## Main results

* `Published.Links.TwistedConjugation.isTwisting_iff`: twistings by elements that normalise `R` are
  actions up to inner automorphisms.
* `Published.Links.TwistedConjugation.isActionUpToInner_iff`: every action arises in this way.
* `Published.Links.TwistedConjugation.exists_isTwisting_notMem_normalizer`: a twisting by an element
  that does not normalise `R`.
* `Published.Links.TwistedConjugation.isObstruction_iff` and
  `Published.Links.TwistedConjugation.isObstruction_holomorph_iff`: the obstructions agree.
-/

open MulOpposite SemidirectProduct
open scoped IsMulCommutative

namespace Published.Links.TwistedConjugation

variable {G 𝔾 N Z : Type*} [Group 𝔾]

/-- The conjugations `x ↦ (W g)⁻¹ * x * W g` of a subgroup by elements of its normaliser, as a
family of automorphisms over the opposite of `G`. -/
def conjAut (R : Subgroup 𝔾) (W : G → Subgroup.normalizer (R : Set 𝔾)) (g : Gᵐᵒᵖ) : MulAut R :=
  R.normalizerMonoidHom (W g.unop)⁻¹

/-- The automorphisms `conjAut` are the conjugations `TwistedConjugation.conjBy`. -/
theorem coe_conjAut_apply (R : Subgroup 𝔾) (W : G → Subgroup.normalizer (R : Set 𝔾)) (g : Gᵐᵒᵖ)
    (x : R) : (conjAut R W g x : 𝔾) = _root_.TwistedConjugation.conjBy (W g.unop : 𝔾) x := by
  simp [conjAut, _root_.TwistedConjugation.conjBy]

variable [Group G] [Group N] [CommGroup Z]

/-- Let the elements `W g` normalise the subgroup `R`, and let the elements `u g h` lie in `R`.
Then `W` and `u` are a twisting of `R`, `TwistedConjugation.IsTwisting`, if and only if the
conjugations by `W g` and the elements `u g h` are an action up to inner automorphisms,
`Published.GroupTheory.IsActionUpToInner`, of the opposite group of `G` on `R`. -/
theorem isTwisting_iff (R : Subgroup 𝔾) (W : G → Subgroup.normalizer (R : Set 𝔾)) (u : G → G → R) :
    _root_.TwistedConjugation.IsTwisting R (fun g => (W g : 𝔾)) (fun g h => (u g h : 𝔾)) ↔
      GroupTheory.IsActionUpToInner (conjAut R W) fun g h => u h.unop g.unop := by
  constructor
  · intro h a b
    ext x
    have := h.conjBy_comp b.unop a.unop x x.2
    simpa [coe_conjAut_apply] using this
  · intro h
    refine ⟨fun g h => (u g h).2, fun k x hx => ?_, fun a b x hx => ?_⟩
    · exact coe_conjAut_apply R W (op k) ⟨x, hx⟩ ▸ (conjAut R W (op k) ⟨x, hx⟩).2
    · have := congrArg Subtype.val (DFunLike.congr_fun (h (op b) (op a)) ⟨x, hx⟩)
      simpa [coe_conjAut_apply] using this

/-- Let the elements `W g` normalise the subgroup `R`, let the elements `u g h` lie in `R`, and let
`σ` be a homomorphism to the centre of `R`.  Then `c` is the obstruction of `W` and `u` through `σ`,
`TwistedConjugation.IsObstruction`, if and only if the elements `(σ (c g h k))⁻¹` are the
obstruction, `Published.GroupTheory.IsObstruction`, of the conjugations by `W g` and the elements
`u g h`, for the opposite group of `G`. -/
theorem isObstruction_iff (R : Subgroup 𝔾) (W : G → Subgroup.normalizer (R : Set 𝔾))
    (u : G → G → R) (σ : Z →* Subgroup.center R) (c : G → G → G → Z) :
    _root_.TwistedConjugation.IsObstruction (R.subtype.comp ((Subgroup.center R).subtype.comp σ))
        (fun g => (W g : 𝔾)) (fun g h => (u g h : 𝔾)) c ↔
      GroupTheory.IsObstruction (conjAut R W) (fun g h => u h.unop g.unop)
        fun g h k => (σ (c k.unop h.unop g.unop))⁻¹ := by
  constructor
  · intro h a b d
    ext
    simp only [coe_conjAut_apply, Subgroup.coe_mul, Subgroup.coe_inv, unop_mul]
    rw [eq_inv_mul_iff_mul_eq]
    exact (h d.unop b.unop a.unop).symm
  · intro h a b d
    have := congrArg Subtype.val (h (op d) (op b) (op a))
    simp only [coe_conjAut_apply, Subgroup.coe_mul, Subgroup.coe_inv, unop_mul, unop_op] at this
    rw [eq_inv_mul_iff_mul_eq] at this
    exact this.symm

section Holomorph

variable (N) in
/-- The holomorph of a group: its semidirect product with its automorphisms. -/
abbrev Holomorph : Type _ := N ⋊[MonoidHom.id (MulAut N)] MulAut N

/-- In the holomorph of `N` every automorphism of `N` is a conjugation. -/
theorem conjBy_inr_inv (a : MulAut N) (n : N) :
    _root_.TwistedConjugation.conjBy (inr a⁻¹ : Holomorph N) (inl n) = inl (a n) := by
  rw [_root_.TwistedConjugation.conjBy, ← map_inv, inv_inv]
  exact (inl_aut (φ := MonoidHom.id (MulAut N)) a n).symm

/-- Every action up to inner automorphisms, `Published.GroupTheory.IsActionUpToInner`, is a
twisting, `TwistedConjugation.IsTwisting`, in the holomorph: automorphisms `α g` and elements
`u g h` of a group `N` are an action up to inner automorphisms if and only if the elements `(α g)⁻¹`
and `u g h` of the holomorph are a twisting of `N`, for the opposite group of `G`. -/
theorem isActionUpToInner_iff (α : G → MulAut N) (u : G → G → N) :
    GroupTheory.IsActionUpToInner α u ↔
      _root_.TwistedConjugation.IsTwisting (inl : N →* Holomorph N).range
        (fun g : Gᵐᵒᵖ => inr (α g.unop)⁻¹) fun g h => inl (u h.unop g.unop) := by
  constructor
  · intro h
    refine ⟨fun g h => ⟨_, rfl⟩, ?_, ?_⟩
    · rintro k _ ⟨n, rfl⟩
      exact ⟨α k.unop n, (conjBy_inr_inv _ _).symm⟩
    · rintro a b _ ⟨n, rfl⟩
      rw [conjBy_inr_inv, conjBy_inr_inv, conjBy_inr_inv, ← map_mul, ← map_inv, ← map_mul]
      exact congrArg inl (DFunLike.congr_fun (h b.unop a.unop) n)
  · intro h a b
    ext n
    have := h.conjBy_comp (op b) (op a) _ ⟨n, rfl⟩
    rw [conjBy_inr_inv, conjBy_inr_inv, conjBy_inr_inv, ← map_mul, ← map_inv, ← map_mul] at this
    exact inl_injective this

/-- Central elements `c g h k` of `N` are the obstruction, `Published.GroupTheory.IsObstruction`, of
automorphisms `α g` and elements `u g h` of `N` if and only if their inverses are the obstruction,
`TwistedConjugation.IsObstruction`, of the elements `(α g)⁻¹` and `u g h` of the holomorph, for the
opposite group of `G`. -/
theorem isObstruction_holomorph_iff (α : G → MulAut N) (u : G → G → N)
    (c : G → G → G → Subgroup.center N) :
    GroupTheory.IsObstruction α u c ↔
      _root_.TwistedConjugation.IsObstruction
        ((inl : N →* Holomorph N).comp (Subgroup.center N).subtype)
        (fun g : Gᵐᵒᵖ => inr (α g.unop)⁻¹) (fun g h => inl (u h.unop g.unop))
        fun g h k => (c k.unop h.unop g.unop)⁻¹ := by
  constructor
  · intro h a b d
    rw [conjBy_inr_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply, ← map_mul]
    refine congrArg inl ?_
    simp only [map_inv, unop_mul, Subgroup.subtype_apply]
    rw [eq_inv_mul_iff_mul_eq]
    exact (h d.unop b.unop a.unop).symm
  · intro h a b d
    have := h (op d) (op b) (op a)
    rw [conjBy_inr_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply, ← map_mul] at this
    replace this := inl_injective this
    simp only [map_inv, unop_mul, unop_op, Subgroup.subtype_apply] at this
    rw [eq_inv_mul_iff_mul_eq] at this
    exact this.symm

end Holomorph

section Example

/-- The permutation of the rational numbers that fixes the numbers `x ≤ 0`, doubles those between
`0` and `1`, and adds `1` to those above. -/
def stretch : Equiv.Perm ℚ where
  toFun x := if x ≤ 0 then x else if x ≤ 1 then 2 * x else x + 1
  invFun x := if x ≤ 0 then x else if x ≤ 2 then x / 2 else x - 1
  left_inv x := by
    dsimp only
    split_ifs <;> linarith
  right_inv x := by
    dsimp only
    split_ifs <;> linarith

/-- The values of `stretch`. -/
theorem stretch_apply (x : ℚ) :
    stretch x = if x ≤ 0 then x else if x ≤ 1 then 2 * x else x + 1 :=
  rfl

/-- In a twisting, `TwistedConjugation.IsTwisting`, the elements `W g` need not normalise the
subgroup `R`, so that their conjugations need not be automorphisms of `R`.  An example for the
trivial group is the group `R` of the permutations of `ℚ` that fix every `x ≤ 0`, with the
translation by `-1` for `W` and `stretch` for `u`: the conjugation by `W` maps `R` to the
permutations that fix every `x ≤ 1`. -/
theorem exists_isTwisting_notMem_normalizer :
    ∃ (R : Subgroup (Equiv.Perm ℚ)) (W : Unit → Equiv.Perm ℚ) (u : Unit → Unit → Equiv.Perm ℚ),
      _root_.TwistedConjugation.IsTwisting R W u ∧ W () ∉ Subgroup.normalizer (R : Set _) := by
  have mem {r : Equiv.Perm ℚ} : r ∈ fixingSubgroup (Equiv.Perm ℚ) (Set.Iic (0 : ℚ)) ↔
      ∀ x ≤ 0, r x = x := mem_fixingSubgroup_iff _
  have conj (r : Equiv.Perm ℚ) (x : ℚ) :
      _root_.TwistedConjugation.conjBy (Equiv.subRight 1) r x = r (x - 1) + 1 := rfl
  refine ⟨fixingSubgroup (Equiv.Perm ℚ) (Set.Iic (0 : ℚ)), fun _ => Equiv.subRight 1,
    fun _ _ => stretch, ⟨fun _ _ => ?_, fun _ r hr => ?_, fun _ _ r hr => ?_⟩, fun h => ?_⟩
  · exact mem.2 fun x hx => if_pos hx
  · refine mem.2 fun x hx => ?_
    rw [conj, mem.1 hr (x - 1) (by linarith), sub_add_cancel]
  · rw [eq_mul_inv_iff_mul_eq]
    ext x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, conj, conj, conj]
    rcases le_or_gt x 1 with hx | hx
    · have h2 : stretch x ≤ 2 := by
        rw [stretch_apply]
        split_ifs <;> linarith
      rw [mem.1 hr (x - 1) (by linarith), mem.1 hr (stretch x - 1 - 1) (by linarith),
        sub_add_cancel, sub_add_cancel, sub_add_cancel]
    · have h0 : 0 < r (x - 1) := by
        by_contra h
        have := r.injective (mem.1 hr (r (x - 1)) (not_lt.1 h))
        linarith
      have h1 : stretch x = x + 1 := by
        rw [stretch_apply, if_neg (by linarith), if_neg (by linarith)]
      have h2 : stretch (r (x - 1) + 1) = r (x - 1) + 1 + 1 := by
        rw [stretch_apply, if_neg (by linarith), if_neg (by linarith)]
      rw [h1, h2, add_sub_cancel_right]
  · have h1 : Equiv.swap (1 / 2 : ℚ) 1 ∈ fixingSubgroup (Equiv.Perm ℚ) (Set.Iic (0 : ℚ)) :=
      mem.2 fun x hx => Equiv.swap_apply_of_ne_of_ne (by linarith) (by linarith)
    have h2 : Equiv.swap (1 / 2 : ℚ) 1 (0 + 1) - 1 = 0 := mem.1 ((h _).1 h1) 0 le_rfl
    rw [zero_add, Equiv.swap_apply_right] at h2
    linarith

end Example

end Published.Links.TwistedConjugation
