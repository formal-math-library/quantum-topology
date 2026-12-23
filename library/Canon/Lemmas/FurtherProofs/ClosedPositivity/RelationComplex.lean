import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Complexes over the field with two elements given by a relation

Let `r` be a relation on a finite type `B`. The differential `differential r` of the space
`B → ZMod 2` sends a basis element `x` to the sum of all `y` with `r x y`. For a set `U` of basis
elements, `SquareZeroOn r U` says that the part of the differential inside `U` squares to zero, and
`ExactOn r deg U t` that the complex spanned by `U` is exact in degree `t`.

* `ExactOn.union`: exactness passes from two pieces to their union;
* `exactOn_of_levels`: it is enough to prove exactness on the levels of a monotone function;
* `exactOn_of_bijOn`: two pieces that the differential matches bijectively form an exact
  complex;
* `ExactOn.of_bijOn`: exactness passes along bijections that respect the incidence relation.
-/

namespace FurtherProofs.ClosedPositivity

open Finset

variable {B : Type*} [Fintype B]

open Classical in
/-- The differential with the incidence relation `r`: the coefficient at `y` of the image of `v` is
the sum of the coefficients of `v` at all `x` with `r x y`. -/
noncomputable def differential (r : B → B → Prop) : (B → ZMod 2) →ₗ[ZMod 2] B → ZMod 2 where
  toFun v y := ∑ x with r x y, v x
  map_add' v w := by
    funext y
    exact sum_add_distrib
  map_smul' a v := by
    funext y
    exact (mul_sum _ _ _).symm

open Classical in
/-- The coefficients of the differential. -/
theorem differential_apply (r : B → B → Prop) (v : B → ZMod 2) (y : B) :
    differential r v y = ∑ x with r x y, v x := rfl

open Classical in
/-- Inside `U` the differential with the incidence relation `r` squares to zero: two elements of `U`
are joined by an even number of paths of length two in `U`. -/
def SquareZeroOn (r : B → B → Prop) (U : Set B) : Prop :=
  ∀ x ∈ U, ∀ z ∈ U, ∑ y with y ∈ U ∧ r x y ∧ r y z, (1 : ZMod 2) = 0

/-- The complex spanned by the basis elements in `U`, with the part of the differential inside `U`,
is exact in degree `t`. -/
def ExactOn (r : B → B → Prop) (deg : B → ℤ) (U : Set B) (t : ℤ) : Prop :=
  ∀ v : B → ZMod 2, (∀ x, v x ≠ 0 → x ∈ U ∧ deg x = t) → (∀ y ∈ U, differential r v y = 0) →
    ∃ w : B → ZMod 2, (∀ x, w x ≠ 0 → x ∈ U ∧ deg x = t - 1) ∧ ∀ y ∈ U, differential r w y = v y

variable {r : B → B → Prop} {deg : B → ℤ} {U V : Set B} {t : ℤ}

/-- A set without elements of degree `t` is exact in degree `t`. -/
theorem exactOn_of_forall_ne (h : ∀ x ∈ U, deg x ≠ t) : ExactOn r deg U t := by
  intro v hv _
  have hv0 : v = 0 := by
    funext x
    by_contra hx
    exact h x (hv x hx).1 (hv x hx).2
  exact ⟨0, fun x hx => absurd rfl hx, fun y _ => by rw [map_zero, hv0]⟩

/-- The square of the differential, on a chain inside a set on which it vanishes. -/
theorem SquareZeroOn.differential_indicator (h : SquareZeroOn r U) {w : B → ZMod 2}
    (hw : ∀ x, w x ≠ 0 → x ∈ U) {z : B} (hz : z ∈ U) :
    differential r (U.indicator (differential r w)) z = 0 := by
  classical
  calc differential r (U.indicator (differential r w)) z
      = ∑ y, ∑ x, if r y z ∧ y ∈ U ∧ r x y then w x else 0 := by
        rw [differential_apply, sum_filter]
        refine sum_congr rfl fun y _ => ?_
        rw [Set.indicator_apply, differential_apply, sum_filter]
        by_cases h1 : r y z <;> by_cases h2 : y ∈ U <;> simp [h1, h2]
    _ = ∑ x, w x * ∑ y with y ∈ U ∧ r x y ∧ r y z, (1 : ZMod 2) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        by_cases h1 : r y z <;> by_cases h2 : y ∈ U <;> by_cases h3 : r x y <;> simp [h1, h2, h3]
    _ = 0 := sum_eq_zero fun x _ => by
        by_cases hx : w x = 0
        · rw [hx, zero_mul]
        · rw [h x (hw x hx) z hz, mul_zero]

/-- **The exact sequence of two pieces.** Let `U` be a set of basis elements and `V` a set disjoint
from it from which the differential does not lead back to `U`. If `U` and `V` are exact in
degree `t`, then so is their union. -/
theorem ExactOn.union (hU : ExactOn r deg U t) (hV : ExactOn r deg V t)
    (hdeg : ∀ x y, r x y → deg y = deg x + 1) (hUV : Disjoint U V)
    (hr : ∀ x ∈ V, ∀ y ∈ U, ¬ r x y) (hsq : SquareZeroOn r (U ∪ V)) :
    ExactOn r deg (U ∪ V) t := by
  classical
  intro v hv hclosed
  have hback : ∀ f : B → ZMod 2, (∀ x, f x ≠ 0 → x ∈ V) → ∀ y ∈ U, differential r f y = 0 := by
    intro f hf y hy
    refine sum_eq_zero fun x hx => ?_
    by_contra h0
    exact hr x (hf x h0) y hy (mem_filter.mp hx).2
  have hsplit : v = U.indicator v + V.indicator v := by
    refine Eq.trans ?_ (Set.indicator_union_of_disjoint hUV v)
    exact (Set.indicator_eq_self.mpr fun x hx => (hv x hx).1).symm
  -- a primitive of the first part
  obtain ⟨w, hw, hwv⟩ := hU (U.indicator v)
    (fun x hx => ⟨Set.mem_of_indicator_ne_zero hx, (hv x fun h0 => hx (by
      rw [Set.indicator_apply, h0, ite_self])).2⟩)
    (fun y hy => by
      have := hclosed y (Or.inl hy)
      rw [hsplit, map_add, Pi.add_apply,
        hback _ (fun x hx => Set.mem_of_indicator_ne_zero hx) y hy, add_zero] at this
      exact this)
  -- the rest lies in the second piece
  have hrest : v - (U ∪ V).indicator (differential r w) =
      V.indicator (v - differential r w) := by
    funext x
    by_cases hxU : x ∈ U
    · have hxV : x ∉ V := Set.disjoint_left.mp hUV hxU
      rw [Pi.sub_apply, Set.indicator_of_mem (Set.mem_union_left V hxU), hwv x hxU,
        Set.indicator_of_mem hxU, Set.indicator_of_notMem hxV, sub_self]
    · by_cases hxV : x ∈ V
      · rw [Pi.sub_apply, Set.indicator_of_mem (Set.mem_union_right U hxV),
          Set.indicator_of_mem hxV, Pi.sub_apply]
      · have hx : x ∉ U ∪ V := fun h => h.elim hxU hxV
        rw [Pi.sub_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxV, sub_zero]
        by_contra h0
        exact hx (hv x h0).1
  obtain ⟨w', hw', hwv'⟩ := hV (V.indicator (v - differential r w))
    (fun x hx => by
      have hxV := Set.mem_of_indicator_ne_zero hx
      refine ⟨hxV, ?_⟩
      rw [Set.indicator_of_mem hxV, Pi.sub_apply] at hx
      by_cases h0 : v x = 0
      · rw [h0, zero_sub, neg_ne_zero] at hx
        obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_sum_ne_zero hx
        rw [hdeg y x (mem_filter.mp hy).2, (hw y hy').2, sub_add_cancel]
      · exact (hv x h0).2)
    (fun y hy => by
      rw [← hrest, map_sub, Pi.sub_apply, hclosed y (Or.inr hy),
        hsq.differential_indicator (fun x hx => Or.inl (hw x hx).1) (Or.inr hy), sub_zero])
  refine ⟨w + w', fun x hx => ?_, fun y hy => ?_⟩
  · by_cases h0 : w x = 0
    · rw [Pi.add_apply, h0, zero_add] at hx
      exact ⟨Or.inr (hw' x hx).1, (hw' x hx).2⟩
    · exact ⟨Or.inl (hw x h0).1, (hw x h0).2⟩
  · rw [map_add, Pi.add_apply]
    by_cases hyU : y ∈ U
    · rw [hwv y hyU, Set.indicator_of_mem hyU, hback w' (fun x hx => (hw' x hx).1) y hyU, add_zero]
    · have hyV : y ∈ V := hy.resolve_left hyU
      rw [hwv' y hyV, Set.indicator_of_mem hyV, Pi.sub_apply, add_sub_cancel]

/-- The square-zero condition passes to a set that contains every path of length two between its
elements. -/
theorem SquareZeroOn.mono (h : SquareZeroOn r V) (hUV : U ⊆ V)
    (hconv : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ U, r x y → r y z → y ∈ U) : SquareZeroOn r U := by
  classical
  intro x hx z hz
  rw [← h x (hUV hx) z (hUV hz)]
  refine sum_congr (filter_congr fun y _ => ?_) fun _ _ => rfl
  exact ⟨fun hy => ⟨hUV hy.1, hy.2⟩, fun hy => ⟨hconv x hx y hy.1 z hz hy.2.1 hy.2.2, hy.2⟩⟩

/-- **Levels.** If the differential does not lower the function `f` with values in a partial order
and every level of `f` in `U` is exact in degree `t`, then `U` is exact in degree `t`. -/
theorem exactOn_of_levels {P : Type*} [PartialOrder P] (f : B → P)
    (hf : ∀ x ∈ U, ∀ y ∈ U, r x y → f x ≤ f y) (hdeg : ∀ x y, r x y → deg y = deg x + 1)
    (hsq : SquareZeroOn r U) (hlevel : ∀ a, ExactOn r deg {x ∈ U | f x = a} t) :
    ExactOn r deg U t := by
  classical
  -- induction on the set of values, split off a maximal value
  have key : ∀ (S : Finset P), ∀ W : Set B, W ⊆ U → (∀ x ∈ W, f x ∈ S) → SquareZeroOn r W →
      (∀ a, ExactOn r deg {x ∈ W | f x = a} t) → ExactOn r deg W t := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro W hWU hWS hWsq hWlevel
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact exactOn_of_forall_ne fun x hx => absurd (hWS x hx) (notMem_empty _)
      · obtain ⟨a, haS, hamax⟩ := S.exists_maximal hS
        have hW : W = {x ∈ W | f x ≠ a} ∪ {x ∈ W | f x = a} := by
          ext x
          by_cases hx : f x = a <;> simp [hx]
        have h1 : ExactOn r deg {x ∈ W | f x ≠ a} t := by
          refine ih (S.erase a) (erase_ssubset haS) _ (fun x hx => hWU hx.1)
            (fun x hx => mem_erase.mpr ⟨hx.2, hWS x hx.1⟩) ?_ ?_
          · refine hWsq.mono (fun x hx => hx.1)
              fun x hx y hy z hz hxy hyz => ⟨hy, fun hya => hz.2 ?_⟩
            have hle := hf y (hWU hy) z (hWU hz.1) hyz
            rw [hya] at hle
            exact le_antisymm (hamax (hWS z hz.1) hle) hle
          · intro b
            by_cases hb : b = a
            · refine exactOn_of_forall_ne fun x hx => absurd (hx.2.trans hb) hx.1.2
            · have : {x ∈ {x ∈ W | f x ≠ a} | f x = b} = {x ∈ W | f x = b} := by
                ext x
                constructor
                · exact fun hx => ⟨hx.1.1, hx.2⟩
                · exact fun hx => ⟨⟨hx.1, fun h => hb (hx.2.symm.trans h)⟩, hx.2⟩
              rw [this]
              exact hWlevel b
        rw [hW]
        refine h1.union (hWlevel a) hdeg ?_ ?_ (hW ▸ hWsq)
        · exact Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'.2
        · intro x hx y hy hxy
          have hle := hf x (hWU hx.1) y (hWU hy.1) hxy
          rw [hx.2] at hle
          exact hy.2 (le_antisymm (hamax (hWS y hy.1) hle) hle)
  exact key (univ.image f) U subset_rfl (fun x _ => mem_image_of_mem f (mem_univ x)) hsq hlevel

/-- **Cancellation.** If the part of the differential from `U` to `V` is given by a bijection `f`,
then `U ∪ V` is exact in every degree. -/
theorem exactOn_of_bijOn (hdeg : ∀ x y, r x y → deg y = deg x + 1) (hsq : SquareZeroOn r (U ∪ V))
    {f : B → B} (hf : Set.BijOn f U V) (hrf : ∀ x ∈ U, ∀ y ∈ V, r x y ↔ y = f x) :
    ExactOn r deg (U ∪ V) t := by
  classical
  intro v hv hclosed
  -- the part of the differential from `U` to `V`
  have hpart : ∀ u : B → ZMod 2, (∀ x, u x ≠ 0 → x ∈ U) → ∀ x ∈ U,
      differential r u (f x) = u x := by
    intro u hu x hx
    refine sum_eq_single x (fun x' hx' hne => ?_) fun h => ?_
    · by_contra h0
      exact hne (hf.injOn (hu x' h0) hx
        ((hrf x' (hu x' h0) _ (hf.mapsTo hx)).mp (mem_filter.mp hx').2).symm)
    · exact absurd (mem_filter.mpr ⟨mem_univ x, (hrf x hx _ (hf.mapsTo hx)).mpr rfl⟩) h
  have hw : ∀ x, U.indicator (v ∘ f) x ≠ 0 → x ∈ U := fun x hx => Set.mem_of_indicator_ne_zero hx
  refine ⟨U.indicator (v ∘ f), fun x hx => ?_, ?_⟩
  · have hxU := hw x hx
    rw [Set.indicator_of_mem hxU] at hx
    have := hdeg x (f x) ((hrf x hxU _ (hf.mapsTo hxU)).mpr rfl)
    exact ⟨Or.inl hxU, by rw [← (hv (f x) hx).2, this, add_sub_cancel_right]⟩
  · have hV : ∀ y ∈ V, differential r (U.indicator (v ∘ f)) y = v y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      rw [hpart _ hw x hx, Set.indicator_of_mem hx, Function.comp_apply]
    -- the rest is a cycle in `U`, hence zero
    have hrest : ∀ x, (v - (U ∪ V).indicator (differential r (U.indicator (v ∘ f)))) x ≠ 0 →
        x ∈ U := by
      intro x hx
      by_contra hxU
      refine hx ?_
      by_cases hxV : x ∈ V
      · rw [Pi.sub_apply, Set.indicator_of_mem (Set.mem_union_right U hxV), hV x hxV, sub_self]
      · have hxUV : x ∉ U ∪ V := fun h => h.elim hxU hxV
        rw [Pi.sub_apply, Set.indicator_of_notMem hxUV, sub_zero]
        by_contra h0
        exact hxUV (hv x h0).1
    rintro y (hy | hy)
    · have h0 := hpart _ hrest y hy
      rw [map_sub, Pi.sub_apply, hclosed _ (Or.inr (hf.mapsTo hy)),
        hsq.differential_indicator (fun x hx => Or.inl (hw x hx)) (Or.inr (hf.mapsTo hy)),
        sub_zero, Pi.sub_apply, Set.indicator_of_mem (Set.mem_union_left V hy)] at h0
      exact (sub_eq_zero.mp h0.symm).symm
    · exact hV y hy

/-- **Transport.** If a bijection `f` from `U` to `V` respects the incidence relation and lowers the
degree by `k`, then `U` is exact in degree `t` as soon as `V` is exact in degree `t - k`. -/
theorem ExactOn.of_bijOn {k : ℤ} (hV : ExactOn r deg V (t - k)) {f : B → B} (hf : Set.BijOn f U V)
    (hdeg : ∀ x ∈ U, deg x = deg (f x) + k) (hr : ∀ x ∈ U, ∀ y ∈ U, r x y ↔ r (f x) (f y)) :
    ExactOn r deg U t := by
  classical
  -- the differential of corresponding chains
  have hdiff : ∀ v w : B → ZMod 2, (∀ x, v x ≠ 0 → x ∈ U) → (∀ y, w y ≠ 0 → y ∈ V) →
      (∀ x ∈ U, w (f x) = v x) → ∀ x ∈ U, differential r w (f x) = differential r v x := by
    intro v w hv hw hvw x hx
    symm
    refine sum_bij_ne_zero (fun y _ _ => f y) (fun y hy h0 => ?_) (fun y hy h0 z hz h0' h => ?_)
      (fun y hy h0 => ?_) fun y _ h0 => (hvw y (hv y h0)).symm
    · exact mem_filter.mpr ⟨mem_univ _, (hr y (hv y h0) x hx).mp (mem_filter.mp hy).2⟩
    · exact hf.injOn (hv y h0) (hv z h0') h
    · obtain ⟨z, hz, rfl⟩ := hf.surjOn (hw y h0)
      exact ⟨z, mem_filter.mpr ⟨mem_univ _, (hr z hz x hx).mpr (mem_filter.mp hy).2⟩,
        hvw z hz ▸ h0, rfl⟩
  intro v hv hclosed
  by_cases hU : U.Nonempty
  · have : Nonempty B := ⟨hU.some⟩
    have hinv := hf.invOn_invFunOn
    have hv' : ∀ x ∈ U, V.indicator (v ∘ Function.invFunOn f U) (f x) = v x := fun x hx => by
      rw [Set.indicator_of_mem (hf.mapsTo hx), Function.comp_apply, hinv.1 hx]
    obtain ⟨w, hw, hwv⟩ := hV (V.indicator (v ∘ Function.invFunOn f U)) (fun y hy => by
      have hyV := Set.mem_of_indicator_ne_zero hy
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hyV
      rw [hv' x hx] at hy
      have := hdeg x hx
      exact ⟨hyV, by rw [← (hv x hy).2]; omega⟩) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      rw [hdiff v _ (fun x hx => (hv x hx).1)
        (fun y hy => Set.mem_of_indicator_ne_zero hy) hv' x hx]
      exact hclosed x hx)
    have hw' : ∀ x ∈ U, w (f x) = U.indicator (w ∘ f) x := fun x hx => by
      rw [Set.indicator_of_mem hx, Function.comp_apply]
    refine ⟨U.indicator (w ∘ f), fun x hx => ?_, fun x hx => ?_⟩
    · have hxU := Set.mem_of_indicator_ne_zero hx
      rw [← hw' x hxU] at hx
      have h1 := hdeg x hxU
      have h2 := (hw _ hx).2
      exact ⟨hxU, by omega⟩
    · rw [← hdiff _ w (fun x hx => Set.mem_of_indicator_ne_zero hx)
        (fun y hy => (hw y hy).1) hw' x hx, hwv _ (hf.mapsTo hx), hv' x hx]
  · exact exactOn_of_forall_ne (fun x hx => absurd ⟨x, hx⟩ hU) v hv hclosed

end FurtherProofs.ClosedPositivity
