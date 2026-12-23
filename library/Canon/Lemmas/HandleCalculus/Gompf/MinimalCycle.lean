import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Minimal cycles modulo two

Let `Z` be a space of vectors modulo two with finitely many coordinates, for instance the cycles of
dimension two of a finite complex. A cycle is minimal if no other non-zero cycle lives on its
coordinates. If any two coordinates lie in a common minimal cycle, then two linear maps on `Z`,
neither of which vanishes, take the value one together on some minimal cycle. So a linear map that
vanishes on the minimal cycles with `w z = 0` and on one minimal cycle with `w z = 1` is zero.
-/

namespace HandleCalculus.Gompf

variable {E : Type*}

/-- A non-zero vector of `Z` is a minimal cycle if no other non-zero vector of `Z` lives on its
coordinates. -/
def IsMinimalCycle (Z : Submodule (ZMod 2) (E → ZMod 2)) (z : E → ZMod 2) : Prop :=
  z ∈ Z ∧ z ≠ 0 ∧ ∀ y ∈ Z, y ≠ 0 → Function.support y ⊆ Function.support z → y = z

variable {Z : Submodule (ZMod 2) (E → ZMod 2)}

/-- A number modulo two that is not zero is one. -/
theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- On the coordinates of a cycle `z` the sum with a cycle `y` on these coordinates is not zero
just where `y` vanishes. -/
theorem support_add_eq_diff {y z : E → ZMod 2} (h : Function.support y ⊆ Function.support z) :
    Function.support (z + y) = Function.support z \ Function.support y := by
  ext e
  by_cases hy : y e = 0
  · simp [hy]
  · have hz : z e ≠ 0 := h hy
    simp [eq_one_of_ne_zero hy, eq_one_of_ne_zero hz, CharTwo.add_self_eq_zero]

variable [Finite E]

/-- Each coordinate of a cycle lies in a minimal cycle on the coordinates of that cycle. -/
theorem exists_isMinimalCycle {z : E → ZMod 2} (hz : z ∈ Z) {e : E} (he : z e ≠ 0) :
    ∃ y, IsMinimalCycle Z y ∧ y e ≠ 0 ∧ Function.support y ⊆ Function.support z := by
  induction hn : (Function.support z).ncard using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hmin : ∀ y ∈ Z, y ≠ 0 → Function.support y ⊆ Function.support z → y = z
  · exact ⟨z, ⟨hz, fun h ↦ he (by simp [h]), hmin⟩, he, subset_rfl⟩
  push Not at hmin
  obtain ⟨y, hy, hy0, hyz, hne⟩ := hmin
  have hadd := support_add_eq_diff hyz
  have hlt : ∀ x : E → ZMod 2, Function.support x ⊆ Function.support z →
      Function.support x ≠ Function.support z → (Function.support x).ncard < n := fun x h h' ↦ by
    rw [← hn]
    exact Set.ncard_lt_ncard (lt_of_le_of_ne h h') (Set.toFinite _)
  by_cases hye : y e = 0
  · have hze : (z + y) e ≠ 0 := by simpa [hye] using he
    obtain ⟨x, hx, hxe, hxs⟩ := ih _ (hlt (z + y) (hadd ▸ Set.sdiff_subset) (fun h ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
      have : i ∈ Function.support (z + y) := h ▸ hyz hi
      exact (hadd ▸ this).2 hi)) (Z.add_mem hz hy) hze rfl
    exact ⟨x, hx, hxe, hxs.trans (hadd ▸ Set.sdiff_subset)⟩
  · obtain ⟨x, hx, hxe, hxs⟩ := ih _ (hlt y hyz (fun h ↦ hne (funext fun i ↦ by
      by_cases hi : y i = 0
      · have : i ∉ Function.support z := h ▸ fun h' ↦ h' hi
        rw [hi, Function.notMem_support.1 this]
      · rw [eq_one_of_ne_zero hi, eq_one_of_ne_zero (hyz hi)]))) hy hye rfl
    exact ⟨x, hx, hxe, hxs.trans hyz⟩

/-- Two minimal cycles with a common coordinate: each coordinate of the first and each coordinate of
the second lie in one minimal cycle. -/
theorem IsMinimalCycle.exists_common {y z : E → ZMod 2} (hy : IsMinimalCycle Z y)
    (hz : IsMinimalCycle Z z) {e f g : E} (hye : y e ≠ 0) (hyf : y f ≠ 0) (hzf : z f ≠ 0)
    (hzg : z g ≠ 0) : ∃ x, IsMinimalCycle Z x ∧ x e ≠ 0 ∧ x g ≠ 0 := by
  induction hn : (Function.support y ∪ Function.support z).ncard using Nat.strong_induction_on
    generalizing y z f with
  | _ n ih =>
  by_cases hyg : y g = 0; swap
  · exact ⟨y, hy, hye, hyg⟩
  by_cases hze : z e = 0; swap
  · exact ⟨z, hz, hze, hzg⟩
  have hsub : Function.support (y + z) ⊆ Function.support y ∪ Function.support z :=
    Function.support_add y z
  have hf : (y + z) f = 0 := by
    simp [eq_one_of_ne_zero hyf, eq_one_of_ne_zero hzf, CharTwo.add_self_eq_zero]
  have hmem := Z.add_mem hy.1 hz.1
  obtain ⟨a, ha, hae, has⟩ := exists_isMinimalCycle hmem (e := e) (by simpa [hze] using hye)
  obtain ⟨b, hb, hbg, hbs⟩ := exists_isMinimalCycle hmem (e := g) (by simpa [hyg] using hzg)
  have hlt : ∀ s ⊆ Function.support y ∪ Function.support z,
      s ≠ Function.support y ∪ Function.support z → s.ncard < n := fun s h h' ↦ by
    rw [← hn]
    exact Set.ncard_lt_ncard (lt_of_le_of_ne h h') (Set.toFinite _)
  obtain ⟨p, hap, hpy⟩ : ∃ p, a p ≠ 0 ∧ y p = 0 := by
    by_contra! h
    have := hy.2.2 a ha.1 ha.2.1 fun i hi ↦ h i hi
    exact has (this ▸ hyf) hf
  obtain ⟨q, hbq, hqz⟩ : ∃ q, b q ≠ 0 ∧ z q = 0 := by
    by_contra! h
    have := hz.2.2 b hb.1 hb.2.1 fun i hi ↦ h i hi
    exact hbs (this ▸ hzf) hf
  have hzp : z p ≠ 0 := (hsub (has hap)).resolve_left fun h ↦ h hpy
  have hyq : y q ≠ 0 := (hsub (hbs hbq)).resolve_right fun h ↦ h hqz
  by_cases hall : Function.support a ∪ Function.support z =
      Function.support y ∪ Function.support z
  · have haq : a q ≠ 0 :=
      (hall ▸ Or.inl hyq : q ∈ Function.support a ∪ Function.support z).resolve_right
        fun h ↦ h hqz
    exact ih _ (hlt (Function.support a ∪ Function.support b)
      ((Set.union_subset has hbs).trans hsub) fun h ↦
        Set.union_subset has hbs (h ▸ Or.inl hyf : f ∈ _) hf) ha hb hae haq hbq hbg rfl
  · exact ih _ (hlt _ (Set.union_subset (has.trans hsub) Set.subset_union_right) hall)
      ha hz hae hap hzp hzg rfl

/-- Let `a` and `b` be linear maps on the cycles, not zero on `y` and on `z`. If each coordinate of
`y` and each one of `z` lie in a common minimal cycle, then `a` and `b` are both one on some minimal
cycle. (Give each cycle `x` the two further coordinates `a x` and `b x`.) -/
theorem exists_isMinimalCycle_forall_eq_one {a b : Z →ₗ[ZMod 2] ZMod 2} {y z : Z} (hy : a y ≠ 0)
    (hz : b z ≠ 0) (h : ∀ e f, y.1 e ≠ 0 → z.1 f ≠ 0 →
      ∃ x, IsMinimalCycle Z x ∧ x e ≠ 0 ∧ x f ≠ 0) :
    ∃ x : Z, IsMinimalCycle Z x.1 ∧ a x = 1 ∧ b x = 1 := by
  let F : Z →ₗ[ZMod 2] (E ⊕ Bool → ZMod 2) :=
    { toFun x := Sum.elim x.1 fun i ↦ if i then a x else b x
      map_add' x x' := by ext (i | i | i) <;> simp
      map_smul' c x := by ext (i | i | i) <;> simp }
  have hF : ∀ x e, F x (.inl e) = x.1 e := fun _ _ ↦ rfl
  have ha : ∀ x, F x (.inr true) = a x := fun _ ↦ rfl
  have hb : ∀ x, F x (.inr false) = b x := fun _ ↦ rfl
  have hinj : ∀ x x', F x = F x' → x = x' := fun x x' h ↦
    Subtype.ext (funext fun e ↦ by rw [← hF, h, hF])
  have hmin : ∀ x : Z, IsMinimalCycle Z x.1 → IsMinimalCycle (LinearMap.range F) (F x) := by
    refine fun x hx ↦ ⟨⟨x, rfl⟩, fun h ↦ hx.2.1 ?_, ?_⟩
    · exact congrArg Subtype.val (hinj x 0 (h.trans (map_zero F).symm))
    · rintro _ ⟨u, rfl⟩ hu hs
      refine congrArg F (Subtype.ext (hx.2.2 u.1 u.2 (fun h ↦ hu ?_) fun e he ↦ ?_))
      · rw [show u = 0 from Subtype.ext h, map_zero]
      · exact hs (show F u (.inl e) ≠ 0 from he)
  have hfoot : ∀ (x : Z) (i : Bool), F x (.inr i) ≠ 0 → ∃ u, IsMinimalCycle (LinearMap.range F) u ∧
      u (.inr i) ≠ 0 ∧ ∃ e, u (.inl e) ≠ 0 ∧ x.1 e ≠ 0 := by
    intro x i hi
    obtain ⟨u, hu, hui, hs⟩ := exists_isMinimalCycle (Z := LinearMap.range F) ⟨x, rfl⟩ hi
    obtain ⟨v, rfl⟩ := hu.1
    obtain ⟨e, he⟩ : ∃ e, v.1 e ≠ 0 := by
      by_contra! h
      exact hu.2.1 (by rw [show v = 0 from Subtype.ext (funext h), map_zero])
    exact ⟨F v, hu, hui, e, he, hs (show F v (.inl e) ≠ 0 from he)⟩
  obtain ⟨u, hu, hui, e, hue, hye⟩ := hfoot y true hy
  obtain ⟨v, hv, hvi, f, hvf, hzf⟩ := hfoot z false hz
  obtain ⟨x, hx, hxe, hxf⟩ := h e f hye hzf
  obtain ⟨p, hp, hpi, hpf⟩ := hu.exists_common (hmin ⟨x, hx.1⟩ hx) hui hue hxe
    (show F ⟨x, hx.1⟩ (.inl f) ≠ 0 from hxf)
  obtain ⟨q, hq, hqi, hqj⟩ := hp.exists_common hv hpi hpf hvf hvi
  obtain ⟨w, rfl⟩ := hq.1
  have hwa : a w ≠ 0 := hqi
  have hwb : b w ≠ 0 := hqj
  refine ⟨w, ⟨w.2, fun h ↦ hwa ?_, fun t ht ht0 hs ↦ ?_⟩, eq_one_of_ne_zero hwa,
    eq_one_of_ne_zero hwb⟩
  · rw [show w = 0 from Subtype.ext h, map_zero]
  · refine congrArg Subtype.val (hinj ⟨t, ht⟩ w (hq.2.2 _ ⟨_, rfl⟩ (fun h ↦ ht0 ?_) ?_))
    · exact congrArg Subtype.val (hinj ⟨t, ht⟩ 0 (h.trans (map_zero F).symm))
    · rintro (i | i | i) hi
      · exact hs hi
      · exact hwb
      · exact hwa

/-- Let any two coordinates of cycles lie in a common minimal cycle. A linear map `o` on the cycles
is zero if it vanishes on the minimal cycles `z` with `w z = 0` and, unless `w` is zero, on one cycle
`z` with `w z = 1`. -/
theorem eq_zero_of_isMinimalCycle {o w : Z →ₗ[ZMod 2] ZMod 2}
    (h : ∀ (y z : Z) (e f : E), y.1 e ≠ 0 → z.1 f ≠ 0 →
      ∃ x, IsMinimalCycle Z x ∧ x e ≠ 0 ∧ x f ≠ 0)
    (h₀ : ∀ z : Z, IsMinimalCycle Z z.1 → w z = 0 → o z = 0)
    (h₁ : w ≠ 0 → ∃ z : Z, w z = 1 ∧ o z = 0) : o = 0 := by
  by_contra ho
  obtain ⟨y, hy⟩ : ∃ y, o y ≠ 0 := by
    by_contra! h
    exact ho (LinearMap.ext h)
  obtain ⟨z, hz⟩ : ∃ z, (w + o) z ≠ 0 := by
    by_cases hw : w = 0
    · exact ⟨y, by simpa [hw] using hy⟩
    · obtain ⟨z, hz, hoz⟩ := h₁ hw
      exact ⟨z, by simp [hz, hoz]⟩
  obtain ⟨x, hx, hox, hwx⟩ := exists_isMinimalCycle_forall_eq_one hy hz (h y z)
  refine one_ne_zero (hox.symm.trans (h₀ x hx ?_))
  simpa [hox] using hwx

end HandleCalculus.Gompf
