/-
Division closures of subgroups in a division ring and their spans over normal subgroups.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Division closures with independent cosets

Let `ι : Γ →* D` be a homomorphism of a group into a division ring, and for a subgroup `H` let
`divClosure ι H` be the least sub-division ring containing the image of `H`.  We assume throughout
that elements in distinct left cosets of a subgroup are linearly independent over its division
closure, as they are in a ring of Malcev–Neumann series of a bi-ordered group.

For `N` normalised by `H` the ring `cosetSpan ι N H` is spanned by the image of `H` over the
division closure of `N`.  If `H ⧸ N` is finite it is the whole division closure of `H`; if it is
abelian every element of the division closure is a quotient of two of its elements.

## Main results

* `VirtualFibring.exists_sum_eq_of_finite`: the expansion over finitely many representatives.
* `VirtualFibring.exists_mul_eq_mul`: the Ore condition for an abelian quotient, by counting
  dimensions in boxes of polynomial growth.
* `VirtualFibring.exists_eq_mul_inv`: elements of the division closure are quotients.
-/

open MulOpposite
open scoped Pointwise

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] (ι : Γ →* D)

/-- The least sub-division ring containing the image of the subgroup `H`. -/
def divClosure (H : Subgroup Γ) : Subfield D :=
  Subfield.closure (ι '' H)

/-- Elements in distinct left cosets of every subgroup are linearly independent, from the left,
over its division closure. -/
def CosetIndependent : Prop :=
  ∀ (H : Subgroup Γ) (s : Finset Γ) (x : Γ → D), (∀ g ∈ s, x g ∈ divClosure ι H) →
    (∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ H → g = g') → ∑ g ∈ s, ι g * x g = 0 → ∀ g ∈ s, x g = 0

variable {ι}

theorem map_ne_zero_of_group (g : Γ) : ι g ≠ 0 := (ι.toHomUnits g).ne_zero

theorem inv_map_eq (g : Γ) : (ι g)⁻¹ = ι g⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])

theorem map_mem_divClosure {H : Subgroup Γ} {g : Γ} (hg : g ∈ H) : ι g ∈ divClosure ι H :=
  Subfield.subset_closure ⟨g, hg, rfl⟩

theorem divClosure_mono {H H' : Subgroup Γ} (h : H ≤ H') : divClosure ι H ≤ divClosure ι H' :=
  Subfield.closure_le.2 fun _ ⟨_, hg, hx⟩ => hx ▸ map_mem_divClosure (h hg)

/-- Conjugation carries the division closure of a subgroup into that of its conjugate. -/
theorem conj_mem_divClosure {N N' : Subgroup Γ} {g : Γ} (hg : ∀ n ∈ N, g * n * g⁻¹ ∈ N') {x : D}
    (hx : x ∈ divClosure ι N) : ι g * x * ι g⁻¹ ∈ divClosure ι N' := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rw [← map_mul, ← map_mul]
    exact map_mem_divClosure (hg n hn)
  | one =>
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
    exact one_mem _
  | add x y _ _ hx hy => simpa [mul_add, add_mul] using add_mem hx hy
  | neg x _ hx => simpa using neg_mem hx
  | inv x _ hx =>
    have e : ι g * x⁻¹ * ι g⁻¹ = (ι g * x * ι g⁻¹)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_map_eq g⁻¹, inv_inv, inv_map_eq g, mul_assoc]
    rw [e]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    have e : ι g * (x * y) * ι g⁻¹ = ι g * x * ι g⁻¹ * (ι g * y * ι g⁻¹) := by
      have h1 : ι g⁻¹ * ι g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      simp only [mul_assoc, reassoc_of_mul_eq h1]
    rw [e]
    exact mul_mem hx hy
where
  reassoc_of_mul_eq {a b : D} (h : a * b = 1) {c : D} : a * (b * c) = c := by
    rw [← mul_assoc, h, one_mul]

/-- The subgroup `N` is normalised by every element of `H`. -/
def NormalisedBy (N H : Subgroup Γ) : Prop :=
  ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N

/-- An element of the division closure of `N` moves to the right past an element of `H`. -/
theorem exists_mul_comm_of_normalisedBy {N H : Subgroup Γ} (hN : NormalisedBy N H) {h : Γ}
    (hh : h ∈ H) {a : D} (ha : a ∈ divClosure ι N) :
    ∃ b ∈ divClosure ι N, a * ι h = ι h * b := by
  refine ⟨ι h⁻¹ * a * ι h, ?_, ?_⟩
  · simpa using conj_mem_divClosure (g := h⁻¹)
      (fun n hn => hN h⁻¹ (H.inv_mem hh) n hn) ha
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

variable (ι)

/-- The terms of `cosetSpan`. -/
def cosetTerms (N : Subgroup Γ) (P : Set Γ) : Set D :=
  {x | ∃ h ∈ P, ∃ a ∈ divClosure ι N, x = ι h * a}

/-- The sums of elements `ι h * a` with `h ∈ H` and `a` in the division closure of `N`. -/
def cosetSpan (N H : Subgroup Γ) : AddSubgroup D :=
  AddSubgroup.closure (cosetTerms ι N H)

variable {ι}

theorem mem_cosetSpan_of {N H : Subgroup Γ} {h : Γ} (hh : h ∈ H) {a : D}
    (ha : a ∈ divClosure ι N) : ι h * a ∈ cosetSpan ι N H :=
  AddSubgroup.subset_closure ⟨h, hh, a, ha, rfl⟩

theorem map_mem_cosetSpan {N H : Subgroup Γ} {h : Γ} (hh : h ∈ H) : ι h ∈ cosetSpan ι N H := by
  simpa using mem_cosetSpan_of (ι := ι) (N := N) hh (one_mem _)

theorem cosetSpan_le_divClosure {N H : Subgroup Γ} (hle : N ≤ H) {x : D}
    (hx : x ∈ cosetSpan ι N H) : x ∈ divClosure ι H := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, a, ha, rfl⟩ := hx
    exact mul_mem (map_mem_divClosure hh) (divClosure_mono hle ha)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx

theorem mul_mem_cosetSpan {N H : Subgroup Γ} (hN : NormalisedBy N H) {x y : D}
    (hx : x ∈ cosetSpan ι N H) (hy : y ∈ cosetSpan ι N H) : x * y ∈ cosetSpan ι N H := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨h, hh, b, hb, rfl⟩ := hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, a, ha, rfl⟩ := hx
      obtain ⟨a', ha', e⟩ := exists_mul_comm_of_normalisedBy hN hh ha
      have e' : ι g * a * (ι h * b) = ι (g * h) * (a' * b) := by
        rw [mul_assoc, ← mul_assoc a, e, map_mul, mul_assoc, mul_assoc]
      rw [e']
      exact mem_cosetSpan_of (H.mul_mem hg hh) (mul_mem ha' hb)
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | neg u _ hu => rw [neg_mul]; exact neg_mem hu
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | neg u _ hu => rw [mul_neg]; exact neg_mem hu

theorem one_mem_cosetSpan {N H : Subgroup Γ} : (1 : D) ∈ cosetSpan ι N H := by
  simpa using map_mem_cosetSpan (ι := ι) (N := N) H.one_mem

variable (ι) in
/-- `D` as a vector space, from the right, over the division closure of `N`. -/
noncomputable abbrev rightModule (N : Subgroup Γ) : Module (divClosure ι N)ᵐᵒᵖ D :=
  Module.compHom D (RingHom.op (divClosure ι N).subtype)

/-- A finite set of representatives of the cosets met by `H` spans `cosetSpan` from the right. -/
theorem cosetSpan_le_span {N H : Subgroup Γ} (T : Finset Γ) (hT : ∀ h ∈ H, ∃ t ∈ T, t⁻¹ * h ∈ N)
    {x : D} (hx : x ∈ cosetSpan ι N H) :
    let _ := rightModule ι N
    x ∈ Submodule.span (divClosure ι N)ᵐᵒᵖ (ι '' T) := by
  let _ := rightModule ι N
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, a, ha, rfl⟩ := hx
    obtain ⟨t, ht, htn⟩ := hT h hh
    have e : ι h * a = (op (⟨ι (t⁻¹ * h) * a, mul_mem (map_mem_divClosure htn) ha⟩ :
        divClosure ι N)) • ι t := by
      change _ = ι t * (ι (t⁻¹ * h) * a)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | neg u _ hu => exact neg_mem hu

/-- If `H` meets finitely many cosets of `N`, the span is closed under inverses. -/
theorem inv_mem_cosetSpan_of_finite {N H : Subgroup Γ} (hN : NormalisedBy N H) (T : Finset Γ)
    (hT : ∀ h ∈ H, ∃ t ∈ T, t⁻¹ * h ∈ N) {x : D}
    (hx : x ∈ cosetSpan ι N H) : x⁻¹ ∈ cosetSpan ι N H := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  let _ := rightModule ι N
  let V : Submodule (divClosure ι N)ᵐᵒᵖ D :=
    { carrier := cosetSpan ι N H
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun c y hy => mul_mem_cosetSpan hN hy (by
        simpa using mem_cosetSpan_of (ι := ι) H.one_mem c.unop.2) }
  have hV : V ≤ Submodule.span (divClosure ι N)ᵐᵒᵖ (ι '' T) := fun y hy =>
    cosetSpan_le_span T hT hy
  have : FiniteDimensional (divClosure ι N)ᵐᵒᵖ (Submodule.span (divClosure ι N)ᵐᵒᵖ (ι '' T)) :=
    Module.Finite.span_of_finite _ (T.finite_toSet.image _)
  have : FiniteDimensional (divClosure ι N)ᵐᵒᵖ V := Submodule.finiteDimensional_of_le hV
  let L : V →ₗ[(divClosure ι N)ᵐᵒᵖ] V :=
    { toFun := fun y => ⟨x * y, mul_mem_cosetSpan hN hx y.2⟩
      map_add' := fun y z => Subtype.ext (mul_add x (y : D) z)
      map_smul' := fun c y => Subtype.ext (mul_assoc x (y : D) _).symm }
  have hinj : Function.Injective L := fun y z h =>
    Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨1, one_mem_cosetSpan⟩
  rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)]
  exact y.2

/-- If `H` meets finitely many cosets of `N`, the span is the whole division closure of `H`. -/
theorem mem_cosetSpan_iff_of_finite {N H : Subgroup Γ} (hle : N ≤ H) (hN : NormalisedBy N H)
    (T : Finset Γ) (hT : ∀ h ∈ H, ∃ t ∈ T, t⁻¹ * h ∈ N) {x : D} :
    x ∈ cosetSpan ι N H ↔ x ∈ divClosure ι H := by
  refine ⟨cosetSpan_le_divClosure hle, fun hx => ?_⟩
  induction hx using Subfield.closure_induction with
  | mem x hx => obtain ⟨h, hh, rfl⟩ := hx; exact map_mem_cosetSpan hh
  | one => exact one_mem_cosetSpan
  | add u v _ _ hu hv => exact add_mem hu hv
  | neg u _ hu => exact neg_mem hu
  | inv u _ hu => exact inv_mem_cosetSpan_of_finite hN T hT hu
  | mul u v _ _ hu hv => exact mul_mem_cosetSpan hN hu hv

/-- Every element of the span is a sum over finitely many elements in distinct cosets. -/
theorem exists_sum_eq {N : Subgroup Γ} {P : Set Γ} {x : D}
    (hx : x ∈ AddSubgroup.closure (cosetTerms ι N P)) :
    ∃ (s : Finset Γ) (a : Γ → D), (∀ g ∈ s, g ∈ P) ∧ (∀ g ∈ s, a g ∈ divClosure ι N) ∧
      (∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ N → g = g') ∧ ∑ g ∈ s, ι g * a g = x := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, a, ha, rfl⟩ := hx
    exact ⟨{h}, fun _ => a, by simp [hh], by simp [ha], by simp, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp, by simp, by simp⟩
  | neg u _ hu =>
    obtain ⟨s, a, hs, ha, hd, rfl⟩ := hu
    exact ⟨s, -a, hs, fun g hg => neg_mem (ha g hg), hd, by simp⟩
  | add u v hu' hv' hu hv =>
    obtain ⟨s, a, hs, ha, hd, rfl⟩ := hu
    obtain ⟨t, b, ht, hb, hd', rfl⟩ := hv
    clear hd' hu' hv'
    induction t using Finset.induction_on with
    | empty => exact ⟨s, a, hs, ha, hd, by simp⟩
    | insert g t hg ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at ht hb
      obtain ⟨r, c, hr, hc, hdr, he⟩ := ih ht.2 hb.2
      rw [Finset.sum_insert hg]
      by_cases h : ∃ f ∈ r, f⁻¹ * g ∈ N
      · obtain ⟨f, hf, hfg⟩ := h
        refine ⟨r, Function.update c f (c f + ι (f⁻¹ * g) * b g), hr, fun k hk => ?_, hdr, ?_⟩
        · rcases eq_or_ne k f with rfl | hkf
          · rw [Function.update_self]
            exact add_mem (hc _ hk) (mul_mem (map_mem_divClosure hfg) hb.1)
          · rw [Function.update_of_ne hkf]
            exact hc _ hk
        · rw [← Finset.add_sum_erase r _ hf, Function.update_self, mul_add, ← mul_assoc,
            ← map_mul, mul_inv_cancel_left]
          rw [Finset.sum_congr rfl (g := fun k => ι k * c k) fun k hk => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
          rw [← Finset.add_sum_erase r _ hf] at he
          rw [add_right_comm, he]
          abel
      · have hgr : g ∉ r := fun hgr => h ⟨g, hgr, by simp⟩
        refine ⟨insert g r, Function.update c g (b g), ?_, ?_, ?_, ?_⟩
        · simpa [ht.1] using hr
        · intro k hk
          rcases eq_or_ne k g with rfl | hkg
          · rw [Function.update_self]; exact hb.1
          · rw [Function.update_of_ne hkg]; exact hc _ (Finset.mem_of_mem_insert_of_ne hk hkg)
        · intro k hk k' hk' hkk
          rw [Finset.mem_insert] at hk hk'
          rcases hk with hk | hk <;> rcases hk' with hk' | hk'
          · rw [hk, hk']
          · exact absurd ⟨k', hk', by simpa [hk] using N.inv_mem hkk⟩ h
          · exact absurd ⟨k, hk, hk' ▸ hkk⟩ h
          · exact hdr k hk k' hk' hkk
        · rw [Finset.sum_insert hgr, Function.update_self,
            Finset.sum_congr rfl (g := fun k => ι k * c k) fun k hk => by
              rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hgr)], he]
          abel

/-- If `H` meets finitely many cosets of `N`, every element of its division closure expands over
any system of representatives. -/
theorem exists_sum_eq_of_finite {N H : Subgroup Γ} (hle : N ≤ H) (hN : NormalisedBy N H)
    (T : Finset Γ) (hT : ∀ h ∈ H, ∃ t ∈ T, t⁻¹ * h ∈ N) {x : D}
    (hx : x ∈ divClosure ι H) :
    ∃ a : Γ → D, (∀ t, a t ∈ divClosure ι N) ∧ ∑ t ∈ T, ι t * a t = x := by
  classical
  have hx' := (mem_cosetSpan_iff_of_finite hle hN T hT).2 hx
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, b, hb, rfl⟩ := hx
    obtain ⟨t, ht, htn⟩ := hT h hh
    refine ⟨fun k => if k = t then ι (t⁻¹ * h) * b else 0, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [mul_mem (map_mem_divClosure htn) hb, zero_mem _]
    · simp [mul_ite, Finset.sum_ite_eq', ht, ← mul_assoc, ← map_mul]
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨a + b, fun t => add_mem (ha t) (hb t), by simp [mul_add, Finset.sum_add_distrib]⟩
  | neg u _ hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨-a, fun t => neg_mem (ha t), by simp⟩

/-- Expansions over elements in distinct cosets are unique. -/
theorem CosetIndependent.coeff_unique (hι : CosetIndependent ι) {N : Subgroup Γ} {s : Finset Γ}
    (hs : ∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ N → g = g') {a b : Γ → D}
    (ha : ∀ g ∈ s, a g ∈ divClosure ι N) (hb : ∀ g ∈ s, b g ∈ divClosure ι N)
    (h : ∑ g ∈ s, ι g * a g = ∑ g ∈ s, ι g * b g) {g : Γ} (hg : g ∈ s) : a g = b g :=
  sub_eq_zero.1 (hι N s (fun g => a g - b g) (fun g hg => sub_mem (ha g hg) (hb g hg)) hs
    (by simp [mul_sub, h]) g hg)

/-- In a commutative monoid some power of a finite set is less than doubled by the next. -/
theorem exists_card_pow_succ_lt {A : Type*} [CommMonoid A] [DecidableEq A] (S : Finset A) : ∃ n : ℕ, (S ^ (n + 1)).card < 2 * (S ^ n).card := by
  by_contra! h
  have hlow : ∀ n, 2 ^ n ≤ (S ^ n).card := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact le_trans (by omega) (h n)
  have hup : ∀ n, (S ^ n).card ≤ (n + 1) ^ S.card := fun n => by
    have hsub : S ^ n ⊆ Finset.univ.image
        (fun e : S → Fin (n + 1) => ∏ x : S, (x : A) ^ (e x : ℕ)) := by
      induction n with
      | zero =>
        intro a ha
        rw [pow_zero, Finset.mem_one] at ha
        exact Finset.mem_image.2 ⟨fun _ => 0, Finset.mem_univ _, by simp [ha]⟩
      | succ n ih =>
        intro a ha
        rw [pow_succ, Finset.mem_mul] at ha
        obtain ⟨b, hb, c, hc, rfl⟩ := ha
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (ih hb)
        refine Finset.mem_image.2 ⟨fun x => ⟨(e x : ℕ) + if x = ⟨c, hc⟩ then 1 else 0, ?_⟩,
          Finset.mem_univ _, ?_⟩
        · have := (e x).2
          split_ifs <;> omega
        · simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero]
          rw [Fintype.prod_ite_eq']
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt S.card (one_lt_two (α := ℝ))).comp
    (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have h1 : ((2 : ℝ) ^ n) ≤ ((n : ℝ) + 1) ^ S.card := by exact_mod_cast (hlow n).trans (hup n)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn
  rw [div_lt_iff₀ (by positivity), pow_succ] at hn
  linarith

/-- **Ore condition**: if `H ⧸ N` is abelian, two elements of the span, one of them not zero,
have a common nonzero right multiple in the span. -/
theorem exists_mul_eq_mul (hι : CosetIndependent ι) {N H : Subgroup Γ}
    (hN : NormalisedBy N H) (hab : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ N) {p q : D}
    (hp : p ∈ cosetSpan ι N H) (hq : q ∈ cosetSpan ι N H) (hq0 : q ≠ 0) :
    ∃ a ∈ cosetSpan ι N H, ∃ b ∈ cosetSpan ι N H, a ≠ 0 ∧ p * a = q * b := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨1, one_mem_cosetSpan, 0, zero_mem _, one_ne_zero, by simp⟩
  let _ := rightModule ι N
  set N' := N.subgroupOf H
  have : N'.Normal := ⟨fun n hn h => hN h h.2 n hn⟩
  let _ : CommGroup (H ⧸ N') :=
    { (inferInstance : Group (H ⧸ N')) with
      mul_comm := fun x y => by
        induction x using QuotientGroup.induction_on with | _ a => ?_
        induction y using QuotientGroup.induction_on with | _ b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := hab (b : Γ)⁻¹ (H.inv_mem b.2) (a : Γ)⁻¹ (H.inv_mem a.2)
        simpa [N', Subgroup.mem_subgroupOf, mul_assoc] using this }
  let π : H →* H ⧸ N' := QuotientGroup.mk' N'
  let r : H ⧸ N' → Γ := fun c => (Quotient.out c : H)
  have hr : ∀ c, r c ∈ H := fun c => (Quotient.out c : H).2
  have hπr : ∀ c, π ⟨r c, hr c⟩ = c := fun c => QuotientGroup.out_eq' c
  have hdiff : ∀ c c', (r c)⁻¹ * r c' ∈ N → c = c' := fun c c' h => by
    rw [← hπr c, ← hπr c']
    exact QuotientGroup.eq.2 h
  obtain ⟨s, a, hs, ha, -, rfl⟩ := exists_sum_eq hp
  obtain ⟨t, b, ht, hb, -, rfl⟩ := exists_sum_eq hq
  set S : Finset (H ⧸ N') := insert 1
    ((s.attach.image fun g => π ⟨g.1, hs g.1 g.2⟩) ∪ t.attach.image fun g => π ⟨g.1, ht g.1 g.2⟩)
  obtain ⟨n, hn'⟩ := exists_card_pow_succ_lt S
  have hn : (S ^ (n + 1)).card < 2 * (S ^ n).card := hn'
  -- products with representatives of `S ^ n` lie over representatives of `S ^ (n + 1)`
  have key : ∀ (u : Finset Γ) (d : Γ → D) (hu : ∀ g ∈ u, g ∈ H),
      (∀ g ∈ u, d g ∈ divClosure ι N) → (∀ g (hg : g ∈ u), π ⟨g, hu g hg⟩ ∈ S) →
      ∀ c ∈ S ^ n, (∑ g ∈ u, ι g * d g) * ι (r c) ∈
        Submodule.span (divClosure ι N)ᵐᵒᵖ (((S ^ (n + 1)).image fun c => ι (r c)) : Set D) := by
    intro u d hu hd hS c hc
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun g hg => ?_
    obtain ⟨d', hd', e⟩ := exists_mul_comm_of_normalisedBy hN (hr c) (hd g hg)
    let c' : H ⧸ N' := π ⟨g, hu g hg⟩ * c
    have hc' : c' ∈ S ^ (n + 1) := by
      rw [pow_succ']
      exact Finset.mul_mem_mul (hS g hg) hc
    have hmem : (r c')⁻¹ * (g * r c) ∈ N := by
      have he : π ⟨r c', hr c'⟩ = π (⟨g, hu g hg⟩ * ⟨r c, hr c⟩) := by
        rw [map_mul, hπr, hπr]
      exact (QuotientGroup.eq (s := N')).1 he
    have e' : ι g * d g * ι (r c) =
        (op (⟨ι ((r c')⁻¹ * (g * r c)) * d', mul_mem (map_mem_divClosure hmem) hd'⟩ :
          divClosure ι N)) • ι (r c') := by
      change _ = ι (r c') * (ι ((r c')⁻¹ * (g * r c)) * d')
      rw [mul_assoc, e, ← mul_assoc, ← map_mul, ← mul_assoc (ι (r c')), ← map_mul,
        mul_inv_cancel_left]
    rw [e']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hc'))
  set p := ∑ g ∈ s, ι g * a g
  set q := ∑ g ∈ t, ι g * b g
  let v : ↥(S ^ n) ⊕ ↥(S ^ n) → D := Sum.elim (fun c => p * ι (r c)) fun c => q * ι (r c)
  have hdep : ¬ LinearIndependent (divClosure ι N)ᵐᵒᵖ v := by
    intro hli
    let W := Submodule.span (divClosure ι N)ᵐᵒᵖ
      (((S ^ (n + 1)).image fun c => ι (r c)) : Set D)
    have hW : ∀ i, v i ∈ W := by
      rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · exact key s a hs ha (fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩))) c hc
      · exact key t b ht hb (fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩))) c hc
    have : FiniteDimensional (divClosure ι N)ᵐᵒᵖ W := Module.Finite.span_of_finite _
      (Finset.finite_toSet _)
    have h1 : (LinearIndependent (divClosure ι N)ᵐᵒᵖ fun i => (⟨v i, hW i⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h2 := h1.fintype_card_le_finrank
    have h3 : Module.finrank (divClosure ι N)ᵐᵒᵖ W ≤
        ((S ^ (n + 1)).image fun c => ι (r c)).card := finrank_span_finset_le_card _
    have h4 := Finset.card_image_le (s := S ^ (n + 1)) (f := fun c => ι (r c))
    rw [Fintype.card_sum, Fintype.card_coe] at h2
    omega
  obtain ⟨f, hf0, i, hfi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let A := ∑ c : ↥(S ^ n), ι (r c) * ((f (Sum.inl c)).unop : D)
  let B := ∑ c : ↥(S ^ n), ι (r c) * ((f (Sum.inr c)).unop : D)
  have hA : A ∈ cosetSpan ι N H :=
    AddSubgroup.sum_mem _ fun c _ => mem_cosetSpan_of (hr _) (f (Sum.inl c)).unop.2
  have hB : B ∈ cosetSpan ι N H :=
    AddSubgroup.sum_mem _ fun c _ => mem_cosetSpan_of (hr _) (f (Sum.inr c)).unop.2
  have hAB : p * A + q * B = 0 := by
    rw [← hf0, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm)
      (Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm)
  refine ⟨A, hA, -B, neg_mem hB, fun hA0 => ?_, by rw [mul_neg, eq_neg_iff_add_eq_zero, hAB]⟩
  have hB0 : B = 0 := by
    rw [hA0, mul_zero, zero_add] at hAB
    exact (mul_eq_zero.1 hAB).resolve_left hq0
  -- distinct representatives are independent
  have zero_of : ∀ d : ↥(S ^ n) → divClosure ι N,
      ∑ c : ↥(S ^ n), ι (r c) * (d c : D) = 0 → ∀ c, (d c : D) = 0 := by
    intro d hd c
    let d' : Γ → D := fun g => ∑ c : ↥(S ^ n), if r c = g then (d c : D) else 0
    have hinj : ∀ c c' : ↥(S ^ n), r c = r c' → c = c' := fun c c' h =>
      Subtype.ext (hdiff _ _ (by rw [h, inv_mul_cancel]; exact N.one_mem))
    have hd' : ∀ c : ↥(S ^ n), d' (r c) = (d c : D) := fun c =>
      (Finset.sum_eq_single c (fun c' _ hne => if_neg fun h => hne (hinj c' c h))
        fun h => (h (Finset.mem_univ c)).elim).trans (if_pos rfl)
    have := hι N (Finset.univ.image fun c : ↥(S ^ n) => r c) d'
      (fun g hg => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
        rw [hd']; exact (d c).2)
      (fun g hg g' hg' h => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hg'
        rw [hdiff _ _ h])
      (by
        rw [Finset.sum_image fun c _ c' _ h => hinj c c' h]
        simpa [hd'] using hd)
      (r c) (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    rwa [hd'] at this
  refine hfi (MulOpposite.unop_injective (Subtype.ext ?_))
  rcases i with c | c
  · exact zero_of (fun c => (f (Sum.inl c)).unop) hA0 c
  · exact zero_of (fun c => (f (Sum.inr c)).unop) hB0 c

/-- If `H ⧸ N` is abelian, the division closure of `H` consists of quotients from the span. -/
theorem exists_eq_mul_inv (hι : CosetIndependent ι) {N H : Subgroup Γ}
    (hN : NormalisedBy N H) (hab : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ N) {x : D}
    (hx : x ∈ divClosure ι H) :
    ∃ p ∈ cosetSpan ι N H, ∃ q ∈ cosetSpan ι N H, q ≠ 0 ∧ x = p * q⁻¹ := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    exact ⟨ι h, map_mem_cosetSpan hh, 1, one_mem_cosetSpan, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem_cosetSpan, 1, one_mem_cosetSpan, one_ne_zero, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hu
    obtain ⟨p', hp', q', hq', hq'0, rfl⟩ := hv
    obtain ⟨a, ha, b, hb, ha0, he⟩ := exists_mul_eq_mul hι hN hab hq hq' hq'0
    have hb0 : b ≠ 0 := fun h => mul_ne_zero hq0 ha0 (by rw [he, h, mul_zero])
    refine ⟨p * a + p' * b, add_mem (mul_mem_cosetSpan hN hp ha) (mul_mem_cosetSpan hN hp' hb),
      q * a, mul_mem_cosetSpan hN hq ha, mul_ne_zero hq0 ha0, ?_⟩
    have e1 : p * a * (q * a)⁻¹ = p * q⁻¹ := by
      rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ ha0]
    have e2 : p' * b * (q * a)⁻¹ = p' * q'⁻¹ := by
      rw [he, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hb0]
    rw [add_mul, e1, e2]
  | neg u _ hu =>
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hu
    exact ⟨-p, neg_mem hp, q, hq, hq0, (neg_mul _ _).symm⟩
  | inv u _ hu =>
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hu
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨0, zero_mem _, 1, one_mem_cosetSpan, one_ne_zero, by simp⟩
    · exact ⟨q, hq, p, hp, hp0, by rw [mul_inv_rev, inv_inv]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hu
    obtain ⟨p', hp', q', hq', hq'0, rfl⟩ := hv
    obtain ⟨a, ha, b, hb, ha0, he⟩ := exists_mul_eq_mul hι hN hab hp' hq hq0
    refine ⟨p * b, mul_mem_cosetSpan hN hp hb, q' * a, mul_mem_cosetSpan hN hq' ha,
      mul_ne_zero hq'0 ha0, ?_⟩
    have hpb : q⁻¹ * p' = b * a⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ ha0, mul_assoc, he, inv_mul_cancel_left₀ hq0]
    rw [mul_inv_rev, mul_assoc p, ← mul_assoc q⁻¹, hpb, mul_assoc p, mul_assoc b]

end VirtualFibring
