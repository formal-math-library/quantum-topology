/-
A fixed point for a group with a cut that is nested with its translates.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.Linarith

/-!
# Shifted sides of a nested cut

Let a set `C` of elements of a group `Q`, infinite with infinite complement, be nested with all
its translates, only finitely many of which separate two given elements.  Some element of
infinite order then shifts `C` strictly into itself.  If every element of infinite order fixes
exactly one point of a `Q`-set, elements with a common such point are commensurable, and these
points fall into finitely many orbits, then all elements that shift a translate of `C` fix the
same point, and so it is fixed by the whole group.

## Main result

* `ShiftedSides.exists_forall_smul_eq_self`
-/

open Set
open scoped Pointwise

namespace ShiftedSides

variable {Q : Type*} [Group Q] {C K D : Set Q} {c d h z : Q}

/-- The element `h` carries `K` or its complement strictly into itself. -/
private def Shifts (h : Q) (K : Set Q) : Prop :=
  h • K ⊂ K ∨ h • Kᶜ ⊂ Kᶜ

private theorem smul_ssubset_smul_iff {A B : Set Q} (a : Q) : a • A ⊂ a • B ↔ A ⊂ B :=
  and_congr smul_set_subset_smul_set_iff (not_congr smul_set_subset_smul_set_iff)

private theorem zpow_smul_strictAnti (hK : h • K ⊂ K) :
    StrictAnti fun n : ℤ => h ^ n • K := by
  refine strictAnti_int_of_succ_lt fun n => ?_
  rw [zpow_add_one, mul_smul]
  exact (smul_ssubset_smul_iff _).2 hK

private theorem zpow_smul_subset (hK : h • K ⊂ K) {m n : ℤ} (hmn : m ≤ n) :
    h ^ n • K ⊆ h ^ m • K :=
  (zpow_smul_strictAnti hK).antitone hmn

private theorem not_isOfFinOrder (hK : h • K ⊂ K) : ¬IsOfFinOrder h := by
  rw [← injective_zpow_iff_not_isOfFinOrder]
  exact fun m n hmn => (zpow_smul_strictAnti hK).injective (congrArg (· • K) hmn)

private theorem smul_compl_ssubset_iff : h • Kᶜ ⊂ Kᶜ ↔ K ⊂ h • K := by
  rw [smul_set_compl]
  exact compl_lt_compl_iff_lt

private theorem inv_smul_ssubset_iff : h⁻¹ • K ⊂ K ↔ K ⊂ h • K := by
  rw [← smul_ssubset_smul_iff h, smul_inv_smul]

private theorem Shifts.not_isOfFinOrder (hK : Shifts h K) : ¬IsOfFinOrder h :=
  hK.elim ShiftedSides.not_isOfFinOrder ShiftedSides.not_isOfFinOrder

private theorem Shifts.zpow (hK : Shifts h K) {n : ℤ} (hn : n ≠ 0) : Shifts (h ^ n) K := by
  have key : ∀ {L : Set Q}, h • L ⊂ L → h ^ n • L ⊂ L ∨ h ^ n • Lᶜ ⊂ Lᶜ := by
    intro L hL
    rcases lt_or_gt_of_ne hn with hn | hn <;> have hlt := zpow_smul_strictAnti hL hn <;>
      simp only [zpow_zero, one_smul] at hlt
    · exact .inr (smul_compl_ssubset_iff.2 hlt)
    · exact .inl hlt
  rcases hK with hK | hK
  · exact key hK
  · simpa [Shifts, or_comm] using key hK

private theorem Shifts.conj (hK : Shifts h K) (q : Q) : Shifts (q * h * q⁻¹) (q • K) := by
  have hL : ∀ L : Set Q, h • L ⊂ L → (q * h * q⁻¹) • q • L ⊂ q • L := by
    intro L hL
    rw [smul_smul, inv_mul_cancel_right, mul_smul]
    exact (smul_ssubset_smul_iff q).2 hL
  refine hK.imp (hL K) fun hK => ?_
  rw [← smul_set_compl]
  exact hL _ hK

/-- Nestedness of two sets. -/
private def Nested (A B : Set Q) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = univ

omit [Group Q] in
private theorem Nested.compl_left {A B : Set Q} (hAB : Nested A B) : Nested Aᶜ B := by
  rcases hAB with hd | hl | hr | hu
  · exact .inr (.inr (.inl (subset_compl_iff_disjoint_left.2 hd)))
  · exact .inr (.inr (.inr (eq_univ_of_forall fun x =>
      (em (x ∈ A)).elim (fun hx => .inr (hl hx)) .inl)))
  · exact .inl (disjoint_compl_left_iff_subset.2 hr)
  · exact .inr (.inl fun x hx => ((hu ▸ mem_univ x : x ∈ A ∪ B)).resolve_left hx)

private theorem nested_smul (hnest : ∀ q : Q, Nested C (q • C)) (a b : Q) :
    Nested (a • C) (b • C) := by
  have hb : b • C = a • (a⁻¹ * b) • C := by rw [smul_smul, mul_inv_cancel_left]
  rw [hb]
  rcases hnest (a⁻¹ * b) with hd | hl | hr | hu
  · exact .inl (disjoint_image_of_injective (MulAction.injective a) hd)
  · exact .inr (.inl (smul_set_mono hl))
  · exact .inr (.inr (.inl (smul_set_mono hr)))
  · exact .inr (.inr (.inr (by rw [← smul_set_union, hu, smul_set_univ])))

section Translates

variable (hsep : ∀ x y : Q,
  {q : Q | (x ∈ q • C ∧ y ∉ q • C) ∨ (y ∈ q • C ∧ x ∉ q • C)}.Finite)
include hsep

private theorem finite_separating (k x y : Q) :
    {q : Q | (x ∈ q • k • C ∧ y ∉ q • k • C) ∨ (y ∈ q • k • C ∧ x ∉ q • k • C)}.Finite := by
  refine ((hsep x y).preimage (mul_left_injective k).injOn).subset fun q hq => ?_
  simpa [smul_smul] using hq

/-- A shifted translate leaves every element behind and swallows every element. -/
private theorem exists_notMem_and_mem (k : Q) (hh : h • k • C ⊂ k • C) (y : Q) :
    (∃ n : ℤ, y ∉ h ^ n • k • C) ∧ ∃ n : ℤ, y ∈ h ^ n • k • C := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 (not_isOfFinOrder hh)
  obtain ⟨x, hx, hx'⟩ := exists_of_ssubset hh
  constructor <;> by_contra! hy
  · refine infinite_of_injective_forall_mem
      (f := fun n : ℕ => h ^ ((n : ℤ) + 1)) ?_ (fun n => Or.inr ⟨hy _, fun hn => hx' ?_⟩)
      (finite_separating hsep k x y)
    · intro m n hmn
      simpa using hinj hmn
    · have := zpow_smul_subset hh (show (1 : ℤ) ≤ (n : ℤ) + 1 by omega) hn
      rwa [zpow_one] at this
  · refine infinite_of_injective_forall_mem
      (f := fun n : ℕ => h ^ (-(n : ℤ))) ?_ (fun n => Or.inl ⟨?_, hy _⟩)
      (finite_separating hsep k x y)
    · intro m n hmn
      simpa using hinj hmn
    · have := zpow_smul_subset hh (show -(n : ℤ) ≤ 0 by omega) (by simpa using hx)
      exact this

/-- The stabiliser of an infinite proper set with the separation property is finite. -/
private theorem finite_setOf_smul_eq (hne : C.Nonempty) (hne' : Cᶜ.Nonempty) :
    {q : Q | q • C = C}.Finite := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro hne hne'
  refine (hsep x y).subset fun q (hq : q • C = C) => .inl ⟨?_, ?_⟩
  · rwa [hq]
  · rwa [hq]

variable (hC : C.Infinite) (hC' : Cᶜ.Infinite) (hnest : ∀ q : Q, Nested C (q • C))
include hC hC' hnest

/-- Some element shifts the set. -/
private theorem exists_smul_ssubset : ∃ h : Q, h • C ⊂ C := by
  by_contra! hno
  have heq : ∀ a b : Q, a • C ⊆ b • C → a • C = b • C := by
    intro a b hab
    by_contra hne
    refine hno (b⁻¹ * a) ⟨?_, fun hle => hne (hab.antisymm ?_)⟩
    · rw [mul_smul, ← subset_smul_set_iff]
      exact hab
    · rw [mul_smul, ← smul_set_subset_iff_subset_inv_smul_set] at hle
      exact hle
  have part : ∀ L : Set Q, L.Infinite → (∀ q : Q, q • L = L → q • C = C) →
      ¬∀ q : Q, q • L = L ∨ Disjoint L (q • L) := by
    intro L hL hstab hall
    obtain ⟨x, hx⟩ := hL.nonempty
    refine hL (((finite_setOf_smul_eq hsep hC.nonempty hC'.nonempty).image (· * x)).subset
      fun y hy => ⟨y * x⁻¹, hstab _ ((hall _).resolve_right fun hd => ?_), by simp⟩)
    exact disjoint_left.1 hd hy ⟨x, hx, by simp [smul_eq_mul]⟩
  by_cases hr : ∃ r : Q, r • C ≠ C ∧ C ∪ r • C = univ
  · obtain ⟨r, hrne, hru⟩ := hr
    refine part Cᶜ hC' (fun q hq => by rwa [smul_set_compl, compl_inj_iff] at hq) fun q => ?_
    rcases eq_or_ne (q • C) C with hq | hq
    · exact .inl (by rw [smul_set_compl, hq])
    refine .inr ?_
    rw [smul_set_compl]
    rcases hnest q with hd | hl | hl | hu
    · have hqr : q • C ⊆ r • C := fun x hx =>
        (hru ▸ mem_univ x : x ∈ C ∪ r • C).resolve_left (disjoint_right.1 hd hx)
      rw [heq q r hqr]
      exact disjoint_left.2 fun x hx hx' => (hru ▸ mem_univ x : x ∈ C ∪ r • C).elim hx hx'
    · exact absurd (heq 1 q (by simpa using hl)) (by simpa using Ne.symm hq)
    · exact absurd (heq q 1 (by simpa using hl)) (by simpa using hq)
    · exact disjoint_left.2 fun x hx hx' => (hu ▸ mem_univ x : x ∈ C ∪ q • C).elim hx hx'
  · push Not at hr
    refine part C hC (fun _ hq => hq) fun q => ?_
    rcases eq_or_ne (q • C) C with hq | hq
    · exact .inl hq
    rcases hnest q with hd | hl | hl | hu
    · exact .inr hd
    · exact absurd (heq 1 q (by simpa using hl)) (by simpa using Ne.symm hq)
    · exact absurd (heq q 1 (by simpa using hl)) (by simpa using hq)
    · exact absurd hu (hr q hq)

omit hC hC'

/-- Up to powers of `c`, only finitely many translates are shifted by powers of `c`. -/
private theorem exists_finite_shifts (c : Q) : ∃ F : Set Q, F.Finite ∧
    ∀ (k : Q) (j : ℤ), j ≠ 0 → Shifts (c ^ j) (k • C) → ∃ (m : ℤ) (f : Q), f ∈ F ∧
      k = c ^ m * f := by
  by_cases hA : ∃ (k : Q) (m : ℤ), m ≠ 0 ∧ c ^ m • k • C ⊂ k • C
  swap
  · refine ⟨∅, finite_empty, fun k j hj hs => absurd ?_ hA⟩
    rcases hs with hs | hs
    · exact ⟨k, j, hj, hs⟩
    · refine ⟨k, -j, neg_ne_zero.2 hj, ?_⟩
      rw [zpow_neg, inv_smul_ssubset_iff]
      exact smul_compl_ssubset_iff.1 hs
  obtain ⟨k₀, m, hm, hd⟩ := hA
  obtain ⟨x, hx⟩ : (k₀ • C).Nonempty := (exists_of_ssubset hd).imp fun _ => And.left
  obtain ⟨y, hy⟩ : ∃ y, y ∉ (c ^ m) ^ (-1 : ℤ) • k₀ • C := by
    obtain ⟨z, hz⟩ := exists_of_ssubset (zpow_smul_strictAnti hd (show (-2 : ℤ) < -1 by omega))
    exact ⟨z, hz.2⟩
  refine ⟨_, hsep x y, fun k j hj hs => ?_⟩
  obtain ⟨D, hD, l, hl, hDl⟩ : ∃ D, (D = k • C ∨ D = (k • C)ᶜ) ∧
      ∃ l : ℤ, 0 < l ∧ (c ^ m) ^ l • D ⊂ D := by
    have hmj : Shifts ((c ^ m) ^ |j|) (k • C) := by
      rcases abs_choice j with hj' | hj' <;> rw [hj', ← zpow_mul]
      · rw [mul_comm, zpow_mul]
        exact hs.zpow hm
      · rw [mul_neg, ← neg_mul, mul_comm, zpow_mul]
        exact hs.zpow (neg_ne_zero.2 hm)
    rcases hmj with hs | hs
    · exact ⟨_, .inl rfl, |j|, abs_pos.2 hj, hs⟩
    · exact ⟨_, .inr rfl, |j|, abs_pos.2 hj, hs⟩
  generalize hdd : c ^ m = d at hd hy hDl
  have hnest' : ∀ n : ℤ, Nested D (d ^ n • k₀ • C) := by
    intro n
    rw [smul_smul]
    rcases hD with rfl | rfl
    · exact nested_smul hnest k _
    · exact (nested_smul hnest k _).compl_left
  have hkey : ∀ n : ℤ, D ⊆ d ^ n • k₀ • C ∨ d ^ n • k₀ • C ⊆ D := by
    intro n
    have hsub : ∀ r : ℕ, (d ^ l) ^ (r : ℤ) • D ⊆ D := fun r => by
      simpa using zpow_smul_subset hDl (show (0 : ℤ) ≤ r by omega)
    rcases hnest' n with hdis | hle | hge | hun
    · obtain ⟨a, ha, -⟩ := exists_of_ssubset hDl
      obtain ⟨N, hN⟩ := (exists_notMem_and_mem hsep k₀ hd a).2
      obtain ⟨r, hr⟩ : ∃ r : ℕ, n ≤ l * r + N := ⟨(n - N).toNat, by
        have := Int.self_le_toNat (n - N)
        nlinarith⟩
      refine absurd (zpow_smul_subset hd hr ?_) (disjoint_left.1 hdis
        (hsub r (smul_mem_smul_set ha)))
      rw [zpow_add, mul_smul, zpow_mul]
      exact smul_mem_smul_set hN
    · exact .inl hle
    · exact .inr hge
    · obtain ⟨a, -, ha⟩ := exists_of_ssubset hDl
      obtain ⟨b, hb⟩ : ∃ b, b ∉ D := by
        by_contra! hall
        exact hDl.2 fun w _ => ⟨(d ^ l)⁻¹ • w, hall _, smul_inv_smul _ _⟩
      obtain ⟨N, hN⟩ := (exists_notMem_and_mem hsep k₀ hd b).1
      obtain ⟨r, hr⟩ : ∃ r : ℕ, N - l * r ≤ n := ⟨(N - n).toNat, by
        have := Int.self_le_toNat (N - n)
        nlinarith⟩
      have hmem := (hun ▸ mem_univ (((d ^ l) ^ (r : ℤ))⁻¹ • b) :
        ((d ^ l) ^ (r : ℤ))⁻¹ • b ∈ D ∪ d ^ n • k₀ • C)
      rcases hmem with hmem | hmem
      · exact absurd (hsub r ⟨_, hmem, smul_inv_smul _ _⟩) hb
      · refine absurd ?_ hN
        have := smul_mem_smul_set (a := (d ^ l) ^ (r : ℤ)) (zpow_smul_subset hd hr hmem)
        rwa [smul_inv_smul, ← mul_smul, ← zpow_mul, ← zpow_add, add_sub_cancel] at this
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ¬d ^ i • k₀ • C ⊆ D := by
    by_contra! hall
    exact hDl.2 fun w hw => ⟨(d ^ l)⁻¹ • w,
      ((exists_notMem_and_mem hsep k₀ hd _).2.elim fun n hn => hall n hn), smul_inv_smul _ _⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, d ^ e • k₀ • C ⊆ D := by
    by_contra! hall
    obtain ⟨a, ha, -⟩ := exists_of_ssubset hDl
    obtain ⟨n, hn⟩ := (exists_notMem_and_mem hsep k₀ hd a).1
    exact hn ((hkey n).resolve_right (hall n) ha)
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd (P := fun n => d ^ n • k₀ • C ⊆ D)
    ⟨i, fun a ha => le_of_not_gt fun hai => hi ((zpow_smul_subset hd hai.le).trans ha)⟩ ⟨e, he⟩
  have hn' : D ⊆ d ^ (n - 1) • k₀ • C :=
    (hkey _).resolve_right fun h' => by have := hmin _ h'; omega
  refine ⟨m * n, (d ^ n)⁻¹ * k, ?_, by rw [zpow_mul, hdd, mul_inv_cancel_left]⟩
  have hxD : x ∈ (d ^ n)⁻¹ • D := ⟨d ^ n • x, hn (smul_mem_smul_set hx), inv_smul_smul _ _⟩
  have hyD : y ∉ (d ^ n)⁻¹ • D := by
    rintro ⟨w, hw, rfl⟩
    refine hy ?_
    obtain ⟨v, hv, rfl⟩ := hn' hw
    refine ⟨v, hv, ?_⟩
    simp only [smul_eq_mul, ← mul_assoc, ← zpow_neg, ← zpow_add]
    congr 2
    omega
  rcases hD with rfl | rfl
  · exact .inl ⟨by rwa [mul_smul], by rwa [mul_smul]⟩
  · rw [smul_set_compl] at hxD hyD
    exact .inr ⟨by rw [mul_smul]; exact not_not.1 hyD, by rw [mul_smul]; exact hxD⟩

/-- A translate and its complement are either sandwiched between shifted sides, or one of the two
lies in a single band. -/
private theorem shifts_or_band (k : Q) (hh : h • k • C ⊂ k • C) (q : Q) :
    (∃ N : ℤ, N ≠ 0 ∧ Shifts (h ^ N) (q • C)) ∨
      ∃ D, (D = q • C ∨ D = (q • C)ᶜ) ∧
        ∀ E, (E = k • C ∨ E = (k • C)ᶜ) → ∃ a : ℤ, h ^ a • D ⊂ E := by
  rw [or_iff_not_imp_left]
  intro hno
  have sandwich : ∀ D, (D = q • C ∨ D = (q • C)ᶜ) → ∀ i j : ℤ,
      h ^ j • k • C ⊆ D → ¬D ⊆ h ^ i • k • C := by
    intro D hD i j hj hi
    refine hno ⟨|j - i| + 1, by have := abs_nonneg (j - i); omega, ?_⟩
    have hlt : j < |j - i| + 1 + i := by linarith [le_abs_self (j - i)]
    have : h ^ (|j - i| + 1) • D ⊂ D := by
      refine (smul_set_mono hi).trans_ssubset ?_
      rw [← mul_smul, ← zpow_add]
      exact (zpow_smul_strictAnti hh hlt).trans_le hj
    rcases hD with rfl | rfl
    exacts [.inl this, .inr this]
  obtain ⟨D, hD, hall⟩ : ∃ D, (D = q • C ∨ D = (q • C)ᶜ) ∧
      ∀ n : ℤ, D ⊆ h ^ n • k • C ∨ Disjoint D (h ^ n • k • C) := by
    by_cases hb : ∀ n : ℤ, q • C ⊆ h ^ n • k • C ∨ Disjoint (q • C) (h ^ n • k • C)
    · exact ⟨_, .inl rfl, hb⟩
    refine ⟨_, .inr rfl, fun n => ?_⟩
    push Not at hb
    obtain ⟨i, hi, hi'⟩ := hb
    have hn := nested_smul hnest q (h ^ n * k)
    have hm := nested_smul hnest q (h ^ i * k)
    simp only [mul_smul] at hn hm
    have hne : ∀ e : ℤ, (h ^ e • k • C).Nonempty := fun e =>
      Set.Nonempty.smul_set ((exists_of_ssubset hh).imp fun _ => And.left)
    rcases hm with hm | hm | hm | hm
    · exact absurd hm hi'
    · exact absurd hm hi
    · -- the translate contains the side at `i`
      rcases hn with hn | hn | hn | hn
      · exfalso
        obtain ⟨w, hw⟩ := hne (max i n)
        exact disjoint_left.1 hn (hm (zpow_smul_subset hh (le_max_left i n) hw))
          (zpow_smul_subset hh (le_max_right i n) hw)
      · exact absurd hn (sandwich _ (.inl rfl) n i hm)
      · exact .inr (disjoint_compl_left_iff_subset.2 hn)
      · exact .inl fun w hw => (hn ▸ mem_univ w : w ∈ q • C ∪ h ^ n • k • C).resolve_left hw
    · -- the translate and the side at `i` cover the group
      rcases hn with hn | hn | hn | hn
      · exact absurd (show (q • C)ᶜ ⊆ h ^ i • k • C from fun w hw =>
          (hm ▸ mem_univ w : w ∈ q • C ∪ h ^ i • k • C).resolve_left hw)
          (sandwich _ (.inr rfl) i n (subset_compl_iff_disjoint_left.2 hn))
      · exfalso
        obtain ⟨w, hw⟩ : ∃ w, w ∉ h ^ min i n • k • C := by
          obtain ⟨w, hw⟩ := exists_of_ssubset
            (zpow_smul_strictAnti hh (show min i n - 1 < min i n by omega))
          exact ⟨w, hw.2⟩
        rcases (hm ▸ mem_univ w : w ∈ q • C ∪ h ^ i • k • C) with hw' | hw'
        · exact hw (zpow_smul_subset hh (min_le_right i n) (hn hw'))
        · exact hw (zpow_smul_subset hh (min_le_left i n) hw')
      · exact .inr (disjoint_compl_left_iff_subset.2 hn)
      · exact .inl fun w hw => (hn ▸ mem_univ w : w ∈ q • C ∪ h ^ n • k • C).resolve_left hw
  have hne : D.Nonempty := by
    rcases hD with rfl | rfl
    · obtain ⟨w, hw, -⟩ := exists_of_ssubset hh
      obtain ⟨v, hv, -⟩ := hw
      exact ⟨q * v, v, hv, rfl⟩
    · by_contra hempty
      rw [not_nonempty_iff_eq_empty, compl_empty_iff, smul_set_eq_univ] at hempty
      exact hh.2 (by simp [hempty])
  refine ⟨D, hD, fun E hE => ?_⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_notMem_and_mem hsep k hh w
  have hjD : D ⊆ h ^ j • k • C :=
    (hall j).resolve_right fun hd => disjoint_left.1 hd hw hj
  have hiD : Disjoint D (h ^ i • k • C) :=
    (hall i).resolve_left fun hs => hi (hs hw)
  have h0 : h ^ (0 : ℤ) • k • C = k • C := by rw [zpow_zero, one_smul]
  rcases hE with rfl | rfl
  · refine ⟨1 - j, (smul_set_mono hjD).trans_ssubset ?_⟩
    rw [← mul_smul, ← zpow_add, sub_add_cancel, zpow_one]
    exact hh
  · refine ⟨-1 - i, (smul_set_mono (subset_compl_iff_disjoint_right.2 hiD)).trans_ssubset ?_⟩
    rw [smul_set_compl, ← mul_smul, ← zpow_add, sub_add_cancel]
    refine compl_lt_compl_iff_lt.2 ?_
    simpa [h0] using zpow_smul_strictAnti hh (show (-1 : ℤ) < 0 by omega)

end Translates

/-- If a group has a set with infinite sides that is nested with its translates, only finitely
many of which separate two given elements, and acts on a set such that every element of infinite
order fixes exactly one point, elements fixing a common point are commensurable and these points
lie in finitely many orbits, then the group fixes a point. -/
theorem exists_forall_smul_eq_self {T : Type*} [MulAction Q T] (C : Set Q)
    (hC : C.Infinite) (hC' : Cᶜ.Infinite)
    (hnest : ∀ q : Q, Disjoint C (q • C) ∨ C ⊆ q • C ∨ q • C ⊆ C ∨ C ∪ q • C = univ)
    (hsep : ∀ x y : Q,
      {q : Q | (x ∈ q • C ∧ y ∉ q • C) ∨ (y ∈ q • C ∧ x ∉ q • C)}.Finite)
    (hfix : ∀ h : Q, ¬IsOfFinOrder h → ∃! t : T, h • t = t)
    (hpow : ∀ (t : T) (h u : Q), h • t = t → u • t = t → ¬IsOfFinOrder h → ¬IsOfFinOrder u →
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ h ^ i = u ^ j)
    (horb : ∃ s : Set T, s.Finite ∧ ∀ (h : Q) (t : T), ¬IsOfFinOrder h → h • t = t →
      ∃ y : Q, y • t ∈ s) :
    ∃ t : T, ∀ q : Q, q • t = t := by
  have huniq : ∀ {h : Q} {t t' : T}, ¬IsOfFinOrder h → h • t = t → h • t' = t' → t = t' :=
    fun hh ht ht' => (hfix _ hh).unique ht ht'
  have hzfix : ∀ {h : Q} {t : T} (n : ℤ), h • t = t → h ^ n • t = t := fun {h t} n ht =>
    (MulAction.mem_stabilizer_iff (G := Q)).1 ((MulAction.stabilizer Q t).zpow_mem ht n)
  -- the points of the shifting elements are finite in number
  have hU : {t : T | ∃ h : Q, h • C ⊂ C ∧ h • t = t}.Finite := by
    obtain ⟨s, hs, hsy⟩ := horb
    choose! c hc using fun (t : T) (ht : ∃ c : Q, ¬IsOfFinOrder c ∧ c • t = t) => ht
    choose F hF hFk using fun t : T => exists_finite_shifts hsep hnest (c t)
    refine (hs.biUnion fun t _ => (hF t).image fun f => f⁻¹ • t).subset ?_
    rintro t ⟨h, hh, ht⟩
    have hh' := not_isOfFinOrder hh
    obtain ⟨y, hy⟩ := hsy h t hh' ht
    have hyfix : (y * h * y⁻¹) • y • t = y • t := by
      rw [smul_smul, inv_mul_cancel_right, mul_smul, ht]
    have hshift : Shifts (y * h * y⁻¹) (y • C) := Shifts.conj (.inl hh) y
    have hinf := hshift.not_isOfFinOrder
    obtain ⟨hc₁, hc₂⟩ := hc (y • t) ⟨_, hinf, hyfix⟩
    obtain ⟨i, j, hi, hj, hij⟩ := hpow _ _ _ hyfix hc₂ hinf hc₁
    obtain ⟨m, f, hf, hyf⟩ := hFk (y • t) y j hj (hij ▸ hshift.zpow hi)
    refine mem_biUnion hy ⟨f, hf, ?_⟩
    calc f⁻¹ • y • t = f⁻¹ • (c (y • t)) ^ (-m) • y • t := by rw [hzfix _ hc₂]
      _ = t := by
        generalize c (y • t) = e at hyf
        rw [smul_smul, smul_smul, hyf, zpow_neg]
        simp [mul_assoc]
  -- they all fix one point
  obtain ⟨h, hh⟩ := exists_smul_ssubset hsep hC hC' hnest
  have hh' := not_isOfFinOrder hh
  obtain ⟨R, hR, -⟩ := hfix h hh'
  have hR1 : ∀ u : Q, u • C ⊂ C → u • R = R := by
    intro u hu
    have hsh : ∀ n : ℕ, (h ^ ((n : ℤ) + 1) * u) • C ⊂ C := fun n => by
      rw [mul_smul]
      refine (smul_set_mono hu.1).trans_ssubset ?_
      simpa using zpow_smul_strictAnti hh (show (0 : ℤ) < (n : ℤ) + 1 by omega)
    choose r hr hru using fun n : ℕ => hfix _ (not_isOfFinOrder (hsh n))
    obtain ⟨a, -, b, -, hab, hrab⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
      (t := {t : T | ∃ h : Q, h • C ⊂ C ∧ h • t = t})
      (fun n _ => ⟨_, hsh n, hr n⟩) hU
    have ha : (h ^ ((a : ℤ) + 1) * u) • r a = r a := hr a
    have hb : (h ^ ((b : ℤ) + 1) * u) • r a = r a := hrab ▸ hr b
    have hdiff : h ^ ((a : ℤ) - b) • r a = r a := by
      conv_lhs => rw [← hb]
      rw [smul_smul, ← mul_assoc, ← zpow_add, show (a : ℤ) - b + (b + 1) = a + 1 by omega]
      exact ha
    have hinf : ¬IsOfFinOrder (h ^ ((a : ℤ) - b)) :=
      (Shifts.zpow (.inl hh) (by omega)).not_isOfFinOrder
    have hra : r a = R := huniq hinf hdiff (hzfix _ hR)
    rw [hra, mul_smul] at ha
    exact (smul_left_cancel_iff (h ^ ((a : ℤ) + 1))).1 (ha.trans (hzfix _ hR).symm)
  have key : ∀ {z : Q}, Shifts z C → z • R = R := by
    rintro z (hz | hz)
    · exact hR1 z hz
    · rw [smul_compl_ssubset_iff, ← inv_smul_ssubset_iff] at hz
      exact eq_inv_smul_iff.1 (hR1 _ hz).symm
  refine ⟨R, fun q => ?_⟩
  have keyq : ∀ {z : Q}, Shifts z (q • C) → z • q • R = q • R := by
    intro z hz
    have hz' := hz.conj q⁻¹
    rw [inv_smul_smul, inv_inv] at hz'
    calc z • q • R = q • (q⁻¹ * z * q) • R := by simp [smul_smul, mul_assoc]
      _ = q • R := by rw [key hz']
  have h1 : h • (1 : Q) • C ⊂ (1 : Q) • C := by rwa [one_smul]
  have hu : (q * h * q⁻¹) • q • C ⊂ q • C := by
    rw [smul_smul, inv_mul_cancel_right, mul_smul]
    exact (smul_ssubset_smul_iff q).2 hh
  rcases shifts_or_band hsep hnest 1 h1 q with ⟨N, hN, hs⟩ | ⟨D, hD, hDE⟩
  · exact huniq hs.not_isOfFinOrder (keyq hs) (hzfix _ hR)
  rcases shifts_or_band hsep hnest q hu 1 with ⟨N, hN, hs⟩ | ⟨E, hE, hED⟩
  · rw [one_smul] at hs
    exact huniq hs.not_isOfFinOrder (hzfix _ (keyq (.inl hu))) (key hs)
  obtain ⟨a, ha⟩ := hDE E hE
  obtain ⟨b, hb⟩ := hED D hD
  rw [one_smul] at hE
  have hz : Shifts (h ^ a * (q * h * q⁻¹) ^ b) C := by
    have : (h ^ a * (q * h * q⁻¹) ^ b) • E ⊂ E := by
      rw [mul_smul]
      exact (smul_set_mono hb.1).trans_ssubset ha
    rcases hE with rfl | rfl
    exacts [.inl this, .inr this]
  have hz' : Shifts ((q * h * q⁻¹) ^ b * h ^ a) (q • C) := by
    have : ((q * h * q⁻¹) ^ b * h ^ a) • D ⊂ D := by
      rw [mul_smul]
      exact (smul_set_mono ha.1).trans_ssubset hb
    rcases hD with rfl | rfl
    exacts [.inl this, .inr this]
  refine huniq hz'.not_isOfFinOrder (keyq hz') ?_
  have := key hz
  rw [mul_smul] at this ⊢
  rw [hzfix a hR]
  exact (smul_left_cancel_iff (h ^ a)).1 (this.trans (hzfix a hR).symm)

end ShiftedSides
