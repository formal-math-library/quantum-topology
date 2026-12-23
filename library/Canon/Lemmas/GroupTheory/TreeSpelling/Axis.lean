/-
Axes of hyperbolic elements and orders of their cosets.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Core
import Canon.Lemmas.GroupTheory.TreeSpelling.RelativeOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas

/-!
# Axes of hyperbolic elements and orders of their cosets

An axis of `w` is a doubly infinite reduced walk on which `w` acts by a positive translation.  If
the stabilisers of the vertices are locally indicable, a finitely generated group that contains
`w` and has no rational character killing `w` translates the axis: its smallest core is the axis
alone.  So, if `w` is not a proper power on its axis, the cosets of the cyclic group of `w` have a
total order invariant under left translation.

## Main results

* `TreeSpelling.Axis.exists_translates`: the smallest core is the axis.
* `TreeSpelling.Axis.exists_primitive`: every axis is that of a power of a primitive element.
* `TreeSpelling.Axis.exists_cosetOrder`: the order.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V]

/-- A doubly infinite reduced walk that `w` translates by `period` steps. -/
structure Axis (T : FreeTree G E V) (w : G) where
  /-- The translation length. -/
  period : ℕ
  period_pos : 0 < period
  /-- The directed edges in their order. -/
  dart : ℤ → E × Bool
  tail_succ : ∀ i, T.tail (dart (i + 1)) = T.head (dart i)
  reduced : ∀ i, (dart (i + 1)).1 ≠ (dart i).1
  moveDart_dart : ∀ i, moveDart w (dart i) = dart (i + period)

namespace Axis

variable {T : FreeTree G E V} {w : G} (A : Axis T w)

/-- The vertex before the `i`th edge. -/
abbrev pos (i : ℤ) : V := T.tail (A.dart i)

theorem head_dart (i : ℤ) : T.head (A.dart i) = A.pos (i + 1) := (A.tail_succ i).symm

/-- Consecutive directed edges, `m` of them, from the `i`th on. -/
def segment (i : ℤ) : ℕ → List (E × Bool)
  | 0 => []
  | m + 1 => A.dart i :: segment (i + 1) m

theorem isEdgeWalk_segment (i : ℤ) (m : ℕ) :
    IsEdgeWalk T.ends (A.pos i) (A.segment i m) (A.pos (i + m)) := by
  induction m generalizing i with
  | zero => exact congrArg A.pos (by simp)
  | succ m ih =>
    refine ⟨rfl, ?_⟩
    have h := ih (i + 1)
    rw [← A.head_dart i, show i + 1 + (m : ℤ) = i + (m + 1 : ℕ) by push_cast; ring] at h
    exact h

theorem isReducedWalk_segment (i : ℤ) (m : ℕ) : IsReducedWalk (A.segment i m) := by
  induction m generalizing i with
  | zero => exact List.isChain_nil
  | succ m ih =>
    cases m with
    | zero => exact List.isChain_singleton _
    | succ m => exact List.isChain_cons_cons.2 ⟨(A.reduced i).symm, ih (i + 1)⟩

theorem segment_eq_path (i : ℤ) (m : ℕ) : A.segment i m = T.path (A.pos i) (A.pos (i + m)) :=
  FreeTree.eq_path (A.isEdgeWalk_segment i m) (A.isReducedWalk_segment i m)

theorem mem_segment {i j : ℤ} {m : ℕ} (h₁ : i ≤ j) (h₂ : j < i + m) :
    A.dart j ∈ A.segment i m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le h₁ with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega) (by push_cast at h₂; omega))

/-- The edges of an axis are different. -/
theorem edge_injective : Function.Injective fun i => (A.dart i).1 := by
  have key : ∀ i j, i < j → (A.dart i).1 ≠ (A.dart j).1 := by
    intro i j hij heq
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = i + 1 + m := ⟨(j - (i + 1)).toNat, by omega⟩
    have hn := T.nodup_of_isReducedWalk (A.isEdgeWalk_segment i (m + 2))
      (A.isReducedWalk_segment i (m + 2))
    refine (List.nodup_cons.1 hn).1 (heq ▸ List.mem_map_of_mem ?_)
    exact A.mem_segment (by omega) (by push_cast; omega)
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd h (key i j h'), h', absurd h.symm (key j i h')]

/-- The vertices of an axis are different. -/
theorem pos_injective : Function.Injective A.pos := by
  have key : ∀ i j, i < j → A.pos i ≠ A.pos j := by
    intro i j hij heq
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = i + ((m + 1 : ℕ) : ℤ) := ⟨(j - (i + 1)).toNat, by omega⟩
    have h := A.segment_eq_path i (m + 1)
    rw [← heq, FreeTree.path_self] at h
    exact List.cons_ne_nil _ _ h
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd h (key i j h'), h', absurd h.symm (key j i h')]

/-- The element `g` translates the axis by `τ` steps. -/
def Translates (g : G) (τ : ℤ) : Prop := ∀ i, moveDart g (A.dart i) = A.dart (i + τ)

variable {A}

theorem Translates.mul {g h : G} {σ τ : ℤ} (hg : A.Translates g σ) (hh : A.Translates h τ) :
    A.Translates (g * h) (τ + σ) := fun i => by
  rw [moveDart_mul, hh, hg, add_assoc]

theorem Translates.inv {g : G} {τ : ℤ} (hg : A.Translates g τ) : A.Translates g⁻¹ (-τ) :=
  fun i => by
    refine moveDart_injective g ?_
    rw [← moveDart_mul, mul_inv_cancel, moveDart_one, hg]
    simp

theorem Translates.zpow {g : G} {τ : ℤ} (hg : A.Translates g τ) :
    ∀ m : ℤ, A.Translates (g ^ m) (m * τ) := by
  have hn : ∀ m : ℕ, A.Translates (g ^ m) (m * τ) := fun m => by
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      rw [pow_succ', show ((m + 1 : ℕ) : ℤ) * τ = m * τ + τ by push_cast; ring]
      exact hg.mul ih
  intro m
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hn m
  · simpa using (hn m).inv

theorem Translates.smul_pos {g : G} {τ : ℤ} (hg : A.Translates g τ) (i : ℤ) :
    g • A.pos i = A.pos (i + τ) := by
  rw [pos, pos, ← hg i, T.tail_moveDart]

/-- A translation is determined by its length. -/
theorem Translates.unique {g h : G} {τ : ℤ} (hg : A.Translates g τ) (hh : A.Translates h τ) :
    g = h :=
  T.smul_left_cancel (congrArg Prod.fst ((hg 0).trans (hh 0).symm))

variable (A)

theorem translates_self : A.Translates w A.period := A.moveDart_dart

theorem translates_zpow (m : ℤ) : A.Translates (w ^ m) (m * A.period) :=
  A.translates_self.zpow m

/-- An element that keeps the edges of the axis, and fixes none of its vertices unless it is
trivial, translates it. -/
theorem translates_of_mapsTo {g : G} (h : ∀ i, ∃ j, g • (A.dart i).1 = (A.dart j).1)
    (hfree : ∀ i, g • A.pos i = A.pos i → g = 1) : ∃ τ, A.Translates g τ := by
  choose J hJ using h
  have hJinj : Function.Injective J := fun i j hij => A.edge_injective
    (MulAction.injective g (by rw [hJ, hJ, hij] :
      g • (fun i => (A.dart i).1) i = g • (fun i => (A.dart i).1) j))
  have hend : ∀ i b, T.ends (A.dart i).1 b = A.pos i ∨ T.ends (A.dart i).1 b = A.pos (i + 1) := by
    intro i b
    by_cases hb : b = (A.dart i).2
    · exact .inr (by rw [hb]; exact A.head_dart i)
    · refine .inl ?_
      show _ = T.ends (A.dart i).1 (!(A.dart i).2)
      congr 1
      revert hb; cases b <;> cases (A.dart i).2 <;> simp
  have himg : ∀ i, (g • A.pos i = A.pos (J i) ∨ g • A.pos i = A.pos (J i + 1)) ∧
      (g • A.pos (i + 1) = A.pos (J i) ∨ g • A.pos (i + 1) = A.pos (J i + 1)) := by
    intro i
    rw [← A.head_dart i]
    simp only [pos, FreeTree.tail, FreeTree.head, ← T.ends_smul, hJ]
    exact ⟨hend _ _, hend _ _⟩
  have hstep : ∀ i, J (i + 1) = J i + 1 ∨ J (i + 1) = J i - 1 := by
    intro i
    have hne : J (i + 1) ≠ J i := fun hc => by have := hJinj hc; omega
    rcases (himg i).2 with h₁ | h₁ <;> rcases (himg (i + 1)).1 with h₂ | h₂ <;>
      have := A.pos_injective (h₁.symm.trans h₂) <;> omega
  have hconst : ∀ i, J (i + 1) - J i = J 1 - J 0 := by
    have hsucc : ∀ i, J (i + 1 + 1) - J (i + 1) = J (i + 1) - J i := fun i => by
      have hne : J (i + 1 + 1) ≠ J i := fun hc => by have := hJinj hc; omega
      have := hstep i
      have := hstep (i + 1)
      omega
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hsucc]; exact ih
    | pred i ih =>
      have := hsucc (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this ⊢
      omega
  have hlin : ∀ i, J i = J 0 + i * (J 1 - J 0) := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => have := hconst i; rw [add_mul, one_mul]; omega
    | pred i ih =>
      have := hconst (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [sub_mul, one_mul]; omega
  rcases hstep 0 with hd | hd <;> rw [zero_add] at hd
  · refine ⟨J 0, fun i => ?_⟩
    have hJi : ∀ i, J i = i + J 0 := fun i => by rw [hlin i, hd, add_sub_cancel_left]; ring
    refine Prod.ext (by rw [moveDart_fst, hJ, hJi]) ?_
    have h₁ : g • A.pos (i + 1) = A.pos (J i + 1) := by
      rcases (himg i).2 with h₁ | h₁
      · rcases (himg (i + 1)).1 with h₂ | h₂ <;>
          have := A.pos_injective (h₁.symm.trans h₂) <;> have := hJi i <;> have := hJi (i + 1) <;>
            omega
      · exact h₁
    rw [← A.head_dart i, ← A.head_dart (J i), FreeTree.head, FreeTree.head, ← T.ends_smul, hJ] at h₁
    rw [moveDart_snd, ← hJi i]
    have h₂ := congrArg (T.colour (A.dart (J i)).1) h₁
    rwa [T.colour_self, T.colour_self] at h₂
  · exfalso
    have hJi : ∀ i, J i = J 0 - i := fun i => by rw [hlin i, hd]; ring
    have hg1 : g ≠ 1 := fun hg1 => by
      have hid : ∀ i, J i = i := fun i => A.edge_injective (by
        show (A.dart (J i)).1 = (A.dart i).1
        rw [← hJ, hg1, one_smul])
      have := hid 1
      have := hJi 1
      have := hid 0
      omega
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Int.even_or_odd (J 0)
    · refine hg1 (T.free g (A.dart m).1 ?_)
      rw [hJ, hJi, hm, add_sub_cancel_right]
    · refine hg1 (hfree (m + 1) ?_)
      rcases (himg m).2 with h₁ | h₁
      · rw [h₁, hJi, hm]; ring_nf
      · rcases (himg (m + 1)).1 with h₂ | h₂ <;>
          have := A.pos_injective (h₁.symm.trans h₂) <;> have := hJi m <;>
            have := hJi (m + 1) <;> omega

section Core

variable {K : Subgroup G}

/-- A core contains the axis if it contains two of its vertices one period apart. -/
theorem dart_mem_edges (C : Core T K) (hw : w ∈ K) (h₀ : cls K (A.pos 0) ∈ C.verts) (i : ℤ) :
    cls K (A.dart i).1 ∈ C.edges := by
  have hl : cls K (A.pos A.period) ∈ C.verts := by
    rw [← zero_add (A.period : ℤ), ← A.translates_self.smul_pos 0, cls_smul hw]
    exact h₀
  set r : ℤ := i % A.period
  have hr₁ : 0 ≤ r := Int.emod_nonneg _ (by have := A.period_pos; omega)
  have hr₂ : r < A.period := Int.emod_lt_of_pos _ (by have := A.period_pos; omega)
  have hmem : cls K (A.dart r).1 ∈ C.edges := C.convex (A.pos 0) (A.pos A.period) h₀ hl _ <| by
    have h := A.segment_eq_path 0 A.period
    rw [zero_add] at h
    rw [← h]
    exact List.mem_map_of_mem (A.mem_segment hr₁ (by omega))
  have hi : (A.dart i).1 = (w ^ (i / A.period)) • (A.dart r).1 := by
    have h := congrArg Prod.fst (A.translates_zpow (i / A.period) r)
    rw [moveDart_fst, mul_comm, Int.emod_add_mul_ediv] at h
    exact h.symm
  rw [hi, cls_smul (zpow_mem hw _)]
  exact hmem

/-- **The smallest core is the axis.** -/
theorem exists_translates (hfg : K.FG) (hw : w ∈ K)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v))
    (hK : ∀ θ : ↥K → ℚ, (∀ a b, θ (a * b) = θ a + θ b) → θ ⟨w, hw⟩ = 0 → θ = 0) :
    ∀ k ∈ K, ∃ τ, A.Translates k τ := by
  classical
  have hex : ∃ n, ∃ C : Core T K, C.edges.card = n ∧ ∀ i, cls K (A.dart i).1 ∈ C.edges := by
    have hne : A.pos 1 ≠ A.pos 0 := fun h => by simpa using A.pos_injective h
    obtain ⟨C, h₀, -⟩ := exists_core T hfg (v := A.pos 0) (pts := {A.pos 1})
      ⟨_, mem_singleton_self _, hne⟩
    exact ⟨_, C, rfl, A.dart_mem_edges C hw h₀⟩
  obtain ⟨C, hCcard, hC⟩ := Nat.find_spec hex
  -- The incidences of the edge classes at a vertex class.
  let fib : Quotient (MulAction.orbitRel ↥K V) → Finset (EdgeClass K E × Bool) := fun q =>
    (C.edges ×ˢ (univ : Finset Bool)).filter fun p => T.endClass K p.1 p.2 = q
  have hfib : ∀ {e : E} {b : Bool}, cls K e ∈ C.edges →
      (cls K e, b) ∈ fib (cls K (T.ends e b)) := fun {e b} he => by simp [fib, he]
  have hsame : ∀ {e e' : E} {b : Bool}, cls K e ∈ C.edges → cls K e' = cls K e →
      T.ends e' b = T.ends e b → cls K (T.ends e b) ∉ C.special → e' = e := by
    intro e e' b he hee hb hns
    obtain ⟨k, hk, rfl⟩ := cls_eq_iff.1 hee
    rw [T.ends_smul] at hb
    rw [C.eq_one_of_smul_eq (C.ends_mem_verts he b) hns hk hb, one_smul]
  have hprev : ∀ i, T.ends (A.dart (i - 1)).1 (A.dart (i - 1)).2 = A.pos i := fun i => by
    rw [show A.pos i = A.pos (i - 1 + 1) by rw [sub_add_cancel]]
    exact A.head_dart _
  have haxis : ∀ i, (cls K (A.dart i).1, !(A.dart i).2) ∈ fib (cls K (A.pos i)) ∧
      (cls K (A.dart (i - 1)).1, (A.dart (i - 1)).2) ∈ fib (cls K (A.pos i)) := fun i => by
    refine ⟨hfib (hC i), ?_⟩
    have h := hfib (b := (A.dart (i - 1)).2) (hC (i - 1))
    rwa [hprev] at h
  have hleaf : ∀ q ∈ C.verts, q ∉ C.special → 2 ≤ (fib q).card := by
    intro q hq hns
    by_contra! hlt
    obtain ⟨e₁, b, he₁, hq₁⟩ := T.mem_classVerts.1 hq
    have huniq : ∀ p ∈ fib q, p = (cls K e₁, b) := fun p hp =>
      card_le_one.1 (by omega) p hp _ (hq₁ ▸ hfib he₁)
    set a := cls K e₁
    have hbad : ∀ x y, cls K x ∈ T.classVerts K (C.edges.erase a) →
        cls K y ∈ T.classVerts K (C.edges.erase a) → ∀ e, cls K e = a →
        (e, b) ∉ T.path x y := by
      intro x y hx hy e he hmem
      have hnot : ∀ {z}, cls K z ∈ T.classVerts K (C.edges.erase a) → cls K z ≠ q := by
        intro z hz hzq
        obtain ⟨f, c, hf, hfz⟩ := T.mem_classVerts.1 hz
        have hfC := (mem_erase.1 hf).2
        have := huniq _ (hzq ▸ hfz ▸ hfib hfC)
        exact (mem_erase.1 hf).1 (congrArg Prod.fst this)
      have hsub : ∀ {z}, cls K z ∈ T.classVerts K (C.edges.erase a) → cls K z ∈ C.verts := by
        intro z hz
        obtain ⟨f, c, hf, hfz⟩ := T.mem_classVerts.1 hz
        exact hfz ▸ C.ends_mem_verts (mem_erase.1 hf).2 c
      have hez : cls K (T.ends e b) = q := by
        rw [← hq₁, ← T.endClass_cls, ← T.endClass_cls, he]
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
      obtain ⟨z, -, hw₂⟩ := IsEdgeWalk.append_iff.1 (hl ▸ T.path_walk x y)
      cases l₂ with
      | nil => exact hnot hy (by rw [← show T.ends e b = y from hw₂.2, hez])
      | cons t l₂ =>
        obtain ⟨f, c⟩ := t
        have hfC : cls K f ∈ C.edges :=
          C.convex x y (hsub hx) (hsub hy) f (by simp [hl])
        have hft : T.ends f (!c) = T.ends e b := hw₂.2.1
        have hf : (cls K f, !c) ∈ fib q := by
          have h := hfib (b := !c) hfC
          rwa [hft, hez] at h
        obtain ⟨hfa, hcb⟩ := Prod.ext_iff.1 (huniq _ hf)
        subst hcb
        have heq : f = e := hsame (he ▸ he₁) (hfa.trans he.symm) hft (hez.symm ▸ hns)
        have hr := hl ▸ T.path_nodup x y
        rw [List.map_append, List.map_cons, List.map_cons] at hr
        exact (List.nodup_cons.1 hr.of_append_right).1 (by simp [heq])
    have hstay : ∀ i, cls K (A.dart i).1 ≠ a := by
      intro i hi
      have hez : cls K (T.ends (A.dart i).1 b) = q := by
        rw [← hq₁, ← T.endClass_cls, ← T.endClass_cls, hi]
      by_cases hb : b = (A.dart i).2
      · have hz : T.ends (A.dart i).1 b = A.pos (i + 1) := by rw [hb]; exact A.head_dart i
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (huniq _ (hez ▸ hz.symm ▸ (haxis (i + 1)).1))
        refine A.reduced i (hsame (hC i) (h₁.trans hi.symm) ?_ (hez.symm ▸ hns))
        change (!(A.dart (i + 1)).2) = b at h₂
        rw [hz, ← h₂]
      · obtain rfl : b = !(A.dart i).2 := by revert hb; cases b <;> cases (A.dart i).2 <;> simp
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (huniq _ (hez ▸ (haxis i).2))
        refine A.reduced (i - 1) ?_
        rw [sub_add_cancel]
        refine (hsame (hC i) (h₁.trans hi.symm) ?_ (hez.symm ▸ hns)).symm
        change (A.dart (i - 1)).2 = !(A.dart i).2 at h₂
        rw [← h₂]
        exact (hprev i).trans (by rw [h₂])
    have ha : a ∈ C.edges := he₁
    have hlt' : (C.edges.erase a).card < Nat.find hex := by
      rw [← hCcard]; exact card_erase_lt_of_mem ha
    refine Nat.find_min hex hlt' ⟨⟨C.edges.erase a, ⟨_, mem_erase.2 ⟨hstay 0, hC 0⟩⟩, ?_⟩, rfl,
      fun i => mem_erase.2 ⟨hstay i, hC i⟩⟩
    intro x y hx hy e he
    have hsub : ∀ {z}, cls K z ∈ T.classVerts K (C.edges.erase a) → cls K z ∈ C.verts := by
      intro z hz
      obtain ⟨f, c, hf, hfz⟩ := T.mem_classVerts.1 hz
      exact hfz ▸ C.ends_mem_verts (mem_erase.1 hf).2 c
    refine mem_erase.2 ⟨fun hea => ?_, C.convex x y (hsub hx) (hsub hy) e he⟩
    obtain ⟨⟨e, c⟩, hmem, rfl⟩ := List.mem_map.1 he
    by_cases hc : c = b
    · subst hc
      exact hbad x y hx hy e hea hmem
    · refine hbad y x hy hx e hea ?_
      obtain rfl : b = !c := by revert hc; cases b <;> cases c <;> simp
      rw [← FreeTree.eq_path (FreeTree.isEdgeWalk_reverse (T.path_walk x y))
        (FreeTree.isReducedWalk_reverse (T.path_reduced x y)), List.mem_reverse]
      exact List.mem_map.2 ⟨_, hmem, rfl⟩
  have hone : ∀ q ∈ C.verts, 1 ≤ (fib q).card := fun q hq => by
    obtain ⟨e₁, b, he₁, rfl⟩ := T.mem_classVerts.1 hq
    exact card_pos.2 ⟨_, hfib he₁⟩
  have hcount := C.card_le hfg hloc (fun _ : Unit => (⟨w, hw⟩ : ↥K))
    fun θ hadd h0 => hK θ hadd (h0 ())
  rw [Fintype.card_unit] at hcount
  have hsum : ∑ q ∈ C.verts, (fib q).card = 2 * C.edges.card := by
    rw [← card_eq_sum_card_fiberwise]
    · rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    · intro p hp
      exact mem_image_of_mem _ hp
  have hsp : C.special ⊆ C.verts := fun q hq => (mem_filter.1 hq).1
  have h₁ : ∑ q ∈ C.verts, (fib q).card =
      ∑ q ∈ C.verts \ C.special, (fib q).card + ∑ q ∈ C.special, (fib q).card :=
    (sum_sdiff hsp).symm
  have h₂ := card_nsmul_le_sum (C.verts \ C.special) (fun q => (fib q).card) 2 fun q hq =>
    hleaf q (mem_sdiff.1 hq).1 (mem_sdiff.1 hq).2
  have h₃ := card_nsmul_le_sum C.special (fun q => (fib q).card) 1 fun q hq => hone q (hsp hq)
  rw [smul_eq_mul] at h₂ h₃
  rw [card_sdiff_of_subset hsp] at h₂
  have hsple := card_le_card hsp
  have hspec : C.special = ∅ := card_eq_zero.1 (by omega)
  have hns : ∀ x, cls K x ∉ C.special := fun x => by simp [hspec]
  have hle2 : ∀ q ∈ C.verts, (fib q).card ≤ 2 := by
    intro q hq
    by_contra! hgt
    have : ∑ _q ∈ C.verts, 2 < ∑ q ∈ C.verts, (fib q).card :=
      sum_lt_sum (fun p hp => hleaf p hp (hspec ▸ notMem_empty p)) ⟨q, hq, hgt⟩
    rw [sum_const, smul_eq_mul] at this
    omega
  have hat : ∀ i f b, cls K f ∈ C.edges → T.ends f b = A.pos i → ∃ j, f = (A.dart j).1 := by
    intro i f b hf hfi
    by_contra! hno
    have hq : cls K (A.pos i) ∈ C.verts := hfi ▸ C.ends_mem_verts hf b
    have h3 : ({(cls K (A.dart i).1, !(A.dart i).2), (cls K (A.dart (i - 1)).1, (A.dart (i - 1)).2),
        (cls K f, b)} : Finset (EdgeClass K E × Bool)) ⊆ fib (cls K (A.pos i)) := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨(haxis i).1, (haxis i).2, hfi ▸ hfib hf⟩
    have hcard := card_le_card h3
    have h12 : (cls K (A.dart i).1, !(A.dart i).2) ≠
        (cls K (A.dart (i - 1)).1, (A.dart (i - 1)).2) := by
      intro h
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      refine A.reduced (i - 1) ?_
      rw [sub_add_cancel]
      refine (hsame (b := (A.dart (i - 1)).2) (hC i) ha.symm ?_ (hns _)).symm
      change (!(A.dart i).2) = (A.dart (i - 1)).2 at hb
      exact (hprev i).trans (by rw [← hb])
    have h13 : (cls K (A.dart i).1, !(A.dart i).2) ≠ (cls K f, b) := by
      intro h
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      change (!(A.dart i).2) = b at hb
      subst hb
      exact hno i (hsame (hC i) ha.symm hfi (hns _))
    have h23 : (cls K (A.dart (i - 1)).1, (A.dart (i - 1)).2) ≠ (cls K f, b) := by
      intro h
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      change (A.dart (i - 1)).2 = b at hb
      subst hb
      refine hno (i - 1) (hsame (b := (A.dart (i - 1)).2) (hC (i - 1)) ha.symm ?_ (hns _))
      exact hfi.trans (hprev i).symm
    have := hle2 _ hq
    simp [card_insert_of_notMem, h12, h13, h23] at hcard
    omega
  have hall : ∀ f, cls K f ∈ C.edges → ∃ j, f = (A.dart j).1 := by
    intro f hf
    have hx : ∃ i, T.ends f true = A.pos i := by
      have hp := C.convex (A.pos 0) (T.ends f true) (C.ends_mem_verts (hC 0) _)
        (C.ends_mem_verts hf true)
      have hwalk := T.path_walk (A.pos 0) (T.ends f true)
      have hstart : ∃ i, A.pos 0 = A.pos i := ⟨0, rfl⟩
      revert hp hwalk hstart
      generalize T.path (A.pos 0) (T.ends f true) = l
      generalize A.pos 0 = x
      induction l generalizing x with
      | nil => rintro - hwalk ⟨i, hi⟩; exact ⟨i, (show x = _ from hwalk) ▸ hi⟩
      | cons t l ih =>
        rintro hp hwalk ⟨i, hi⟩
        obtain ⟨j, hj⟩ := hat i t.1 (!t.2) (hp _ List.mem_cons_self) (hwalk.1.trans hi)
        refine ih _ (fun e he => hp e (List.mem_cons_of_mem _ he)) hwalk.2 ?_
        rw [hj]
        by_cases hb : t.2 = (A.dart j).2
        · exact ⟨j + 1, by rw [hb]; exact A.head_dart j⟩
        · refine ⟨j, ?_⟩
          show _ = T.ends (A.dart j).1 (!(A.dart j).2)
          congr 1
          revert hb; cases t.2 <;> cases (A.dart j).2 <;> simp
    obtain ⟨i, hi⟩ := hx
    exact hat i f true hf hi
  intro k hk
  refine A.translates_of_mapsTo (fun i => hall (k • (A.dart i).1) (by rw [cls_smul hk]; exact hC i)) fun i hi => ?_
  exact C.eq_one_of_smul_eq (C.ends_mem_verts (hC i) _) (hns _) hk hi

end Core

/-- The translation length of `w` divides that of every translation of its axis. -/
def Primitive : Prop := ∀ g τ, A.Translates g τ → (A.period : ℤ) ∣ τ

/-- Only powers of `w` translate a primitive axis. -/
theorem Primitive.mem_zpowers (hA : A.Primitive) {g : G} {τ : ℤ} (hg : A.Translates g τ) :
    g ∈ Subgroup.zpowers w := by
  obtain ⟨m, rfl⟩ := hA g τ hg
  exact ⟨m, (Translates.unique (A := A) (by rwa [mul_comm] at hg) (A.translates_zpow m)).symm⟩

/-- **Every axis is the primitive axis of a root.** -/
theorem exists_primitive : ∃ (r : G) (B : Axis T r) (k : ℕ),
    0 < k ∧ w = r ^ k ∧ B.dart = A.dart ∧ B.Primitive := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ r, A.Translates r d := ⟨_, A.period_pos, w, A.translates_self⟩
  obtain ⟨hd, r, hr⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hdvd : ∀ g τ, A.Translates g τ → (d : ℤ) ∣ τ := fun g τ hg => by
    by_contra hnd
    have h₁ := hg.mul (hr.zpow (-(τ / (d : ℤ))))
    have h₂ : -(τ / (d : ℤ)) * d + τ = τ % d := by
      have := Int.emod_add_ediv_mul τ d
      linarith
    rw [h₂] at h₁
    have hpos : 0 < τ % d := lt_of_le_of_ne (Int.emod_nonneg _ (by omega))
      fun h => hnd (Int.dvd_of_emod_eq_zero h.symm)
    have hlt : τ % d < d := Int.emod_lt_of_pos _ (by omega)
    refine Nat.find_min hex (show (τ % (d : ℤ)).toNat < d by omega) ⟨by omega, g * r ^ (-(τ / (d : ℤ))), ?_⟩
    rw [Int.toNat_of_nonneg hpos.le]
    exact h₁
  obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.1 (hdvd w _ A.translates_self)
  refine ⟨r, ⟨d, hd, A.dart, A.tail_succ, A.reduced, hr⟩, k, ?_, ?_, rfl, hdvd⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · have := A.period_pos; simp [hk] at this
    · exact h
  · refine Translates.unique (A := A) A.translates_self ?_
    rw [show (A.period : ℤ) = (k : ℤ) * d by rw [hk]; push_cast; ring, ← zpow_natCast]
    exact hr.zpow k

/-- A rational character of a finitely generated group has an integral multiple. -/
theorem exists_intChar {K : Subgroup G} (hfg : K.FG) {θ : ↥K → ℚ}
    (hadd : ∀ a b, θ (a * b) = θ a + θ b) (hθ : θ ≠ 0) :
    ∃ ψ : ↥K →* Multiplicative ℤ, ψ ≠ 1 ∧ ∀ k, θ k = 0 → ψ k = 1 := by
  classical
  have : Group.FG ↥K := (Group.fg_iff_subgroup_fg K).2 hfg
  obtain ⟨S, hS⟩ := this.out
  have h1 : θ 1 = 0 := by have := hadd 1 1; rw [one_mul] at this; linarith
  have hinv : ∀ a, θ a⁻¹ = -θ a := fun a => by
    have := hadd a a⁻¹; rw [mul_inv_cancel, h1] at this; linarith
  set N : ℕ := ∏ g ∈ S, (θ g).den
  have hN : (N : ℚ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun g _ => (θ g).den_nz
  have hint : ∀ k, ∃ z : ℤ, (z : ℚ) = N * θ k := fun k => by
    induction (hS ▸ Subgroup.mem_top k : k ∈ Subgroup.closure (S : Set ↥K))
      using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨c, hc⟩ : (θ g).den ∣ N := Finset.dvd_prod_of_mem _ hg
      exact ⟨c * (θ g).num, by
        rw [hc]
        push_cast
        rw [← Rat.mul_den_eq_num (θ g)]
        ring⟩
    | one => exact ⟨0, by simp [h1]⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨y, hy⟩ := iha; obtain ⟨z, hz⟩ := ihb
      exact ⟨y + z, by rw [hadd]; push_cast; rw [hy, hz]; ring⟩
    | inv a _ iha =>
      obtain ⟨y, hy⟩ := iha
      exact ⟨-y, by rw [hinv]; push_cast; rw [hy]; ring⟩
  choose z hz using hint
  refine ⟨MonoidHom.mk' (fun k => Multiplicative.ofAdd (z k)) fun a b => ?_, fun h => hθ ?_,
    fun k hk => ?_⟩
  · rw [← ofAdd_add]
    congr 1
    exact_mod_cast (show (z (a * b) : ℚ) = (z a + z b : ℤ) by
      rw [hz, hadd]; push_cast; rw [hz, hz]; ring)
  · funext k
    have hk : z k = 0 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h k)
    have := hz k
    rw [hk, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hN
  · show Multiplicative.ofAdd (z k) = 1
    have h₁ : (z k : ℚ) = 0 := by rw [hz, hk, mul_zero]
    have : z k = 0 := by exact_mod_cast h₁
    rw [this, ofAdd_zero]

/-- **The cosets of a primitive element can be ordered.** -/
theorem exists_cosetOrder (hA : A.Primitive)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) :
    Nonempty (CosetOrder w) := by
  refine TreeSpelling.exists_cosetOrder fun K hwK hfg hnot => ?_
  by_contra! hno
  refine hnot fun k hk => ?_
  obtain ⟨τ, hτ⟩ := A.exists_translates hfg hwK hloc (fun θ hadd h0 => by
    by_contra hθ
    obtain ⟨ψ, hψ, hψ0⟩ := exists_intChar hfg hadd hθ
    exact hψ (hno ψ (hψ0 _ h0))) k hk
  exact Primitive.mem_zpowers A hA hτ

end Axis

end TreeSpelling
