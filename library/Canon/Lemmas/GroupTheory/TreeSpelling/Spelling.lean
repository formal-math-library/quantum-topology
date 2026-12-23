/-
The spelling theorem for proper powers acting on trees.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Alternating
import Canon.Lemmas.GroupTheory.TreeSpelling.Freeness

/-!
# The spelling theorem for proper powers acting on trees

Let `w` have a primitive axis in a tree with a free action on the edges and locally indicable
vertex stabilisers, and let `n ≥ 2`.  The path from a vertex to its image under a non-trivial
element of the normal closure of `wⁿ` contains a translate, possibly reversed, of `n - 1` periods
of the axis and one more edge.

The proof removes the loops of the conjugates one at a time, each along an edge that it alone
traverses, and builds labels of the edges in free products with cyclic groups of order `n`: the
loops get values of order dividing `n`, and a path without such a piece of the axis a non-trivial
one, as fewer than `n` crossings of a private edge in a row follow the axis.

## Main results

* `TreeSpelling.Axis.isSpelt_path`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset Monoid
open scoped Classical

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] {T : FreeTree G E V} {w : G}

/-- The value of a walk under labels of the edge classes. -/
def classValue {H : Subgroup G} {M : Type*} [Group M] (Λ : EdgeClass H E → M)
    (l : List (E × Bool)) : M :=
  EdgeForest.walkValue (fun e => Λ (cls H e)) l

/-- A list with a member of a kind splits at the first one. -/
theorem exists_first {α : Type*} {p : α → Prop} (l : List α) (h : ∃ u ∈ l, p u) :
    ∃ γ t r, l = γ ++ t :: r ∧ (∀ u ∈ γ, ¬ p u) ∧ p t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, by simp, ha⟩
    · obtain ⟨u, hu, hue⟩ := h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd hue ha
      · obtain ⟨γ, t, r, h₁, h₂, h₃⟩ := ih ⟨u, hu, hue⟩
        exact ⟨a :: γ, t, r, by simp [h₁], by simpa [ha] using h₂, h₃⟩

section Value

variable {H : Subgroup G} {M : Type*} [Group M] (Λ : EdgeClass H E → M)

@[simp] theorem classValue_nil : classValue Λ [] = 1 := rfl

theorem classValue_append (l m : List (E × Bool)) :
    classValue Λ (l ++ m) = classValue Λ l * classValue Λ m := by
  simp [classValue, EdgeForest.walkValue]

theorem classValue_cons (s : E × Bool) (l : List (E × Bool)) :
    classValue Λ (s :: l) = classValue Λ [s] * classValue Λ l := classValue_append Λ [s] l

theorem classValue_reverse (l : List (E × Bool)) :
    classValue Λ (l.map flipDart).reverse = (classValue Λ l)⁻¹ := by
  induction l with
  | nil => simp [classValue, EdgeForest.walkValue]
  | cons s l ih =>
    rw [List.map_cons, List.reverse_cons, classValue_append, ih, classValue_cons Λ s l, mul_inv_rev]
    congr 1
    obtain ⟨e, b⟩ := s
    cases b <;> simp [classValue, EdgeForest.walkValue, flipDart]

theorem classValue_moveDart {h : G} (hh : h ∈ H) (l : List (E × Bool)) :
    classValue Λ (l.map (moveDart h)) = classValue Λ l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, classValue_cons Λ _ (l.map _), ih, classValue_cons Λ s l]
    congr 1
    simp [classValue, EdgeForest.walkValue, cls_smul hh]

theorem map_classValue {N : Type*} [Group N] (φ : M →* N) (l : List (E × Bool)) :
    φ (classValue Λ l) = classValue (fun q => φ (Λ q)) l := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [classValue_cons, map_mul, ih, classValue_cons (fun q => φ (Λ q))]
    congr 1
    obtain ⟨e, b⟩ := s
    cases b <;> simp [classValue, EdgeForest.walkValue]

theorem classValue_congr {Λ' : EdgeClass H E → M} {l : List (E × Bool)}
    (h : ∀ s ∈ l, Λ' (cls H s.1) = Λ (cls H s.1)) : classValue Λ' l = classValue Λ l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [classValue_cons Λ', classValue_cons Λ, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    congr 1
    simp [classValue, EdgeForest.walkValue, h s List.mem_cons_self]

end Value

namespace Axis

variable (A : Axis T w)

/-- The walk contains a translate of `m` periods and one more edge of the axis, forwards or
backwards. -/
def IsSpelt (m : ℕ) (l : List (E × Bool)) : Prop :=
  ∃ (y : G) (i : ℤ), (A.segment i (m * A.period + 1)).map (moveDart y) <:+: l ∨
    (((A.segment i (m * A.period + 1)).map (moveDart y)).map flipDart).reverse <:+: l

variable {A}

theorem IsSpelt.mono {k : ℕ} {l m : List (E × Bool)} (h : A.IsSpelt k l) (hlm : l <:+: m) :
    A.IsSpelt k m := by
  obtain ⟨y, i, h⟩ := h
  exact ⟨y, i, h.imp (·.trans hlm) (·.trans hlm)⟩

theorem segment_add (i : ℤ) (a b : ℕ) :
    A.segment i (a + b) = A.segment i a ++ A.segment (i + a) b := by
  induction a generalizing i with
  | zero => simp [segment]
  | succ a ih =>
    rw [Nat.succ_add]
    show A.dart i :: A.segment (i + 1) (a + b) = _
    rw [ih, show i + 1 + (a : ℤ) = i + ((a + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl

theorem segment_succ_last (i : ℤ) (a : ℕ) :
    A.segment i (a + 1) = A.segment i a ++ [A.dart (i + a)] :=
  A.segment_add i a 1

theorem segment_period (i : ℤ) :
    A.segment i A.period = A.dart i :: A.segment (i + 1) (A.period - 1) := by
  conv_lhs => rw [show A.period = A.period - 1 + 1 by have := A.period_pos; omega]
  rfl

theorem exists_of_mem_segment {i : ℤ} {a : ℕ} {s : E × Bool} (hs : s ∈ A.segment i a) :
    ∃ j, i ≤ j ∧ j < i + a ∧ s = A.dart j := by
  induction a generalizing i with
  | zero => simp [segment] at hs
  | succ a ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨i, le_rfl, by omega, rfl⟩
    · obtain ⟨j, h₁, h₂, rfl⟩ := ih hs
      exact ⟨j, by omega, by push_cast; omega, rfl⟩

variable (A)

/-- The list starts with a translate of `r` periods and one more edge of the axis, beginning at
the position `i`, forwards or backwards. -/
def IsRun (i : ℤ) (r : ℕ) (l : List (E × Bool)) : Prop :=
  ∃ y : G, (A.segment i (r * A.period + 1)).map (moveDart y) <+: l ∨
    (((A.segment (i - (r * A.period : ℕ)) (r * A.period + 1)).map (moveDart y)).map
      flipDart).reverse <+: l

variable {A}

theorem isRun_zero {i : ℤ} {s : E × Bool} {l : List (E × Bool)} {y : G}
    (hs : y • (A.dart i).1 = s.1) : A.IsRun i 0 (s :: l) := by
  obtain ⟨e, b⟩ := s
  obtain rfl : y • (A.dart i).1 = e := hs
  refine ⟨y, ?_⟩
  by_cases hb : b = (A.dart i).2
  · exact .inl ⟨l, by simp [segment, moveDart, hb]⟩
  · have hb' : b = !(A.dart i).2 := by revert hb; cases b <;> cases (A.dart i).2 <;> simp
    exact .inr ⟨l, by simp [segment, moveDart, flipDart, hb']⟩

/-- A long run is a piece of the axis. -/
theorem IsRun.isSpelt {i : ℤ} {r m : ℕ} {l : List (E × Bool)} (h : A.IsRun i r l) (hm : m ≤ r) :
    A.IsSpelt m l := by
  obtain ⟨a, ha⟩ : ∃ a, r * A.period + 1 = (m * A.period + 1) + a :=
    Nat.exists_eq_add_of_le (by have := Nat.mul_le_mul_right A.period hm; omega)
  obtain ⟨y, h | h⟩ := h
  · refine ⟨y, i, .inl (List.IsInfix.trans ?_ h.isInfix)⟩
    conv_rhs => rw [ha, A.segment_add, List.map_append]
    exact (List.prefix_append _ _).isInfix
  · refine ⟨y, i - (r * A.period : ℕ), .inr (List.IsInfix.trans ?_ h.isInfix)⟩
    conv_rhs => rw [ha, A.segment_add, List.map_append, List.map_append, List.reverse_append]
    exact (List.suffix_append _ _).isInfix

theorem segment_add_period (i : ℤ) (c : ℕ) :
    A.segment (i + A.period) c = (A.segment i c).map (moveDart w) := by
  induction c generalizing i with
  | zero => simp [segment]
  | succ c ih =>
    simp only [segment, List.map_cons, A.moveDart_dart]
    rw [← ih, add_right_comm]

/-- A period forwards makes a run longer. -/
theorem IsRun.cons_forward {i : ℤ} {r : ℕ} {s t : E × Bool} {γ rest : List (E × Bool)} {y : G}
    (hy : s :: γ ++ [t] = (A.segment i (A.period + 1)).map (moveDart y))
    (h : A.IsRun i r (t :: rest)) :
    s.2 = t.2 ∧ A.IsRun i (r + 1) (s :: γ ++ t :: rest) := by
  rw [segment_succ_last, List.map_append, List.map_singleton] at hy
  obtain ⟨hγ, ht⟩ := List.append_inj' hy rfl
  obtain rfl : t = moveDart y (A.dart (i + A.period)) := by simpa using ht
  have hd : (A.dart (i + A.period)).2 = (A.dart i).2 := by rw [← A.moveDart_dart, moveDart_snd]
  refine ⟨?_, ?_⟩
  · rw [segment_period] at hγ
    rw [(List.cons.inj hγ).1, moveDart_snd, moveDart_snd, hd]
  obtain ⟨z, ⟨a, ha⟩ | ⟨a, ha⟩⟩ := h
  · refine ⟨y, .inl ⟨a, ?_⟩⟩
    have hz : z = y * w := by
      have h₁ : z • (A.dart i).1 = (y * w) • (A.dart i).1 := by
        have := congrArg (fun l => (l.head?).map Prod.fst) ha
        simpa [segment, ← A.moveDart_dart, mul_smul] using this
      exact T.smul_left_cancel h₁
    subst hz
    rw [show (r + 1) * A.period + 1 = A.period + (r * A.period + 1) by ring, segment_add,
      List.map_append, hγ, ← ha, List.append_assoc, segment_add_period, List.map_map]
    simp [Function.comp_def, ← moveDart_mul]
  · exfalso
    have h₁ := congrArg (fun l => (l.head?).map Prod.snd) ha
    rw [segment_succ_last] at h₁
    simp [hd] at h₁

/-- A period backwards makes a run longer. -/
theorem IsRun.cons_backward {i : ℤ} {r : ℕ} {s t : E × Bool} {γ rest : List (E × Bool)} {y : G}
    (hy : s :: γ ++ [t] = (((A.segment i (A.period + 1)).map (moveDart y)).map flipDart).reverse)
    (h : A.IsRun i r (t :: rest)) :
    s.2 = t.2 ∧ A.IsRun i (r + 1) (s :: γ ++ t :: rest) := by
  rw [show A.segment i (A.period + 1) = A.dart i :: A.segment (i + 1) A.period from rfl,
    List.map_cons, List.map_cons, List.reverse_cons] at hy
  obtain ⟨hγ, ht⟩ := List.append_inj' hy rfl
  obtain rfl : t = flipDart (moveDart y (A.dart i)) := by simpa using ht
  have hd : (A.dart (i + A.period)).2 = (A.dart i).2 := by rw [← A.moveDart_dart, moveDart_snd]
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, A.period = p + 1 := ⟨A.period - 1, by have := A.period_pos; omega⟩
    have h₁ := congrArg (fun l => (l.head?).map Prod.snd) hγ
    rw [hp, segment_succ_last] at h₁
    rw [show (i + 1 + (p : ℤ)) = i + A.period by rw [hp]; push_cast; ring] at h₁
    simpa [hd] using h₁
  obtain ⟨z, ⟨a, ha⟩ | ⟨a, ha⟩⟩ := h
  · exfalso
    have h₁ := congrArg (fun l => (l.head?).map Prod.snd) ha
    simp [segment] at h₁
  · refine ⟨y * w, .inr ⟨a, ?_⟩⟩
    rw [segment_succ_last, show i - (r * A.period : ℕ) + ((r * A.period : ℕ) : ℤ) = i by ring,
      List.map_append, List.map_append, List.reverse_append] at ha
    simp only [List.map_singleton, List.reverse_singleton,
      List.cons_append, List.cons.injEq] at ha
    obtain ⟨ha₀, ha₁⟩ := ha
    have hzy : z = y := T.smul_left_cancel (congrArg Prod.fst ha₀)
    subst hzy
    have hwhole : (A.segment (i - ((r + 1) * A.period : ℕ)) ((r + 1) * A.period + 1)).map
        (moveDart (z * w)) = (A.segment (i - (r * A.period : ℕ)) (r * A.period)).map (moveDart z) ++
          (moveDart z (A.dart i) :: (A.segment (i + 1) A.period).map (moveDart z)) := by
      rw [show moveDart (z * w) = (moveDart z : E × Bool → E × Bool) ∘ moveDart w from
        funext fun s => moveDart_mul z w s, ← List.map_map, ← segment_add_period,
        show i - ((r + 1) * A.period : ℕ) + (A.period : ℤ) = i - (r * A.period : ℕ) by
          push_cast; ring,
        show (r + 1) * A.period + 1 = r * A.period + (A.period + 1) by ring, segment_add,
        show i - (r * A.period : ℕ) + ((r * A.period : ℕ) : ℤ) = i by ring, List.map_append]
      rfl
    rw [hwhole, hγ, ← ha₁]
    simp

end Axis

namespace Family

variable {A : Axis T w} {H : Subgroup G} {ι : Type*} (F : Family A H ι)

/-- Consecutive edges of the loop of a conjugate, upstairs. -/
def loopWalk (f : ι) (i : ℤ) (m : ℕ) : List (E × Bool) :=
  (A.segment i m).map (moveDart (F.rep f))

theorem isEdgeWalk_loopWalk (f : ι) (i : ℤ) (m : ℕ) :
    IsEdgeWalk T.ends (F.rep f • A.pos i) (F.loopWalk f i m) (F.rep f • A.pos (i + m)) :=
  FreeTree.isEdgeWalk_moveDart _ (A.isEdgeWalk_segment i m)

/-- The value of the loop of `f` to the power `n` is trivial from every start or from none. -/
theorem classValue_pow_iff {M : Type*} [Group M] (Λ : EdgeClass H E → M) (n : ℕ) (f : ι) (i : ℤ) :
    classValue Λ (F.loopWalk f i A.period) ^ n = 1 ↔
      classValue Λ (F.loopWalk f 0 A.period) ^ n = 1 := by
  have hstep : ∀ i, classValue Λ (F.loopWalk f (i + 1) A.period) ^ n = 1 ↔
      classValue Λ (F.loopWalk f i A.period) ^ n = 1 := by
    intro i
    set a := classValue Λ [moveDart (F.rep f) (A.dart i)]
    have h₁ : classValue Λ (F.loopWalk f i (A.period + 1)) =
        a * classValue Λ (F.loopWalk f (i + 1) A.period) :=
      classValue_cons Λ _ _
    have h₂ : classValue Λ (F.loopWalk f i (A.period + 1)) =
        classValue Λ (F.loopWalk f i A.period) * a := by
      rw [loopWalk, A.segment_succ_last, List.map_append, classValue_append]
      congr 1
      have hd : (A.dart (i + A.period)).2 = (A.dart i).2 := by
        rw [← A.moveDart_dart, moveDart_snd]
      have hc : cls H (F.rep f • (A.dart (i + A.period)).1) = cls H (F.rep f • (A.dart i).1) := by
        simpa using F.cls_edge_periodic f i 1
      cases hb : (A.dart i).2 <;> simp [a, classValue, EdgeForest.walkValue, hd, hc, hb]
    rw [show classValue Λ (F.loopWalk f (i + 1) A.period) =
        a⁻¹ * classValue Λ (F.loopWalk f i A.period) * a⁻¹⁻¹ by
      rw [inv_inv, mul_assoc, ← h₂, h₁, inv_mul_cancel_left], conj_pow, conj_eq_one_iff]
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (hstep i).trans ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- Labels that give every loop in `R` an order dividing `n` and separate two walks. -/
def Separated (n : ℕ) (R : Finset ι) (P Q : List (E × Bool)) : Prop :=
  ∃ (M : Type) (_ : Group M) (Λ : EdgeClass H E → M),
    (∀ f ∈ R, classValue Λ (F.loopWalk f 0 A.period) ^ n = 1) ∧ classValue Λ P ≠ classValue Λ Q

/-- Every unspelt reduced walk in `Ed'` between equivalent vertices is separated from the trivial
one. -/
def Plain (n : ℕ) (R : Finset ι) (Ed' : Finset (EdgeClass H E)) : Prop :=
  ∀ x y P, IsEdgeWalk T.ends x P y → P ≠ [] → IsReducedWalk P →
    (∀ s ∈ P, cls H s.1 ∈ Ed') → ¬ A.IsSpelt (n - 1) P → cls H x = cls H y → F.Separated n R P []

/-- An unspelt reduced walk in `Ed'` with the ends of the rest of a further loop, which has one
edge outside `Ed'`, is that rest or is separated from it. -/
def Extended (n : ℕ) (R : Finset ι) (Ed' : Finset (EdgeClass H E)) : Prop :=
  ∀ f ∉ R, ∀ i : ℤ, cls H (F.rep f • (A.dart i).1) ∉ Ed' →
    (∀ j, i < j → j < i + A.period → cls H (F.rep f • (A.dart j).1) ∈ Ed') →
    ∀ y P, IsEdgeWalk T.ends (F.rep f • A.pos (i + 1)) P y →
      cls H y = cls H (F.rep f • A.pos (i + A.period)) → IsReducedWalk P →
      (∀ s ∈ P, cls H s.1 ∈ Ed') → ¬ A.IsSpelt (n - 1) P → P ≠ F.loopWalk f (i + 1) (A.period - 1) →
      F.Separated n R P (F.loopWalk f (i + 1) (A.period - 1))

/-- The value of a loop with one private edge. -/
theorem classValue_loop {M : Type*} [Group M] (Λ : EdgeClass H E → M) (f : ι) (i : ℤ) :
    classValue Λ (F.loopWalk f i A.period) = classValue Λ [moveDart (F.rep f) (A.dart i)] *
      classValue Λ (F.loopWalk f (i + 1) (A.period - 1)) := by
  rw [loopWalk, A.segment_period]
  exact classValue_cons Λ _ _

theorem rest_avoids {f g : ι} {i i' : ℤ}
    (h : ∀ j, i < j → j < i + A.period →
      cls H (F.rep f • (A.dart j).1) ≠ cls H (F.rep g • (A.dart i').1)) :
    ∀ s ∈ F.loopWalk f (i + 1) (A.period - 1), cls H s.1 ≠ cls H (F.rep g • (A.dart i').1) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  obtain ⟨j, h₁, h₂, rfl⟩ := A.exists_of_mem_segment ht
  exact h j (by omega) (by have := A.period_pos; omega)

section Step

variable [DecidableEq ι] {n : ℕ} {R : Finset ι} {Ed' : Finset (EdgeClass H E)} {g : ι} {i₀ : ℤ}
  (hg : g ∈ R)
  (hother : ∀ f ∈ R, f ≠ g → ∀ j, cls H (F.rep f • (A.dart j).1) ≠ cls H (F.rep g • (A.dart i₀).1))
  (hself : ∀ j, i₀ < j → j < i₀ + A.period →
    cls H (F.rep g • (A.dart j).1) ≠ cls H (F.rep g • (A.dart i₀).1))

include hg hother hself

/-- New labels: the private edge gets the inverse of the rest of its loop, times `z`. -/
theorem exists_extend {M' M : Type} [Group M'] [Group M] (φ : M' →* M) (z : M) (hz : z ^ n = 1)
    (Λ' : EdgeClass H E → M')
    (hΛ' : ∀ f ∈ R.erase g, classValue Λ' (F.loopWalk f 0 A.period) ^ n = 1) :
    ∃ Λ : EdgeClass H E → M, (∀ f ∈ R, classValue Λ (F.loopWalk f 0 A.period) ^ n = 1) ∧
      (∀ l : List (E × Bool), (∀ s ∈ l, cls H s.1 ≠ cls H (F.rep g • (A.dart i₀).1)) →
        classValue Λ l = φ (classValue Λ' l)) ∧
      ∀ s : E × Bool, cls H s.1 = cls H (F.rep g • (A.dart i₀).1) → classValue Λ [s] =
        if s.2 = (A.dart i₀).2 then z * (φ (classValue Λ' (F.loopWalk g (i₀ + 1) (A.period - 1))))⁻¹
        else φ (classValue Λ' (F.loopWalk g (i₀ + 1) (A.period - 1))) * z⁻¹ := by
  classical
  set e := cls H (F.rep g • (A.dart i₀).1) with he
  set K := φ (classValue Λ' (F.loopWalk g (i₀ + 1) (A.period - 1)))
  let Λ : EdgeClass H E → M := fun q =>
    if q = e then (if (A.dart i₀).2 then z * K⁻¹ else K * z⁻¹) else φ (Λ' q)
  have havoid : ∀ l : List (E × Bool), (∀ s ∈ l, cls H s.1 ≠ e) →
      classValue Λ l = φ (classValue Λ' l) := fun l hl => by
    rw [map_classValue]
    exact classValue_congr _ fun s hs => by simp [Λ, hl s hs]
  have hdart : ∀ s : E × Bool, cls H s.1 = e →
      classValue Λ [s] = if s.2 = (A.dart i₀).2 then z * K⁻¹ else K * z⁻¹ := by
    rintro ⟨f, b⟩ hf
    cases b <;> cases hd : (A.dart i₀).2 <;>
      simp [classValue, EdgeForest.walkValue, Λ, hf, hd]
  refine ⟨Λ, fun f hf => ?_, havoid, hdart⟩
  by_cases hfg : f = g
  · subst hfg
    rw [← F.classValue_pow_iff Λ n f i₀, F.classValue_loop, hdart _ (by rw [moveDart_fst]),
      moveDart_snd, if_pos rfl, havoid _ (F.rest_avoids hself), inv_mul_cancel_right, hz]
  · rw [havoid _ fun s hs => ?_, ← map_pow, hΛ' f (mem_erase.2 ⟨hfg, hf⟩), map_one]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    obtain ⟨j, -, -, rfl⟩ := A.exists_of_mem_segment ht
    exact hother f hf hfg j

/-- Two walks avoiding the private edge stay separated. -/
theorem separated_of_avoid {P Q : List (E × Bool)}
    (hP : ∀ s ∈ P, cls H s.1 ≠ cls H (F.rep g • (A.dart i₀).1))
    (hQ : ∀ s ∈ Q, cls H s.1 ≠ cls H (F.rep g • (A.dart i₀).1))
    (h : F.Separated n (R.erase g) P Q) : F.Separated n R P Q := by
  obtain ⟨M, _, Λ', hkill, hne⟩ := h
  obtain ⟨Λ, hΛ, havoid, -⟩ :=
    F.exists_extend hg hother hself (MonoidHom.id M) 1 (one_pow _) Λ' hkill
  refine ⟨M, inferInstance, Λ, hΛ, ?_⟩
  rwa [havoid P hP, havoid Q hQ]

variable (hn : 2 ≤ n) (hsp : F.core.special = ∅) (hRmem : ∀ f ∈ R, ∀ j : ℤ,
    cls H (F.rep f • (A.dart j).1) ∈ Ed')
  (hplain : F.Plain n (R.erase g) (Ed'.erase (cls H (F.rep g • (A.dart i₀).1))))
  (hext : F.Extended n (R.erase g) (Ed'.erase (cls H (F.rep g • (A.dart i₀).1))))

include hn hsp hRmem hplain hext

omit hother hn in
/-- The letter between two crossings of the private edge can be made non-trivial. -/
theorem exists_letter_ne_one {s t : E × Bool} {γ P : List (E × Bool)}
    (hs : cls H s.1 = cls H (F.rep g • (A.dart i₀).1))
    (ht : cls H t.1 = cls H (F.rep g • (A.dart i₀).1))
    (hγ : ∀ u ∈ γ, cls H u.1 ≠ cls H (F.rep g • (A.dart i₀).1))
    {x y : V} (hP : IsEdgeWalk T.ends x P y) (hred : IsReducedWalk P)
    (hPE : ∀ u ∈ P, cls H u.1 ∈ Ed') (hns : ¬ A.IsSpelt (n - 1) P) (hin : s :: γ ++ [t] <:+: P)
    (hfw : ∀ y : G, s :: γ ++ [t] ≠ (A.segment i₀ (A.period + 1)).map (moveDart y))
    (hbw : ∀ y : G, s :: γ ++ [t] ≠
      (((A.segment i₀ (A.period + 1)).map (moveDart y)).map flipDart).reverse) :
    ∃ (M : Type) (_ : Group M) (Λ : EdgeClass H E → M),
      (∀ f ∈ R.erase g, classValue Λ (F.loopWalk f 0 A.period) ^ n = 1) ∧
      (if s.2 = (A.dart i₀).2 then (classValue Λ (F.loopWalk g (i₀ + 1) (A.period - 1)))⁻¹ else 1) *
        classValue Λ γ *
        (if t.2 = (A.dart i₀).2 then 1 else classValue Λ (F.loopWalk g (i₀ + 1) (A.period - 1))) ≠
        1 := by
  classical
  obtain ⟨l₁, l₂, hl⟩ := hin
  rw [← hl] at hP
  obtain ⟨z₁, -, hP'⟩ := IsEdgeWalk.append_iff.1
    (show IsEdgeWalk T.ends x (l₁ ++ ((s :: γ ++ [t]) ++ l₂)) y by rwa [← List.append_assoc])
  obtain ⟨z₂, hwalk, -⟩ := IsEdgeWalk.append_iff.1 hP'
  obtain ⟨hs₀, hwalk'⟩ := hwalk
  obtain ⟨z₃, hγw, htw⟩ := IsEdgeWalk.append_iff.1 hwalk'
  have hz₃ : T.tail t = z₃ := htw.1
  subst hz₃
  have hγred : IsReducedWalk γ := by
    refine hred.infix ?_
    rw [← hl]
    exact ((List.infix_append [s] γ [t]).trans (by exact ⟨l₁, l₂, by simp⟩)).map _
  have hγE : ∀ u ∈ γ, cls H u.1 ∈ Ed'.erase (cls H (F.rep g • (A.dart i₀).1)) := fun u hu =>
    mem_erase.2 ⟨hγ u hu, hPE u (by rw [← hl]; simp [hu])⟩
  have hγns : ¬ A.IsSpelt (n - 1) γ := fun h => hns (h.mono (by rw [← hl]; exact
    ⟨l₁ ++ [s], [t] ++ l₂, by simp⟩))
  obtain ⟨h, hh, hhe⟩ := cls_eq_iff.1 hs
  obtain ⟨h', hh', hhe'⟩ := cls_eq_iff.1 ht
  have hsdart : moveDart h (moveDart (F.rep g) (A.dart i₀)) = (s.1, (A.dart i₀).2) :=
    Prod.ext hhe rfl
  have htdart : moveDart h' (moveDart (F.rep g) (A.dart i₀)) = (t.1, (A.dart i₀).2) :=
    Prod.ext hhe' rfl
  have hfwd : ∀ {k : G} {u : E}, k • F.rep g • (A.dart i₀).1 = u →
      T.ends u (A.dart i₀).2 = k • F.rep g • A.pos (i₀ + 1) ∧
      T.ends u (!(A.dart i₀).2) = k • F.rep g • A.pos i₀ := by
    rintro k _ rfl
    exact ⟨by rw [T.ends_smul, T.ends_smul]; exact congrArg _ (congrArg _ (A.head_dart i₀)),
      by rw [T.ends_smul, T.ends_smul]⟩
  have hfree : ∀ (k k' : G) (p : ℤ), k ∈ H → k' ∈ H → k • F.rep g • A.pos p = k' • F.rep g • A.pos p →
      k = k' := fun k k' p hk hk' he => by
    have := F.core.eq_one_of_smul_eq (F.vert_mem g p) (by simp [hsp]) (mul_mem (inv_mem hk') hk)
      (by rw [mul_smul, he, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  have hne_adj : γ = [] → s.1 ≠ t.1 := fun hγ0 => by
    subst hγ0
    have hc : [s, t] <:+: P := ⟨l₁, l₂, by simpa using hl⟩
    exact (List.isChain_cons_cons.1 (hred.infix (hc.map Prod.fst))).1
  -- A forward crossing, a gap and a forward crossing spell the loop, unless separated.
  have hcore : ∀ {k k' : G} {δ : List (E × Bool)}, k ∈ H → k' ∈ H →
      IsEdgeWalk T.ends (k • F.rep g • A.pos (i₀ + 1)) δ (k' • F.rep g • A.pos i₀) →
      IsReducedWalk δ → (∀ u ∈ δ, cls H u.1 ∈ Ed'.erase (cls H (F.rep g • (A.dart i₀).1))) →
      ¬ A.IsSpelt (n - 1) δ →
      (∀ y : G, moveDart k (moveDart (F.rep g) (A.dart i₀)) :: δ ++
        [moveDart k' (moveDart (F.rep g) (A.dart i₀))] ≠
          (A.segment i₀ (A.period + 1)).map (moveDart y)) →
      F.Separated n (R.erase g) δ (F.loopWalk g (i₀ + 1) (A.period - 1)) := by
    intro k k' δ hk hk' hδw hδr hδE hδns hlong
    have hδ' := FreeTree.isEdgeWalk_moveDart k⁻¹ hδw
    rw [inv_smul_smul] at hδ'
    have hperiod : i₀ + 1 + ((A.period - 1 : ℕ) : ℤ) = i₀ + A.period := by
      have := A.period_pos; omega
    obtain ⟨M, _, Λ, hkill, hne⟩ := hext g (notMem_erase g R) i₀ (notMem_erase _ _)
      (fun j h₁ h₂ => mem_erase.2 ⟨hself j h₁ h₂, hRmem g hg j⟩) _ (δ.map (moveDart k⁻¹)) hδ'
      (by rw [cls_smul (inv_mem hk), cls_smul hk']
          simpa using (F.cls_pos_periodic g i₀ 1).symm)
      (FreeTree.isReducedWalk_moveDart _ hδr)
      (by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        rw [moveDart_fst, cls_smul (inv_mem hk)]
        exact hδE v hv)
      (fun hsp' => by
        obtain ⟨y, j, h⟩ := hsp'
        refine hδns ⟨k * y, j, h.imp (fun h => ?_) fun h => ?_⟩
        · have := h.map (moveDart k)
          simpa [List.map_map, Function.comp_def, ← moveDart_mul] using this
        · have := h.map (moveDart k)
          simpa [List.map_map, Function.comp_def, ← moveDart_mul, List.map_reverse,
            moveDart_flipDart] using this)
      (fun heq => by
        have hδeq : δ = (F.loopWalk g (i₀ + 1) (A.period - 1)).map (moveDart k) := by
          rw [← heq, List.map_map]
          simp [Function.comp_def, ← moveDart_mul]
        have hend : k' • F.rep g • A.pos i₀ = k • F.rep g • A.pos (i₀ + A.period) := by
          have h₁ := FreeTree.isEdgeWalk_moveDart k
            (F.isEdgeWalk_loopWalk g (i₀ + 1) (A.period - 1))
          rw [hperiod, ← hδeq] at h₁
          clear hδE hδr hδns hlong hδeq heq hδ'
          revert h₁ hδw
          generalize k • F.rep g • A.pos (i₀ + 1) = a
          generalize k' • F.rep g • A.pos i₀ = b
          generalize k • F.rep g • A.pos (i₀ + A.period) = c
          induction δ generalizing a with
          | nil => intro h₁ h₂; exact (show a = b from h₁).symm.trans h₂
          | cons u δ ih => intro h₁ h₂; exact ih _ h₁.2 h₂.2
        have hk'' : k' = k * (F.rep g * w * (F.rep g)⁻¹) := by
          refine hfree k' _ i₀ hk' (mul_mem hk (F.conj_mem g)) ?_
          rw [hend, mul_smul, mul_smul, mul_smul, inv_smul_smul, A.translates_self.smul_pos]
        refine hlong (k * F.rep g) (Eq.symm ?_)
        rw [A.segment_succ_last, A.segment_period, hδeq, hk'', loopWalk]
        simp [List.map_map, Function.comp_def, ← moveDart_mul, ← A.moveDart_dart i₀, mul_assoc])
    refine ⟨M, inferInstance, Λ, hkill, ?_⟩
    rwa [classValue_moveDart Λ (inv_mem hk)] at hne
  by_cases hsb : s.2 = (A.dart i₀).2 <;> by_cases htb : t.2 = (A.dart i₀).2
  · -- forwards, forwards
    have hseq : s = moveDart h (moveDart (F.rep g) (A.dart i₀)) := by rw [hsdart, ← hsb]
    have hteq : t = moveDart h' (moveDart (F.rep g) (A.dart i₀)) := by rw [htdart, ← htb]
    have hends₁ : T.ends s.1 s.2 = h • F.rep g • A.pos (i₀ + 1) := by
      rw [hsb]; exact (hfwd hhe).1
    have hends₂ : T.tail t = h' • F.rep g • A.pos i₀ := by
      show T.ends t.1 (!t.2) = _
      rw [htb]; exact (hfwd hhe').2
    obtain ⟨M, _, Λ, hkill, hne⟩ := hcore hh hh' (hends₁ ▸ hends₂ ▸ hγw)
      hγred hγE hγns (by rw [← hseq, ← hteq]; exact hfw)
    refine ⟨M, inferInstance, Λ, hkill, ?_⟩
    rw [if_pos hsb, if_pos htb, mul_one, ne_eq, inv_mul_eq_one]
    exact Ne.symm hne
  · -- forwards, backwards
    have htb' : (!t.2) = (A.dart i₀).2 := by
      revert htb; cases t.2 <;> cases (A.dart i₀).2 <;> simp
    have hends₁ : T.ends s.1 s.2 = h • F.rep g • A.pos (i₀ + 1) := by
      rw [hsb]; exact (hfwd hhe).1
    have hends₂ : T.tail t = h' • F.rep g • A.pos (i₀ + 1) := by
      show T.ends t.1 (!t.2) = _
      rw [htb']; exact (hfwd hhe').1
    have hne : γ ≠ [] := fun h0 => by
      refine hne_adj h0 ?_
      subst h0
      have he : T.ends s.1 s.2 = T.tail t := hγw
      rw [hends₁, hends₂] at he
      rw [← hhe, ← hhe', hfree h h' _ hh hh' he]
    obtain ⟨M, _, Λ, hkill, hne'⟩ := hplain _ _ γ hγw hne hγred hγE hγns (by
      rw [hends₁, hends₂, cls_smul hh, cls_smul hh'])
    refine ⟨M, inferInstance, Λ, hkill, ?_⟩
    rw [if_pos hsb, if_neg htb, ne_eq, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]
    exact hne'
  · -- backwards, forwards
    have hsb' : (!s.2) = (A.dart i₀).2 := by
      revert hsb; cases s.2 <;> cases (A.dart i₀).2 <;> simp
    have hends₁ : T.ends s.1 s.2 = h • F.rep g • A.pos i₀ := by
      rw [← (hfwd hhe).2, ← hsb', Bool.not_not]
    have hends₂ : T.tail t = h' • F.rep g • A.pos i₀ := by
      show T.ends t.1 (!t.2) = _
      rw [htb]; exact (hfwd hhe').2
    have hne : γ ≠ [] := fun h0 => by
      refine hne_adj h0 ?_
      subst h0
      have he : T.ends s.1 s.2 = T.tail t := hγw
      rw [hends₁, hends₂] at he
      rw [← hhe, ← hhe', hfree h h' _ hh hh' he]
    obtain ⟨M, _, Λ, hkill, hne'⟩ := hplain _ _ γ hγw hne hγred hγE hγns (by
      rw [hends₁, hends₂, cls_smul hh, cls_smul hh'])
    refine ⟨M, inferInstance, Λ, hkill, ?_⟩
    rw [if_neg hsb, if_pos htb, one_mul, mul_one]
    exact hne'
  · -- backwards, backwards
    have hsb' : (!s.2) = (A.dart i₀).2 := by
      revert hsb; cases s.2 <;> cases (A.dart i₀).2 <;> simp
    have htb' : (!t.2) = (A.dart i₀).2 := by
      revert htb; cases t.2 <;> cases (A.dart i₀).2 <;> simp
    have hseq : flipDart s = moveDart h (moveDart (F.rep g) (A.dart i₀)) := by
      rw [hsdart, ← hsb']; rfl
    have hteq : flipDart t = moveDart h' (moveDart (F.rep g) (A.dart i₀)) := by
      rw [htdart, ← htb']; rfl
    have hends₁ : T.ends s.1 s.2 = h • F.rep g • A.pos i₀ := by
      rw [← (hfwd hhe).2, ← hsb', Bool.not_not]
    have hends₂ : T.tail t = h' • F.rep g • A.pos (i₀ + 1) := by
      show T.ends t.1 (!t.2) = _
      rw [htb']; exact (hfwd hhe').1
    have hrev : ∀ {l : List (E × Bool)}, A.IsSpelt (n - 1) (l.map flipDart).reverse → A.IsSpelt (n - 1) l := by
      rintro l ⟨y, j, hy⟩
      refine ⟨y, j, hy.symm.imp (fun hy => ?_) fun hy => ?_⟩
      · have := (hy.reverse).map flipDart
        simpa [List.map_reverse, List.map_map, Function.comp_def] using this
      · have := (hy.reverse).map flipDart
        simpa [List.map_reverse, List.map_map, Function.comp_def] using this
    obtain ⟨M, _, Λ, hkill, hne⟩ := hcore hh' hh (δ := (γ.map flipDart).reverse)
      (by rw [← hends₁, ← hends₂]; exact FreeTree.isEdgeWalk_reverse hγw)
      (FreeTree.isReducedWalk_reverse hγred)
      (by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hu)
        exact hγE v hv)
      (fun hc => hγns (hrev hc))
      (fun y hc => hbw y (by
        rw [← hseq, ← hteq] at hc
        rw [← hc]
        simp [List.map_append, List.reverse_append, List.map_reverse, Function.comp_def]))
    refine ⟨M, inferInstance, Λ, hkill, ?_⟩
    rw [classValue_reverse] at hne
    rw [if_neg hsb, if_neg htb, one_mul, ne_eq, mul_eq_one_iff_inv_eq]
    exact hne

/-- **A crossing walk separates.** -/
theorem separated_of_crossing {P Q : List (E × Bool)} {x y : V}
    (hP : IsEdgeWalk T.ends x P y) (hred : IsReducedWalk P) (hPE : ∀ u ∈ P, cls H u.1 ∈ Ed')
    (hns : ¬ A.IsSpelt (n - 1) P)
    (hcross : ∃ u ∈ P, cls H u.1 = cls H (F.rep g • (A.dart i₀).1))
    (hQ : ∀ s ∈ Q, cls H s.1 ≠ cls H (F.rep g • (A.dart i₀).1)) : F.Separated n R P Q := by
  classical
  set e := cls H (F.rep g • (A.dart i₀).1) with he
  let J := {q : (E × Bool) × List (E × Bool) × (E × Bool) //
    q ∈ P.toFinset ×ˢ (P.sublists.toFinset ×ˢ P.toFinset)}
  let Gap : J → Prop := fun q => cls H q.1.1.1 = e ∧ cls H q.1.2.2.1 = e ∧
    (∀ u ∈ q.1.2.1, cls H u.1 ≠ e) ∧ q.1.1 :: q.1.2.1 ++ [q.1.2.2] <:+: P ∧
      (∀ y : G, q.1.1 :: q.1.2.1 ++ [q.1.2.2] ≠ (A.segment i₀ (A.period + 1)).map (moveDart y)) ∧
      ∀ y : G, q.1.1 :: q.1.2.1 ++ [q.1.2.2] ≠
        (((A.segment i₀ (A.period + 1)).map (moveDart y)).map flipDart).reverse
  have hchoice : ∀ q : J, ∃ (M : Type) (_ : Group M) (Λ : EdgeClass H E → M),
      (∀ f ∈ R.erase g, classValue Λ (F.loopWalk f 0 A.period) ^ n = 1) ∧
      (Gap q →
        (if q.1.1.2 = (A.dart i₀).2 then (classValue Λ (F.loopWalk g (i₀ + 1) (A.period - 1)))⁻¹
          else 1) * classValue Λ q.1.2.1 *
        (if q.1.2.2.2 = (A.dart i₀).2 then 1
          else classValue Λ (F.loopWalk g (i₀ + 1) (A.period - 1))) ≠ 1) := fun q => by
    by_cases hq : Gap q
    · obtain ⟨h₁, h₂, h₃, h₄, hfw, hbw⟩ := hq
      obtain ⟨M, i, Λ, h₅, h₆⟩ := F.exists_letter_ne_one hg hself hsp hRmem hplain
        hext h₁ h₂ h₃ hP hred hPE hns h₄ hfw hbw
      exact ⟨M, i, Λ, h₅, fun _ => h₆⟩
    · refine ⟨PUnit, inferInstance, fun _ => 1, fun f _ => Subsingleton.elim _ _,
        fun h => absurd h hq⟩
  choose Mq instq Λq hkillq hletq using hchoice
  have : Finite J := Finite.of_fintype _
  obtain ⟨m, ⟨eJ⟩⟩ := Finite.exists_equiv_fin J
  let M' := ∀ i : Fin m, Mq (eJ.symm i)
  let Λ' : EdgeClass H E → M' := fun c i => Λq (eJ.symm i) c
  let ev : ∀ i : Fin m, M' →* Mq (eJ.symm i) := fun i =>
    Pi.evalMonoidHom (fun i => Mq (eJ.symm i)) i
  have hproj : ∀ (i : Fin m) (l : List (E × Bool)),
      ev i (classValue Λ' l) = classValue (Λq (eJ.symm i)) l := fun i l => by
    rw [map_classValue]
    rfl
  have hkill' : ∀ f ∈ R.erase g, classValue Λ' (F.loopWalk f 0 A.period) ^ n = 1 := fun f hf => by
    funext i
    show ev i (classValue Λ' (F.loopWalk f 0 A.period) ^ n) = 1
    rw [map_pow, hproj]
    exact hkillq _ f hf
  set K := classValue Λ' (F.loopWalk g (i₀ + 1) (A.period - 1)) with hK
  let pre : E × Bool → M' := fun s => if s.2 = (A.dart i₀).2 then 1 else K
  let post : E × Bool → M' := fun s => if s.2 = (A.dart i₀).2 then K⁻¹ else 1
  have hlet : ∀ s t γ, cls H s.1 = e → cls H t.1 = e → (∀ u ∈ γ, cls H u.1 ≠ e) →
      s :: γ ++ [t] <:+: P → post s * classValue Λ' γ * pre t = 1 →
      (∃ y : G, s :: γ ++ [t] = (A.segment i₀ (A.period + 1)).map (moveDart y)) ∨
      ∃ y : G, s :: γ ++ [t] =
        (((A.segment i₀ (A.period + 1)).map (moveDart y)).map flipDart).reverse := by
    intro s t γ hs ht hγ hin heq
    by_contra! hno
    have hmem : ∀ u ∈ s :: γ ++ [t], u ∈ P := fun u hu => hin.subset hu
    let q : J := ⟨(s, γ, t), by
      simp only [mem_product, List.mem_toFinset, List.mem_sublists]
      exact ⟨hmem s (by simp), ((List.infix_append [s] γ [t]).trans hin).sublist,
        hmem t (by simp)⟩⟩
    have h₁ := hletq (eJ.symm (eJ q)) (by rw [eJ.symm_apply_apply]; exact ⟨hs, ht, hγ, hin, hno.1, hno.2⟩)
    apply h₁
    have h₂ := congrArg (ev (eJ q)) heq
    simp only [map_mul, map_one, pre, post, apply_ite (ev (eJ q)), K, hproj] at h₂
    rw [map_inv (ev (eJ q)), hproj] at h₂
    rw [show (eJ.symm (eJ q)).1.1 = s from congrArg (fun q : J => q.1.1) (eJ.symm_apply_apply q),
      show (eJ.symm (eJ q)).1.2.1 = γ from congrArg (fun q : J => q.1.2.1) (eJ.symm_apply_apply q),
      show (eJ.symm (eJ q)).1.2.2 = t from congrArg (fun q : J => q.1.2.2) (eJ.symm_apply_apply q)]
    exact h₂
  obtain ⟨Λ, hΛ, havoid, hdart⟩ :=
    F.exists_extend hg hother hself (labelIncl M' n) (labelGen M' n) labelGen_pow_self Λ' hkill'
  let zel : E × Bool → LabelFactor M' n true := fun s =>
    if decide (s.2 = (A.dart i₀).2) then Multiplicative.ofAdd (1 : ZMod n)
    else (Multiplicative.ofAdd (1 : ZMod n))⁻¹
  have hval : ∀ s, cls H s.1 = e → classValue Λ [s] =
      labelIncl M' n (pre s) * CoprodI.of (zel s) * labelIncl M' n (post s) := fun s hs => by
    rw [hdart s hs]
    by_cases h : s.2 = (A.dart i₀).2
    · simp only [pre, post, zel, h, decide_true, if_true, map_one, one_mul]
      rfl
    · simp only [pre, post, zel, h, decide_false, Bool.false_eq_true, if_false, map_one, mul_one]
      exact congrArg _ (map_inv _ _).symm
  -- Runs are too short to give the trivial letter.
  have hne_one : ∀ (s : E × Bool) (rest : List (E × Bool)) (r : ℕ), A.IsRun i₀ r (s :: rest) →
      s :: rest <:+: P → zel s ^ (r + 1) ≠ 1 := by
    intro s rest r hrun hin
    have hlt : r + 1 < n := by
      by_contra hge
      exact hns ((hrun.isSpelt (by omega)).mono hin)
    exact zsign_pow_ne_one hlt _
  have hword : ∀ (k : ℕ) (s : E × Bool) (rest : List (E × Bool)), rest.length = k →
      cls H s.1 = e → s :: rest <:+: P →
      ∃ (r : ℕ) (v : CoprodI (LabelFactor M' n)), A.IsRun i₀ r (s :: rest) ∧
        (v ∈ (labelIncl M' n).range ∨ ∃ (a c : M') (W : CoprodI.NeWord (LabelFactor M' n) true true),
          a ≠ 1 ∧ v = labelIncl M' n a * W.prod * labelIncl M' n c) ∧
        classValue Λ (s :: rest) =
          labelIncl M' n (pre s) * CoprodI.of (zel s ^ (r + 1)) * v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s rest hk hs hin
      by_cases hno : ∀ u ∈ rest, cls H u.1 ≠ e
      · obtain ⟨h, -, hhe⟩ := cls_eq_iff.1 hs
        refine ⟨0, labelIncl M' n (post s * classValue Λ' rest),
          Axis.isRun_zero (y := h * F.rep g) (by rw [mul_smul]; exact hhe), .inl ⟨_, rfl⟩, ?_⟩
        rw [classValue_cons, hval s hs, havoid rest hno, zero_add, pow_one, map_mul]
        simp [mul_assoc]
      · push Not at hno
        obtain ⟨γ, t, r₂, hrest, hγ, ht⟩ := exists_first (p := fun u => cls H u.1 = e) rest hno
        have hin' : t :: r₂ <:+: P :=
          (List.suffix_append (s :: γ) _).isInfix.trans (by rwa [hrest] at hin)
        obtain ⟨r, v, hrun, hv, hW⟩ := ih r₂.length (by rw [← hk, hrest]; simp; omega) t r₂ rfl ht
          hin'
        set a := post s * classValue Λ' γ * pre t with ha
        have hvalue : classValue Λ (s :: rest) = labelIncl M' n (pre s) * CoprodI.of (zel s) *
            (labelIncl M' n a * (CoprodI.of (zel t ^ (r + 1)) * v)) := by
          rw [hrest, classValue_cons, hval s hs, classValue_append, havoid γ hγ, hW, ha, map_mul,
            map_mul]
          simp [mul_assoc]
        by_cases ha1 : a = 1
        · have hfst := hlet s t γ hs ht hγ
            ((show s :: γ ++ [t] <+: s :: rest from ⟨r₂, by simp [hrest]⟩).isInfix.trans hin) ha1
          obtain ⟨hst, hrun'⟩ : s.2 = t.2 ∧ A.IsRun i₀ (r + 1) (s :: γ ++ t :: r₂) :=
            hfst.elim (fun ⟨y, hy⟩ => hrun.cons_forward hy) fun ⟨y, hy⟩ => hrun.cons_backward hy
          refine ⟨r + 1, v, by rw [hrest]; exact hrun', hv, ?_⟩
          rw [hvalue, ha1, map_one, one_mul, show zel t = zel s by simp only [zel, hst],
            pow_succ' (zel s) (r + 1), map_mul]
          simp [mul_assoc]
        · have hpow := hne_one t r₂ r hrun hin'
          obtain ⟨h, -, hhe⟩ := cls_eq_iff.1 hs
          refine ⟨0, labelIncl M' n a * (CoprodI.of (zel t ^ (r + 1)) * v),
            Axis.isRun_zero (y := h * F.rep g) (by rw [mul_smul]; exact hhe), .inr ?_,
            by rw [hvalue, zero_add, pow_one]⟩
          rcases hv with ⟨c, rfl⟩ | ⟨a', c, W, ha', rfl⟩
          · exact ⟨a, c, .singleton _ hpow, ha1,
              by rw [CoprodI.NeWord.prod_singleton, mul_assoc]⟩
          · refine ⟨a, c, (CoprodI.NeWord.singleton _ hpow).append Bool.noConfusion
              ((CoprodI.NeWord.singleton (M := LabelFactor M' n) (i := false) _ ha').append
                Bool.noConfusion W), ha1, ?_⟩
            rw [CoprodI.NeWord.append_prod, CoprodI.NeWord.append_prod,
              CoprodI.NeWord.prod_singleton, CoprodI.NeWord.prod_singleton]
            simp only [mul_assoc]
  obtain ⟨γ₀, s, rest, hP₀, hγ₀, hs⟩ := exists_first (p := fun u => cls H u.1 = e) P hcross
  have hin : s :: rest <:+: P := hP₀ ▸ (List.suffix_append γ₀ _).isInfix
  obtain ⟨r, v, hrun, hv, hW⟩ := hword rest.length s rest rfl hs hin
  have hpow := hne_one s rest r hrun hin
  refine ⟨CoprodI (LabelFactor M' n), inferInstance, Λ, hΛ, fun heq => ?_⟩
  rw [havoid Q hQ, hP₀, classValue_append, havoid γ₀ hγ₀, hW, ← mul_assoc, ← mul_assoc,
    ← map_mul] at heq
  rcases hv with ⟨c, rfl⟩ | ⟨a, c, W, ha, rfl⟩
  · exact incl_mul_mul_incl_ne _ c (.singleton _ hpow) _
      (by rwa [CoprodI.NeWord.prod_singleton])
  · exact incl_mul_mul_incl_ne _ c ((CoprodI.NeWord.singleton _ hpow).append Bool.noConfusion
      ((CoprodI.NeWord.singleton (M := LabelFactor M' n) (i := false) _ ha).append
        Bool.noConfusion W)) _ (by
      rw [CoprodI.NeWord.append_prod, CoprodI.NeWord.append_prod, CoprodI.NeWord.prod_singleton,
        CoprodI.NeWord.prod_singleton]
      refine Eq.trans ?_ heq
      simp only [mul_assoc]
      rfl)

end Step

variable [NeZero A.period]

omit [NeZero A.period] in
theorem eq_of_map_cls_eq (hsp : F.core.special = ∅) {x y y' : V} {P Q : List (E × Bool)}
    (hP : IsEdgeWalk T.ends x P y) (hQ : IsEdgeWalk T.ends x Q y')
    (hPE : ∀ u ∈ P, cls H u.1 ∈ F.core.edges)
    (h : P.map (fun s => (cls H s.1, s.2)) = Q.map fun s => (cls H s.1, s.2)) : P = Q := by
  induction P generalizing x Q with
  | nil => simpa using h.symm
  | cons s P ih =>
    cases Q with
    | nil => simp at h
    | cons t Q =>
      obtain ⟨⟨hc, hd⟩, h'⟩ := by simpa using h
      obtain ⟨k, hk, hke⟩ := cls_eq_iff.1 hc
      have hkfix : k = 1 := by
        refine F.core.eq_one_of_smul_eq (F.core.ends_mem_verts (hPE s List.mem_cons_self) (!s.2))
          (by simp [hsp]) hk ?_
        conv_lhs => rw [hP.1, ← hQ.1, ← T.ends_smul, hke, ← hd]
      rw [hkfix, one_smul] at hke
      have hst : s = t := Prod.ext hke.symm hd
      subst hst
      rw [ih hP.2 hQ.2 (fun u hu => hPE u (List.mem_cons_of_mem _ hu)) h']

/-- Walks in the core give walks of classes without backtracking. -/
theorem isEdgeWalk_map_cls (hsp : F.core.special = ∅) {x y : V} {P : List (E × Bool)}
    (hP : IsEdgeWalk T.ends x P y) (hr : IsReducedWalk P)
    (hPE : ∀ u ∈ P, cls H u.1 ∈ F.core.edges) (hx : cls H x ∈ F.core.verts)
    (hy : cls H y ∈ F.core.verts) :
    IsEdgeWalk F.loopSystem.ends ⟨cls H x, hx⟩ (P.map fun s => (cls H s.1, s.2)) ⟨cls H y, hy⟩ ∧
      (P.map fun s => (cls H s.1, s.2)).IsChain fun s t => t ≠ (s.1, !s.2) := by
  induction P generalizing x with
  | nil => obtain rfl : x = y := hP; exact ⟨rfl, List.isChain_nil⟩
  | cons a P ih =>
    have ha := hPE a List.mem_cons_self
    have hends : ∀ b, F.loopSystem.ends (cls H a.1) b =
        ⟨cls H (T.ends a.1 b), F.core.ends_mem_verts ha b⟩ := fun b => by
      show dite _ _ _ = _
      rw [dif_pos (by rw [FreeTree.endClass_cls]; exact F.core.ends_mem_verts ha b)]
      rfl
    obtain ⟨hw, hc⟩ := ih hP.2 hr.tail (fun u hu => hPE u (List.mem_cons_of_mem _ hu))
      (F.core.ends_mem_verts ha _)
    refine ⟨⟨(hends _).trans (Subtype.ext (congrArg (cls H) hP.1)), by rw [hends]; exact hw⟩, ?_⟩
    cases P with
    | nil => exact List.isChain_singleton _
    | cons b P =>
      refine List.isChain_cons_cons.2 ⟨fun hcon => ?_, hc⟩
      obtain ⟨hc', hd⟩ := Prod.ext_iff.1 hcon
      obtain ⟨k, hk, hke⟩ := cls_eq_iff.1 hc'
      change b.2 = !a.2 at hd
      have hz : T.ends b.1 a.2 = T.ends a.1 a.2 := by rw [← hP.2.1, hd, Bool.not_not]
      have hk1 : k = 1 := F.core.eq_one_of_smul_eq (F.core.ends_mem_verts ha a.2)
        (by simp [hsp]) hk (by rw [← T.ends_smul, hke, hz])
      rw [hk1, one_smul] at hke
      exact (List.isChain_cons_cons.1 hr).1 hke

/-- **The induction.** -/
theorem plain_and_extended [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hsp : F.core.special = ∅) (R : Finset ι) (Ed' : Finset (EdgeClass H E))
    (hadm : F.loopSystem.Admissible R Ed') (hEd : Ed' ⊆ F.core.edges) :
    F.Plain n R Ed' ∧ F.Extended n R Ed' := by
  classical
  induction R using Finset.strongInduction generalizing Ed' with
  | _ R ih =>
  have hmem : ∀ f ∈ R, ∀ j : ℤ, cls H (F.rep f • (A.dart j).1) ∈ Ed' := fun f hf j => by
    obtain ⟨k, hk⟩ : ∃ k : Fin A.period, (k : ℤ) = j % A.period := by
      have h₁ := Int.emod_nonneg j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
      have h₂ := Int.emod_lt_of_pos j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
      exact ⟨⟨(j % (A.period : ℤ)).toNat, by omega⟩, Int.toNat_of_nonneg h₁⟩
    rw [show j = (k : ℤ) + (j / A.period) * A.period by
      rw [hk, mul_comm]; exact (Int.emod_add_mul_ediv j _).symm, F.cls_edge_periodic]
    exact hadm.mem (f, k) hf
  have hres : ∀ (R' : Finset ι) (p : ι × Fin A.period), R ⊆ R' → p.1 ∈ R →
      F.loopSystem.IsPrivate R' p → ∀ f ∈ R', ∀ j : ℤ, (f = p.1 → (p.2 : ℤ) < j ∧
        j < (p.2 : ℤ) + A.period) → cls H (F.rep f • (A.dart j).1) ≠
          cls H (F.rep p.1 • (A.dart p.2).1) := by
    intro R' p _ _ hpriv f hf j hj he
    obtain ⟨k, hk⟩ : ∃ k : Fin A.period, (k : ℤ) = j % A.period := by
      have h₁ := Int.emod_nonneg j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
      have h₂ := Int.emod_lt_of_pos j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
      exact ⟨⟨(j % (A.period : ℤ)).toNat, by omega⟩, Int.toNat_of_nonneg h₁⟩
    rw [show j = (k : ℤ) + (j / A.period) * A.period by
      rw [hk, mul_comm]; exact (Int.emod_add_mul_ediv j _).symm, F.cls_edge_periodic] at he
    have hp := hpriv (f, k) hf he
    rw [← hp] at hj
    obtain ⟨h₁, h₂⟩ := hj rfl
    have h₃ := Int.emod_add_mul_ediv j (A.period : ℤ)
    rcases lt_trichotomy (j / (A.period : ℤ)) 0 with hd | hd | hd
    · have : (A.period : ℤ) * (j / A.period) ≤ -(A.period : ℤ) := by nlinarith
      dsimp only at h₁ h₂
      omega
    · rw [hd, mul_zero] at h₃
      dsimp only at h₁ h₂
      omega
    · have : (A.period : ℤ) ≤ (A.period : ℤ) * (j / A.period) := by nlinarith
      dsimp only at h₁ h₂
      omega
  -- One removal.
  have hstep : ∀ (R' : Finset ι) (p : ι × Fin A.period), R ⊆ R' → p.1 ∈ R →
      F.loopSystem.IsPrivate R' p →
      ∀ {P Q : List (E × Bool)} {x y : V}, IsEdgeWalk T.ends x P y → IsReducedWalk P →
        (∀ u ∈ P, cls H u.1 ∈ Ed') → ¬ A.IsSpelt (n - 1) P →
        (∀ s ∈ Q, cls H s.1 ≠ cls H (F.rep p.1 • (A.dart p.2).1)) →
        ((∀ s ∈ P, cls H s.1 ∈ Ed'.erase (cls H (F.rep p.1 • (A.dart p.2).1))) →
          F.Plain n (R.erase p.1) (Ed'.erase (cls H (F.rep p.1 • (A.dart p.2).1))) →
          F.Extended n (R.erase p.1) (Ed'.erase (cls H (F.rep p.1 • (A.dart p.2).1))) →
          F.Separated n (R.erase p.1) P Q) →
        F.Separated n R P Q := by
    intro R' p hRR' hp hpriv P Q x y hP hred hPE hns hQ hrec
    have hpR : F.loopSystem.IsPrivate R p := fun q hq => hpriv q (hRR' hq)
    have hadm' := hadm.erase (p := p) hp hpR
    obtain ⟨hplain, hext⟩ := ih (R.erase p.1) (erase_ssubset hp) _ hadm'
      ((erase_subset _ _).trans hEd)
    have hother : ∀ f ∈ R, f ≠ p.1 → ∀ j : ℤ, cls H (F.rep f • (A.dart j).1) ≠
        cls H (F.rep p.1 • (A.dart p.2).1) := fun f hf hfg j =>
      hres R' p hRR' hp hpriv f (hRR' hf) j fun h => absurd h hfg
    have hself : ∀ j : ℤ, (p.2 : ℤ) < j → j < (p.2 : ℤ) + A.period →
        cls H (F.rep p.1 • (A.dart j).1) ≠ cls H (F.rep p.1 • (A.dart p.2).1) := fun j h₁ h₂ =>
      hres R' p hRR' hp hpriv p.1 (hRR' hp) j fun _ => ⟨h₁, h₂⟩
    by_cases hcross : ∃ u ∈ P, cls H u.1 = cls H (F.rep p.1 • (A.dart p.2).1)
    · exact F.separated_of_crossing hp hother hself hn hsp hmem hplain hext hP hred hPE hns
        hcross hQ
    · push Not at hcross
      exact F.separated_of_avoid hp hother hself hcross hQ
        (hrec (fun s hs => mem_erase.2 ⟨hcross s hs, hPE s hs⟩) hplain hext)
  constructor
  · intro x y P hP hne hred hPE hns hxy
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exfalso
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil P hne
      have hPE' := fun v hv => hEd (hPE v hv)
      have hx : cls H x ∈ F.core.verts := by
        cases P with
        | nil => exact absurd rfl hne
        | cons a P => rw [← hP.1]; exact F.core.ends_mem_verts (hPE' a List.mem_cons_self) _
      obtain ⟨hw, hc⟩ := F.isEdgeWalk_map_cls hsp hP hred hPE' hx (hxy ▸ hx)
      have hy : (⟨cls H y, hxy ▸ hx⟩ : ↥F.core.verts) = ⟨cls H x, hx⟩ := Subtype.ext hxy.symm
      rw [hy] at hw
      refine hne (List.map_eq_nil_iff.1 (hadm.walk_eq hw ?_ hc (m := []) rfl (by simp)
        List.isChain_nil))
      intro s hs
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
      exact hPE v hv
    · obtain ⟨p, hp, hpriv⟩ := hadm.exists_private hR
      refine hstep R p subset_rfl hp hpriv hP hred hPE hns (by simp) fun hPE' hplain _ => ?_
      exact hplain x y P hP hne hred hPE' hns hxy
  · intro f hf i hi hrest y P hP hy hred hPE hns hne
    set L := F.loopWalk f (i + 1) (A.period - 1) with hLdef
    have hperiod : i + 1 + ((A.period - 1 : ℕ) : ℤ) = i + A.period := by
      have := A.period_pos; omega
    have hLw := F.isEdgeWalk_loopWalk f (i + 1) (A.period - 1)
    rw [hperiod] at hLw
    have hLE : ∀ s ∈ L, cls H s.1 ∈ Ed' := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      obtain ⟨j, h₁, h₂, rfl⟩ := A.exists_of_mem_segment ht
      exact hrest j (by omega) (by omega)
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exfalso
      have hx : cls H (F.rep f • A.pos (i + 1)) ∈ F.core.verts := F.vert_mem _ _
      have hy' : cls H y ∈ F.core.verts := hy ▸ F.vert_mem _ _
      obtain ⟨hw, hc⟩ := F.isEdgeWalk_map_cls hsp hP hred (fun u hu => hEd (hPE u hu)) hx hy'
      obtain ⟨hw', hc'⟩ := F.isEdgeWalk_map_cls hsp hLw
        (FreeTree.isReducedWalk_moveDart _ (A.isReducedWalk_segment _ _))
        (fun u hu => hEd (hLE u hu)) hx (F.vert_mem _ _)
      have he : (⟨cls H (F.rep f • A.pos (i + A.period)), F.vert_mem _ _⟩ : ↥F.core.verts) =
          ⟨cls H y, hy'⟩ := Subtype.ext hy.symm
      rw [he] at hw'
      refine hne (F.eq_of_map_cls_eq hsp hP hLw (fun u hu => hEd (hPE u hu))
        (hadm.walk_eq hw ?_ hc hw' ?_ hc'))
      · intro s hs
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
        exact hPE v hv
      · intro s hs
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
        exact hLE v hv
    · obtain ⟨r, hr⟩ := hR
      have hadm' := hadm.insert hf hi (fun q hq => by
        show cls H (F.rep q.1 • (A.dart q.2).1) ∈ _
        rw [show q.1 = f from hq]
        by_cases hqi : cls H (F.rep f • (A.dart q.2).1) = cls H (F.rep f • (A.dart i).1)
        · rw [hqi]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          set d := ((q.2 : ℤ) - i) % A.period
          have hd₁ : 0 ≤ d := Int.emod_nonneg _ (by have := A.period_pos; omega)
          have hd₂ : d < A.period := Int.emod_lt_of_pos _ (by have := A.period_pos; omega)
          have hq : (q.2 : ℤ) = (i + d) + (((q.2 : ℤ) - i) / A.period) * A.period := by
            have := Int.emod_add_mul_ediv ((q.2 : ℤ) - i) (A.period : ℤ)
            linarith
          rw [hq, F.cls_edge_periodic] at hqi ⊢
          have : d ≠ 0 := fun h0 => hqi (by rw [h0, add_zero])
          exact hrest _ (by omega) (by omega))
      obtain ⟨p, hp, hpf, hpriv⟩ := hadm'.exists_private_ne (f := f) (r := r)
        (mem_insert_of_mem hr) (fun h => hf (h ▸ hr))
      have hpR : p.1 ∈ R := by
        rcases mem_insert.1 hp with h | h
        exacts [absurd h hpf, h]
      have hfp : f ≠ p.1 := fun h => hf (h ▸ hpR)
      have hLavoid : ∀ s ∈ L, cls H s.1 ≠ cls H (F.rep p.1 • (A.dart p.2).1) := fun s hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        obtain ⟨j, h₁, h₂, rfl⟩ := A.exists_of_mem_segment ht
        exact hres _ p (subset_insert f R) hpR hpriv f (mem_insert_self _ _) j
          fun h => absurd h hfp
      refine hstep _ p (subset_insert f R) hpR hpriv hP hred hPE hns hLavoid fun hPE' _ hext => ?_
      exact hext f (fun h => hf (mem_erase.1 h).2) i (fun h => hi (mem_erase.1 h).2)
        (fun j h₁ h₂ => mem_erase.2 ⟨hres _ p (subset_insert f R) hpR hpriv f (mem_insert_self _ _)
          j fun h => absurd h hfp, hrest j h₁ h₂⟩)
        y P hP hy hred hPE' hns hne

end Family

/-- **The spelling theorem.**  The path from a vertex to its image under a non-trivial element of
the normal closure of a proper power spells the axis. -/
theorem Axis.isSpelt_path (A : Axis T w) (hA : A.Primitive)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {n : ℕ} (hn : 2 ≤ n) {u : G}
    (hu : u ∈ Subgroup.normalClosure ({w ^ n} : Set G)) (hu1 : u ≠ 1) (v : V) :
    A.IsSpelt (n - 1) (T.path v (u • v)) := by
  classical
  have : NeZero A.period := ⟨A.period_pos.ne'⟩
  obtain ⟨S, hS, hmem⟩ := exists_finset_of_mem_normalClosure hu
  set H := Subgroup.closure ((fun x => x * w * x⁻¹) '' (S : Set G)) with hH
  obtain ⟨hfg, R, F, hpts, hreps, hs⟩ := exists_family A hA hloc hS {v} hH
  have hsp := F.special_eq_empty hfg hloc hs
  have hv : cls H v ∈ F.core.verts := hpts v (mem_singleton_self v)
  have huH : u ∈ H := by
    refine (Subgroup.closure_le _).2 ?_ hmem
    rintro _ ⟨x, hx, rfl⟩
    show x * w ^ n * x⁻¹ ∈ H
    rw [← conj_pow]
    exact pow_mem (Subgroup.subset_closure (k := (fun x => x * w * x⁻¹) '' (S : Set G))
          ⟨x, hx, rfl⟩) n
  have huv : u • v ≠ v := fun h => hu1 (F.core.eq_one_of_smul_eq hv (by simp [hsp]) huH h)
  by_contra hns
  obtain ⟨hplain, -⟩ := F.plain_and_extended hn hsp univ F.core.edges
    (F.admissible hfg hloc hs) subset_rfl
  obtain ⟨M, _, Λ, hkill, hne⟩ := hplain v (u • v) _ (T.path_walk _ _)
    (FreeTree.path_ne_nil (T := T) (Ne.symm huv)) (T.path_reduced _ _)
    (fun s hs => F.core.convex v (u • v) hv (by rw [cls_smul huH]; exact hv) _
      (List.mem_map_of_mem hs)) hns (cls_smul huH v).symm
  obtain ⟨C, hC, hwalk⟩ := T.exists_potential fun e => Λ (cls H e)
  have hequiv : ∀ h ∈ H, ∀ x y, (C (h • x))⁻¹ * C (h • y) = (C x)⁻¹ * C y := by
    intro h hh x y
    rw [hwalk _ _ _ (T.path_walk x y),
      hwalk _ _ _ (FreeTree.isEdgeWalk_moveDart h (T.path_walk x y)), inv_mul_cancel_left,
      inv_mul_cancel_left]
    exact classValue_moveDart Λ hh _
  let θ : ↥H →* M := MonoidHom.mk' (fun h => (C v)⁻¹ * C ((h : G) • v)) fun a b => by
    have h₁ := hequiv a a.2 v ((b : G) • v)
    rw [Subgroup.coe_mul, mul_smul]
    calc (C v)⁻¹ * C ((a : G) • (b : G) • v)
        = (C v)⁻¹ * C ((a : G) • v) * ((C ((a : G) • v))⁻¹ * C ((a : G) • (b : G) • v)) := by group
      _ = _ := by rw [h₁]
  have hθrep : ∀ f, θ (⟨_, F.conj_mem f⟩ : ↥H) ^ n = 1 := by
    intro f
    have h₁ := hkill f (mem_univ f)
    set c : G := F.rep f * w * (F.rep f)⁻¹
    have h₂ : classValue Λ (F.loopWalk f 0 A.period) =
        (C (F.rep f • A.pos 0))⁻¹ * C (c • F.rep f • A.pos 0) := by
      have h := hwalk _ _ _ (F.isEdgeWalk_loopWalk f 0 A.period)
      rw [← A.translates_self.smul_pos 0] at h
      rw [show c • F.rep f • A.pos 0 = F.rep f • w • A.pos 0 by
        simp [c, mul_smul], h, inv_mul_cancel_left]
      rfl
    have h₃ : (C v)⁻¹ * C (c • v) = (C v)⁻¹ * C (F.rep f • A.pos 0) *
        classValue Λ (F.loopWalk f 0 A.period) * ((C v)⁻¹ * C (F.rep f • A.pos 0))⁻¹ := by
      have h := hequiv c (F.conj_mem f) (F.rep f • A.pos 0) v
      rw [inv_mul_eq_iff_eq_mul] at h
      rw [h, h₂]
      group
    show ((C v)⁻¹ * C (c • v)) ^ n = 1
    rw [h₃, conj_pow, h₁, mul_one, mul_inv_cancel]
  have hθu : θ ⟨u, huH⟩ = 1 := by
    have key : ∀ g (hg : g ∈ Subgroup.closure ((fun x => x * w ^ n * x⁻¹) '' (S : Set G))),
        ∀ hgH : g ∈ H, θ ⟨g, hgH⟩ = 1 := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem _ hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        intro hgH
        obtain ⟨f, h, hh, rfl⟩ := hreps x hx
        rw [show (⟨h * F.rep f * w ^ n * (h * F.rep f)⁻¹, hgH⟩ : ↥H) =
          (⟨h, hh⟩ : ↥H) * (⟨_, F.conj_mem f⟩ : ↥H) ^ n * (⟨h, hh⟩ : ↥H)⁻¹ from Subtype.ext (by
            show h * F.rep f * w ^ n * (h * F.rep f)⁻¹ =
              h * (F.rep f * w * (F.rep f)⁻¹) ^ n * h⁻¹
            rw [conj_pow]
            group), map_mul, map_mul, map_pow, hθrep, mul_one,
          map_inv, mul_inv_cancel]
      | one => exact fun _ => map_one θ
      | mul a b ha hb iha ihb =>
        intro hgH
        have hle : ∀ z ∈ Subgroup.closure ((fun x => x * w ^ n * x⁻¹) '' (S : Set G)), z ∈ H := by
          intro z hz
          refine (Subgroup.closure_le _).2 ?_ hz
          rintro _ ⟨x, hx, rfl⟩
          show x * w ^ n * x⁻¹ ∈ H
          rw [← conj_pow]
          exact pow_mem (Subgroup.subset_closure (k := (fun x => x * w * x⁻¹) '' (S : Set G))
          ⟨x, hx, rfl⟩) n
        rw [show (⟨a * b, hgH⟩ : ↥H) = (⟨a, hle a ha⟩ : ↥H) * ⟨b, hle b hb⟩ from rfl, map_mul,
          iha _, ihb _, one_mul]
      | inv a ha iha =>
        intro hgH
        rw [show (⟨a⁻¹, hgH⟩ : ↥H) = (⟨a, by simpa using inv_mem hgH⟩ : ↥H)⁻¹ from rfl, map_inv, iha _,
          inv_one]
    exact key u hmem huH
  refine hne ?_
  have h := hwalk _ _ _ (T.path_walk v (u • v))
  rw [show C (u • v) = C v by
    have := hθu
    rwa [MonoidHom.mk'_apply, inv_mul_eq_one, eq_comm] at this, eq_comm, mul_eq_left] at h
  exact h

end TreeSpelling
