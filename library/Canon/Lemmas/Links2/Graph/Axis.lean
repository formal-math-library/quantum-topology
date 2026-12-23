import Canon.Lemmas.Links2.Graph.Tree
import Canon.Published2.Graph.Axis
import Mathlib.Data.List.GetD

/-!
# Hyperbolic automorphisms of trees

An element of a group that acts on a tree without inversions and fixes no vertex has an axis.  The
vertices of the axis are those which the element moves by the smallest distance, and the axis is
unique up to the choice of its first edge.

## Main results

* `Published2.Graph.exists_isAxis`: existence.
* `Published2.Graph.IsAxis.exists_length_eq_iff`: the vertices of the axis.
* `Published2.Graph.IsAxis.eq_add`: uniqueness.
-/

namespace Published2.Graph

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L} {g : G}
  {ℓ : ℕ} {a : ℤ → L}

/-- Where there is an edge path there is a reduced one that is not longer. -/
theorem IsEdgePath.exists_isReduced_length_le {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    ∃ q, IsEdgePath Γ x q y ∧ IsReduced Γ q ∧ q.length ≤ p.length := by
  induction p generalizing x with
  | nil => exact ⟨[], h, .nil, le_rfl⟩
  | cons e p ih =>
    obtain ⟨he, h⟩ := h
    obtain ⟨q, hq, hr, hl⟩ := ih h
    cases q with
    | nil => exact ⟨[e], ⟨he, hq⟩, .singleton e, by simp⟩
    | cons f q =>
      by_cases hf : f = Γ.reverse e
      · refine ⟨q, ?_, hr.tail, ?_⟩
        · have h1 := hq.2
          rwa [hf, target_reverse, he] at h1
        · simp only [List.length_cons] at hl ⊢
          omega
      · exact ⟨e :: f :: q, ⟨he, hq⟩, List.isChain_cons_cons.2 ⟨hf, hr⟩, by simpa using hl⟩

/-- The start of an edge goes to the start of its image. -/
theorem IsAction.source_smul (hG : IsAction G Γ) (g : G) (e : L) :
    Γ.source (g • e) = g • Γ.source e := by
  rw [LinkGraph.source, hG.reverse_smul, hG.target_smul, LinkGraph.source]

/-- The image of an edge path under an element of a group that acts on the graph. -/
theorem IsEdgePath.smul (hG : IsAction G Γ) (g : G) {x y : V} {p : List L}
    (h : IsEdgePath Γ x p y) : IsEdgePath Γ (g • x) (p.map (g • ·)) (g • y) := by
  induction p generalizing x with
  | nil => exact congrArg (g • ·) h
  | cons e p ih =>
    refine ⟨(hG.source_smul g e).trans (congrArg (g • ·) h.1), ?_⟩
    rw [hG.target_smul]
    exact ih h.2

/-- The image of a reduced edge path is reduced. -/
theorem IsReduced.smul (hG : IsAction G Γ) (g : G) {p : List L} (h : IsReduced Γ p) :
    IsReduced Γ (p.map (g • ·)) := by
  rw [IsReduced, List.isChain_map]
  refine List.IsChain.imp (fun e f hef hfe => hef ?_) h
  rw [hG.reverse_smul] at hfe
  exact smul_left_cancel g hfe

/-- The part with `k` edges of an edge path, infinite in both directions, that starts at the edge
with the number `n`. -/
def axisPath (a : ℤ → L) : ℤ → ℕ → List L
  | _, 0 => []
  | n, k + 1 => a n :: axisPath a (n + 1) k

theorem length_axisPath (n : ℤ) (k : ℕ) : (axisPath a n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [axisPath, List.length_cons, ih]

theorem getElem?_axisPath (n : ℤ) {k i : ℕ} (hi : i < k) : (axisPath a n k)[i]? =
    some (a (n + i)) := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [axisPath]
    | succ i =>
      rw [axisPath, List.getElem?_cons_succ, ih (n + 1) (by omega)]
      simp [add_assoc, add_comm (1 : ℤ)]

theorem getLast?_axisPath (n : ℤ) (k : ℕ) : (axisPath a n (k + 1)).getLast? = some (a (n + k)) := by
  induction k generalizing n with
  | zero => simp [axisPath]
  | succ k ih =>
    rw [axisPath, List.getLast?_cons, ih]
    simp [add_assoc, add_comm (1 : ℤ)]

namespace IsAxis

theorem isEdgePath_axisPath (h : IsAxis Γ g ℓ a) (n : ℤ) (k : ℕ) :
    IsEdgePath Γ (Γ.source (a n)) (axisPath a n k) (Γ.source (a (n + k))) := by
  induction k generalizing n with
  | zero => simp [axisPath, IsEdgePath]
  | succ k ih =>
    refine ⟨rfl, ?_⟩
    have := ih (n + 1)
    rw [h.source_succ] at this
    convert this using 3
    push_cast
    ring

theorem isReduced_axisPath (h : IsAxis Γ g ℓ a) (n : ℤ) (k : ℕ) : IsReduced Γ (axisPath a n k) := by
  induction k generalizing n with
  | zero => exact .nil
  | succ k ih =>
    cases k with
    | zero => exact .singleton _
    | succ k => exact List.isChain_cons_cons.2 ⟨h.succ_ne_reverse n, ih (n + 1)⟩

/-- From every vertex of a connected graph a reduced edge path leads to an axis and meets it only at
its end. -/
theorem exists_path (h : IsAxis Γ g ℓ a) {x : V} {q : List L} {n : ℤ}
    (hq : IsEdgePath Γ x q (Γ.source (a n))) (hr : IsReduced Γ q) :
    ∃ (n : ℤ) (q : List L), IsEdgePath Γ x q (Γ.source (a n)) ∧ IsReduced Γ q ∧
      ∀ e ∈ q.getLast?, e ≠ Γ.reverse (a n) ∧ e ≠ a (n - 1) := by
  induction q using List.reverseRecOn generalizing n with
  | nil => exact ⟨n, [], hq, hr, by simp⟩
  | append_singleton q e ih =>
    obtain ⟨w, hw, he, he'⟩ := (isEdgePath_append Γ).1 hq
    have hr' : IsReduced Γ q := (List.isChain_append.1 hr).1
    by_cases h1 : e = Γ.reverse (a n)
    · refine ih (n := n + 1) ?_ hr'
      rw [h.source_succ, ← source_reverse, ← h1, he]
      exact hw
    · by_cases h2 : e = a (n - 1)
      · refine ih (n := n - 1) ?_ hr'
        rw [← h2, he]
        exact hw
      · exact ⟨n, q ++ [e], hq, hr, by simp [h1, h2]⟩

/-- The reduced edge path of a tree from a vertex to its image under an element with an axis: it
leads to the axis, follows it for the translation length, and leaves it. -/
theorem exists_reduced (h : IsAxis Γ g ℓ a) (x : V) :
    ∃ (n : ℤ) (q r : List L), IsEdgePath Γ x q (Γ.source (a n)) ∧ IsEdgePath Γ x r (g • x) ∧
      IsReduced Γ r ∧ r.length = 2 * q.length + ℓ := by
  have hG := h.toIsAction
  obtain ⟨p, hp, hpr⟩ := (h.exists_isEdgePath x (Γ.source (a 0))).choose_spec.exists_isReduced
  obtain ⟨n, q, hq, hr, he⟩ := h.exists_path hp hpr
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.length_pos.ne'
  refine ⟨n, q, q ++ (axisPath a n ℓ ++ inverse Γ (q.map (g • ·))), hq, ?_, ?_, ?_⟩
  · refine (isEdgePath_append Γ).2 ⟨_, hq, (isEdgePath_append Γ).2 ⟨_, h.isEdgePath_axisPath n ℓ,
      ?_⟩⟩
    have h1 := (hq.smul hG g).inverse
    rwa [← hG.source_smul, h.smul_eq] at h1
  · refine List.isChain_append.2 ⟨hr, List.isChain_append.2 ⟨h.isReduced_axisPath n ℓ,
      (hr.smul hG g).inverse, fun e₁ h₁ e₂ h₂ h₃ => ?_⟩, fun e₁ h₁ e₂ h₂ h₃ => ?_⟩
    · rw [hk, Nat.succ_eq_add_one, getLast?_axisPath, Option.mem_some_iff] at h₁
      simp only [inverse, List.head?_reverse, List.getLast?_map, Option.map_map, Option.mem_def,
        Option.map_eq_some_iff, Function.comp_apply] at h₂
      obtain ⟨e, h₄, h₅⟩ := h₂
      refine (he e h₄).2 (smul_left_cancel g ?_)
      rw [h.smul_eq, hk]
      have h₆ := congrArg Γ.reverse (h₅.trans h₃)
      rw [Γ.reverse_reverse, Γ.reverse_reverse, ← h₁] at h₆
      rw [h₆]
      congr 1
      push_cast
      ring
    · rw [hk, axisPath, List.cons_append, List.head?_cons, Option.mem_some_iff] at h₂
      refine (he e₁ h₁).1 ?_
      rw [h₂, h₃, Γ.reverse_reverse]
  · simp [inverse, length_axisPath]
    ring

/-- An edge path of a tree from a vertex to its image under an element with an axis has at least the
translation length, and only for the vertices of the axis can it have this length. -/
theorem length_le (h : IsAxis Γ g ℓ a) {x : V} {p : List L} (hp : IsEdgePath Γ x p (g • x)) :
    ℓ ≤ p.length ∧ (p.length = ℓ → ∃ n, Γ.source (a n) = x) := by
  obtain ⟨n, q, r, hq, hr, hrr, hl⟩ := h.exists_reduced x
  obtain ⟨r', hr', hrr', hl'⟩ := hp.exists_isReduced_length_le
  rw [eq_of_isReduced (fun _ _ => h.eq_nil) hr' hr hrr' hrr] at hl'
  refine ⟨by omega, fun hpl => ⟨n, ?_⟩⟩
  obtain rfl : q = [] := List.length_eq_zero_iff.1 (by omega)
  exact Eq.symm hq

/-- The vertices of the axis are those which the element moves by the translation length. -/
theorem exists_length_eq_iff (h : IsAxis Γ g ℓ a) {x : V} :
    (∃ p, IsEdgePath Γ x p (g • x) ∧ p.length = ℓ) ↔ ∃ n, Γ.source (a n) = x := by
  refine ⟨fun ⟨p, hp, hpl⟩ => (h.length_le hp).2 hpl, ?_⟩
  rintro ⟨n, rfl⟩
  refine ⟨axisPath a n ℓ, ?_, length_axisPath n ℓ⟩
  rw [← h.toIsAction.source_smul, h.smul_eq]
  exact h.isEdgePath_axisPath n ℓ

/-- The powers of the element translate its axis by the multiples of the translation length. -/
theorem zpow_smul (h : IsAxis Γ g ℓ a) (m n : ℤ) : g ^ m • a n = a (n + m * ℓ) := by
  induction m using Int.induction_on generalizing n with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, mul_smul, h.smul_eq, ih]
    congr 1
    ring
  | pred m ih =>
    have h' : g⁻¹ • a n = a (n - ℓ) := inv_smul_eq_iff.2 (by rw [h.smul_eq, sub_add_cancel])
    rw [zpow_sub_one, mul_smul, h', ih]
    congr 1
    ring

/-- **The axis is unique**: two axes of the same element of a group that acts on a tree have the
same translation length and differ by a shift of the numbers. -/
theorem eq_add {ℓ' : ℕ} {b : ℤ → L} (h : IsAxis Γ g ℓ a) (h' : IsAxis Γ g ℓ' b) :
    ℓ' = ℓ ∧ ∃ k, ∀ n, b n = a (n + k) := by
  have hG := h.toIsAction
  obtain ⟨p, hp, hpl⟩ := h.exists_length_eq_iff.2 ⟨0, rfl⟩
  obtain ⟨p', hp', hpl'⟩ := h'.exists_length_eq_iff.2 ⟨0, rfl⟩
  obtain rfl : ℓ' = ℓ := le_antisymm (hpl ▸ (h'.length_le hp).1) (hpl' ▸ (h.length_le hp').1)
  obtain ⟨k, hk⟩ := (h.length_le hp').2 hpl'
  refine ⟨rfl, k, fun n => ?_⟩
  have h₁ := h'.isEdgePath_axisPath 0 ℓ'
  have h₂ := h.isEdgePath_axisPath k ℓ'
  rw [← h.smul_eq, hG.source_smul, hk] at h₂
  rw [← h'.smul_eq, hG.source_smul] at h₁
  have h₃ := eq_of_isReduced (fun _ _ => h.eq_nil) h₁ h₂ (h'.isReduced_axisPath _ _)
    (h.isReduced_axisPath _ _)
  have hℓ : (0 : ℤ) < ℓ' := mod_cast h.length_pos
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hℓ.ne')
  have hi' : i < ℓ' := by
    have := Int.emod_lt_of_pos n hℓ
    omega
  have h₄ : b (0 + i) = a (k + i) := by
    have := congrArg (·[i]?) h₃
    simpa only [getElem?_axisPath _ hi', Option.some_inj] using this
  have hn : n = 0 + i + n / ℓ' * ℓ' := by
    rw [zero_add, ← hi, mul_comm]
    exact (Int.emod_add_mul_ediv n ℓ').symm
  rw [hn, ← h'.zpow_smul, h₄, h.zpow_smul]
  congr 1
  ring

end IsAxis

/-- Each edge of an edge path starts where the one before it ends. -/
theorem IsEdgePath.isChain {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    p.IsChain fun e f => Γ.source f = Γ.target e := by
  induction p generalizing x with
  | nil => exact .nil
  | cons e p ih =>
    cases p with
    | nil => exact .singleton e
    | cons f p => exact List.isChain_cons_cons.2 ⟨h.2.1, ih h.2⟩

/-- **Hyperbolic automorphisms have an axis**: an element of a group that acts on a tree without
inversions has an axis if it fixes no vertex. -/
theorem exists_isAxis (hΓ : IsTree Γ) (hG : ActsWithoutInversions G Γ)
    (hg : ∀ x : V, g • x ≠ x) : ∃ (ℓ : ℕ) (a : ℤ → L), IsAxis Γ g ℓ a := by
  classical
  have hex : ∃ m x p, IsEdgePath Γ x p (g • x) ∧ p.length = m := by
    obtain ⟨x⟩ := hΓ.nonempty
    obtain ⟨p, hp⟩ := hΓ.exists_isEdgePath x (g • x)
    exact ⟨_, x, p, hp, rfl⟩
  obtain ⟨x, p, hp, hpl⟩ := Nat.find_spec hex
  obtain ⟨r, hr, hrr, hrl⟩ := hp.exists_isReduced_length_le
  have hmin (y : V) (q : List L) (hq : IsEdgePath Γ y q (g • y)) : r.length ≤ q.length :=
    (hrl.trans hpl.le).trans (Nat.find_min' hex ⟨y, q, hq, rfl⟩)
  obtain ⟨e, s, rfl⟩ : ∃ e s, r = e :: s := by
    cases r with
    | nil => exact absurd (Eq.symm hr) (hg x)
    | cons e s => exact ⟨e, s, rfl⟩
  have hlast : ∃ f, (e :: s).getLast? = some f ∧ Γ.target f = g • x ∧ g • e ≠ Γ.reverse f := by
    rcases List.eq_nil_or_concat' s with rfl | ⟨t, f, rfl⟩
    · exact ⟨e, rfl, hr.2, hG.smul_ne_reverse g e⟩
    · obtain ⟨he, hr⟩ := hr
      obtain ⟨y, hy, hf, hf'⟩ := (isEdgePath_append Γ).1 hr
      refine ⟨f, List.getLast?_concat (l := e :: t), hf', fun h => ?_⟩
      have h' : y = g • Γ.target e := by
        rw [← hG.target_smul, h, target_reverse, hf]
      have := hmin _ t (h' ▸ hy)
      simp at this
  obtain ⟨f, hf, hfx, hfe⟩ := hlast
  -- the edges of the path, and their translates
  let m := s.length + 1
  let c (i : ℕ) : L := (e :: s).getD i e
  have hc {i : ℕ} (hi : i < (e :: s).length) : (e :: s)[i] = c i :=
    (List.getD_eq_getElem _ e hi).symm
  have hf' : c s.length = f := by
    rw [← hc (by simp)]
    rw [List.getLast?_eq_getElem?] at hf
    simpa using hf
  have hcs {i : ℕ} (hi : i + 1 < m) : Γ.source (c (i + 1)) = Γ.target (c i) := by
    rw [← hc hi, ← hc (Nat.lt_of_succ_lt hi)]
    exact List.isChain_iff_getElem.1 hr.isChain i hi
  have hcr {i : ℕ} (hi : i + 1 < m) : c (i + 1) ≠ Γ.reverse (c i) := by
    rw [← hc hi, ← hc (Nat.lt_of_succ_lt hi)]
    exact List.isChain_iff_getElem.1 hrr i hi
  let a (n : ℤ) : L := g ^ (n / m) • c (n % m).toNat
  have hm : (0 : ℤ) < m := by positivity
  have ha (q : ℤ) {i : ℕ} (hi : i < m) : a (i + q * m) = g ^ q • c i := by
    have h₁ : ((i : ℤ) + q * m) / m = q := by
      rw [Int.add_mul_ediv_right _ _ hm.ne', Int.ediv_eq_zero_of_lt (by positivity) (mod_cast hi),
        zero_add]
    have h₂ : ((i : ℤ) + q * m) % m = i := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (mod_cast hi)]
    simp only [a, h₁, h₂, Int.toNat_natCast]
  have hn (n : ℤ) : ∃ (q : ℤ) (i : ℕ), i < m ∧ n = i + q * m := by
    refine ⟨n / m, (n % m).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos n hm
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg n hm.ne'), mul_comm]
      exact (Int.emod_add_mul_ediv n m).symm
  have hsucc (q : ℤ) : ((s.length : ℕ) : ℤ) + q * m + 1 = ((0 : ℕ) : ℤ) + (q + 1) * m := by
    simp only [m]
    push_cast
    ring
  refine ⟨m, a, hΓ, hG.toIsAction, fun n => ?_, fun n => ?_, s.length.succ_pos, fun n => ?_⟩
  · obtain ⟨q, i, hi, rfl⟩ := hn n
    rcases Nat.lt_or_ge (i + 1) m with hi' | hi'
    · have h₁ : (i : ℤ) + q * m + 1 = ((i + 1 : ℕ) : ℤ) + q * m := by
        push_cast
        ring
      rw [h₁, ha q hi', ha q hi, hG.source_smul, hG.target_smul, hcs hi']
    · obtain rfl : i = s.length := by omega
      rw [hsucc, ha (q + 1) s.length.succ_pos, ha q hi, hG.source_smul, hG.target_smul, hf', hfx,
        zpow_add_one, mul_smul]
      exact congrArg (g ^ q • g • ·) hr.1
  · obtain ⟨q, i, hi, rfl⟩ := hn n
    rcases Nat.lt_or_ge (i + 1) m with hi' | hi'
    · have h₁ : (i : ℤ) + q * m + 1 = ((i + 1 : ℕ) : ℤ) + q * m := by
        push_cast
        ring
      rw [h₁, ha q hi', ha q hi, hG.reverse_smul]
      exact fun h => hcr hi' (smul_left_cancel _ h)
    · obtain rfl : i = s.length := by omega
      rw [hsucc, ha (q + 1) s.length.succ_pos, ha q hi, hG.reverse_smul, hf', zpow_add_one,
        mul_smul]
      exact fun h => hfe (smul_left_cancel _ h)
  · obtain ⟨q, i, hi, rfl⟩ := hn n
    have h₁ : (i : ℤ) + q * m + m = i + (q + 1) * m := by ring
    rw [h₁, ha (q + 1) hi, ha q hi, ← mul_smul, ← zpow_one_add, add_comm]

end Published2.Graph
