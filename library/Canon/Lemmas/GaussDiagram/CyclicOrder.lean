/-
Lists of points of a circle in the order of their parameters.
-/
import Canon.GaussDiagram.Reidemeister
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.GaussDiagram.ReadOff

/-!
# Points of a circle listed in the order of their parameters  The arrow ends on a circle of a Gauss diagram of a projection are
listed in the order of their parameters in `[0, 2π)`.  The lemmas compare two such lists.

* `GaussDiagramB.eq_of_pairwise_lt_of_mem_iff`: two lists with the same members along which the
  parameter increases strictly are equal.
* `GaussDiagramB.map_eq_filter_of_pairwise_lt`: a map that keeps the order of the parameters
  carries such a list to the list of the members of another one that it reaches.
* `GaussDiagramB.isRotated_map_of_pairwise_lt`: a list of points of a circle met once around,
  starting anywhere, is a rotation of the list in the order of the parameters in `[0, T)`.
* `GaussDiagramB.next_eq_of_window`: the cyclic successor in such a list is the next point met
  around the circle.
-/

namespace GaussDiagramB

variable {α β : Type*}

/-- Two lists along which `θ` increases strictly and which have the same members are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {θ : α → ℝ} {l l' : List α}
    (hl : l.Pairwise fun e e' => θ e < θ e') (hl' : l'.Pairwise fun e e' => θ e < θ e')
    (h : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  have hnd : l.Nodup := hl.imp fun h => fun h' => by rw [h'] at h; exact lt_irrefl _ h
  have hnd' : l'.Nodup := hl'.imp fun h => fun h' => by rw [h'] at h; exact lt_irrefl _ h
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) hl hl'
    ((List.perm_ext_iff_of_nodup hnd hnd').2 h)

/-- Let `θ` increase strictly along `l` and `θ'` along `l'`, and let `f` carry the members of `l`
onto the members of `l'` that satisfy `p`, without decreasing the order of the parameters.  Then
`f` carries the list `l` to the list of the members of `l'` that satisfy `p`. -/
theorem map_eq_filter_of_pairwise_lt {θ : α → ℝ} {θ' : β → ℝ} {l : List α} {l' : List β}
    (hl : l.Pairwise fun e e' => θ e < θ e') (hl' : l'.Pairwise fun e e' => θ' e < θ' e')
    (f : α → β) (p : β → Bool) (hf : ∀ x ∈ l, f x ∈ l' ∧ p (f x) = true)
    (hsurj : ∀ y ∈ l', p y = true → ∃ x ∈ l, f x = y)
    (hmono : ∀ x ∈ l, ∀ y ∈ l, θ x < θ y → θ' (f x) < θ' (f y)) :
    l.map f = l'.filter p := by
  refine eq_of_pairwise_lt_of_mem_iff (θ := θ') ?_ (hl'.filter _) ?_
  · rw [List.pairwise_map]
    exact hl.imp_of_mem fun hx hy h => hmono _ hx _ hy h
  · intro y
    rw [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hf x hx
    · rintro ⟨hy, hp⟩
      exact hsurj y hy hp

/-- A list along which `U` increases strictly is the list of its members below a bound followed
by the list of its other members. -/
theorem filter_lt_append_filter_not_lt {U : α → ℝ} {l : List α}
    (hl : l.Pairwise fun e e' => U e < U e') (c : ℝ) :
    l.filter (fun x => decide (U x < c)) ++ l.filter (fun x => !decide (U x < c)) = l := by
  refine eq_of_pairwise_lt_of_mem_iff (θ := U) ?_ hl ?_
  · rw [List.pairwise_append]
    refine ⟨hl.filter _, hl.filter _, fun x hx y hy => ?_⟩
    rw [List.mem_filter] at hx hy
    have h1 : U x < c := by simpa using hx.2
    have h2 : ¬ U y < c := by simpa using hy.2
    exact lt_of_lt_of_le h1 (not_lt.1 h2)
  · intro x
    rw [List.mem_append, List.mem_filter, List.mem_filter]
    by_cases h : U x < c <;> simp [h]

/-- **Points of a circle listed once around.**  Let `U` increase strictly along the list `l` and
stay within one period `T`: no member has `U` as large as `U` of another member plus `T`.  Let
`f` carry the members of `l` onto the members of a list `l'` along which `θ'` increases strictly
with values in `[0, T)`, so that `U x` and `θ' (f x)` differ by a multiple of `T`.  Then `f`
carries `l` to a rotation of `l'`: both list the same points of the circle of length `T` in the
order in which they are met. -/
theorem isRotated_map_of_pairwise_lt {U : α → ℝ} {θ' : β → ℝ} {T : ℝ} {l : List α} {l' : List β}
    (hl : l.Pairwise fun e e' => U e < U e') (hwin : ∀ x ∈ l, ∀ y ∈ l, U y < U x + T)
    (hl' : l'.Pairwise fun e e' => θ' e < θ' e') (hθ' : ∀ y ∈ l', 0 ≤ θ' y ∧ θ' y < T)
    (f : α → β) (hf : ∀ x ∈ l, f x ∈ l' ∧ ∃ k : ℤ, U x = θ' (f x) + k * T)
    (hsurj : ∀ y ∈ l', ∃ x ∈ l, f x = y) : l.map f ~r l' := by
  rcases l with _ | ⟨x₁, t⟩
  · rcases l' with _ | ⟨y, t'⟩
    · exact List.IsRotated.refl _
    · obtain ⟨x, hx, -⟩ := hsurj y List.mem_cons_self
      exact absurd hx List.not_mem_nil
  set l := x₁ :: t with hldef
  have hx₁ : x₁ ∈ l := List.mem_cons_self
  obtain ⟨k₁, hk₁⟩ := (hf x₁ hx₁).2
  have hT : 0 < T := lt_of_le_of_lt (hθ' _ (hf x₁ hx₁).1).1 (hθ' _ (hf x₁ hx₁).1).2
  have hmin : ∀ x ∈ l, U x₁ ≤ U x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_refl _
    · exact ((List.pairwise_cons.1 hl).1 x hx').le
  -- the multiple of `T` is `k₁` below the bound and `k₁ + 1` above it
  have hlow : ∀ x ∈ l, U x < (k₁ + 1) * T → U x = θ' (f x) + k₁ * T := by
    intro x hx hlt
    obtain ⟨k, hk⟩ := (hf x hx).2
    have hb := hθ' _ (hf x hx).1
    have hb₁ := hθ' _ (hf x₁ hx₁).1
    have h1 := hmin x hx
    have hk_le : k ≤ k₁ := by
      have : (k : ℝ) * T < (k₁ + 1) * T := by linarith
      have := lt_of_mul_lt_mul_right this hT.le
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have hk_ge : k₁ ≤ k := by
      have : (k₁ : ℝ) * T < (k + 1) * T := by nlinarith
      have := lt_of_mul_lt_mul_right this hT.le
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    rw [hk, le_antisymm hk_le hk_ge]
  have hhigh : ∀ x ∈ l, ¬ U x < (k₁ + 1) * T → U x = θ' (f x) + (k₁ + 1) * T := by
    intro x hx hge
    obtain ⟨k, hk⟩ := (hf x hx).2
    have hb := hθ' _ (hf x hx).1
    have hb₁ := hθ' _ (hf x₁ hx₁).1
    have h1 := hwin x₁ hx₁ x hx
    have hk_le : k ≤ k₁ + 1 := by
      have : (k : ℝ) * T < (k₁ + 1 + 1) * T := by nlinarith
      have := lt_of_mul_lt_mul_right this hT.le
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have hk_ge : k₁ + 1 ≤ k := by
      have : ((k₁ : ℝ) + 1) * T < (k + 1) * T := by nlinarith [not_lt.1 hge]
      have := lt_of_mul_lt_mul_right this hT.le
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    rw [hk]
    have : k = k₁ + 1 := le_antisymm hk_le hk_ge
    rw [this]
    push_cast
    ring
  set l₁ := l.filter (fun x => decide (U x < (k₁ + 1) * T)) with hl₁
  set l₂ := l.filter (fun x => !decide (U x < (k₁ + 1) * T)) with hl₂
  have hsplit : l₁ ++ l₂ = l := filter_lt_append_filter_not_lt hl _
  have hmem₁ : ∀ x, x ∈ l₁ ↔ x ∈ l ∧ U x < (k₁ + 1) * T := by
    intro x
    rw [hl₁, List.mem_filter]
    simp
  have hmem₂ : ∀ x, x ∈ l₂ ↔ x ∈ l ∧ ¬ U x < (k₁ + 1) * T := by
    intro x
    rw [hl₂, List.mem_filter]
    simp
  have key : (l₂ ++ l₁).map f = l' := by
    refine eq_of_pairwise_lt_of_mem_iff (θ := θ') ?_ hl' ?_
    · rw [List.pairwise_map, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · refine (hl.filter _).imp_of_mem fun {x y} hx hy h => ?_
        have hx' := (hmem₂ x).1 hx
        have hy' := (hmem₂ y).1 hy
        have e1 := hhigh x hx'.1 hx'.2
        have e2 := hhigh y hy'.1 hy'.2
        linarith
      · refine (hl.filter _).imp_of_mem fun {x y} hx hy h => ?_
        have hx' := (hmem₁ x).1 hx
        have hy' := (hmem₁ y).1 hy
        have e1 := hlow x hx'.1 hx'.2
        have e2 := hlow y hy'.1 hy'.2
        linarith
      · intro x hx y hy
        have hx' := (hmem₂ x).1 hx
        have hy' := (hmem₁ y).1 hy
        have e1 := hhigh x hx'.1 hx'.2
        have e2 := hlow y hy'.1 hy'.2
        have h1 := hwin x₁ hx₁ x hx'.1
        have h2 := hmin y hy'.1
        have h3 := hlow x₁ hx₁ (by
          have hb₁ := hθ' _ (hf x₁ hx₁).1
          rw [hk₁]
          nlinarith)
        have hb₁ := hθ' _ (hf x₁ hx₁).1
        nlinarith
    · intro y
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ l := by
          rw [← hsplit]
          rcases List.mem_append.1 hx with h | h
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ h
        exact (hf x hx').1
      · intro hy
        obtain ⟨x, hx, rfl⟩ := hsurj y hy
        refine ⟨x, ?_, rfl⟩
        rw [← hsplit] at hx
        rcases List.mem_append.1 hx with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ h
  rw [← key, ← hsplit, List.map_append, List.map_append]
  exact List.isRotated_append

/-- **The next point around a circle.**  Let `θ` increase strictly along the list `l`, with values
in one period `[0, T)`.  If a translate of `θ y` by a multiple of `T` lies after `θ x` and no
translate of a parameter of a member of `l` lies strictly in between, then `y` is the cyclic
successor of `x` in `l`. -/
theorem next_eq_of_window [DecidableEq α] {θ : α → ℝ} {T : ℝ} {l : List α}
    (hl : l.Pairwise fun e e' => θ e < θ e') (hθ : ∀ e ∈ l, 0 ≤ θ e ∧ θ e < T) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (m : ℤ) (h1 : θ x < θ y + m * T)
    (hno : ∀ c ∈ l, ∀ k : ℤ, ¬ (θ x < θ c + k * T ∧ θ c + k * T < θ y + m * T)) :
    l.next x hx = y := by
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_next_window hl hθ hx
  have hz : l.next x hx ∈ l := List.next_mem l x hx
  have hT : 0 < T := lt_of_le_of_lt (hθ x hx).1 (hθ x hx).2
  rcases lt_trichotomy (θ y + m * T) (θ (l.next x hx) + k * T) with hlt | heq | hgt
  · exact absurd ⟨h1, hlt⟩ (hk3 y hy m)
  · have hb := hθ y hy
    have hb' := hθ _ hz
    have hkm : k = m := by
      have e : (θ (l.next x hx) - θ y) = ((m : ℝ) - k) * T := by linarith
      have h3 : ((m : ℝ) - k) * T < 1 * T := by linarith
      have h4 : (-1 : ℝ) * T < ((m : ℝ) - k) * T := by linarith
      have h5 := lt_of_mul_lt_mul_right h3 hT.le
      have h6 := lt_of_mul_lt_mul_right h4 hT.le
      have h7 : m - k < 1 := by exact_mod_cast h5
      have h8 : -1 < m - k := by exact_mod_cast h6
      omega
    rw [hkm] at heq
    exact eq_of_pairwise_lt_of_eq hl hz hy (by linarith)
  · exact absurd ⟨hk1, hgt⟩ (hno _ hz k)

end GaussDiagramB
