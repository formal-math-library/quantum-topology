/-
The facets made of parallel sheets some of whose cuts are open.
-/
import Mathlib.Data.Finset.Max

/-!
# The facets made of parallel sheets

Over a point of the plane a left-directed foam with `N` sheets has the facets that its open cuts
leave: a run of `a` sheets with no open cut between them is an `a`-labelled facet.

* `FoamCat.SpaceFoam.facets`: the labels of the facets made of a run of sheets.
* `FoamCat.SpaceFoam.facets_append`, `FoamCat.SpaceFoam.facets_join`: two runs side by side.
* `FoamCat.SpaceFoam.exists_facets_last`, `FoamCat.SpaceFoam.exists_facets_first`: the last and the
  first facet of a run.
* `FoamCat.SpaceFoam.IsThin`: all labels are at most `n`.
-/

namespace FoamCat.SpaceFoam

/-- The labels of the facets made of the `d` sheets after the cut `i` when the cuts in `S` are
open: a facet is a run of sheets with no open cut between, and its label is their number. -/
def facetsFrom (S : Finset ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, d + 1 =>
    match facetsFrom S (i + 1) d with
    | [] => [1]
    | c :: l => if i + 1 ∈ S then 1 :: c :: l else (c + 1) :: l

/-- The labels of the facets made of the sheets between the cuts `i` and `j` when the cuts in `S`
are open. The cut `k` has `k` sheets on its left. -/
def facets (S : Finset ℕ) (i j : ℕ) : List ℕ := facetsFrom S i (j - i)

variable {S T : Finset ℕ} {i j l : ℕ}

/-- Facets only depend on the cuts between their sheets. -/
theorem facetsFrom_congr {d : ℕ} (h : ∀ x, i < x → x < i + d → (x ∈ S ↔ x ∈ T)) :
    facetsFrom S i d = facetsFrom T i d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [facetsFrom, facetsFrom, ih fun x hx hx' => h x (by omega) (by omega)]
    rcases d with _ | d
    · simp [facetsFrom]
    · have := h (i + 1) (by omega) (by omega)
      simp only [this]

/-- Facets only depend on the cuts between their sheets. -/
theorem facets_congr (h : ∀ x, i < x → x < j → (x ∈ S ↔ x ∈ T)) : facets S i j = facets T i j :=
  facetsFrom_congr fun x hx hx' => h x hx (by omega)

/-- No facet has the label `0`. -/
theorem zero_notMem_facetsFrom {d : ℕ} : 0 ∉ facetsFrom S i d := by
  induction d generalizing i with
  | zero => simp [facetsFrom]
  | succ d ih =>
    have := @ih (i + 1)
    rw [facetsFrom]
    rcases hf : facetsFrom S (i + 1) d with _ | ⟨c, l⟩
    · simp
    · rw [hf] at this
      split_ifs <;> simp_all

/-- Labels are not zero. -/
theorem zero_notMem_facets : 0 ∉ facets S i j := zero_notMem_facetsFrom

/-- A run of sheets has a facet. -/
theorem facetsFrom_ne_nil {d : ℕ} : facetsFrom S i (d + 1) ≠ [] := by
  rw [facetsFrom]
  rcases facetsFrom S (i + 1) d with _ | ⟨c, l⟩
  · simp
  · split_ifs <;> simp

/-- Between two numbers there is a facet. -/
theorem facets_ne_nil (h : i < j) : facets S i j ≠ [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [facets, show i + d + 1 - i = d + 1 by omega]
  exact facetsFrom_ne_nil

/-- The facets of two runs side by side. -/
theorem facetsFrom_add {d e : ℕ} {L R : List ℕ} {a b : ℕ} (h₁ : facetsFrom S i d = L ++ [a])
    (h₂ : facetsFrom S (i + d) e = b :: R) :
    facetsFrom S i (d + e) = if i + d ∈ S then L ++ a :: b :: R else L ++ (a + b) :: R := by
  induction d generalizing i L a with
  | zero => simp [facetsFrom] at h₁
  | succ d ih =>
    rw [Nat.add_right_comm, facetsFrom]
    rcases d with _ | d
    · obtain ⟨rfl, rfl⟩ : [] = L ∧ 1 = a := by
        have : [1] = L ++ [a] := h₁
        rw [← List.nil_append [1]] at this
        simpa using List.append_inj' this rfl
      simp only [Nat.zero_add] at h₂ ⊢
      rw [h₂]
      simp [Nat.add_comm]
    · rw [facetsFrom] at h₁
      rcases hf : facetsFrom S (i + 1) (d + 1) with _ | ⟨c, l⟩
      · exact absurd hf facetsFrom_ne_nil
      · have ih' := fun {L'} {a'} h => @ih (i + 1) L' a' h (by
          rwa [show i + 1 + (d + 1) = i + (d + 1 + 1) by omega])
        rw [show i + 1 + (d + 1) = i + (d + 1 + 1) by omega] at ih'
        rw [hf] at h₁ ih'
        by_cases hi : i + 1 ∈ S
        · simp only [if_pos hi] at h₁
          obtain ⟨L, rfl, hL⟩ : ∃ L', L = 1 :: L' ∧ c :: l = L' ++ [a] := by
            cases L with
            | nil => simp at h₁
            | cons x L => exact ⟨L, by simp_all, by simp_all⟩
          rw [ih' hL]
          cases L <;> split_ifs <;> simp
        · simp only [if_neg hi] at h₁
          cases L with
          | nil =>
            obtain ⟨rfl, rfl⟩ : c + 1 = a ∧ l = [] := by simpa using h₁
            rw [ih' (L' := []) rfl]
            split_ifs <;> simp [Nat.add_right_comm]
          | cons x L =>
            obtain ⟨rfl, rfl⟩ : c + 1 = x ∧ l = L ++ [a] := by simpa using h₁
            rw [ih' (L' := c :: L) rfl]
            split_ifs <;> simp

/-- Where two runs of sheets meet, two facets meet if the cut is open and one facet passes if it
is closed. -/
theorem facets_join {L R : List ℕ} {a b : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h₁ : facets S i j = L ++ [a]) (h₂ : facets S j l = b :: R) :
    facets S i l = if j ∈ S then L ++ a :: b :: R else L ++ (a + b) :: R := by
  have := facetsFrom_add (S := S) (i := i) (d := j - i) (e := l - j) h₁
    (by rwa [show i + (j - i) = j by omega])
  rwa [show i + (j - i) = j by omega, show j - i + (l - j) = l - i by omega] at this

/-- The sheets before a cut, by facets. -/
theorem exists_facets_eq_append (h : i < j) : ∃ L a, facets S i j = L ++ [a] :=
  (List.eq_nil_or_concat' _).resolve_left (facets_ne_nil h)

/-- The sheets after a cut, by facets. -/
theorem exists_facets_eq_cons (h : i < j) : ∃ b R, facets S i j = b :: R :=
  List.exists_cons_of_ne_nil (facets_ne_nil h)

/-- A run without open cuts is one facet. -/
theorem facetsFrom_of_forall {d : ℕ} (h : ∀ x, i < x → x < i + (d + 1) → x ∉ S) :
    facetsFrom S i (d + 1) = [d + 1] := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [facetsFrom, ih fun x hx hx' => h x (by omega) (by omega)]
    simp [h (i + 1) (by omega) (by omega)]

/-- Sheets without an open cut form one facet. -/
theorem facets_of_forall (hij : i < j) (h : ∀ x, i < x → x < j → x ∉ S) :
    facets S i j = [j - i] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [facets, show i + d + 1 - i = d + 1 by omega]
  exact facetsFrom_of_forall fun x hx hx' => h x hx (by omega)

@[simp]
theorem facets_self : facets S i i = [] := by
  simp [facets, facetsFrom]

/-- An open cut cuts the list of the facets. -/
theorem facets_append (hij : i ≤ j) (hjl : j ≤ l) (hj : j ∈ S) :
    facets S i l = facets S i j ++ facets S j l := by
  rcases hij.eq_or_lt with rfl | hij
  · simp
  rcases hjl.eq_or_lt with rfl | hjl
  · simp
  obtain ⟨L, a, h₁⟩ := exists_facets_eq_append (S := S) hij
  obtain ⟨b, R, h₂⟩ := exists_facets_eq_cons (S := S) hjl
  rw [facets_join hij.le hjl.le h₁ h₂, if_pos hj, h₁, h₂]
  simp

/-- The last facet of a run of sheets begins after the last open cut. -/
theorem exists_facets_last (hij : i < j) : ∃ p, i ≤ p ∧ p < j ∧ (p = i ∨ p ∈ S) ∧
    (∀ x, p < x → x < j → x ∉ S) ∧ facets S i j = facets S i p ++ [j - p] := by
  by_cases h : ∃ x ∈ S, i < x ∧ x < j
  · have hne : {x ∈ S | i < x ∧ x < j}.Nonempty := by
      obtain ⟨x, hx, hx'⟩ := h
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩
    have hm := Finset.max'_mem _ hne
    have hmax : ∀ x ∈ {x ∈ S | i < x ∧ x < j}, x ≤ Finset.max' _ hne := fun x hx =>
      Finset.le_max' _ x hx
    generalize Finset.max' _ hne = p at hm hmax
    obtain ⟨hpS, hip, hpj⟩ := Finset.mem_filter.1 hm
    have hp : ∀ x, p < x → x < j → x ∉ S := fun x hx hx' hxS =>
      absurd (hmax x (Finset.mem_filter.2 ⟨hxS, by omega, hx'⟩)) (by omega)
    exact ⟨p, hip.le, hpj, .inr hpS, hp, by
      rw [facets_append hip.le hpj.le hpS, facets_of_forall hpj hp]⟩
  · push Not at h
    have hp : ∀ x, i < x → x < j → x ∉ S := fun x hx hx' hxS => absurd (h x hxS hx) (by omega)
    exact ⟨i, le_rfl, hij, .inl rfl, hp, by simp [facets_of_forall hij hp]⟩

/-- The first facet of a run of sheets ends at the first open cut. -/
theorem exists_facets_first (hij : i < j) : ∃ q, i < q ∧ q ≤ j ∧ (q = j ∨ q ∈ S) ∧
    (∀ x, i < x → x < q → x ∉ S) ∧ facets S i j = (q - i) :: facets S q j := by
  by_cases h : ∃ x ∈ S, i < x ∧ x < j
  · have hne : {x ∈ S | i < x ∧ x < j}.Nonempty := by
      obtain ⟨x, hx, hx'⟩ := h
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩
    have hm := Finset.min'_mem _ hne
    have hmin : ∀ x ∈ {x ∈ S | i < x ∧ x < j}, Finset.min' _ hne ≤ x := fun x hx =>
      Finset.min'_le _ x hx
    generalize Finset.min' _ hne = q at hm hmin
    obtain ⟨hqS, hiq, hqj⟩ := Finset.mem_filter.1 hm
    have hq : ∀ x, i < x → x < q → x ∉ S := fun x hx hx' hxS =>
      absurd (hmin x (Finset.mem_filter.2 ⟨hxS, hx, by omega⟩)) (by omega)
    exact ⟨q, hiq, hqj.le, .inr hqS, hq, by
      rw [facets_append hiq.le hqj.le hqS, facets_of_forall hiq hq]; simp⟩
  · push Not at h
    have hq : ∀ x, i < x → x < j → x ∉ S := fun x hx hx' hxS => absurd (h x hxS hx) (by omega)
    exact ⟨j, hij, le_rfl, .inl rfl, hq, by simp [facets_of_forall hij hq]⟩

/-- No more than `n` of the `N` sheets lie on each other where the cuts in `S` are open: every facet
has a label at most `n`. -/
def IsThin (N n : ℕ) (S : Finset ℕ) : Prop := ∀ b, b + n < N → ∃ x ∈ S, b < x ∧ x ≤ b + n

variable {N n : ℕ}

/-- Sheets that lie on each other are at most `n`. -/
theorem IsThin.sub_le (h : IsThin N n S) (hj : j ≤ N) (hij : ∀ x, i < x → x < j → x ∉ S) :
    j - i ≤ n := by
  by_contra hlt
  obtain ⟨x, hx, hx₁, hx₂⟩ := h i (by omega)
  exact hij x hx₁ (by omega) hx

/-- Where more cuts are open, fewer sheets lie on each other. -/
theorem IsThin.mono {T : Finset ℕ} (h : IsThin N n S) (hST : ∀ x ∈ S, x ∈ T) : IsThin N n T :=
  fun b hb => by
    obtain ⟨x, hx, hx'⟩ := h b hb
    exact ⟨x, hST x hx, hx'⟩

/-- On the two sides of an open cut the facets are independent. -/
theorem IsThin.mix {S₁ S₂ : Finset ℕ} {m : ℕ} (h₁ : IsThin N n S₁) (h₂ : IsThin N n S₂)
    (hm : m ∈ S) (hS₁ : ∀ x ∈ S₁, x < m → x ∈ S) (hS₂ : ∀ x ∈ S₂, m < x → x ∈ S) :
    IsThin N n S := fun b hb => by
  by_cases hbm : m ≤ b
  · obtain ⟨x, hx, hx'⟩ := h₂ b hb
    exact ⟨x, hS₂ x hx (by omega), hx'⟩
  by_cases hmb : b + n < m
  · obtain ⟨x, hx, hx'⟩ := h₁ b hb
    exact ⟨x, hS₁ x hx (by omega), hx'⟩
  · exact ⟨m, hm, by omega, by omega⟩

end FoamCat.SpaceFoam
