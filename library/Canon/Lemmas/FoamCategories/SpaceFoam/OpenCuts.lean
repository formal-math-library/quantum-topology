/-
The cuts between facets with given labels.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Crossings

/-!
# The cuts between facets with given labels

A sequence of labels is a row of sheets with some cuts open.

* `FoamCat.SpaceFoam.openCuts`: the cuts between the facets with given labels.
* `FoamCat.SpaceFoam.region_openCuts`: the labels are read off their cuts.
* `FoamCat.SpaceFoam.vertex_of_labels`: so are the vertices of webs.
* `FoamCat.SpaceFoam.crossing_of_labels`: what lies around two cuts inside a facet.
-/

open scoped symmDiff

namespace FoamCat.SpaceFoam

/-- The cuts between facets with the labels `l`, the first of which begins at the cut `i`. -/
def openCuts : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | _, [_] => ∅
  | i, a :: b :: l => insert (i + a) (openCuts (i + a) (b :: l))

variable {i n x : ℕ} {l X Y Z : List ℕ}

theorem openCuts_cons {a : ℕ} (hl : l ≠ []) :
    openCuts i (a :: l) = insert (i + a) (openCuts (i + a) l) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons b l => rfl

/-- The cuts between facets lie between their ends. -/
theorem mem_openCuts_lt (hl : ∀ a ∈ l, 0 < a) (hx : x ∈ openCuts i l) : i < x ∧ x < i + l.sum := by
  induction l generalizing i with
  | nil => simp [openCuts] at hx
  | cons a l ih =>
    by_cases h : l = []
    · subst h
      simp [openCuts] at hx
    · have ha := hl a (by simp)
      obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil h
      have hb := hl b (by simp)
      rw [openCuts_cons h, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp
        omega
      · have := ih (fun c hc => hl c (by simp [hc])) hx
        simp at this ⊢
        omega

/-- The cuts between the facets of two runs. -/
theorem mem_openCuts_append (hX : X ≠ []) (hY : Y ≠ []) : x ∈ openCuts i (X ++ Y) ↔
    x ∈ openCuts i X ∨ x = i + X.sum ∨ x ∈ openCuts (i + X.sum) Y := by
  induction X generalizing i with
  | nil => exact (hX rfl).elim
  | cons a X ih =>
    rw [List.cons_append, openCuts_cons (by simp [hY]), Finset.mem_insert]
    by_cases h : X = []
    · subst h
      simp [openCuts]
    · rw [ih h, openCuts_cons h, Finset.mem_insert]
      simp only [List.sum_cons, Nat.add_assoc, or_assoc]

/-- Labels are read off their cuts. -/
theorem facets_openCuts (hl : ∀ a ∈ l, 0 < a) : facets (openCuts i l) i (i + l.sum) = l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, 0 < b := fun b hb => hl b (by simp [hb])
    by_cases h : l = []
    · subst h
      rw [facets_of_forall (by simpa using ha) fun x _ _ => by simp [openCuts]]
      simp
    · rw [openCuts_cons h, List.sum_cons, ← Nat.add_assoc,
        facets_append (by omega) (Nat.le_add_right _ _) (Finset.mem_insert_self _ _),
        facets_of_forall (by omega) fun x hx hx' hxS => ?_,
        facets_congr (T := openCuts (i + a) l) fun x hx _ => ?_, ih hl']
      · simp
      · simp only [Finset.mem_insert]
        exact or_iff_right (by omega)
      · rcases Finset.mem_insert.1 hxS with rfl | hxS
        · omega
        · have := mem_openCuts_lt hl' hxS
          omega

/-- The labels of a run are read off the cuts between its ends. -/
theorem facets_eq_of_openCuts {S : Finset ℕ} {i' j' : ℕ} (hl : ∀ a ∈ X ++ Y ++ Z, 0 < a)
    (hi : i' = i + X.sum) (hj : j' = i + X.sum + Y.sum)
    (h : ∀ x, i' < x → x < j' → (x ∈ S ↔ x ∈ openCuts i (X ++ Y ++ Z))) : facets S i' j' = Y := by
  subst hi hj
  have hY : ∀ a ∈ Y, 0 < a := fun a ha => hl a (by simp [ha])
  have hX : ∀ a ∈ X, 0 < a := fun a ha => hl a (by simp [ha])
  have hZ : ∀ a ∈ Z, 0 < a := fun a ha => hl a (by simp [ha])
  conv_rhs => rw [← facets_openCuts (i := i + X.sum) hY]
  refine facets_congr fun x hx hx' => (h x hx hx').trans ?_
  by_cases hY₀ : Y = []
  · subst hY₀
    simp at hx'
    omega
  have e₁ : x ∈ openCuts i (X ++ Y ++ Z) ↔ x ∈ openCuts i (X ++ Y) := by
    by_cases hZ₀ : Z = []
    · simp [hZ₀]
    · rw [mem_openCuts_append (by simp [hY₀]) hZ₀]
      refine ⟨fun h => ?_, .inl⟩
      rcases h with h | h | h
      · exact h
      · simp at h
        omega
      · have := mem_openCuts_lt hZ h
        simp at this
        omega
  rw [e₁]
  by_cases hX₀ : X = []
  · simp [hX₀]
  · rw [mem_openCuts_append hX₀ hY₀]
    refine ⟨fun h => ?_, fun h => .inr (.inr h)⟩
    rcases h with h | h | h
    · have := mem_openCuts_lt hX h
      omega
    · omega
    · exact h

/-- A facet is cut in two. -/
theorem openCuts_split {a b : ℕ} : openCuts i (X ++ a :: b :: Z) =
    insert (i + X.sum + a) (openCuts i (X ++ (a + b) :: Z)) := by
  induction X generalizing i with
  | nil =>
    cases Z with
    | nil => simp [openCuts]
    | cons c Z => simp [openCuts, Nat.add_assoc]
  | cons x X ih =>
    rw [List.cons_append, openCuts_cons (by simp), ih, List.cons_append, openCuts_cons (by simp),
      Finset.insert_comm]
    simp [Nat.add_assoc]

theorem notMem_openCuts {a b : ℕ} (hl : ∀ c ∈ X ++ a :: b :: Z, 0 < c) :
    i + X.sum + a ∉ openCuts i (X ++ (a + b) :: Z) := by
  induction X generalizing i with
  | nil =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    cases Z with
    | nil => simp [openCuts]
    | cons c Z =>
      have := fun h => mem_openCuts_lt (i := i + (a + b)) (l := c :: Z) (x := i + a)
        (fun d hd => hl d (by simp at hd ⊢; tauto)) h
      simp only [List.nil_append, List.sum_nil, Nat.add_zero, openCuts, Finset.mem_insert, not_or]
      exact ⟨by omega, fun h => by have := this h; omega⟩
  | cons x X ih =>
    have hx := hl x (by simp)
    have ha := hl a (by simp)
    have hX : ∀ c ∈ X, 0 < c := fun c hc => hl c (by simp [hc])
    rw [List.cons_append, openCuts_cons (by simp), Finset.mem_insert, not_or]
    refine ⟨by simp; omega, ?_⟩
    have := ih (i := i + x) fun c hc => hl c (by simp at hc ⊢; tauto)
    simpa [Nat.add_assoc] using this

/-- The cut at a vertex that stands after `b` sheets. -/
def vertexCut (b : ℕ) : Vertex → ℕ
  | .merge a _ => b + a
  | .split a _ => b + a

/-- What lies around a cut between two facets with given labels. -/
theorem cut_of_labels {S : Finset ℕ} {A B : List ℕ} {a b c N : ℕ}
    (hl : ∀ x ∈ A ++ a :: b :: B, 0 < x) (hc : c = A.sum + a) (hN : N = (A ++ a :: b :: B).sum)
    (h : ∀ x, x ≠ c → (x ∈ S ↔ x ∈ openCuts 0 (A ++ a :: b :: B))) :
    beforeCut 0 S c = A ∧ leftOfCut 0 S c = a ∧ rightOfCut N S c = b ∧ afterCut N S c = B := by
  have h₁ : facets S 0 c = A ++ [a] :=
    facets_eq_of_openCuts (X := []) (Y := A ++ [a]) (Z := b :: B) (i := 0) (by simpa using hl) rfl
      (by simp [hc]) fun x _ hx => by simpa using h x hx.ne
  have h₂ : facets S c N = b :: B :=
    facets_eq_of_openCuts (X := A ++ [a]) (Y := b :: B) (Z := []) (i := 0) (by simpa using hl)
      (by simp [hc]) (by simp [hN]; omega) fun x hx _ => by simpa using h x hx.ne'
  simp [beforeCut, leftOfCut, rightOfCut, afterCut, h₁, h₂]

/-- A vertex of a web is read off its cut. -/
theorem vertex_of_labels {A B r : List ℕ} {v : Vertex} (hr : r = A ++ v.input ++ B)
    (hl : ∀ x ∈ r, 0 < x) (hv : ∀ x ∈ v.labels, 0 < x) :
    beforeCut 0 (openCuts 0 r) (vertexCut A.sum v) = A ∧
      seamVertex 0 r.sum (openCuts 0 r) (vertexCut A.sum v) = v ∧
      afterCut r.sum (openCuts 0 r) (vertexCut A.sum v) = B ∧
      openCuts 0 r ∆ {vertexCut A.sum v} = openCuts 0 (A ++ v.output ++ B) ∧
      0 < vertexCut A.sum v ∧ vertexCut A.sum v < r.sum := by
  subst hr
  cases v with
  | merge a b =>
    have ha := hv a (by simp [Vertex.labels])
    have hb := hv b (by simp [Vertex.labels])
    simp only [Vertex.input, Vertex.output, vertexCut, List.append_assoc, List.cons_append,
      List.nil_append] at hl ⊢
    have hs := openCuts_split (i := 0) (X := A) (a := a) (b := b) (Z := B)
    have hn := notMem_openCuts (i := 0) hl
    rw [Nat.zero_add] at hs hn
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_of_labels (c := A.sum + a) hl rfl rfl fun x _ => Iff.rfl
    refine ⟨h₁, ?_, h₄, ?_, by omega, by simp; omega⟩
    · rw [seamVertex, if_pos (by rw [hs]; exact Finset.mem_insert_self _ _), h₂, h₃]
    · rw [hs]
      ext x
      by_cases hx : x = A.sum + a <;> simp [Finset.mem_symmDiff, hx, hn]
  | split a b =>
    have ha := hv a (by simp [Vertex.labels])
    have hb := hv b (by simp [Vertex.labels])
    simp only [Vertex.input, Vertex.output, vertexCut, List.append_assoc, List.cons_append,
      List.nil_append] at hl ⊢
    have hl' : ∀ x ∈ A ++ a :: b :: B, 0 < x := fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      exacts [hl x (by simp [hx]), ha, hb, hl x (by simp [hx])]
    have hs := openCuts_split (i := 0) (X := A) (a := a) (b := b) (Z := B)
    have hn := notMem_openCuts (i := 0) hl'
    rw [Nat.zero_add] at hs hn
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_of_labels (c := A.sum + a)
      (S := openCuts 0 (A ++ (a + b) :: B)) hl' rfl (N := (A ++ (a + b) :: B).sum)
      (by simp; omega) fun x hx => by simp [hs, hx]
    refine ⟨h₁, ?_, h₄, ?_, by omega, by simp; omega⟩
    · rw [seamVertex, if_neg hn, h₂, h₃]
    · rw [hs]
      ext x
      by_cases hx : x = A.sum + a <;> simp [Finset.mem_symmDiff, hx, hn]

/-- The labels of an object: they lie in `{1, …, n}`. -/
abbrev IsLegal (n : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, 0 < a ∧ a ≤ n

/-- Between facets with labels at most `n` no more than `n` sheets lie on each other. -/
theorem isThin_openCuts (hl : IsLegal n l) : IsThin l.sum n (openCuts 0 l) := by
  suffices h : ∀ i b, i ≤ b → b + n < i + l.sum → ∃ x ∈ openCuts i l, b < x ∧ x ≤ b + n from
    fun b hb => h 0 b (Nat.zero_le b) (by omega)
  induction l with
  | nil => intro i b hib hb; simp at hb; omega
  | cons a l ih =>
    intro i b hib hb
    have ha := hl a (by simp)
    by_cases h : l = []
    · subst h
      simp at hb
      omega
    · rw [openCuts_cons h]
      rw [List.sum_cons] at hb
      by_cases hba : b < i + a
      · exact ⟨i + a, Finset.mem_insert_self _ _, hba, by omega⟩
      · obtain ⟨x, hx, hx'⟩ := ih (fun c hc => hl c (by simp [hc])) (i + a) b (by omega) (by omega)
        exact ⟨x, Finset.mem_insert_of_mem hx, hx'⟩

/-- Labels are read off their cuts. -/
theorem region_openCuts (hl : ∀ a ∈ l, 0 < a) : region 0 l.sum (openCuts 0 l) = some l := by
  have := facets_openCuts (i := 0) hl
  rw [Nat.zero_add] at this
  rw [region, this]

/-- There is no open cut inside a facet. -/
theorem notMem_openCuts_inside {a : ℕ} (hl : ∀ c ∈ X ++ a :: Z, 0 < c) (h : X.sum < x)
    (h' : x < X.sum + a) : x ∉ openCuts 0 (X ++ a :: Z) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt (show b + 1 < a by omega)
  have := notMem_openCuts (i := 0) (X := X) (a := b + 1) (b := c + 1) (Z := Z) fun d hd => by
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | rfl | hd
    exacts [hl d (by simp [hd]), by omega, by omega, hl d (by simp [hd])]
  simpa [Nat.add_assoc] using this

/-- The cut between two runs of facets is open. -/
theorem sum_mem_openCuts (hX : X ≠ []) (hY : Y ≠ []) : X.sum ∈ openCuts 0 (X ++ Y) :=
  (mem_openCuts_append hX hY).2 (.inr (.inl (Nat.zero_add _).symm))

/-- What lies around two cuts inside a facet. -/
theorem crossing_of_labels {L R r : List ℕ} {a b c : ℕ}
    (hl : ∀ x ∈ L ++ a :: b :: c :: R, 0 < x) (hr : r = L ++ [a + b + c] ++ R) :
    (Touch (openCuts 0 r) (L.sum + a) (L.sum + a + b) ∧ L.sum + a ∉ openCuts 0 r ∧
        L.sum + a + b ∉ openCuts 0 r) ∧
      (beforeCut 0 (openCuts 0 r) (L.sum + a) = L ∧
        leftOfCut 0 (openCuts 0 r) (L.sum + a) = a) ∧
      (rightOfCut r.sum (openCuts 0 r) (L.sum + a + b) = c ∧
        afterCut r.sum (openCuts 0 r) (L.sum + a + b) = R) ∧
      L.sum + a + b < r.sum := by
  have ha := hl a (by simp)
  have hb := hl b (by simp)
  have hc := hl c (by simp)
  have hl' : ∀ x ∈ L ++ (a + b + c) :: R, 0 < x := fun x hx => by
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    exacts [hl x (by simp [hx]), by omega, hl x (by simp [hx])]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hr
  have hin : ∀ x, L.sum < x → x < L.sum + (a + b + c) → x ∉ openCuts 0 r := fun x hx hx' =>
    hr ▸ notMem_openCuts_inside hl' hx hx'
  have e : openCuts 0 (L ++ a :: b :: c :: R) =
      insert (L.sum + a) (insert (L.sum + a + b) (openCuts 0 r)) := by
    rw [openCuts_split, openCuts_split, ← hr]
    simp [Nat.add_assoc]
  have h : ∀ x, x ≠ L.sum + a → x ≠ L.sum + a + b →
      (x ∈ openCuts 0 r ↔ x ∈ openCuts 0 (L ++ a :: b :: c :: R)) := fun x hx hx' => by
    simp [e, hx, hx']
  have h₁ : facets (openCuts 0 r) 0 (L.sum + a) = L ++ [a] :=
    facets_eq_of_openCuts (X := []) (Y := L ++ [a]) (Z := b :: c :: R) (i := 0) (by simpa using hl)
      rfl (by simp) fun x _ hx => by simpa using h x (by omega) (by omega)
  have h₂ : facets (openCuts 0 r) (L.sum + a + b) r.sum = c :: R :=
    facets_eq_of_openCuts (X := L ++ [a, b]) (Y := c :: R) (Z := []) (i := 0) (by simpa using hl)
      (by simp; omega) (by simp [hr]; omega) fun x hx _ => by
        simpa using h x (by omega) (by omega)
  refine ⟨⟨fun x hxS hx => hin x (by omega) (by omega) hxS, hin _ (by omega) (by omega),
    hin _ (by omega) (by omega)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp [hr]; omega⟩
  · simp [beforeCut, h₁]
  · simp [leftOfCut, h₁]
  · simp [rightOfCut, h₂]
  · simp [afterCut, h₂]

end FoamCat.SpaceFoam
