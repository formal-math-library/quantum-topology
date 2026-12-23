/-
Webs between identity sheets in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.FoamWeight

/-!
# Webs between sheets

A word of vertices that stays inside `m` facets can be moved between two further lists of facets;
its paths there are its own paths with those facets written around every colouring.

* `FoamCat.SymModel.WordLength`: the numbers of facets below and above a word inside them.
* `FoamCat.SymModel.isPath_shift`, `FoamCat.SymModel.pathsBetween_shift`: the paths of a moved
  word.
* `FoamCat.SymModel.wordLength_bottom`, `FoamCat.SymModel.wordLength_top`: the webs of the pieces
  of foams stay inside their facets.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- The vertex `l` lies inside `m` facets and leaves `m'` of them. -/
def StepLength : WebStep → ℕ → ℕ → Prop
  | .merge p, m, m' => p + 2 ≤ m ∧ m' + 1 = m
  | .split p _, m, m' => p + 1 ≤ m ∧ m' = m + 1

/-- The word `w` lies inside `m` facets and leaves `m'` of them. -/
def WordLength : List WebStep → ℕ → ℕ → Prop
  | [], m, m' => m' = m
  | l :: w, m, m'' => ∃ m', WordLength w m m' ∧ StepLength l m' m''

/-- A vertex at a position is the vertex moved there. -/
theorem step_eq_shift (v : Vertex) (p : ℕ) : v.step p = (v.step 0).shift p := by
  cases v <;> rfl

/-- A vertex lies inside its own edges. -/
theorem stepLength_vertex (v : Vertex) :
    StepLength (v.step 0) v.input.length v.output.length := by
  cases v <;> simp [StepLength, Vertex.step, Vertex.input, Vertex.output]

/-- A moved vertex lies inside the facets with those to its sides added. -/
theorem StepLength.shift {l : WebStep} {m m' : ℕ} (h : StepLength l m m') (p q : ℕ) :
    StepLength (l.shift p) (p + m + q) (p + m' + q) := by
  cases l <;> obtain ⟨h₁, h₂⟩ := h <;> constructor <;> omega

/-- Facets after a merge are carried along. -/
theorem mergeSucc_append {p : ℕ} {t post : List (Finset (Fin n))} (h : p + 2 ≤ t.length) :
    mergeSucc p (t ++ post) = (mergeSucc p t).image (· ++ post) := by
  induction p generalizing t with
  | zero =>
    match t, h with
    | A :: B :: t, _ =>
      simp only [List.cons_append, mergeSucc]
      split_ifs <;> simp
  | succ p ih =>
    match t, h with
    | A :: t, h =>
      rw [List.cons_append, mergeSucc, ih (by simpa using h), mergeSucc, Finset.image_image,
        Finset.image_image]
      rfl

/-- Facets before a merge are carried along. -/
theorem mergeSucc_prepend (pre t : List (Finset (Fin n))) (p : ℕ) :
    mergeSucc (pre.length + p) (pre ++ t) = (mergeSucc p t).image (pre ++ ·) := by
  induction pre with
  | nil => simp
  | cons A pre ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, mergeSucc, ih, Finset.image_image]
    rfl

/-- Facets after a split are carried along. -/
theorem splitSucc_append {p a : ℕ} {t post : List (Finset (Fin n))} (h : p + 1 ≤ t.length) :
    splitSucc p a (t ++ post) = (splitSucc p a t).image (· ++ post) := by
  induction p generalizing t with
  | zero =>
    match t, h with
    | S :: t, _ =>
      rw [List.cons_append, splitSucc, splitSucc]
      split_ifs
      · rw [Finset.image_image]
        rfl
      · rw [Finset.image_empty]
  | succ p ih =>
    match t, h with
    | A :: t, h =>
      rw [List.cons_append, splitSucc, ih (by simpa using h), splitSucc, Finset.image_image,
        Finset.image_image]
      rfl

/-- Facets before a split are carried along. -/
theorem splitSucc_prepend (pre t : List (Finset (Fin n))) (p a : ℕ) :
    splitSucc (pre.length + p) a (pre ++ t) = (splitSucc p a t).image (pre ++ ·) := by
  induction pre with
  | nil => simp
  | cons A pre ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, splitSucc, ih, Finset.image_image]
    rfl

/-- The colourings beyond a moved vertex. -/
theorem webSucc_shift {l : WebStep} {pre t post : List (Finset (Fin n))} {m' : ℕ}
    (h : StepLength l t.length m') :
    webSucc (l.shift pre.length) (pre ++ t ++ post) =
      (webSucc l t).image fun t' => pre ++ t' ++ post := by
  rw [List.append_assoc]
  cases l with
  | merge p =>
    simp only [WebStep.shift, webSucc, mergeSucc_prepend, mergeSucc_append h.1,
      Finset.image_image]
    simp [Function.comp_def]
  | split p a =>
    simp only [WebStep.shift, webSucc, splitSucc_prepend, splitSucc_append h.1,
      Finset.image_image]
    simp [Function.comp_def]

/-- A vertex leaves as many facets as its shape says. -/
theorem length_of_mem_webSucc {l : WebStep} {t t' : List (Finset (Fin n))} {m' : ℕ}
    (h : StepLength l t.length m') (ht : t' ∈ webSucc l t) : t'.length = m' := by
  cases l with
  | merge p =>
    obtain ⟨pre, A, B, post, rfl, -, -, rfl, rfl⟩ := mem_mergeSucc.1 ht
    simp [StepLength] at h ⊢
    omega
  | split p a =>
    obtain ⟨pre, A, B, post, rfl, -, -, -, -, rfl, rfl⟩ := mem_splitSucc.1 ht
    simp [StepLength] at h ⊢
    omega

/-- The paths of a word leave as many facets as its shape says. -/
theorem length_of_isPath {w : List WebStep} {t t' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} {m' : ℕ} (h : WordLength w t.length m')
    (hs : IsPath (succStep webSucc) w t t' s) : t'.length = m' := by
  induction w generalizing t' s m' with
  | nil => rw [hs.1]; exact h.symm
  | cons l w ih =>
    obtain ⟨m, hw, hl⟩ := h
    obtain ⟨d, s', hd, hstep, -⟩ := hs
    exact length_of_mem_webSucc ((ih hw hd).symm ▸ hl) hstep

/-- **The paths of a moved word.** -/
theorem isPath_shift {w : List WebStep} {pre t post : List (Finset (Fin n))} {m' : ℕ}
    (h : WordLength w t.length m') {c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} :
    IsPath (succStep webSucc) (w.map (WebStep.shift pre.length)) (pre ++ t ++ post) c' s ↔
      ∃ t' s', IsPath (succStep webSucc) w t t' s' ∧ c' = pre ++ t' ++ post ∧
        s = s'.map fun d => pre ++ d ++ post := by
  induction w generalizing c' s m' with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨t, [t], ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨t', s', ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons l w ih =>
    obtain ⟨m, hw, hl⟩ := h
    constructor
    · rintro ⟨d, s₁, hd, hstep, rfl⟩
      obtain ⟨t', s', ht', rfl, rfl⟩ := (ih hw).1 hd
      rw [succStep, webSucc_shift ((length_of_isPath hw ht').symm ▸ hl),
        Finset.mem_image] at hstep
      obtain ⟨t'', ht'', rfl⟩ := hstep
      exact ⟨t'', t'' :: s', ⟨t', s', ht', ht'', rfl⟩, rfl, rfl⟩
    · rintro ⟨t'', s', ⟨t', s'', ht', ht'', rfl⟩, rfl, rfl⟩
      refine ⟨pre ++ t' ++ post, _, (ih hw).2 ⟨t', s'', ht', rfl, rfl⟩, ?_, rfl⟩
      rw [succStep, webSucc_shift ((length_of_isPath hw ht').symm ▸ hl), Finset.mem_image]
      exact ⟨t'', ht'', rfl⟩

/-- Writing facets around a colouring is injective. -/
theorem context_injective (pre post : List (Finset (Fin n))) :
    Function.Injective fun d => pre ++ d ++ post :=
  fun _ _ h => List.append_cancel_left (List.append_cancel_right h)

/-- **The paths of a moved word between moved ends.** -/
theorem pathsBetween_shift {w : List WebStep} {pre t t' post : List (Finset (Fin n))} {m' : ℕ}
    (h : WordLength w t.length m') :
    pathsBetween webSucc (w.map (WebStep.shift pre.length)) (pre ++ t ++ post)
        (pre ++ t' ++ post) =
      (pathsBetween webSucc w t t').image (List.map fun d => pre ++ d ++ post) := by
  ext s
  rw [mem_pathsBetween, Finset.mem_image, isPath_shift h]
  constructor
  · rintro ⟨t'', s', hs, e, rfl⟩
    exact ⟨s', (mem_pathsBetween webSucc).2 (context_injective pre post e ▸ hs), rfl⟩
  · rintro ⟨s', hs, rfl⟩
    exact ⟨t', s', (mem_pathsBetween webSucc).1 hs, rfl, rfl⟩

/-- The labels below a piece. -/
theorem wordLength_bottom (π : FoamPiece) :
    ∃ m', WordLength π.bottom π.source.length m' := by
  cases π with
  | interchange u M v =>
    refine ⟨u.output.length + M.length + v.output.length,
      u.input.length + M.length + v.output.length, ⟨_, rfl, ?_⟩, ?_⟩
    · have h := (stepLength_vertex v).shift (u.input.length + M.length) 0
      rw [← step_eq_shift] at h
      simpa [FoamPiece.source, Nat.add_assoc] using h
    · have h := (stepLength_vertex u).shift 0 (M.length + v.output.length)
      rw [← step_eq_shift] at h
      simpa [Nat.add_assoc] using h
  | interchangeInv u M v =>
    refine ⟨u.output.length + M.length + v.output.length,
      u.output.length + M.length + v.input.length, ⟨_, rfl, ?_⟩, ?_⟩
    · have h := (stepLength_vertex u).shift 0 (M.length + v.input.length)
      rw [← step_eq_shift] at h
      simpa [FoamPiece.source, Nat.add_assoc] using h
    · have h := (stepLength_vertex v).shift (u.output.length + M.length) 0
      rw [← step_eq_shift] at h
      simpa [Nat.add_assoc] using h
  | _ => simp [WordLength, StepLength, FoamPiece.bottom, FoamPiece.source]

/-- The labels above a piece. -/
theorem wordLength_top (π : FoamPiece) : ∃ m', WordLength π.top π.source.length m' := by
  cases π with
  | interchange u M v =>
    refine ⟨u.output.length + M.length + v.output.length,
      u.output.length + M.length + v.input.length, ⟨_, rfl, ?_⟩, ?_⟩
    · have h := (stepLength_vertex u).shift 0 (M.length + v.input.length)
      rw [← step_eq_shift] at h
      simpa [FoamPiece.source, Nat.add_assoc] using h
    · have h := (stepLength_vertex v).shift (u.output.length + M.length) 0
      rw [← step_eq_shift] at h
      simpa [Nat.add_assoc] using h
  | interchangeInv u M v =>
    refine ⟨u.output.length + M.length + v.output.length,
      u.input.length + M.length + v.output.length, ⟨_, rfl, ?_⟩, ?_⟩
    · have h := (stepLength_vertex v).shift (u.input.length + M.length) 0
      rw [← step_eq_shift] at h
      simpa [FoamPiece.source, Nat.add_assoc] using h
    · have h := (stepLength_vertex u).shift 0 (M.length + v.output.length)
      rw [← step_eq_shift] at h
      simpa [Nat.add_assoc] using h
  | _ => simp [WordLength, StepLength, FoamPiece.top, FoamPiece.source]

end FoamCat.SymModel
