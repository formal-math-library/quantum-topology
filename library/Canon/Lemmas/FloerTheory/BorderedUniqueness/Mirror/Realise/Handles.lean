/-
Bordered diagrams with any number of α-circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.RenamedArcs

/-!
# Bordered diagrams with any number of α-circles

A realisable code stays realisable when a handle is put into the region of the base point, with an
α-circle and a β-circle that cross once.  A realisable code of the solid torus has no α-circle:
its β-circle runs along one loop, with a finger across it.  So for every `n` the torus has a
bordered diagram with `n` α-circles.

## Main definitions

* `FloerTheory.BorderedUniqueness.handleEdge`: the arcs of a code with one more handle.
* `FloerTheory.BorderedUniqueness.solidEdge`: the arcs of a code of the solid torus.

## Main results

* `FloerTheory.BorderedUniqueness.isRealisableCode_handle`: a handle keeps codes realisable.
* `FloerTheory.BorderedUniqueness.exists_alphaCount_eq`: diagrams with `n` α-circles.
-/

open Set Function BorderedFloer BorderedFloer.CodeGluing HeegaardFloer FloerAnalysis
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The arcs of a code and, at one more crossing, a pair of circles that cross only there. -/
def handleEdge (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin (m + 1) × ZMod 4) :
    Fin (m + 1) × ZMod 4 :=
  Fin.cases (0, d.2 + 2) (fun p => ((edge (p, d.2)).1.succ, (edge (p, d.2)).2)) d.1

/-- An end of the code as one of the longer code. -/
def oldEnd (d : Fin m × ZMod 4) : Fin (m + 1) × ZMod 4 :=
  (d.1.succ, d.2)

/-- Different ends stay different. -/
theorem oldEnd_injective : Injective (oldEnd (m := m)) := fun d e h =>
  Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
    (show (oldEnd d).2 = (oldEnd e).2 from congrArg _ h)

/-- An end of the longer code is at the new crossing or old. -/
theorem eq_zero_or_eq_oldEnd (d : Fin (m + 1) × ZMod 4) :
    (∃ j, d = (0, j)) ∨ ∃ e, d = oldEnd e := by
  obtain ⟨p, j⟩ := d
  induction p using Fin.cases with
  | zero => exact Or.inl ⟨j, rfl⟩
  | succ p => exact Or.inr ⟨(p, j), rfl⟩

/-- An arc at the new crossing is a whole circle. -/
theorem handleEdge_zero (j : ZMod 4) : handleEdge edge (0, j) = (0, j + 2) := rfl

/-- The old arcs are kept. -/
theorem handleEdge_oldEnd (d : Fin m × ZMod 4) :
    handleEdge edge (oldEnd d) = oldEnd (edge d) := rfl

/-- So are the old faces. -/
theorem faceNext_handleEdge_oldEnd (d : Fin m × ZMod 4) :
    faceNext (handleEdge edge) (oldEnd d) = oldEnd (faceNext edge d) := rfl

/-- Old corners lead to old corners. -/
theorem iterate_faceNext_oldEnd (n : ℕ) (d : Fin m × ZMod 4) :
    (faceNext (handleEdge edge))^[n] (oldEnd d) = oldEnd ((faceNext edge)^[n] d) :=
  ((show Semiconj oldEnd (faceNext edge) (faceNext (handleEdge edge)) from
    fun _ => rfl).iterate_right n d).symm

/-- The corners at the base point, with the four corners at the new crossing. -/
def handleBase (P : Finset (Fin m × ZMod 4)) : Finset (Fin (m + 1) × ZMod 4) :=
  Finset.univ.image (fun j => (0, j)) ∪ P.image oldEnd

/-- The corners at the new crossing are in the region of the base point. -/
theorem zero_mem_handleBase (j : ZMod 4) : (0, j) ∈ handleBase P :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- An old corner is there if it was. -/
theorem oldEnd_mem_handleBase {d : Fin m × ZMod 4} : oldEnd d ∈ handleBase P ↔ d ∈ P := by
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      exact absurd (congrArg Prod.fst hj).symm (Fin.succ_ne_zero _)
    · obtain ⟨e, he, hed⟩ := Finset.mem_image.1 h
      exact oldEnd_injective hed ▸ he
  · exact fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

/-- An arc has two ends. -/
theorem handleEdge_handleEdge (h : ∀ d, edge (edge d) = d) (d : Fin (m + 1) × ZMod 4) :
    handleEdge edge (handleEdge edge d) = d := by
  rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
  · rw [handleEdge_zero, handleEdge_zero, add_assoc]
    exact Prod.ext rfl (by simpa using (by decide : (2 + 2 : ZMod 4) = 0))
  · rw [handleEdge_oldEnd, handleEdge_oldEnd, h]

/-- The face of an old corner. -/
theorem faceOf_oldEnd (h : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceOf (handleEdge edge) (oldEnd d) = (faceOf edge d).image oldEnd := by
  ext e
  rw [mem_faceOf_iff (handleEdge_handleEdge h), Finset.mem_image]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, (mem_faceOf_iff h).2 ⟨n, rfl⟩, (iterate_faceNext_oldEnd n d).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff h).1 he
    exact ⟨n, iterate_faceNext_oldEnd n d⟩

/-- The corners at the new crossing lie on one circuit. -/
theorem faceOf_zero (h : ∀ d, edge (edge d) = d) (j : ZMod 4) :
    faceOf (handleEdge edge) (0, j) = faceOf (handleEdge edge) (0, 0) := by
  refine CodeDarts.faceOf_eq_of_mem (handleEdge_handleEdge h)
    ((mem_faceOf_iff (handleEdge_handleEdge h)).2 ?_)
  have hn : ∀ j : ZMod 4, j = 0 ∨ j = 0 + 2 - 1 ∨ j = 0 + 2 - 1 + 2 - 1 ∨
      j = 0 + 2 - 1 + 2 - 1 + 2 - 1 := by
    decide
  obtain rfl | rfl | rfl | rfl := hn j
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The faces away from the base point are those of the code. -/
theorem faces_handleEdge (h : ∀ d, edge (edge d) = d) :
    faces (handleEdge edge) (handleBase P) = (faces edge P).image (Finset.image oldEnd) := by
  ext F
  simp only [faces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact absurd (zero_mem_handleBase j) hd
    · exact ⟨_, ⟨e, fun he => hd (oldEnd_mem_handleBase.2 he), rfl⟩, (faceOf_oldEnd h e).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨oldEnd e, fun he' => he (oldEnd_mem_handleBase.1 he'), faceOf_oldEnd h e⟩

/-- There is one more circuit at the base point. -/
theorem card_image_faceOf_handleBase (h : ∀ d, edge (edge d) = d) :
    ((handleBase P).image (faceOf (handleEdge edge))).card = (P.image (faceOf edge)).card + 1 := by
  have he : (handleBase P).image (faceOf (handleEdge edge)) =
      insert (faceOf (handleEdge edge) (0, 0)) ((P.image (faceOf edge)).image
        (Finset.image oldEnd)) := by
    ext F
    simp only [handleBase, Finset.mem_image, Finset.mem_insert, Finset.mem_union, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩ | ⟨e, he, rfl⟩, rfl⟩
      · exact Or.inl (faceOf_zero h j)
      · exact Or.inr ⟨_, ⟨e, he, rfl⟩, (faceOf_oldEnd h e).symm⟩
    · rintro (rfl | ⟨_, ⟨e, he, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨0, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨e, he, rfl⟩, faceOf_oldEnd h e⟩
  rw [he, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    (Finset.image_injective oldEnd_injective)]
  rintro hF
  obtain ⟨F, -, hF⟩ := Finset.mem_image.1 hF
  have h0 := CodeDarts.mem_faceOf_self (handleEdge_handleEdge h) ((0 : Fin (m + 1)), (0 : ZMod 4))
  rw [← hF] at h0
  obtain ⟨e, -, he⟩ := Finset.mem_image.1 h0
  exact Fin.succ_ne_zero _ (congrArg Prod.fst he)

/-- The straight steps of the longer code are those of the code. -/
theorem iterate_straight_oldEnd (k : ℕ) (d : Fin m × ZMod 4) :
    (fun x => ((handleEdge edge x).1, (handleEdge edge x).2 + 2))^[k] (oldEnd d) =
      oldEnd ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d) :=
  ((show Semiconj oldEnd (fun x => ((edge x).1, (edge x).2 + 2))
    (fun x => ((handleEdge edge x).1, (handleEdge edge x).2 + 2)) from fun _ => rfl).iterate_right
      k d).symm

/-- The α-curves of the longer code. -/
def handleLow (low : Fin m → Fin g ⊕ Fin 2) : Fin (m + 1) → Fin (g + 1) ⊕ Fin 2 :=
  Fin.cons (Sum.inl 0) fun p => (low p).map Fin.succ id

/-- The β-circles of the longer code. -/
def handleUp (up : Fin m → Fin (g + 1)) : Fin (m + 1) → Fin (g + 1 + 1) :=
  Fin.cons 0 fun p => (up p).succ

/-- The old ends of α-curves. -/
theorem isAlphaEnd_oldEnd {d : Fin m × ZMod 4} :
    IsAlphaEnd p₀.succ (oldEnd d) ↔ IsAlphaEnd p₀ d := by
  simp [IsAlphaEnd, oldEnd]

/-- The α-curve of an old end. -/
theorem alphaLabel_oldEnd (d : Fin m × ZMod 4) :
    alphaLabel p₀.succ (handleLow low) (oldEnd d) = (alphaLabel p₀ low d).map Fin.succ id := by
  by_cases h : d.1 = p₀ <;> simp [alphaLabel, oldEnd, handleLow, h]

/-- The α-curve at the new crossing. -/
theorem alphaLabel_zero (j : ZMod 4) :
    alphaLabel p₀.succ (handleLow low) (0, j) = Sum.inl 0 := by
  simp [alphaLabel, handleLow, (Fin.succ_ne_zero p₀).symm]

/-- **A handle in the region of the base point keeps a code realisable.** -/
theorem isRealisableCode_handle (h : IsRealisableCode p₀ edge low up P) :
    IsRealisableCode p₀.succ (handleEdge edge) (handleLow low) (handleUp up) (handleBase P) := by
  have hz : ∀ (x : Fin g ⊕ Fin 2), x.map Fin.succ id ≠ Sum.inl 0 := by
    rintro (i | s) e
    · exact Fin.succ_ne_zero i (Sum.inl_injective e)
    · exact Sum.inr_ne_inl e
  have hf : ∀ d, faceNext (handleEdge edge) d ∈ handleBase P ↔ d ∈ handleBase P := fun d => by
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact iff_of_true (zero_mem_handleBase _) (zero_mem_handleBase _)
    · rw [faceNext_handleEdge_oldEnd, oldEnd_mem_handleBase, oldEnd_mem_handleBase, h.faceNext_mem]
  constructor
  · constructor
    · exact handleEdge_handleEdge h.edge_edge
    · intro d
      rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · intro hj
        have := congrArg Prod.snd hj
        simp [handleEdge_zero] at this
        exact absurd this (by decide)
      · exact oldEnd_injective.ne (h.edge_ne e)
    · intro d hd
      rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · rcases hd with hd | hd | hd
        · exact absurd hd (Fin.succ_ne_zero _).symm
        · exact Or.inr (Or.inr (by simp [handleEdge_zero, show j = 0 from hd]))
        · exact Or.inr (Or.inl (by simpa [handleEdge_zero, show j = 2 from hd] using by decide))
      · exact isAlphaEnd_oldEnd.2 (h.isAlphaEnd_edge e (isAlphaEnd_oldEnd.1 hd))
    · intro d hd
      rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · rw [handleEdge_zero, alphaLabel_zero, alphaLabel_zero]
      · rw [handleEdge_oldEnd, alphaLabel_oldEnd, alphaLabel_oldEnd,
          h.alphaLabel_edge e (isAlphaEnd_oldEnd.1 hd)]
    · exact hf
    · exact oldEnd_mem_handleBase.2 h.base_mem
    · intro d hd
      rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · exact absurd (zero_mem_handleBase j) hd
      · have := h.hasSmallFaces e fun he => hd (oldEnd_mem_handleBase.2 he)
        rw [faceOf_oldEnd h.edge_edge, Finset.card_image_of_injective _ oldEnd_injective,
          Finset.filter_image, Finset.card_image_of_injective _ oldEnd_injective]
        simpa [oldEnd] using this
  · intro d hd
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨e, rfl⟩
    · rfl
    · exact congrArg Fin.succ (h.up_edge e fun he => hd (isAlphaEnd_oldEnd.2 he))
  · intro d e hd he hde
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨d, rfl⟩ <;>
      rcases eq_zero_or_eq_oldEnd e with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨0, rfl⟩
    · rw [alphaLabel_zero, alphaLabel_oldEnd] at hde
      exact absurd hde (hz _)
    · rw [alphaLabel_zero, alphaLabel_oldEnd] at hde
      exact absurd hde.symm (hz _)
    · rw [alphaLabel_oldEnd, alphaLabel_oldEnd] at hde
      obtain ⟨k, hk⟩ := h.alpha_circle d e (isAlphaEnd_oldEnd.1 hd) (isAlphaEnd_oldEnd.1 he)
        (Sum.map_injective.2 ⟨Fin.succ_injective _, injective_id⟩ hde)
      exact ⟨k, by rw [iterate_straight_oldEnd]; exact congrArg Fin.succ hk⟩
  · intro d e hd he hde
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨d, rfl⟩ <;>
      rcases eq_zero_or_eq_oldEnd e with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨0, rfl⟩
    · exact absurd hde (Fin.succ_ne_zero _)
    · exact absurd hde.symm (Fin.succ_ne_zero _)
    · obtain ⟨k, hk⟩ := h.beta_circle d e (fun h' => hd (isAlphaEnd_oldEnd.2 h'))
        (fun h' => he (isAlphaEnd_oldEnd.2 h')) (Fin.succ_injective _ hde)
      exact ⟨k, by rw [iterate_straight_oldEnd]; exact congrArg Fin.succ hk⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨0, (Fin.succ_ne_zero _).symm, rfl⟩
    | succ i =>
      obtain ⟨p, hp, hi⟩ := h.exists_low i
      exact ⟨p.succ, (Fin.succ_injective _).ne hp, by simp [handleLow, hi]⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨0, (Fin.succ_ne_zero _).symm, rfl⟩
    | succ i =>
      obtain ⟨p, hp, hi⟩ := h.exists_up i
      exact ⟨p.succ, (Fin.succ_injective _).ne hp, by simp [handleUp, hi]⟩
  · intro R hP hR hA d
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨d, rfl⟩
    · exact hP _ (zero_mem_handleBase j)
    · exact h.alpha_complement (fun d => R (oldEnd d))
        (fun d hd => hP _ (oldEnd_mem_handleBase.2 hd)) (fun d => hR (oldEnd d))
        (fun d hd => hA (oldEnd d) fun h' => hd (isAlphaEnd_oldEnd.1 h')) d
  · intro R hP hR hA d
    rcases eq_zero_or_eq_oldEnd d with ⟨j, rfl⟩ | ⟨d, rfl⟩
    · exact hP _ (zero_mem_handleBase j)
    · exact h.beta_complement (fun d => R (oldEnd d))
        (fun d hd => hP _ (oldEnd_mem_handleBase.2 hd)) (fun d => hR (oldEnd d))
        (fun d hd => hA (oldEnd d) (isAlphaEnd_oldEnd.2 hd)) d
  · rw [faces_handleEdge h.edge_edge, card_image_faceOf_handleBase h.edge_edge,
      Finset.card_image_of_injective _ (Finset.image_injective oldEnd_injective)]
    linarith [h.genus_eq]

/-- Where the arcs of the code of the solid torus lead. -/
def solidEdge (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  ![![(2, 2), (1, 2), (3, 0), (1, 0)], ![(0, 3), (3, 3), (0, 1), (2, 3)],
    ![(3, 2), (3, 1), (0, 0), (1, 3)], ![(0, 2), (2, 1), (2, 0), (1, 1)]] d.1 (d.2 : Fin 4)

/-- The corners of the region of the base point. -/
def solidBase : Finset (Fin 4 × ZMod 4) :=
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)}

/-- A property of the faces that holds at the base point and on the other three faces. -/
theorem solid_induction {R : Fin 4 × ZMod 4 → Prop} (hP : ∀ d ∈ solidBase, R d)
    (hR : ∀ d, R (faceNext solidEdge d) ↔ R d) (h1 : R (3, 1)) (h2 : R (1, 3)) (h3 : R (3, 3))
    (d : Fin 4 × ZMod 4) : R d := by
  have h : ∀ d, d ∈ solidBase ∨ ∃ k : Fin 3, (faceNext solidEdge)^[k] (3, 1) = d ∨
      (faceNext solidEdge)^[k] (1, 3) = d ∨ (faceNext solidEdge)^[k] (3, 3) = d := by
    decide
  have hk : ∀ (k : ℕ) {e}, R e → R ((faceNext solidEdge)^[k] e) := fun k e he => by
    induction k with
    | zero => exact he
    | succ k ih => rw [iterate_succ_apply', hR]; exact ih
  obtain hd | ⟨k, rfl | rfl | rfl⟩ := h d
  exacts [hP d hd, hk k h1, hk k h2, hk k h3]

/-- **The code of the solid torus is realisable.** -/
theorem isRealisableCode_solid : IsRealisableCode (g := 0) (0 : Fin 4) solidEdge
    ![Sum.inr 0, Sum.inr 1, Sum.inr 0, Sum.inr 0] (fun _ => 0) solidBase := by
  constructor
  · constructor
    · decide
    · decide
    · unfold IsAlphaEnd; decide
    · unfold IsAlphaEnd; decide
    · decide
    · decide
    · unfold HasSmallFaces; decide +kernel
  · exact fun _ _ => rfl
  · have h : ∀ d e : Fin 4 × ZMod 4, IsAlphaEnd 0 d → IsAlphaEnd 0 e →
        alphaLabel 0 ![Sum.inr 0, Sum.inr 1, Sum.inr 0, Sum.inr 0] e =
          (alphaLabel 0 ![Sum.inr 0, Sum.inr 1, Sum.inr 0, Sum.inr 0] d : Fin 0 ⊕ Fin 2) →
        ∃ k : Fin 8, ((fun x => ((solidEdge x).1, (solidEdge x).2 + 2))^[k] d).1 = e.1 := by
      unfold IsAlphaEnd
      decide +kernel
    exact fun d e hd he hde => (h d e hd he hde).imp' _ fun _ h => h
  · have h : ∀ d e : Fin 4 × ZMod 4, ¬IsAlphaEnd 0 d → ¬IsAlphaEnd 0 e →
        ∃ k : Fin 8, ((fun x => ((solidEdge x).1, (solidEdge x).2 + 2))^[k] d).1 = e.1 := by
      unfold IsAlphaEnd
      decide +kernel
    exact fun d e hd he _ => (h d e hd he).imp' _ fun _ h => h
  · exact fun i => i.elim0
  · exact fun j => ⟨1, by decide, (Fin.fin_one_eq_zero j).symm⟩
  · intro R hP hR hA
    have h1 : R (3, 1) := (hA (2, 1) (by simp +decide [IsAlphaEnd])).2 (hP _ (by decide))
    have h2 : R (1, 3) := (hA (2, 3) (by simp +decide [IsAlphaEnd])).2 (hP _ (by decide))
    have h3 : R (3, 3) := (hA (1, 1) (by simp +decide [IsAlphaEnd])).2 (hP _ (by decide))
    exact solid_induction hP hR h1 h2 h3
  · intro R hP hR hA
    have h1 : R (2, 0) := (hA (3, 2) (by simp [IsAlphaEnd])).2 (hP _ (by decide))
    have h2 : R (2, 2) := (hA (0, 0) (by simp [IsAlphaEnd])).2 (hP _ (by decide))
    have h3 : R (0, 2) := (hA (3, 0) (by simp [IsAlphaEnd])).2 (hP _ (by decide))
    exact solid_induction hP hR ((hR (3, 1)).1 h1) ((hR (1, 3)).1 h2)
      ((hR (3, 3)).1 ((hR (1, 0)).1 h3))
  · decide +kernel

/-- There are realisable codes with any number of α-circles. -/
theorem exists_isRealisableCode (n : ℕ) : ∃ (m : ℕ) (p₀ : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin n ⊕ Fin 2)
    (up : Fin m → Fin (n + 1)) (P : Finset (Fin m × ZMod 4)),
    IsRealisableCode p₀ edge low up P := by
  induction n with
  | zero => exact ⟨_, _, _, _, _, _, isRealisableCode_solid⟩
  | succ n ih =>
    obtain ⟨m, p₀, edge, low, up, P, h⟩ := ih
    exact ⟨_, _, _, _, _, _, isRealisableCode_handle h⟩

/-- **For every `n` there is a bordered diagram for the torus with `n` α-circles.** -/
theorem exists_alphaCount_eq (n : ℕ) :
    ∃ H : AnalyticBorderedDiagram torusCircle, H.alphaCount = n := by
  obtain ⟨m, p₀, edge, low, up, P, h⟩ := exists_isRealisableCode n
  obtain ⟨ρ, hρ⟩ := Realise.exists_slit h
  exact ⟨renameArcs (Realise.diagram h ρ hρ) (σ := Equiv.swap 0 1) (by decide), rfl⟩

end FloerTheory.BorderedUniqueness
