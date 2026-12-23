/-
The pairings of a Morse knot on a component are the words of pairs of edges of a picture.
-/
import Canon.Kontsevich.Pairing
import Canon.Lemmas.Kontsevich.Pairing.Branches

/-!
# Pairings and words of pairs of edges

Let a picture present a Morse knot.  Over a connected component of the decreasing sequences of
regular levels, each branch of a pairing follows one edge of the picture, so a pairing on the
component is a word of pairs of edges that live over the component.  This gives the chords of a
pairing at a point of the component, shows that a pairing is determined by its chords at one
point and that every choice of chords at a point comes from a pairing, and that the chord
diagram of a pairing does not depend on the point.

## Main results

* `Kontsevich.Pairing.exists_word`: the word of a pairing.
* `Kontsevich.Pairing.chord_eq_edgeChord`: the chords of a pairing are the chords of its word.
* `Kontsevich.Pairing.isChord_chord`: the pairs of a pairing are horizontal chords of the knot.
* `Kontsevich.Pairing.planar_chord`: the feet of the chord of a pair are the two points of the
  pair.
* `Kontsevich.Pairing.chord_injective`, `Kontsevich.Pairing.exists_chord_eq`: the pairings on a
  component correspond to the choices of a chord at each level of one of its points.
* `Kontsevich.Pairing.diagramAt_eq`, `Kontsevich.Pairing.diagram_eq`: the chord diagram of a
  pairing is the same at all points of the component.
-/

open scoped Manifold

open Set ChordDiagram

noncomputable section

namespace Kontsevich

open Invariance

namespace Pairing

variable {K : Knot3} {m : ℕ} {τ : Fin m → ℝ}

/-- The points of the component of a pairing are decreasing sequences. -/
theorem strictAnti (K : Knot3) {τ : Fin m → ℝ}
    (σ : connectedComponentIn (integral.levels K m) τ) : StrictAnti σ.1 :=
  (connectedComponentIn_subset _ _ σ.2).1

/-- The heights of the points of the component of a pairing are regular levels. -/
theorem isRegularLevel (K : Knot3) {τ : Fin m → ℝ}
    (σ : connectedComponentIn (integral.levels K m) τ) (j : Fin m) :
    integral.IsRegularLevel K (σ.1 j) :=
  (connectedComponentIn_subset _ _ σ.2).2 j

/-- The branch of the edge `e` of a picture over the heights number `j` of the points of a set
`C` of sequences of heights. -/
def edgeBranch (M : Picture) (C : Set (Fin m → ℝ)) (j : Fin m) (e : Fin M.c) :
    Function.eval j '' C → ℂ :=
  fun t => M.pos e t

variable {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- **The word of a pairing.**  If a picture presents the knot, every pair of a pairing is the
pair of the branches of two edges `e < f` of the picture that live at all the heights of the
pair. -/
theorem exists_word (P : Pairing K τ) (hP : M.PresentsBy K s) (hM : M.IsMorseLike) :
    ∃ w : Fin m → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) ∧
      (∀ j, ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
        M.Alive (w j).1 t ∧ M.Alive (w j).2 t) ∧
      ∀ j, P.branches j = s(edgeBranch M (connectedComponentIn (integral.levels K m) τ) j (w j).1,
        edgeBranch M (connectedComponentIn (integral.levels K m) τ) j (w j).2) := by
  have key : ∀ j, ∃ q : Fin M.c × Fin M.c, q.1 < q.2 ∧
      (∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
        M.Alive q.1 t ∧ M.Alive q.2 t) ∧
      P.branches j = s(edgeBranch M (connectedComponentIn (integral.levels K m) τ) j q.1,
        edgeBranch M (connectedComponentIn (integral.levels K m) τ) j q.2) := by
    intro j
    have hI := isPreconnected_eval_image (integral.levels K m) τ j
    have hreg : ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
        integral.IsRegularLevel K t := fun t ht => isRegularLevel_of_mem_eval_image K τ j ht
    set t₀ : Function.eval j '' connectedComponentIn (integral.levels K m) τ :=
      ⟨τ j, τ, mem_connectedComponentIn P.mem_levels, rfl⟩
    obtain ⟨⟨z, z'⟩, hzz⟩ := Sym2.mk_surjective (P.branches j)
    have hzz' : P.branches j = s(z, z') := hzz.symm
    have hz := P.continuous_of_mem j z (hzz' ▸ Sym2.mem_mk_left z z')
    have hz' := P.continuous_of_mem j z' (hzz' ▸ Sym2.mem_mk_right z z')
    have hpt := P.isPoint_of_mem j z (hzz' ▸ Sym2.mem_mk_left z z')
    have hpt' := P.isPoint_of_mem j z' (hzz' ▸ Sym2.mem_mk_right z z')
    obtain ⟨e, he, hze⟩ := hP.exists_alive_pos_eq (hreg t₀ t₀.2) (hpt t₀)
    obtain ⟨f, hf, hzf⟩ := hP.exists_alive_pos_eq (hreg t₀ t₀.2) (hpt' t₀)
    have hne : e ≠ f := by
      rintro rfl
      have hd := P.not_isDiag j t₀
      rw [hzz', Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      exact hd (hze.symm.trans hzf)
    have h1 : z = edgeBranch M _ j e :=
      funext fun t => hP.eq_pos_of_continuous hM hI hreg hz hpt he hze.symm t
    have h2 : z' = edgeBranch M _ j f :=
      funext fun t => hP.eq_pos_of_continuous hM hI hreg hz' hpt' hf hzf.symm t
    have hae : ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
        M.Alive e t := fun t ht => hP.alive_of_isPreconnected hI hreg t₀.2 ht he
    have haf : ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
        M.Alive f t := fun t ht => hP.alive_of_isPreconnected hI hreg t₀.2 ht hf
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(e, f), h, fun t ht => ⟨hae t ht, haf t ht⟩, by rw [hzz', h1, h2]⟩
    · exact ⟨(f, e), h, fun t ht => ⟨haf t ht, hae t ht⟩, by rw [hzz', h1, h2, Sym2.eq_swap]⟩
  choose w h1 h2 h3 using key
  exact ⟨w, h1, h2, h3⟩

/-- The chord of a pair of a pairing at a point of its component is the chord of the two edges
of the pair. -/
theorem chord_eq_edgeChord (P : Pairing K τ) (hP : M.PresentsBy K s)
    {w : Fin m → Fin M.c × Fin M.c}
    (ha : ∀ j, ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
      M.Alive (w j).1 t ∧ M.Alive (w j).2 t)
    (hb : ∀ j, P.branches j =
      s(edgeBranch M (connectedComponentIn (integral.levels K m) τ) j (w j).1,
        edgeBranch M (connectedComponentIn (integral.levels K m) τ) j (w j).2))
    (σ : connectedComponentIn (integral.levels K m) τ) (j : Fin m) :
    P.chord σ j = edgeChord K s (w j) (σ.1 j) := by
  have hmem : σ.1 j ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ :=
    ⟨σ.1, σ.2, rfl⟩
  have h1 : param K (σ.1 j) (M.pos (w j).1 (σ.1 j)) = (edgePoint K s (w j).1 (σ.1 j)).2 :=
    hP.csInf_pos (ha j _ hmem).1
  have h2 : param K (σ.1 j) (M.pos (w j).2 (σ.1 j)) = (edgePoint K s (w j).2 (σ.1 j)).2 :=
    hP.csInf_pos (ha j _ hmem).2
  have h3 : P.pair σ j = s(M.pos (w j).1 (σ.1 j), M.pos (w j).2 (σ.1 j)) := by
    rw [pair, hb j, Sym2.map_mk]
    rfl
  rw [chord, h3, Sym2.lift_mk]
  simp only [h1, h2]
  have e1 : ∀ e : Fin M.c, ((0 : Fin 1), (edgePoint K s e (σ.1 j)).2) = edgePoint K s e (σ.1 j) :=
    fun e => rfl
  unfold edgeChord
  split_ifs with hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le, e1, e1]
  · rw [min_eq_right (not_lt.1 hlt), max_eq_left (not_lt.1 hlt), e1, e1]

/-- The two points of a pair of a pairing, at a point of the component, are the feet of a
horizontal chord of the knot in the sense of the Kontsevich integral. -/
theorem isChord_chord (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (j : Fin m) : integral.IsChord K (σ.1 j) (P.chord σ j) := by
  obtain ⟨M, hpres, hM, -⟩ := exists_picture_presents P.isMorse
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hpres
  obtain ⟨w, hw, ha, hb⟩ := P.exists_word hP hM
  have hmem : σ.1 j ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ :=
    ⟨σ.1, σ.2, rfl⟩
  rw [P.chord_eq_edgeChord hP ha hb]
  exact hP.isChord_edgeChord (hw j).ne (ha j _ hmem).1 (ha j _ hmem).2

/-- The feet of the chord of a pair are the parameters of the two points of the pair: the
complex coordinates of the knot at the two feet make the pair. -/
theorem planar_chord (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (j : Fin m) :
    s(integral.planar K 0 (P.chord σ j).1.2, integral.planar K 0 (P.chord σ j).2.2) =
      P.pair σ j := by
  have hpt : ∀ z ∈ P.pair σ j, ∃ x : ℝ, K.height 0 x = σ.1 j ∧ integral.planar K 0 x = z := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Sym2.mem_map.1 hz
    exact P.isPoint_of_mem j f hf ⟨σ.1 j, σ.1, σ.2, rfl⟩
  obtain ⟨⟨z, z'⟩, hzz⟩ := Sym2.mk_surjective (P.pair σ j)
  have hzz' : P.pair σ j = s(z, z') := hzz.symm
  have h1 : integral.planar K 0 (param K (σ.1 j) z) = z :=
    (csInf_param_spec K (hpt z (hzz' ▸ Sym2.mem_mk_left z z'))).2.2
  have h2 : integral.planar K 0 (param K (σ.1 j) z') = z' :=
    (csInf_param_spec K (hpt z' (hzz' ▸ Sym2.mem_mk_right z z'))).2.2
  have hc : P.chord σ j = ((0, min (param K (σ.1 j) z) (param K (σ.1 j) z')),
      (0, max (param K (σ.1 j) z) (param K (σ.1 j) z'))) := by
    unfold chord
    rw [hzz']
    rfl
  rw [hc, hzz']
  rcases le_total (param K (σ.1 j) z) (param K (σ.1 j) z') with h | h
  · rw [min_eq_left h, max_eq_right h, h1, h2]
  · rw [min_eq_right h, max_eq_left h, h1, h2, Sym2.eq_swap]

/-- A pairing is determined by its chords at one point of the component. -/
theorem chord_injective (P Q : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (h : ∀ j, P.chord σ j = Q.chord σ j) : P = Q := by
  obtain ⟨M, hpres, hM, -⟩ := exists_picture_presents P.isMorse
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hpres
  obtain ⟨w, hw, ha, hb⟩ := P.exists_word hP hM
  obtain ⟨w', hw', ha', hb'⟩ := Q.exists_word hP hM
  refine Pairing.ext (funext fun j => ?_)
  have hmem : σ.1 j ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ :=
    ⟨σ.1, σ.2, rfl⟩
  have hj := h j
  rw [P.chord_eq_edgeChord hP ha hb, Q.chord_eq_edgeChord hP ha' hb'] at hj
  obtain ⟨h1, h2⟩ := hP.edgeChord_injective (hw j) (hw' j) (ha j _ hmem).1 (ha j _ hmem).2
    (ha' j _ hmem).1 (ha' j _ hmem).2 hj
  rw [hb j, hb' j, h1, h2]

/-- Every choice of a horizontal chord of a Morse knot at each level of a point of the component
of a decreasing sequence of regular levels comes from a pairing. -/
theorem exists_chord_eq (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ)
    {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hQ : ∀ j, integral.IsChord K (σ.1 j) (Q j)) :
    ∃ P : Pairing K τ, ∀ j, P.chord σ j = Q j := by
  obtain ⟨M, hpres, hM, -⟩ := exists_picture_presents hK
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hpres
  have hI : ∀ j, IsPreconnected
      (Function.eval j '' connectedComponentIn (integral.levels K m) τ) :=
    fun j => isPreconnected_eval_image _ _ _
  have hreg : ∀ j, ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
      integral.IsRegularLevel K t := fun j t ht => isRegularLevel_of_mem_eval_image K τ j ht
  have hmem : ∀ j, σ.1 j ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ :=
    fun j => ⟨σ.1, σ.2, rfl⟩
  have key : ∀ j, ∃ q : Fin M.c × Fin M.c, q.1 < q.2 ∧ M.Alive q.1 (σ.1 j) ∧
      M.Alive q.2 (σ.1 j) ∧ Q j = edgeChord K s q (σ.1 j) := by
    intro j
    obtain ⟨e, f, h1, h2, h3, h4⟩ := hP.exists_edgeChord_of_isChord (hreg j _ (hmem j)) (hQ j)
    exact ⟨(e, f), h1, h2, h3, h4⟩
  choose w hw hw1 hw2 hw3 using key
  have ha : ∀ j, ∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ,
      M.Alive (w j).1 t ∧ M.Alive (w j).2 t :=
    fun j t ht => ⟨hP.alive_of_isPreconnected (hI j) (hreg j) (hmem j) ht (hw1 j),
      hP.alive_of_isPreconnected (hI j) (hreg j) (hmem j) ht (hw2 j)⟩
  have hcont : ∀ j (e : Fin M.c),
      (∀ t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ, M.Alive e t) →
      Continuous (edgeBranch M (connectedComponentIn (integral.levels K m) τ) j e) :=
    fun j e he => ContinuousOn.comp_continuous (hM.smooth e).continuousOn
      continuous_subtype_val fun t => he t t.2
  let P : Pairing K τ :=
    { isMorse := hK
      mem_levels := hτ
      branches := fun j => s(edgeBranch M _ j (w j).1, edgeBranch M _ j (w j).2)
      continuous_of_mem := by
        intro j z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hcont j _ fun t ht => (ha j t ht).1
        · exact hcont j _ fun t ht => (ha j t ht).2
      isPoint_of_mem := by
        intro j z hz t
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact ⟨_, (hP.exists_height_planar_pos (ha j t t.2).1).2⟩
        · exact ⟨_, (hP.exists_height_planar_pos (ha j t t.2).2).2⟩
      not_isDiag := by
        intro j t
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact hM.pos_ne _ _ t (hw j).ne (ha j t t.2).1 (ha j t t.2).2 }
  refine ⟨P, fun j => ?_⟩
  rw [P.chord_eq_edgeChord hP ha (fun _ => rfl), hw3 j]

/-- A knot has finitely many pairings at a sequence of heights. -/
theorem finite (K : Knot3) (τ : Fin m → ℝ) : Finite (Pairing K τ) := by
  by_cases hne : Nonempty (Pairing K τ)
  · obtain ⟨P₀⟩ := hne
    obtain ⟨M, hpres, hM, -⟩ := exists_picture_presents P₀.isMorse
    obtain ⟨s, hP⟩ := Picture.presents_iff.1 hpres
    refine Finite.of_injective (β := Fin m → Fin M.c × Fin M.c)
      (fun P => (P.exists_word hP hM).choose) fun P Q h => ?_
    have hb := (P.exists_word hP hM).choose_spec.2.2
    have hb' := (Q.exists_word hP hM).choose_spec.2.2
    refine Pairing.ext (funext fun j => ?_)
    rw [hb j, hb' j]
    have h' : (P.exists_word hP hM).choose = (Q.exists_word hP hM).choose := h
    rw [h']
  · have : IsEmpty (Pairing K τ) := ⟨fun P => hne ⟨P⟩⟩
    infer_instance

/-- **The chord diagram of a pairing does not depend on the point of the component.** -/
theorem diagramAt_eq (P : Pairing K τ) (σ σ' : connectedComponentIn (integral.levels K m) τ) :
    P.diagramAt σ = P.diagramAt σ' := by
  obtain ⟨M, hpres, hM, -⟩ := exists_picture_presents P.isMorse
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hpres
  obtain ⟨w, hw, ha, hb⟩ := P.exists_word hP hM
  have key : ∀ ρ : connectedComponentIn (integral.levels K m) τ,
      P.diagramAt ρ = wordDiagram M.up w := by
    intro ρ
    have h : (fun j b => bif b then (P.chord ρ j).2 else (P.chord ρ j).1) =
        fun j b => bif b then (edgeChord K s (w j) (ρ.1 j)).2
          else (edgeChord K s (w j) (ρ.1 j)).1 := by
      funext j b
      rw [P.chord_eq_edgeChord hP ha hb]
    rw [diagramAt, h]
    exact hP.ofEndpoints_edgeChord (strictAnti K ρ) w hw fun j => ha j _ ⟨ρ.1, ρ.2, rfl⟩
  rw [key σ, key σ']

/-- The class `D_P` of a pairing is the class of its chord diagram at any point of the
component. -/
theorem diagram_eq (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ) :
    P.diagram = ReducedSpace.of ℂ (P.diagramAt σ) := by
  rw [diagram, P.diagramAt_eq _ σ]

end Pairing

end Kontsevich

end
