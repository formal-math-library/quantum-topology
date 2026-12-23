import Canon.Lemmas.KLR.WStendhalPicture.Draw
import Canon.Lemmas.KLR.WStendhalPicture.Events
import Canon.Lemmas.KLR.WStendhalPicture.Reduced

/-!
# The isotopy classes of drawn `w`-Stendhal diagrams

A drawn `w`-Stendhal diagram is read from the bottom to the top as a stack of pieces. Two drawn
diagrams are isotopic exactly when they are read as the same `w`-Stendhal diagram, that is, as
stacks that differ by exchanging the heights of pieces on different strands, and every `w`-Stendhal
diagram is drawn.

## Main results

* `KLR.WStendhalPicture.exists_shows`, `KLR.WStendhalPicture.exists_picture`: every picture shows a
  diagram and every diagram is shown by a picture.
* `KLR.WStendhalPicture.Shows.isotopic_iff`: pictures are isotopic exactly when they show the same
  diagram.
-/

universe u

namespace KLR.WStendhalPicture

open KLRAlgebra (Seq)
open WStendhalDiagram (Piece IsReducedFor)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}
  {P P' : WStendhalPicture lam w ν} {L : List (unitInterval × Sym2 (Strand l ν))}

variable (P) in
/-- The black strands are numbered along the bottom. -/
theorem order_row_zero : (P.row 0).order = 1 :=
  Tuple.sort_eq_refl_iff_monotone.2 fun _ _ h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (P.black_lt h).le

variable (P) in
/-- The red strands at the bottom. -/
theorem red_row_zero : (P.row 0).red = w⁻¹ :=
  WStrandRow.red_eq (x := fun s => P.curve s 0)
    (WStrandRow.fits_ofPositions P.curve_zero_injective).strictMono
    fun m m' h => P.red_lt_bottom (m := w⁻¹ m) (m' := w⁻¹ m') (by simpa using h)

variable (P) in
/-- The red strands are numbered along the top. -/
theorem red_row_one : (P.row 1).red = 1 :=
  WStrandRow.red_eq (WStrandRow.fits_ofPositions fun s t h => by
    by_contra hst
    exact P.curve_ne hst (Or.inr rfl) h).strictMono fun m m' h => P.red_lt_top h

/-- An event with at most one height occurs at most once. -/
theorem count_le_one {S : Type*} [DecidableEq S] {L : List (unitInterval × S)} (hL : L.Nodup)
    {f : S} (h : ∀ y y', (y, f) ∈ L → (y', f) ∈ L → y = y') : (L.map Prod.snd).count f ≤ 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨y, f'⟩ := p
    rw [List.nodup_cons] at hL
    have ih := ih hL.2 fun y y' hy hy' => h y y' (List.mem_cons_of_mem _ hy)
      (List.mem_cons_of_mem _ hy')
    rw [List.map_cons, List.count_cons]
    by_cases hf : f' = f
    · subst hf
      have : (L.map Prod.snd).count f' = 0 := List.count_eq_zero.2 fun hf => by
        obtain ⟨⟨y', _⟩, hy', rfl⟩ := List.mem_map.1 hf
        exact hL.1 (h y y' List.mem_cons_self (List.mem_cons_of_mem _ hy') ▸ hy')
      simp [this]
    · simpa [hf] using ih

/-- The red strands of a picture draw a reduced diagram of `w`. -/
theorem WeaklyReads.isReducedFor {E : List (Piece lam ν)} (h : P.WeaklyReads L)
    (hE : WStrandRow.Run P.label (P.row 0) (L.map Prod.snd) E (P.row 1)) : IsReducedFor w E := by
  refine (hE.isReducedFor_iff P.red_row_zero).2 ⟨P.red_row_one, fun a b => ?_⟩
  have key {y} (hy : (y, s(Sum.inl a, Sum.inl b)) ∈ L) :
      a ≠ b ∧ P.curve (Sum.inl a) y = P.curve (Sum.inl b) y := by
    rcases (h.2.2 _ _).2 hy with ⟨s, t, hst, hc, e⟩ | ⟨c, -, e⟩
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨fun e => hst (by rw [e]), hc⟩, ⟨fun e => hst (by rw [e]), hc.symm⟩]
    · simp at e
  exact count_le_one h.1 fun y y' hy hy' => P.red_once (key hy).1 (key hy).2 (key hy').2

variable {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
  {D D' : WStendhalDiagram lam w s t}

/-- Every picture shows a `w`-Stendhal diagram. -/
theorem exists_shows (P : WStendhalPicture lam w ν) (hs : (P.row 0).triple P.label = s.relabel lam)
    (ht : (P.row 1).triple P.label = t) : ∃ D : WStendhalDiagram lam w s t, P.Shows D := by
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  obtain ⟨E, hE⟩ := hL.exists_run
  exact ⟨_, hs, ht, L, E, hs ▸ ht ▸ hE.isStack, hL.isReducedFor hE, hL, hE, rfl⟩

/-- **Every `w`-Stendhal diagram is drawn.** -/
theorem exists_picture (D : WStendhalDiagram lam w s t) :
    ∃ P : WStendhalPicture lam w ν, P.Shows D := by
  induction D using Quot.ind with
  | mk E =>
    obtain ⟨E, hE, hw⟩ := E
    let r : WStrandRow l ν := ⟨⟨1, s.kappa⟩, w⁻¹⟩
    have hr : (r.triple s.seq : StendhalTriple lam ν) = s.relabel lam := rfl
    obtain ⟨M, r', h, ht⟩ := WStrandRow.exists_run (r := r) (i := s.seq) (E := E) (t := t) hE
    obtain ⟨h1, h2⟩ := (h.isReducedFor_iff rfl).1 hw
    obtain ⟨P, L, h3, h4, h5, hL, rfl⟩ := exists_weaklyReads_of_run h rfl rfl h1 h2
    refine ⟨P, ?_, ?_, L, E, hE, hw, hL, ?_, rfl⟩
    · rw [h3, h4, hr]
    · rw [h3, h5, ht]
    · rw [h3, h4, h5]; exact h

/-- **Isotopy of drawn diagrams.** Two pictures are isotopic exactly when they show the same
`w`-Stendhal diagram. -/
theorem Shows.isotopic_iff (h : P.Shows D) (h' : P'.Shows D') : P.Isotopic P' ↔ D = D' := by
  obtain ⟨h0, h1, L, E, hE, hw, hL, hr, rfl⟩ := h
  obtain ⟨h0', h1', L', E', hE', hw', hL', hr', rfl⟩ := h'
  have hseq (P : WStendhalPicture lam w ν) :
      ((P.row 0).triple P.label : StendhalTriple lam ν).seq = P.label :=
    Subtype.ext (funext fun a => congrArg P.label.1 (congrFun (congrArg _ P.order_row_zero) a))
  have hl : P'.label = P.label := by
    rw [← hseq P, ← hseq P', h0, h0']
  have hk : (P'.row 0).kappa = (P.row 0).kappa :=
    congrArg StendhalTriple.kappa (h0'.trans h0.symm)
  have hr0 : P'.row 0 = P.row 0 := WStrandRow.eq_of_toStrandRow_eq
    (StrandRow.ext (by rw [order_row_zero, order_row_zero]) hk) (by rw [red_row_zero, red_row_zero])
  rw [hL.isotopic_iff hL']
  rw [hl, hr0] at hr'
  simp only [hl, hr0, true_and]
  exact (hr.mk_eq_iff hr' h0 hE hw hE' hw').symm

end KLR.WStendhalPicture
