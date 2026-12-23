import Canon.Lemmas.FloerLinks.Webster.BraidingStack
import Canon.Lemmas.KLR.StendhalPicture.Algebra
import Canon.Lemmas.KLR.WStendhalPicture.Span

/-!
# The actions of Stendhal diagrams on drawn `w`-Stendhal diagrams

The algebra of Stendhal diagrams acts on the span of the `w`-Stendhal diagrams from the top and from
the bottom. In pictures, a Stendhal diagram is put on top of a `w`-Stendhal diagram, or under it; if
the strands do not fit together there, it acts as zero.

## Main results

* `KLR.WStendhalPicture.topAction_spanEquiv`, `KLR.WStendhalPicture.bottomAction_spanEquiv`: the two
  actions.
* `KLR.WStendhalPicture.IsStack.composeSpan_eq`: a `w`-Stendhal diagram on top of another one.
-/

universe u v

namespace KLR

open FloerLinks.Webster (relabelBlack relabelPiece composeSpan)
open KLRAlgebra (Seq)
open StendhalDiagramAlgebra (ofDiagram)
open WStendhalDiagram (Piece IsStack IsReducedFor StackValue toSpan)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam lam' : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- A stack is one for all red labels. -/
theorem isStack_map_relabelBlack {E : List (StendhalDiagram.Piece lam' ν)}
    {s t : StendhalTriple lam' ν} (h : StendhalDiagram.IsStack E s t) :
    IsStack ((E.map (relabelBlack lam)).map Sum.inl) (s.relabel lam) (t.relabel lam) := by
  have h' := (FloerLinks.Webster.isStack_relabel (lam' := lam)).2
    (StendhalDiagramAlgebra.isStack_map_inl.2 h)
  rwa [List.map_map] at h' ⊢

/-- The value of a stack is the product of the values of its pieces. -/
theorem WStendhalDiagram.StackValue.lift_ofDiagram {A : Type*} [Semiring A] [Algebra k A]
    (V : StackValue (ν := ν) lam k A) {E : List (StendhalDiagram.Piece lam' ν)}
    {s t : StendhalTriple lam' ν} (h : StendhalDiagram.IsStack E s t) :
    StendhalDiagramAlgebra.lift k lam' V.gen V.lift_eq (ofDiagram k (.mk E h)) =
      V.val (E.map (relabelBlack lam)) _ _ (isStack_map_relabelBlack h) := by
  induction E generalizing t with
  | nil =>
    obtain rfl : s = t := h
    refine (congrArg _ (StendhalDiagramAlgebra.ofDiagram_nil k s)).trans ?_
    exact (StendhalDiagramAlgebra.lift_mk _ _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  | cons q E ih =>
    obtain ⟨hq, rfl, hE⟩ := h
    refine (congrArg _ (StendhalDiagramAlgebra.ofDiagram_mul k
      (StendhalDiagram.Piece.isStack hq) hE).symm).trans ?_
    rw [map_mul, StendhalDiagramAlgebra.ofDiagram_piece k hq, ih hE,
      StendhalDiagramAlgebra.lift_mk, FreeAlgebra.lift_ι_apply]
    have e : V.gen (q.gen hq) = V.val [relabelBlack lam q] _ _
        (isStack_map_relabelBlack (E := [q]) (StendhalDiagram.Piece.isStack hq)) := by
      rcases q with x | x | x | x <;> rfl
    rw [e]
    exact V.val_mul _ _

namespace WStrandRow

variable {i : Seq ν} {r r' : WStrandRow l ν}

/-- A crossing or dot is drawn as the same piece for all red labels. -/
theorem Draws.relabel {e : Sym2 (Strand l ν)} {p : Piece lam' ν} (h : Draws i r e p r') :
    Draws i r e (relabelPiece lam p) r' := by
  cases h with
  | @inl r r' e p σ h =>
    refine .inl σ (p := relabelBlack lam p) ?_
    cases h with
    | dot r j => exact .dot r j
    | cross r j h => exact .cross r j (StrandRow.neighbours_iff.2 (StrandRow.neighbours_iff.1 h))
    | left r r' m ho h =>
      have h' : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i) := h
      exact .left r r' m ho h'
    | right r' r m ho h =>
      have h' : (r'.triple i : StendhalTriple lam ν).Step m (r.triple i) := h
      exact .right r' r m ho h'
  | redCross r σ m h => exact .redCross r σ m h

/-- A run is a run for all red labels. -/
theorem Run.relabel {M : List (Sym2 (Strand l ν))} {E : List (Piece lam' ν)}
    (h : Run i r M E r') : Run i r M (E.map (relabelPiece lam)) r' := by
  induction h with
  | nil r => exact .nil r
  | cons hd _ ih => rw [List.map_append]; exact .cons hd.relabel ih

end WStrandRow

/-- A Stendhal diagram is the product of its crossings and dots. -/
theorem StendhalPicture.exists_hasStack (S : StendhalPicture lam' ν) :
    ∃ (E : List (StendhalDiagram.Piece lam' ν))
      (h : StendhalDiagram.IsStack E (S.triple 0) (S.triple 1)),
      equivBlock k lam' ν (draw k S) = ofDiagram k (.mk E h) ∧ ∀ lam : Fin l → I → ℕ,
        S.toWPicture.HasStack ((E.map (relabelBlack lam)).map Sum.inl : List (Piece lam ν)) := by
  obtain ⟨D, hD⟩ := S.exists_shows rfl rfl
  obtain ⟨-, -, L, E, hE, hL, hr, rfl⟩ := id hD
  refine ⟨E, hE, equivBlock_draw k hD, fun lam => ⟨L, hL, ?_⟩⟩
  have h := hr.map_inl.relabel (lam := lam)
  rw [List.map_map] at h ⊢
  rw [S.row_toWPicture (Or.inl rfl), S.row_toWPicture (Or.inr rfl)]
  exact h

namespace WStendhalPicture

variable {P R : WStendhalPicture lam w ν} {E : List (Piece lam ν)}

/-- A stack is read for all red labels. -/
theorem HasStack.relabel {lam₁ lam₂ : Fin l → I → ℕ} {E : List (Piece lam₁ ν)}
    (h : P.HasStack E) : P.HasStack (E.map (relabelPiece lam₂)) := by
  obtain ⟨L, hL, hr⟩ := h
  exact ⟨L, hL, hr.relabel⟩

/-- The crossings and dots of a picture are the pieces of a diagram. -/
theorem HasStack.isStack {E : List (Piece lam' ν)} (h : P.HasStack E) :
    WStendhalDiagram.IsStack E ((P.row 0).triple P.label) ((P.row 1).triple P.label) ∧
      IsReducedFor w E := by
  obtain ⟨L, hL, hr⟩ := h
  exact ⟨hr.isStack,
    FloerLinks.Webster.isReducedFor_relabel.1 (hL.isReducedFor (hr.relabel (lam := lam)))⟩

/-- A picture is the diagram of its crossings and dots. -/
theorem HasStack.spanEquiv_draw (h : P.HasStack E) : spanEquiv k lam w ν (draw k P) =
    toSpan w (Finsupp.single ((P.row 0).triple P.label, E, (P.row 1).triple P.label) 1) := by
  obtain ⟨L, hL, hr⟩ := id h
  rw [WStendhalDiagram.toSpan_of h.isStack.1 h.isStack.2]
  exact WStendhalPicture.spanEquiv_draw k ⟨rfl, rfl, L, E, hr.isStack, h.isStack.2, hL, hr, rfl⟩

/-- Every picture is read. -/
theorem exists_hasStack (P : WStendhalPicture lam w ν) :
    ∃ E : List (Piece lam ν), P.HasStack E := by
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  obtain ⟨E, hE⟩ := hL.exists_run
  exact ⟨E, L, hL, hE⟩

/-- The triples at the bottom and at the top of a Stendhal diagram. -/
theorem triple_toWPicture (S : StendhalPicture lam' ν) {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    (S.toWPicture.row y).triple S.label = (S.triple y).relabel lam := by
  rw [S.row_toWPicture hy]; rfl

/-- The action of a stack at the top. -/
theorem stackTop_toSpan {u : List (StendhalDiagram.Piece lam ν)} {a b c d : StendhalTriple lam ν}
    (hu : WStendhalDiagram.IsStack (u.map Sum.inl) a b) {D : List (Piece lam ν)}
    (hD : WStendhalDiagram.IsStack D c d) (hw : IsReducedFor w D) [Decidable (d = a)] :
    WStendhalModule.stackTop u a b hu (toSpan w (Finsupp.single (c, D, d) 1)) =
      if d = a then toSpan w (Finsupp.single (c, u.map Sum.inl ++ D, b) (1 : k)) else 0 := by
  rw [WStendhalDiagram.toSpan_of hD hw]
  refine (WStendhalModule.extend_of _ _).trans ?_
  by_cases h : d = a
  · subst h
    rw [if_pos rfl, WStendhalDiagram.toSpan_of (hu.append hD) (hw.black_append u)]
    exact dif_pos rfl
  · exact (dif_neg h).trans (if_neg h).symm

/-- The action of a stack at the bottom. -/
theorem stackBottom_toSpan {u : List (StendhalDiagram.Piece lam ν)} {a b c d : StendhalTriple lam ν}
    (hu : WStendhalDiagram.IsStack (u.map Sum.inl) a b) {D : List (Piece lam ν)}
    (hD : WStendhalDiagram.IsStack D c d) (hw : IsReducedFor w D) [Decidable (c = b)] :
    WStendhalModule.stackBottom u a b hu (toSpan w (Finsupp.single (c, D, d) 1)) =
      if c = b then toSpan w (Finsupp.single (a, D ++ u.map Sum.inl, d) (1 : k)) else 0 := by
  rw [WStendhalDiagram.toSpan_of hD hw]
  refine (WStendhalModule.extend_of _ _).trans ?_
  by_cases h : c = b
  · subst h
    rw [if_pos rfl, WStendhalDiagram.toSpan_of (hD.append hu) (hw.append_black u)]
    exact dif_pos rfl
  · rw [if_neg h, dif_neg]
    exact fun e => h (congrArg (StendhalTriple.relabel lam) e :)

/-- **A Stendhal diagram acts at the top** of a picture by being put on top of it. -/
theorem topAction_spanEquiv {S : StendhalPicture lam ν} (h : R.IsStack S.toWPicture P) :
    WStendhalModule.topAction k lam w ν (StendhalPicture.equivBlock k lam ν (S.draw k))
      (spanEquiv k lam w ν (draw k P)) = spanEquiv k lam w ν (draw k R) := by
  classical
  obtain ⟨E, hE, hS, hT⟩ := S.exists_hasStack (k := k)
  obtain ⟨D, hD⟩ := P.exists_hasStack
  obtain ⟨h0, h1, h2⟩ := h.triple_eq (lam₀ := lam)
  rw [hS, hD.spanEquiv_draw, (h.hasStack (hT lam) hD).spanEquiv_draw, h0, h2]
  refine (LinearMap.congr_fun ((WStendhalModule.topValue k lam w ν).lift_ofDiagram hE) _).trans
    ((stackTop_toSpan (isStack_map_relabelBlack hE) hD.isStack.1 hD.isStack.2).trans
      ((if_pos (h1.trans (triple_toWPicture S (Or.inl rfl)))).trans ?_))
  rw [show (S.toWPicture.row 1).triple S.toWPicture.label = _ from
    triple_toWPicture S (Or.inr rfl)]

/-- A Stendhal diagram that does not fit on top of a picture acts as zero. -/
theorem topAction_spanEquiv_eq_zero {S : StendhalPicture lam ν}
    (h : ∀ R : WStendhalPicture lam w ν, ¬ R.IsStack S.toWPicture P) :
    WStendhalModule.topAction k lam w ν (StendhalPicture.equivBlock k lam ν (S.draw k))
      (spanEquiv k lam w ν (draw k P)) = 0 := by
  classical
  obtain ⟨E, hE, hS, hT⟩ := S.exists_hasStack (k := k)
  obtain ⟨D, hD⟩ := P.exists_hasStack
  rw [hS, hD.spanEquiv_draw]
  refine (LinearMap.congr_fun ((WStendhalModule.topValue k lam w ν).lift_ofDiagram hE) _).trans
    ((stackTop_toSpan (isStack_map_relabelBlack hE) hD.isStack.1 hD.isStack.2).trans
      (if_neg fun e => ?_))
  obtain ⟨R, hR⟩ := exists_isStack (w := w) (P := S.toWPicture) (Q := P) (fun _ => rfl)
    (e.trans (triple_toWPicture S (Or.inl rfl)).symm) (hT lam) hD (hD.isStack.2.black_append _)
  exact h R hR

/-- **A Stendhal diagram acts at the bottom** of a picture by being put under it. -/
theorem bottomAction_spanEquiv {S : StendhalPicture (lam ∘ ⇑w⁻¹) ν} (h : R.IsStack P S.toWPicture) :
    (WStendhalModule.bottomAction k lam w ν (StendhalPicture.equivBlock k (lam ∘ ⇑w⁻¹) ν
      (S.draw k))).unop (spanEquiv k lam w ν (draw k P)) =
        spanEquiv k lam w ν (draw k R) := by
  classical
  obtain ⟨E, hE, hS, hT⟩ := S.exists_hasStack (k := k)
  obtain ⟨D, hD⟩ := P.exists_hasStack
  obtain ⟨h0, h1, h2⟩ := h.triple_eq (lam₀ := lam)
  rw [hS, hD.spanEquiv_draw, (h.hasStack hD (hT lam)).spanEquiv_draw, h0, h2]
  refine (LinearMap.congr_fun (congrArg MulOpposite.unop
    ((WStendhalModule.bottomValue k lam w ν).lift_ofDiagram hE)) _).trans
    ((stackBottom_toSpan (isStack_map_relabelBlack hE) hD.isStack.1 hD.isStack.2).trans
      ((if_pos (h1.symm.trans (triple_toWPicture S (Or.inr rfl)))).trans ?_))
  rw [show (S.toWPicture.row 0).triple S.toWPicture.label = _ from
    triple_toWPicture S (Or.inl rfl)]

/-- A Stendhal diagram that does not fit under a picture acts as zero. -/
theorem bottomAction_spanEquiv_eq_zero {S : StendhalPicture (lam ∘ ⇑w⁻¹) ν}
    (h : ∀ R : WStendhalPicture lam w ν, ¬ R.IsStack P S.toWPicture) :
    (WStendhalModule.bottomAction k lam w ν (StendhalPicture.equivBlock k (lam ∘ ⇑w⁻¹) ν
      (S.draw k))).unop (spanEquiv k lam w ν (draw k P)) = 0 := by
  classical
  obtain ⟨E, hE, hS, hT⟩ := S.exists_hasStack (k := k)
  obtain ⟨D, hD⟩ := P.exists_hasStack
  rw [hS, hD.spanEquiv_draw]
  refine (LinearMap.congr_fun (congrArg MulOpposite.unop
    ((WStendhalModule.bottomValue k lam w ν).lift_ofDiagram hE)) _).trans
    ((stackBottom_toSpan (isStack_map_relabelBlack hE) hD.isStack.1 hD.isStack.2).trans
      (if_neg fun e => ?_))
  obtain ⟨R, hR⟩ := exists_isStack (w := w) (P := P) (Q := S.toWPicture)
    (fun m => (congrArg lam (w.symm_apply_apply m)).symm)
    ((triple_toWPicture S (Or.inr rfl)).trans e.symm) hD (hT lam) (hD.isStack.2.append_black _)
  exact h R hR

section Compose

variable {σ τ : Equiv.Perm (Fin l)} {P : WStendhalPicture lam σ ν}
  {Q : WStendhalPicture (lam ∘ ⇑σ⁻¹) τ ν} {R : WStendhalPicture lam (τ * σ) ν}

/-- In a stack of pictures no two red strands cross twice: the numbers of inversions add up. -/
theorem IsStack.inversions_mul (h : R.IsStack P Q) : WStendhalDiagram.inversions (τ * σ) =
    WStendhalDiagram.inversions σ + WStendhalDiagram.inversions τ := by
  obtain ⟨E, hE⟩ := P.exists_hasStack
  obtain ⟨E', hE'⟩ := Q.exists_hasStack
  have h' := (h.hasStack hE (hE'.relabel (lam₂ := lam))).isStack.2.2
  rw [List.map_append, List.sum_append, hE.isStack.2.2,
    FloerLinks.Webster.sum_redCount_relabel, hE'.isStack.2.2] at h'
  exact h'.symm

/-- **A picture on top of a picture** is the composite of their diagrams. -/
theorem IsStack.composeSpan_eq (h : R.IsStack P Q) :
    composeSpan h.inversions_mul (spanEquiv k lam σ ν (draw k P))
      (spanEquiv k (lam ∘ ⇑σ⁻¹) τ ν (draw k Q)) = spanEquiv k lam (τ * σ) ν (draw k R) := by
  classical
  obtain ⟨E, hE⟩ := P.exists_hasStack
  obtain ⟨E', hE'⟩ := Q.exists_hasStack
  obtain ⟨h0, h1, h2⟩ := h.triple_eq (lam₀ := lam)
  rw [hE.spanEquiv_draw, hE'.spanEquiv_draw,
    (h.hasStack hE (hE'.relabel (lam₂ := lam))).spanEquiv_draw,
    WStendhalDiagram.toSpan_of hE.isStack.1 hE.isStack.2,
    FloerLinks.Webster.composeSpan_toSpan_right, FloerLinks.Webster.overRaw,
    LinearMap.comp_apply, FloerLinks.Webster.relabelRaw_single, WStendhalDiagram.prepend,
    Finsupp.linearCombination_single, one_smul, if_pos, h0, h2]
  · rfl
  · show WStendhalDiagram.IsStack E ((Q.row 1).triple Q.label) _
    rw [h1]; exact hE.isStack.1

/-- Pictures that do not fit on top of each other have the composite zero. -/
theorem composeSpan_eq_zero (hlen : WStendhalDiagram.inversions (τ * σ) =
      WStendhalDiagram.inversions σ + WStendhalDiagram.inversions τ)
    (h : ∀ R : WStendhalPicture lam (τ * σ) ν, ¬ R.IsStack P Q) :
    composeSpan hlen (spanEquiv k lam σ ν (draw k P)) (spanEquiv k (lam ∘ ⇑σ⁻¹) τ ν (draw k Q)) =
      0 := by
  classical
  obtain ⟨E, hE⟩ := P.exists_hasStack
  obtain ⟨E', hE'⟩ := Q.exists_hasStack
  rw [hE.spanEquiv_draw, hE'.spanEquiv_draw, WStendhalDiagram.toSpan_of hE.isStack.1 hE.isStack.2,
    FloerLinks.Webster.composeSpan_toSpan_right, FloerLinks.Webster.overRaw,
    LinearMap.comp_apply, FloerLinks.Webster.relabelRaw_single, WStendhalDiagram.prepend,
    Finsupp.linearCombination_single, one_smul, if_neg, map_zero]
  intro h1
  obtain ⟨R, hR⟩ := exists_isStack (w := τ * σ) (P := P) (Q := Q)
    (fun m => (congrArg lam (σ.symm_apply_apply m)).symm) (h1.bottom_unique hE.isStack.1) hE
    (hE'.relabel (lam₂ := lam)) ((FloerLinks.Webster.isReducedFor_append_iff_right hlen
      hE.isStack.2).2 (FloerLinks.Webster.isReducedFor_relabel.2 hE'.isStack.2))
  exact h R hR

end Compose

/-- Every reduced stack is read off from a picture. -/
theorem exists_hasStack_eq {lam₀ : Fin l → I → ℕ} {E : List (Piece lam₀ ν)}
    {a b : StendhalTriple lam₀ ν} (h : WStendhalDiagram.IsStack E a b) (hw : IsReducedFor w E) :
    ∃ P : WStendhalPicture lam w ν, P.HasStack E ∧ (P.row 0).triple P.label = a ∧
      (P.row 1).triple P.label = b := by
  let r : WStrandRow l ν := ⟨⟨1, a.kappa⟩, w⁻¹⟩
  obtain ⟨M, r', h, ht⟩ := WStrandRow.exists_run (r := r) (i := a.seq) h
  obtain ⟨h1, h2⟩ := (h.isReducedFor_iff rfl).1 hw
  obtain ⟨P, L, h3, h4, h5, hL, rfl⟩ :=
    exists_weaklyReads_of_run (h.relabel (lam := lam)) rfl rfl h1 h2
  refine ⟨P, ⟨L, hL, ?_⟩, ?_, ?_⟩
  · rw [h3, h4, h5]; exact h
  · rw [h3, h4]; rfl
  · rw [h3, h5]; exact ht

end WStendhalPicture

/-- A stack in which no two red strands cross twice is reduced. -/
theorem WStrandRow.Run.isReducedFor {i : Seq ν} {r r' : WStrandRow l ν}
    {M : List (Sym2 (Strand l ν))} {E : List (Piece lam ν)} (h : Run i r M E r')
    (hM : ∀ a b : Fin l, M.count s(Sum.inl a, Sum.inl b) ≤ 1) :
    IsReducedFor (WStendhalDiagram.redPerm E)⁻¹ E := by
  let τ : Equiv.Perm (Fin l) := WStendhalDiagram.redPerm E * r.red⁻¹
  have h' := h.rename (τ := τ) (σ := 1) (i := i) fun _ => rfl
  have hr : (r.rename τ 1).red = WStendhalDiagram.redPerm E := by
    show τ * r.red = _
    rw [inv_mul_cancel_right]
  refine (h'.isReducedFor_iff (by rw [hr, inv_inv])).2 ⟨?_, fun a b => ?_⟩
  · rw [h'.red_eq, hr, mul_inv_cancel]
  · have e : (s(Sum.inl a, Sum.inl b) : Sym2 (Strand l ν)) =
        Sym2.map (Equiv.sumCongr τ (1 : Equiv.Perm (Fin (Multiset.card ν))))
          s(Sum.inl (τ.symm a), Sum.inl (τ.symm b)) := by simp
    rw [e, List.count_map_of_injective _ _ (Sym2.map.injective (Equiv.injective _))]
    exact hM _ _

/-- The parts of a reduced stack are reduced. -/
theorem WStendhalDiagram.IsReducedFor.of_append {E E' : List (Piece lam ν)}
    {a b : StendhalTriple lam ν} (hw : IsReducedFor w (E ++ E')) (h : IsStack (E ++ E') a b) :
    IsReducedFor (redPerm E)⁻¹ E ∧ IsReducedFor (redPerm E')⁻¹ E' := by
  let r : WStrandRow l ν := ⟨⟨1, a.kappa⟩, w⁻¹⟩
  obtain ⟨M, r', h, -⟩ := WStrandRow.exists_run (r := r) (i := a.seq) h
  obtain ⟨-, h2⟩ := (h.isReducedFor_iff rfl).1 hw
  obtain ⟨r₁, M₁, M₂, h3, h4, rfl⟩ := h.exists_append_stack
  simp only [List.count_append] at h2
  exact ⟨h4.isReducedFor fun a b => (Nat.le_add_left _ _).trans (h2 a b),
    h3.isReducedFor fun a b => (Nat.le_add_right _ _).trans (h2 a b)⟩

end KLR
