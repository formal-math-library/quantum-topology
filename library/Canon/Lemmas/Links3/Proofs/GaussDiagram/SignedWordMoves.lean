import Canon.Lemmas.Links3.Proofs.GaussDiagram.SignedWordTriangle
import Canon.Published3.Virtual.GaussMoves

/-!
# The moves of a signed Gauss word

The tabulation of the small knots tests on a signed Gauss word whether a Reidemeister move applies,
and computes the word after a third move.  For a valid word these are the conditions of the first
two moves and the outcome of the third move on the official Gauss diagram of the word.

## Main results

* `Published3.Links.SignedWord.isLoopAt_iff_adjacent`: the first move.
* `Published3.Links.SignedWord.isBigonAt_iff_adjacent`: the second move.
* `Published3.Links.SignedWord.next_exchange_iff`,
  `Published3.Links.SignedWord.isThirdMove_iff_slid`: the third move.
-/

open Function GaussDiagramB VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord}

/-- Two visits are neighbours in a valid word exactly when the ends of arrows are adjacent. -/
theorem adjacentVisits_iff (h : W.Valid) (a b : Fin W.size) (s t : Bool) :
    W.adjacentVisits (visitCode (a, !s)) (visitCode (b, !t)) = true ↔
      (linkGauss W).Adjacent (a, s) (b, t) := by
  simp only [adjacentVisits, Bool.or_eq_true, beq_iff_eq, LinkGaussDiagram.Adjacent,
    next_linkGauss_iff h]

/-- **First moves.**  A crossing of a valid word passes the test for a first move exactly when the
tail and the head of its arrow are adjacent. -/
theorem isLoopAt_iff_adjacent (h : W.Valid) {c : ℕ} :
    W.isLoopAt c = true ↔
      ∃ a : Fin W.size, (a : ℕ) = c ∧ (linkGauss W).Adjacent (a, false) (a, true) := by
  simp only [isLoopAt, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, ha⟩
    exact ⟨⟨c, hc⟩, rfl, ((adjacentVisits_iff h ⟨c, hc⟩ ⟨c, hc⟩ true false).1 ha).symm⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a.isLt, (adjacentVisits_iff h a a true false).2 ha.symm⟩

/-- **Second moves.**  Two crossings of a valid word pass the test for a second move exactly when
their arrows have opposite signs, adjacent tails and adjacent heads. -/
theorem isBigonAt_iff_adjacent (h : W.Valid) {c d : ℕ} :
    W.isBigonAt c d = true ↔ ∃ a b : Fin W.size, (a : ℕ) = c ∧ (b : ℕ) = d ∧ a ≠ b ∧
      (linkGauss W).sign a = -(linkGauss W).sign b ∧
        (linkGauss W).Adjacent (a, false) (b, false) ∧
          (linkGauss W).Adjacent (a, true) (b, true) := by
  have hs (a b : Fin W.size) : (W.signs.getD a false != W.signs.getD b false) = true ↔
      (linkGauss W).sign a = -(linkGauss W).sign b := by
    rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
    simp only [Fin.getElem_fin]
    cases W.signs[(a : ℕ)] <;> cases W.signs[(b : ℕ)] <;> decide
  simp only [isBigonAt, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hc, hd, hne⟩, h₁⟩, h₂⟩, h₃⟩
    exact ⟨⟨c, hc⟩, ⟨d, hd⟩, rfl, rfl, fun e => hne (congrArg Fin.val e), (hs _ _).1 h₁,
      (adjacentVisits_iff h _ _ false false).1 h₂, (adjacentVisits_iff h _ _ true true).1 h₃⟩
  · rintro ⟨a, b, rfl, rfl, hne, h₁, h₂, h₃⟩
    exact ⟨⟨⟨⟨a.isLt, b.isLt, Fin.val_ne_of_ne hne⟩, (hs a b).2 h₁⟩,
      (adjacentVisits_iff h a b false false).2 h₂⟩, (adjacentVisits_iff h a b true true).2 h₃⟩

/-- The exchange of visits in a slide is the exchange of the ends of arrows in a third move. -/
theorem slideVisit_visitCode {x : Fin 3 → Fin W.size} (hx : Injective x) (v : Fin W.size × Bool) :
    slideVisit (x 2) (x 1) (x 0) (visitCode (endFlip _ v)) =
      visitCode (endFlip _ (GaussDiagram.exchange x v)) := by
  rw [visitCode_triangleSwap (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))]
  refine congrArg visitCode ?_
  simp only [Canon.GaussDiagram.triangleSwap, GaussDiagram.exchange, Equiv.Perm.mul_apply,
    (endFlip W.size).injective.map_swap, endFlip_apply, Bool.not_false, Bool.not_true]
  rw [Equiv.swap_comm (x 1, true), Equiv.swap_comm (x 0, true), Equiv.swap_comm (x 0, false)]

/-- The exchange of visits in a slide is its own inverse. -/
theorem slideVisit_involutive {n : ℕ} {x : Fin 3 → Fin n} (hx : Injective x) :
    Involutive (slideVisit (x 2) (x 1) (x 0)) :=
  slideVisit_slideVisit (Fin.val_ne_of_ne (hx.ne (by decide)))
    (Fin.val_ne_of_ne (hx.ne (by decide))) (Fin.val_ne_of_ne (hx.ne (by decide)))

/-- **The exchange of visits.**  After the exchange of the ends of three arrows two ends follow each
other exactly when the exchanged visits follow each other in the word. -/
theorem next_exchange_iff (h : W.Valid) {x : Fin 3 → Fin W.size} (hx : Injective x)
    {a b : Fin W.size} {s t : Bool} :
    (GaussDiagram.exchange x * (linkGauss W).next * (GaussDiagram.exchange x)⁻¹) (a, s) = (b, t) ↔
      W.nextVisit (slideVisit (x 2) (x 1) (x 0) (visitCode (a, !s))) =
        slideVisit (x 2) (x 1) (x 0) (visitCode (b, !t)) := by
  have hi (v : Fin W.size × Bool) : slideVisit (x 2) (x 1) (x 0) (visitCode (endFlip _ v)) =
      visitCode (endFlip _ ((GaussDiagram.exchange x)⁻¹ v)) := by
    obtain ⟨v, rfl⟩ := (GaussDiagram.exchange x).surjective v
    rw [← slideVisit_visitCode hx, slideVisit_involutive hx, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  refine Iff.trans ?_ (Eq.congr (congrArg W.nextVisit (hi (a, s))) (hi (b, t))).symm
  exact (Equiv.Perm.eq_inv_iff_eq (f := GaussDiagram.exchange x)).symm.trans (next_linkGauss_iff h)

/-- A valid word stays valid under a slide. -/
theorem valid_slid (h : W.Valid) {x : Fin 3 → Fin W.size} (hx : Injective x) :
    (W.slid (x 2) (x 1) (x 0)).Valid := by
  have hi := slideVisit_involutive hx
  have hl {k : ℕ} (hk : k < 2 * W.size) : slideVisit (x 2) (x 1) (x 0) k ∈ W.word := by
    obtain ⟨v, rfl⟩ := exists_visitCode_eq hk
    obtain ⟨v, rfl⟩ := (endFlip _).surjective v
    rw [slideVisit_visitCode hx]
    exact h.visitCode_mem _
  refine (List.perm_ext_iff_of_nodup (h.nodup.map hi.injective) List.nodup_range).2 fun k => ?_
  rw [List.mem_range]
  refine ⟨fun hk => ?_, fun hk => List.mem_map.2 ⟨_, hl hk, hi k⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
  exact h.mem_word_iff.1 (hl (h.mem_word_iff.1 hj))

/-- The slide of three crossings of a valid word exchanges the ends of their arrows. -/
theorem linkGauss_slid (h : W.Valid) {x : Fin 3 → Fin W.size} (hx : Injective x) :
    linkGauss (W.slid (x 2) (x 1) (x 0)) = { linkGauss W with
      next := GaussDiagram.exchange x * (linkGauss W).next * (GaussDiagram.exchange x)⁻¹ } := by
  have hv := valid_slid h hx
  refine congrArg (fun f => { linkGauss W with next := f }) (Equiv.ext fun v => ?_)
  obtain ⟨v, rfl⟩ := (GaussDiagram.exchange x).surjective v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  refine (endFlip _).injective (visitCode_injective ?_)
  rw [← slideVisit_visitCode hx]
  have hf (y : Fin W.size × Bool) : visitCode (endFlip _ ((endFlip _).symm y)) = visitCode y :=
    congrArg visitCode ((endFlip _).apply_symm_apply y)
  refine (hf _).trans ((hv.visitCode_next (endFlip _ (GaussDiagram.exchange x v))).trans ?_)
  refine (congrArg _ (slideVisit_visitCode hx v).symm).trans ?_
  refine (formPerm_map_apply h.nodup hv.nodup (h.visitCode_mem _)).trans (congrArg _ ?_)
  exact (h.visitCode_next _).symm.trans (hf _).symm

/-- **Third moves.** The third moves of the Gauss diagram of a valid word are the slides of three
crossings whose arrows form a triangle. -/
theorem isThirdMove_iff_slid (h : W.Valid) {B : LinkGaussDiagram} :
    GaussDiagram.IsThirdMove (linkGauss W) B ↔ ∃ x f, (linkGauss W).IsTriangle x f ∧
      GaussDiagram.IsIso (linkGauss (W.slid (x 2) (x 1) (x 0))) B :=
  exists_congr fun x => exists_congr fun f => and_congr_right fun hx => by
    rw [linkGauss_slid h hx.2.1]

end Published3.Links.SignedWord
