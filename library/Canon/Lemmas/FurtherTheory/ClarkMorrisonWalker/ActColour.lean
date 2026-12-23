/-
Colours of the surfaces of interactions inside diagrams and of relabellings.
-/
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.AlternateColour
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# Colours of the surfaces of steps

Checkerboards of a planar arc diagram and of the tangle diagrams in its holes, chosen to agree at
the seams, give a colour that is constant along the curves of the composite diagram and alternate
at each of its crossings.  The signs of the crossings outside the hole of an interaction are then
one before and after it, so that the surface of an interaction has regions oriented against each
other along its seams when the seams in the hole join crossings of one sign.

## Main results

* `FurtherTheory.nonempty_colouring_actSurface`: the surfaces of interactions inside diagrams.
* `FurtherTheory.nonempty_colouring_relabelSurface`: those of relabellings.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD ClarkMorrisonWalker Function Sum

/-- A colour of the marked points that changes along the arcs and around the circles. -/
def Alternates {ι : Type} {ks : ι → ℕ} {k : ℕ} (A : ArcDiagram ι ks k)
    (χ : ArcEnd ι ks k → Bool) : Prop :=
  (∀ x, χ (A.pair x) = !χ x) ∧ ∀ x, χ (rotPerm ι ks k x) = !χ x

/-- The colour along strands: the checkerboard colour, changed where a strand starts. -/
def curveColour {s : List Bool} (T : OrientedTangleDiagram s)
    (χ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) : Bool :=
  χ x ^^ T.start x

/-- The sign of a crossing in a checkerboard colour. -/
def crossingColour {s : List Bool} (T : OrientedTangleDiagram s)
    (χ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool) (c : Fin T.numCrossings) :
    Bool :=
  curveColour T χ (inr ⟨c, (0 : Fin 4)⟩) ^^ !T.start (inr ⟨c, (1 : Fin 4)⟩)

/-- The colour along strands is the sign, changed when the next dart arrives. -/
theorem curveColour_dart {s : List Bool} (T : OrientedTangleDiagram s)
    {χ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hχ : Alternates T.arcs χ)
    (c : Fin T.numCrossings) (p : Fin 4) :
    curveColour T χ (inr ⟨c, p⟩) = (crossingColour T χ c ^^ !T.start (inr ⟨c, p + 1⟩)) := by
  have key : ∀ f x : Fin 4 → Bool, (∀ j, f (j + 2) = !f j) → (∀ j, x (j + 1) = !x j) →
      ∀ j, (x j ^^ f j) = (((x 0 ^^ f 0) ^^ !f 1) ^^ !f (j + 1)) := by
    decide
  refine key (fun j => T.start (inr ⟨c, j⟩)) (fun j => χ (inr ⟨c, j⟩)) (T.start_opp c)
    (fun j => ?_) p
  have h := hχ.2 (inr ⟨c, j⟩)
  rwa [show rotPerm (Fin T.numCrossings) (fun _ => 4) s.length (inr ⟨c, j⟩) =
    inr ⟨c, finRotate 4 j⟩ from rfl, finRotate_apply] at h

/-- A planar tangle diagram has a checkerboard with given alternate colours at its ends. -/
theorem exists_alternates {k : ℕ} (T : TangleDiagram k) (β : Fin k → Bool)
    (hβ : ∀ p, β (finRotate k p) = !β p) :
    ∃ χ, Alternates T.arcs χ ∧ ∀ p, χ (inl p) = β p := by
  obtain ⟨χ, h1, h2⟩ := T.isRegions.1.exists_checkerboard fun _ => even_two_mul 2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨χ, ⟨h1, h2⟩, fun p => p.elim0⟩
  let d := χ (inl ⟨0, hk⟩) ^^ β ⟨0, hk⟩
  have hd : ∀ p, (χ (inl p) ^^ β p) = d := fun p => by
    refine CombinatorialMapB.eq_of_sameCycle (θ := finRotate k)
      (o := fun p => χ (inl p) ^^ β p) (fun q => ?_) (sameCycle_finRotate k p ⟨0, hk⟩)
    have h := h2 (inl (finRotate k q))
    rw [show rotPerm (Fin T.numCrossings) (fun _ => 4) k (inl (finRotate k q)) = inl q from
      congrArg inl ((finRotate k).symm_apply_apply q)] at h
    show (χ (inl (finRotate k q)) ^^ β (finRotate k q)) = (χ (inl q) ^^ β q)
    rw [hβ, h]
    cases χ (inl (finRotate k q)) <;> cases β q <;> rfl
  refine ⟨fun x => χ x ^^ d, ⟨fun x => ?_, fun x => ?_⟩, fun p => ?_⟩
  · simp [h1]
  · simp [h2]
  · show (χ (inl p) ^^ d) = β p
    rw [← hd p]
    cases χ (inl p) <;> cases β p <;> rfl

section Composite

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (P : ∀ i, OrientedTangleDiagram (ss i))
  (χD : ArcEnd (Fin d) (fun i => (ss i).length) ([] : List Bool).length → Bool)
  (χ : ∀ i, ArcEnd (Fin (P i).numCrossings) (fun _ => 4) (ss i).length → Bool)

/-- The colour along the curves of a composite diagram, from checkerboards of its pieces. -/
def pieceColour :
    SubstEnd (Fin d) (fun i => (ss i).length) ([] : List Bool).length
      (fun i => Fin (P i).numCrossings) (fun _ _ => 4) → Bool :=
  Sum.elim (fun x => χD x ^^ isStart ss [] x) fun y => curveColour (P y.1) (χ y.1) y.2

variable {D P χD χ}

/-- It is constant along arcs. -/
theorem pieceColour_substArc (hD : Alternates D.toPlanarArcCode.toArcDiagram χD)
    (hχ : ∀ i, Alternates (P i).arcs (χ i)) (z) :
    pieceColour P χD χ (substArc D.toPlanarArcCode.toArcDiagram (fun i => (P i).arcs) z) =
      pieceColour P χD χ z := by
  rcases z with x | ⟨i, x⟩
  · simp [pieceColour, substArc, hD.1, D.oriented x]
  · show (χ i ((P i).arcs.pair x) ^^ (P i).start ((P i).arcs.pair x)) =
      (χ i x ^^ (P i).start x)
    rw [(hχ i).1, (P i).start_pair]
    cases χ i x <;> cases (P i).start x <;> rfl

/-- It is constant across seams. -/
theorem pieceColour_substSeam (hends : ∀ i p, χ i (inl p) = !χD (inr ⟨i, p⟩)) (z) :
    pieceColour P χD χ (substSeam z) = pieceColour P χD χ z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact q.elim0
  · simp [pieceColour, substSeam, curveColour, isStart, hends, (P i).start_outer]
  · simp [pieceColour, substSeam, curveColour, isStart, hends, (P i).start_outer]
  · rfl

variable (hD : Alternates D.toPlanarArcCode.toArcDiagram χD)
  (hχ : ∀ i, Alternates (P i).arcs (χ i)) (hends : ∀ i p, χ i (inl p) = !χD (inr ⟨i, p⟩))
  {m : ℕ} (J : D.PieceRegion P → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P) (hJ : D.IsRegionGluing P J)

include hD hχ hends

/-- It is constant on every curve. -/
theorem pieceColour_eq {z w}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (P i).arcs)
      substSeam_involutive).r z w) : pieceColour P χD χ z = pieceColour P χD χ w :=
  apply_eq_of_curveSetoid _ _ (pieceColour P χD χ) (pieceColour_substArc hD hχ)
    (pieceColour_substSeam hends) h

/-- It is constant on every strand between crossings. -/
theorem pieceColour_of_onStrand {z w}
    (h : D.toPlanarArcCode.toArcDiagram.OnStrand (fun i => (P i).toTangleDiagram) false z w) :
    pieceColour P χD χ z = pieceColour P χD χ w := by
  refine apply_eq_of_curveSetoid _ _ (pieceColour P χD χ) (pieceColour_substArc hD hχ)
    (fun u => ?_) h
  rcases u with x | ⟨i, (p | y)⟩
  exacts [pieceColour_substSeam hends (inl x), pieceColour_substSeam hends (inr ⟨i, inl p⟩), rfl]

/-- The colour of the points of a composite diagram. -/
def compositeColour : CodePoint (D.composite P J ν hJ).toCode → Bool :=
  Sum.elim (fun y => pieceColour P χD χ (dartPoint (fun i => (P i).toTangleDiagram) y)) fun n =>
    Sum.elim (fun _ => false)
      (fun δ => Quotient.lift (pieceColour P χD χ) (fun _ _ h => pieceColour_eq hD hχ hends h) δ.1)
      (D.loopKind P ν n)

/-- The colour of the points of a composite diagram is alternate. -/
theorem isAlternate_compositeColour :
    IsAlternate (D.composite P J ν hJ).toCode.1 (D.composite P J ν hJ).toCode.2
      (fun c => crossingColour (P (finSigmaFinEquiv.symm c).1) (χ (finSigmaFinEquiv.symm c).1)
        (finSigmaFinEquiv.symm c).2)
      (compositeColour hD hχ hends J ν hJ) := by
  refine ⟨fun y => ?_, fun y => curveColour_dart (P _) (hχ _) _ y.2⟩
  have h0 : ∀ w : ArcEnd (Fin (∑ i, (P i).numCrossings)) (fun _ => 4) 0,
      dartPoint (fun i => (P i).toTangleDiagram) (OrientedTangleDiagram.dartOf w) =
        substIncl (reindexEndSymm finSigmaFinEquiv w) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · rfl
  show pieceColour P χD χ (dartPoint _ (OrientedTangleDiagram.dartOf
      (((D.toPlanarArcCode.toArcDiagram.subst fun i => (P i).arcs).reindex finSigmaFinEquiv).pair
        (inr ⟨y.1, y.2⟩)))) =
    pieceColour P χD χ (dartPoint _ y)
  rw [h0, ArcDiagram.reindex]
  dsimp only
  rw [reindexEndSymm_reindexEnd, substIncl_subst_pair]
  exact (pieceColour_eq hD hχ hends
    (curveSetoid_through _ _ (substSeam_substIncl _))).symm.trans rfl

end Composite

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- **The diagrams before and after an interaction have alternate colours that its joins keep.**
They come from checkerboards of the diagrams in the hole with one value at each end. -/
theorem exists_isAlternate_act :
    ∃ χ χ' τ g g', Alternates L.arcs χ ∧ Alternates L'.arcs χ' ∧ (∀ q, χ (inl q) = χ' (inl q)) ∧
      IsAlternate (D.composite (withActive L T) J ν hJ).toCode.1
        (D.composite (withActive L T) J ν hJ).toCode.2
        (fun c => Sum.elim (crossingColour L χ) τ (holeCrossing L T c)) g ∧
      IsAlternate (D.composite (withActive L' T) J' ν' hJ').toCode.1
        (D.composite (withActive L' T) J' ν' hJ').toCode.2
        (fun c => Sum.elim (crossingColour L' χ') τ (holeCrossing L' T c)) g' ∧
      ∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) p q →
        Sum.elim g g' p = Sum.elim g g' q := by
  have heven : ∀ j, Even (withActiveString s₀ ss j).length := fun j =>
    (withActive L T j).arcs.even_outer fun _ => even_two_mul 2
  obtain ⟨χD, hD⟩ :=
    D.toPlanarArcCode.isRegions.1.exists_checkerboard (fun j => heven j)
  have hex : ∀ j (X : OrientedTangleDiagram (withActiveString s₀ ss j)),
      ∃ χ, Alternates X.arcs χ ∧ ∀ p, χ (inl p) = !χD (inr ⟨j, p⟩) := fun j X =>
    exists_alternates X.toTangleDiagram _ fun p => by
      have := hD.2 (inr ⟨j, p⟩)
      exact congrArg (fun b => !b) this
  choose χT hT hTends using fun j : Fin d => hex j.succ (T j)
  obtain ⟨χL, hL, hLends⟩ : ∃ χ : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length → Bool,
      Alternates L.arcs χ ∧ ∀ p, χ (inl p) = !χD (inr ⟨0, p⟩) := hex 0 L
  obtain ⟨χL', hL', hLends'⟩ : ∃ χ : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s₀.length → Bool,
      Alternates L'.arcs χ ∧ ∀ p, χ (inl p) = !χD (inr ⟨0, p⟩) := hex 0 L'
  let X : ∀ (K : OrientedTangleDiagram s₀)
      (_ : ArcEnd (Fin K.numCrossings) (fun _ => 4) s₀.length → Bool) (j : Fin (d + 1)),
      ArcEnd (Fin (withActive K T j).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss j).length → Bool := fun K χK => Fin.cases χK χT
  have hX : ∀ (K : OrientedTangleDiagram s₀) χK, Alternates K.arcs χK →
      ∀ j, Alternates (withActive K T j).arcs (X K χK j) := fun K χK hK j => by
    cases j using Fin.cases <;> [exact hK; exact hT _]
  have hXends : ∀ (K : OrientedTangleDiagram s₀) χK, (∀ p, χK (inl p) = !χD (inr ⟨0, p⟩)) →
      ∀ j p, X K χK j (inl p) = !χD (inr ⟨j, p⟩) := fun K χK hK j => by
    cases j using Fin.cases <;> [exact hK; exact hTends _]
  have hcode : ∀ (K : OrientedTangleDiagram s₀) χK,
      (fun c => crossingColour (withActive K T (finSigmaFinEquiv.symm c).1)
        (X K χK (finSigmaFinEquiv.symm c).1) (finSigmaFinEquiv.symm c).2) =
      fun c => Sum.elim (crossingColour K χK)
        (fun y : Σ j, Fin (T j).numCrossings => crossingColour (T y.1) (χT y.1) y.2)
        (holeCrossing K T c) := fun K χK => funext fun c => by
    simp only [holeCrossing, Equiv.trans_apply, Equiv.coe_fn_mk]
    generalize finSigmaFinEquiv.symm c = x
    obtain ⟨j, c⟩ := x
    cases j using Fin.cases <;> rfl
  have hout : ∀ (K : OrientedTangleDiagram s₀) (y : Σ j, Fin (T j).numCrossings),
      finSigmaFinEquiv.symm ((holeCrossing K T).symm (inr y)) = ⟨y.1.succ, y.2⟩ := fun K y => by
    simp [holeCrossing]
  refine ⟨χL, χL', fun y => crossingColour (T y.1) (χT y.1) y.2,
    compositeColour hD (hX L χL hL) (hXends L χL hLends) J ν hJ,
    compositeColour hD (hX L' χL' hL') (hXends L' χL' hLends') J' ν' hJ', hL, hL',
    fun q => (hLends q).trans (hLends' q).symm, hcode L χL ▸
      isAlternate_compositeColour hD (hX L χL hL) (hXends L χL hLends) J ν hJ, hcode L' χL' ▸
      isAlternate_compositeColour hD (hX L' χL' hL') (hXends L' χL' hLends') J' ν' hJ', ?_⟩
  rintro p q (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨x, y, hxy, -⟩)
  · have at_point : ∀ (K : OrientedTangleDiagram s₀) χK (hK : Alternates K.arcs χK)
        (hKends : ∀ p, χK (inl p) = !χD (inr ⟨0, p⟩)) {n : ℕ}
        (JK : D.PieceRegion (withActive K T) → Fin n)
        (νK : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T))
        (hJK : D.IsRegionGluing (withActive K T) JK) (w), IsAtMarkedPoint D T JK νK hJK w z →
        compositeColour hD (hX K χK hK) (hXends K χK hKends) JK νK hJK w =
          (χD z ^^ isStart (withActiveString s₀ ss) [] z) := by
      intro K χK hK hKends n JK νK hJK w hw
      rcases w with w | w
      · exact (pieceColour_of_onStrand hD (hX K χK hK) (hXends K χK hKends) hw).symm
      · obtain ⟨δ, hδ, hz⟩ := hw
        simp only [compositeColour, Sum.elim_inr, hδ, ← hz]
        rfl
    exact (at_point L χL hL hLends J ν hJ u hu).trans
      (at_point L' χL' hL' hLends' J' ν' hJ' v hv).symm
  · rcases x with ⟨j, c, p⟩ | l | ⟨j, l⟩
    · let G := fun (K : OrientedTangleDiagram s₀) χK =>
        fun x : Σ j, Fin (withActive K T j).numCrossings =>
          curveColour (withActive K T x.1) (X K χK x.1) (inr ⟨x.2, p⟩)
      show G L χL (finSigmaFinEquiv.symm ((holeCrossing L T).symm (inr ⟨j, c⟩))) =
        G L' χL' (finSigmaFinEquiv.symm ((holeCrossing L' T).symm (inr ⟨j, c⟩)))
      rw [hout, hout]
      rfl
    · show Sum.elim (fun _ => false) _ (D.loopKind (withActive L T) ν
          ((D.loopKind (withActive L T) ν).symm _)) =
        Sum.elim (fun _ => false) _ (D.loopKind (withActive L' T) ν'
          ((D.loopKind (withActive L' T) ν').symm _))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · show Sum.elim (fun _ => false) _ (D.loopKind (withActive L T) ν
          ((D.loopKind (withActive L T) ν).symm _)) =
        Sum.elim (fun _ => false) _ (D.loopKind (withActive L' T) ν'
          ((D.loopKind (withActive L' T) ν').symm _))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
  · exact hxy.elim

/-- **The regions of the surface of an interaction inside a diagram are oriented against each
other along its seams** if the seams in the hole join crossings of one sign. -/
theorem nonempty_colouring_actSurface (mate : HoleMark L L' → HoleMark L L')
    (hsign : ∀ χ χ', Alternates L.arcs χ → Alternates L'.arcs χ' →
      (∀ q, χ (inl q) = χ' (inl q)) → ∀ u,
      Sum.elim (fun x => crossingColour L χ x.1) (fun x => crossingColour L' χ' x.1) (mate u) =
        Sum.elim (fun x => crossingColour L χ x.1) (fun x => crossingColour L' χ' x.1) u)
    (h : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')))) :
    Nonempty (stateSurface h (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).Colouring := by
  obtain ⟨χ, χ', τ, g, g', hχ, hχ', hends, hg, hg', hjoin⟩ :=
    exists_isAlternate_act D (L := L) (L' := L') T J ν hJ J' ν' hJ'
  refine Exists.nonempty (isColouredBy_of_isAlternate h hg hg' (fun x => ?_) hjoin)
  have hm := hsign χ χ' hχ hχ' hends
  let G : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a' → Bool :=
    Sum.elim (fun z => Sum.elim (crossingColour L χ) τ (holeCrossing L T z.1.1))
      fun z => Sum.elim (crossingColour L' χ') τ (holeCrossing L' T z.1.1)
  let S : HoleMark L L' → Bool :=
    Sum.elim (fun u => crossingColour L χ u.1) fun u => crossingColour L' χ' u.1
  have hole : ∀ u w, G w = S u → G (holeMarkOr D T J ν hJ J' ν' hJ' w u) = S u := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) w hw <;> simp only [holeMarkOr, markAt] <;> split_ifs
    · exact congrArg _ ((holeCrossing L T).apply_symm_apply (inl c))
    · exact hw
    · exact congrArg _ ((holeCrossing L' T).apply_symm_apply (inl c))
    · exact hw
  show G (actMate D T J ν hJ J' ν' hJ' mate x) = G x
  rcases x with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · show G (Sum.elim _ _ (holeCrossing L T c)) = Sum.elim _ _ (holeCrossing L T c)
    rcases hh : holeCrossing L T c with c₀ | y
    · exact (hole (mate (inl (c₀, t))) (inl (⟨c, hc⟩, t))
        ((congrArg _ hh).trans (hm (inl (c₀, t))).symm)).trans (hm (inl (c₀, t)))
    · simp only [Sum.elim_inr, markAt]
      split_ifs
      · exact congrArg _ ((holeCrossing L' T).apply_symm_apply (inr y))
      · exact congrArg _ hh
  · show G (Sum.elim _ _ (holeCrossing L' T c)) = Sum.elim _ _ (holeCrossing L' T c)
    rcases hh : holeCrossing L' T c with c₀ | y
    · exact (hole (mate (inr (c₀, t))) (inr (⟨c, hc⟩, t))
        ((congrArg _ hh).trans (hm (inr (c₀, t))).symm)).trans (hm (inr (c₀, t)))
    · simp only [Sum.elim_inr, markAt]
      split_ifs
      · exact congrArg _ ((holeCrossing L T).apply_symm_apply (inr y))
      · exact congrArg _ hh

end Act

section Relabel

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
  {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}

/-- **The regions of the surface of a relabelling are oriented against each other along its
seams.** -/
theorem nonempty_colouring_relabelSurface (hrel : X.IsRelabelling Y e r π)
    (h : IsSeamPairing (stateMate (relabelMate e (a := a) (a' := a')))) :
    Nonempty (stateSurface h (RelabelJoin e r π)).Colouring := by
  obtain ⟨γ, g, hg⟩ := exists_isAlternate Y.toCode.1 Y.toCode.2
  let f : CodePoint X.toCode → CodePoint Y.toCode := Sum.map (fun y =>
    OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩))) π
  have hg' : IsAlternate X.toCode.1 X.toCode.2 (fun c => γ (e c)) (g ∘ f) := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have h1 := hg.1 (OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩)))
      refine Eq.trans ?_ h1
      show g (inl (OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r
          (inr ⟨(OrientedTangleDiagram.dartOf (X.arcs.pair (inr ⟨y.1, y.2⟩))).1,
            (OrientedTangleDiagram.dartOf (X.arcs.pair (inr ⟨y.1, y.2⟩))).2⟩)))) =
        g (inl (OrientedTangleDiagram.dartOf (Y.arcs.pair
          (inr ⟨(OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩))).1,
            (OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩))).2⟩))))
      rw [OrientedTangleDiagram.inr_dartOf, OrientedTangleDiagram.inr_dartOf, hrel.1]
      rfl
    · obtain ⟨c, p⟩ := y
      revert p
      show ∀ p : Fin 4, _
      intro p
      refine (hg.2 (e c, p + r c)).trans (congrArg (fun b => γ (e c) ^^ !b) ?_)
      refine Eq.trans ?_ (hrel.2.2.1 (inr ⟨c, p + 1⟩))
      show Y.start (inr ⟨e c, (p + r c) + 1⟩) = Y.start (inr ⟨e c, (p + 1) + r c⟩)
      rw [add_right_comm]
  refine Exists.nonempty (isColouredBy_of_isAlternate h hg' hg ?_ ?_)
  · rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩) <;> simp only [relabelMate, markAt] <;> split_ifs <;>
      first
      | rfl
      | exact congrArg γ (e.apply_symm_apply c)
  · rintro p q ⟨u, rfl, rfl⟩
    rfl

end Relabel

end FurtherTheory

end
