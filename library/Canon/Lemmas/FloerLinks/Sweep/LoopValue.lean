/-
A marked loop of a closed braid that carries the dots to themselves is the identity.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Resolution
import Canon.Lemmas.FloerLinks.Sweep.LoopScalar
import Canon.Lemmas.FloerLinks.Sweep.StepConnected
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebColourings
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# Loops of closed braids

On the diagram of a closed braid the dots on the arcs tell the colourings apart, and as for every
diagram the coloured resolutions are joined by steps.  So a marked loop of it that carries these
dots to themselves and is root normal is the identity.

* `FloerLinks.Sweep.IsArcPiece`: the segments and the strands entering the crossings.
* `FloerLinks.Sweep.coloured_eq_of_arcs`: their dots tell the colourings apart.
* `FloerLinks.Sweep.toFun_eq_id_braid`: the loop is the identity.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween GlFoam.BraidDrawing FoamCat MvPolynomial
open FloerLinks.RootValue

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A segment of the diagram, or a strand that enters a crossing. -/
def IsArcPiece {D : DrawnDiagram} (p : D.Piece) : Prop :=
  Sum.elim (fun _ => True) (fun x => x.2 = 0 ∨ x.2 = 1) p

variable {N m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- **The dots on the arcs tell the colourings of a closed braid apart.** -/
theorem coloured_eq_of_arcs {x y : Coloured N (diagram w)} (h₁ : x.1 = y.1)
    (h : ∀ p, IsArcPiece p → dotValue x p = dotValue y p) : x = y := by
  obtain ⟨r, γ⟩ := x
  obtain ⟨r', γ'⟩ := y
  obtain rfl : r = r' := h₁
  obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γ
  obtain ⟨b, rfl⟩ := (levelColouringEquiv w N r).surjective γ'
  suffices e : a.1 = b.1 by rw [Subtype.ext e]
  funext l p
  have hl : 2 * l.1 < turn w := by have := l.isLt; simp only [turn]; omega
  obtain ⟨q, ⟨hq, hn⟩, -⟩ := existsUnique_tail w r (⟨2 * l.1, hl⟩, p)
  have harc : IsArcPiece q := by
    rcases q with f | ⟨c, k⟩
    · trivial
    · rw [thickness_ladder w r c k] at hn
      fin_cases k <;> simp [IsArcPiece, tailPt, ladderPt, ladderSource] at hq hn ⊢
  have hread : ∀ a : LevelColouring w N r,
      pigments (⟨r, levelColouringEquiv w N r a⟩ : Coloured N (diagram w)) q =
        BraidDrawing.pieceColour w N r a.1 q := fun a => by
    obtain ⟨e, he⟩ := (diagram w).exists_pieceAt hn
    have hp := (diagram w).pieceColour_pieceAt (r := r) (levelColouringEquiv w N r a).1 e
    rw [he] at hp
    refine hp.trans ?_
    show BraidDrawing.pieceColour w N r a.1 ((diagram w).pieceAt r e) = _
    rw [he]
  have hd := sum_X_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
    (h q harc))
  rw [hread, hread, pieceColour_tail hq hn, pieceColour_tail hq hn] at hd
  have hlev : levelIndex w ⟨2 * l.1, hl⟩ = l :=
    Fin.ext (by have := l.isLt; simp only [levelIndex]; omega)
  simpa [pointColour, hlev] using hd

variable {α : Type*} [Fintype α] {mk : α → Fin (diagram w).numCrossings}
  {f : GradedChainMap N (diagram w) (diagram w) 0}

/-- **A marked loop of a closed braid is the identity** if it carries the dots on the arcs to
themselves and is root normal. -/
theorem toFun_eq_id_braid (hmk : Function.Bijective mk)
    (hmark : ∀ a, IsMonotone (crossingDegree (diagram w) (mk a))
      (crossingDegree (diagram w) (mk a)) f.component)
    (hslide : ∀ p, IsArcPiece p → SlidesTo (markedDiagram N (diagram w) mk)
      (markedDiagram N (diagram w) mk) (componentEntries f) (fun x => dotValue x p)
      fun x => dotValue x p)
    (hroot : TangleMaps.IsRootNormal 0 f) (hN : 1 ≤ N) (i : ℤ) :
    f.toFun i = LinearMap.id := by
  classical
  have hD : (diagram w).IsUncoloured := colour_diagram w
  have hall : ∀ c, IsMonotone (crossingDegree (diagram w) c) (crossingDegree (diagram w) c)
      f.component := fun c => by
    obtain ⟨a, rfl⟩ := hmk.surjective c
    exact hmark a
  have hsum := fun z : Coloured N (diagram w) => degree_eq_sum_mark (N := N) hmk z
  have hdots : ∀ x y, componentEntries f x y ≠ 0 → ∀ p, dotValue x p = dotValue y p := by
    intro x y h p
    rw [coloured_eq_of_arcs (by_contra fun hne => component_ne_zero h
      (eq_zero_of_ne hall (stateDegree_of_componentEntries h) hne))
      fun q hq => (hslide q hq).eq_of_ne_zero hsum hsum h]
  refine toFun_eq_id hD hall hdots (ClassCyclic.isClassCyclic_resolution _ N)
    (ClassCyclic.hasConnectedClasses_resolution _ N) (isStepConnected hD) ⟨0, hN⟩ ?_ i
  rw [hroot hD ⟨0, hN⟩, TangleMaps.rootFactor, zpow_zero, one_mul,
    mul_inv_cancel₀ (rootGauge_ne_zero (isFillable_monochrome hD _))]

end FloerLinks.Sweep
