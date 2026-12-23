/-
Local maps and isotopies as carried steps.
-/
import Canon.Lemmas.FloerLinks.Sweep.LocalStep
import Canon.Lemmas.FloerLinks.Sweep.MarkedStep
import Canon.Lemmas.FloerLinks.Sweep.TracePigments

/-!
# The steps away from the marked crossings

A map made of pieces in a disc is carried when the marked crossings and the tracked pieces are
outside.  The map of an isotopy of the plane is carried when the marks go along with the
renumbering and the segments of the tracked pieces along with the isotopy.

* `FloerLinks.Sweep.isCarried_of_isLocalMapWith`: maps made of pieces in a disc.
* `FloerLinks.Sweep.IsMovedPair`: a piece and where the isotopy takes it.
* `FloerLinks.Sweep.isCarried_of_isTracingMap`: maps of isotopies.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {k : ℕ} {α P : Type*}
  {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings} {π : P → D.Piece}
  {π' : P → D'.Piece}

/-- **A map made of pieces is carried**, the marks and the tracked pieces being outside. -/
theorem isCarried_of_isLocalMapWith {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} (hA : AgreeOutside D D' U k) (hf : IsLocalMapWith U k tf f)
    (hm : ∀ a, (m a : ℕ) = m' a ∧ (m a : ℕ) < k) (hπ : ∀ p, IsOuterPair D D' U (π p) (π' p)) :
    IsCarried f m m' π π' :=
  ⟨f, .refl f, isMarkedMap_of_isLocalMapWith hA hf hm,
    fun p => slidesTo_of_isLocalMapWith hA hf (hπ p)⟩

/-- The isotopy takes the segment of the piece `p` into that of `p'`, both of thickness one. -/
def IsMovedPair (ψ : PlaneIsotopy) (p : D.Piece) (p' : D'.Piece) : Prop :=
  IsThinPiece D p ∧ IsThinPiece D' p' ∧
    ψ.toFun 1 '' segment ℝ (D.pieceTail p) (D.pieceHead p) ⊆
      segment ℝ (D'.pieceTail p') (D'.pieceHead p')

/-- **The map of an isotopy is carried.** -/
theorem isCarried_of_isTracingMap {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}
    (hf : IsTracingMap ψ σ f) (hm : ∀ a, m' a = σ (m a))
    (hπ : ∀ p, IsMovedPair ψ (π p) (π' p)) : IsCarried f m m' π π' := by
  classical
  obtain ⟨-, -, hcar, hc⟩ := hf
  refine ⟨f, .refl f, isMarkedMap_componentEntries f fun a r r' hlt => ?_, fun p =>
    slidesTo_of_agree fun x y hne => ?_⟩
  · refine (hc r r').1 ⟨m a, fun e => ?_⟩
    have hp : D'.IsPositive (m' a) ↔ D.IsPositive (m a) := hm a ▸ hcar.2.1 (m a)
    rw [crossingDegree, crossingDegree, DrawnDiagram.crossingSign, DrawnDiagram.crossingSign,
      hm a, ← e] at hlt
    rw [hm a] at hp
    by_cases hpos : D.IsPositive (m a)
    · rw [if_pos hpos, if_pos (hp.2 hpos)] at hlt
      exact lt_irrefl _ hlt
    · rw [if_neg hpos, if_neg fun h => hpos (hp.1 h)] at hlt
      exact lt_irrefl _ hlt
  · by_cases hs : ∀ c, (x.1 c : ℕ) = y.1 (σ c)
    swap
    · exact absurd ((hc x.1 y.1).1 (not_forall.1 hs)) (component_ne_zero hne)
    obtain ⟨W, hW, hcomp⟩ := (hc x.1 y.1).2 hs
    rw [componentEntries, hcomp, mapEntries_zsmul, mapEntries_foamMap] at hne
    obtain ⟨Y, hY, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show colourMatrix N W x.2.1 y.2.1 ≠ 0 from fun h0 =>
        hne ((congrArg (renumberSign σ x.1 • ·) h0).trans (zsmul_zero _)))
    obtain ⟨-, hb, htop⟩ := Finset.mem_filter.1 hY
    obtain ⟨hp, hp', hmap⟩ := hπ p
    obtain ⟨e, he⟩ := D.exists_pieceAt (r := x.1) (x := π p) (by rw [hp x.1]; omega)
    obtain ⟨e₁, he₁⟩ := D'.exists_pieceAt (r := y.1) (x := π' p) (by rw [hp' y.1]; omega)
    show dotValue x (π p) = dotValue y (π' p)
    rw [dotValue, dotValue, show pigments x (π p) = pigments y (π' p) from ?_]
    rw [← he, ← he₁] at hmap ⊢
    refine (D.pieceColour_pieceAt x.2.1 e).trans
      (Eq.trans ?_ (D'.pieceColour_pieceAt y.2.1 e₁).symm)
    rw [← hb, ← htop]
    exact bottomPigments_eq_topPigments_of_trace hW (e := e) (e₁ := e₁) hmap Y

end FloerLinks.Sweep
