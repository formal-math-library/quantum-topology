/-
Cycle steps round cycles that turn alike.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSquare

/-!
# Cycle steps that turn alike

Steps between the same webs round cycles that turn alike differ in the centres of their membranes
only, so they have the same colour matrix: where a cycle starts does not matter.

* `GlFoam.IsCycleStep.colourMatrix_eq_of_turns`: the statement.
* `GlFoam.polygonTurns_comp_add`: cycles with another start turn alike.
-/

namespace GlFoam

open Triangulation

variable {n k : ℕ} [NeZero n] [NeZero k] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin k → ℝ × ℝ}
  {Q : Fin n → ℝ × ℝ} {left left' : Bool}

/-- A cycle from another start turns alike. -/
theorem polygonTurns_comp_add (P : Fin k → ℝ × ℝ) (a : Fin k) (p q : ℝ × ℝ) :
    polygonTurns (fun j => P (j + a)) p q = polygonTurns P p q := by
  simp only [polygonTurns, add_right_comm _ 1 a]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- **Steps round cycles that turn alike have one colour matrix**, if circles along them have
exits. -/
theorem IsCycleStep.colourMatrix_eq_of_turns (h : IsCycleStep Γ Γ' m P left)
    (h' : IsCycleStep Γ Γ' m Q left') (hturn : ∀ p q, polygonTurns Q p q = polygonTurns P p q)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (ex : HasExits Γ Γ' Q) :
    SlabFoam.colourMatrix N (h.slab D) = SlabFoam.colourMatrix N (h'.slab D) := by
  classical
  set W := h.slab D
  set V := h'.slab D
  have hside := exists_side_iff_of_polygonTurns_eq h'.injective h'.three_le h.injective h.three_le
    hturn
  have hsides : polygonSides Q = polygonSides P := by
    ext e
    induction e using Sym2.ind with
    | h p q => simpa [polygonSides] using hside p q
  have hstep : ∀ {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
      {S : Finset (Fin N)}, IsPigmentStep γ γ' S Q ↔ IsPigmentStep γ γ' S P := by
    intro γ γ' S
    simp only [IsPigmentStep, hturn]
  let Rel : Colouring N W.toFoam → Colouring N V.toFoam → Prop := fun y c =>
    V.bottomPigments c = W.bottomPigments y ∧ V.topPigments c = W.topPigments y ∧
      c.1 h'.membraneFacet = y.1 h.membraneFacet
  have forth : ∀ y, ∃ c, Rel y c := fun y => by
    obtain ⟨c, hb, ht, hS⟩ := h'.exists_colouring D (W.isColouring_bottomPigments y)
      (W.isColouring_topPigments y) (h.card_membrane y) (hstep.2 (h.isPigmentStep D y))
    exact ⟨c, hb, ht, hS⟩
  have back : ∀ c, ∃ y, Rel y c := fun c => by
    obtain ⟨y, hb, ht, hS⟩ := h.exists_colouring D (V.isColouring_bottomPigments c)
      (V.isColouring_topPigments c) (h'.card_membrane c) (hstep.1 (h'.isPigmentStep D c))
    exact ⟨y, hb.symm, ht.symm, hS.symm⟩
  choose f hf using forth
  choose g hg using back
  have hgf : ∀ y, g (f y) = y := fun y =>
    h.colouring_ext D ((hg _).1.symm.trans (hf y).1) ((hg _).2.1.symm.trans (hf y).2.1)
  have hfg : ∀ c, f (g c) = c := fun c =>
    h'.colouring_ext D ((hf _).1.trans (hg c).1.symm) ((hf _).2.1.trans (hg c).2.1.symm)
  have euler : ∀ y (Sel : Finset (Fin N) → Prop),
      eulerChar V.vertex (Finset.univ.filter fun t => Sel ((f y).pigments t)) =
        eulerChar W.vertex (Finset.univ.filter fun t => Sel (y.pigments t)) := by
    intro y Sel
    obtain ⟨e₀, e₁, e₂⟩ := hf y
    refine (h'.eulerChar_selection D (f y) Sel).trans ?_
    refine Eq.trans ?_ (h.eulerChar_selection D y Sel).symm
    rw [e₀, e₁, e₂]
    unfold middleGraph PlaneWeb.selectedPairs
    rw [hsides]
  refine SlabFoam.colourMatrix_eq_of_arcs ⟨f, g, hgf, hfg⟩ (fun y => (hf y).1)
    (fun y => (hf y).2.1) (fun y => ?_) (fun y i => ?_) (fun y i j => ?_) id id (fun _ _ => rfl)
    (fun _ _ => rfl) fun y i j => ?_
  · refine (h'.numerator_slab D (f y)).trans ?_
    refine Eq.trans ?_ (h.numerator_slab D y).symm
    exact rename_orderEmbOfFin_congr (hf y).2.2 _ _ _
  · convert euler y (fun s => i ∈ s)
    all_goals (unfold Colouring.monochrome; congr!)
  · convert euler y (fun s => ¬ (i ∈ s ↔ j ∈ s))
    all_goals (unfold Colouring.bichrome; congr!)
  · set γ := W.bottomPigments y
    set γ' := W.topPigments y
    set S := y.1 h.membraneFacet
    have hy : IsPigmentStep γ γ' S Q := hstep.2 (h.isPigmentStep D y)
    have hB : (fun p q => Parted (rimColours P γ γ' S p q) i j) =
        fun p q => Parted (rimColours Q γ γ' S p q) i j := by
      funext p q
      simp only [rimColours, hside p q]
    have hc : ∀ t, (f y).pigments t = polygonPigments γ γ' S n t := fun t => by
      have e := congrFun (h'.pigments_eq D (f y)) t
      rwa [(hf y).1, (hf y).2.1, (hf y).2.2] at e
    refine ⟨_, _, hB ▸ SlabFoam.hasArcs_cycleStep (W := W) (Equiv.refl _) (fun _ => rfl)
        h.flowStep.isFanTriangulation y (congrFun (h.pigments_eq D y)) i j,
      SlabFoam.hasArcs_cycleStep (W := V) (Equiv.refl _) (fun _ => rfl)
        h'.flowStep.isFanTriangulation (f y) hc i j, ?_⟩
    exact isArcExchange_stepArc h'.injective h'.three_le (W.isColouring_bottomPigments y)
      (W.isColouring_topPigments y) hy ex i j

end GlFoam
