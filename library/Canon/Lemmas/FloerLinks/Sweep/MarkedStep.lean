/-
Steps of a movie that carry marked crossings and tracked dots.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Sweep.DiagramSlides
import Canon.Lemmas.FloerLinks.Window.OutsideLinear

/-!
# Carried steps

Along a movie some crossings are marked and the dots of some pieces are tracked.  A chain map is
carried if a map homotopic to it lowers the degree of no marked crossing and carries each tracked
dot to the next.  Carried maps compose, and the tracked pieces may move along strands.

* `FloerLinks.Sweep.IsCarried`: carried maps.
* `FloerLinks.Sweep.IsCarried.compose`: they compose.
* `FloerLinks.Sweep.IsCarried.move`: the tracked pieces move.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {d d' : ℤ} {α P : Type*}
  {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings} {m'' : α → Fin D''.numCrossings}
  {π : P → D.Piece} {π' : P → D'.Piece} {π'' : P → D''.Piece}

/-- A map homotopic to this one lowers the degree of no marked crossing and carries the tracked
dots. -/
def IsCarried (f : GradedChainMap N D D' d) (m : α → Fin D.numCrossings)
    (m' : α → Fin D'.numCrossings) (π : P → D.Piece) (π' : P → D'.Piece) : Prop :=
  ∃ g : GradedChainMap N D D' d, FoamKom.IsHomotopic f g ∧
    IsMarkedMap (markedDiagram N D m) (markedDiagram N D' m') (componentEntries g) ∧
    ∀ p, SlidesTo (markedDiagram N D m) (markedDiagram N D' m') (componentEntries g)
      (fun x => dotValue x (π p)) fun y => dotValue y (π' p)

open Classical in
/-- The matrix of the identity is one. -/
theorem componentEntries_identity : componentEntries (FoamKom.identity N D) = 1 := by
  ext x y
  rw [componentEntries, Window.component_identity]
  by_cases h : x.1 = y.1
  · obtain ⟨r, γ⟩ := x
    obtain ⟨r', γ'⟩ := y
    obtain rfl : r = r' := h
    rw [dif_pos rfl]
    show mapEntries (LinearMap.id : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] _) γ γ' = _
    rw [mapEntries_id, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [dif_neg h, mapEntries_zero, Matrix.zero_apply,
      Matrix.one_apply_ne fun e => h (congrArg Sigma.fst e)]

/-- The matrix of a composite is the product. -/
theorem componentEntries_compose (f : GradedChainMap N D D' d) (g : GradedChainMap N D' D'' d') :
    componentEntries (FoamKom.compose f g) = componentEntries f * componentEntries g :=
  componentEntries_of_comp f g _ fun _ => rfl

/-- The identity is a marked map. -/
theorem isMarkedMap_one :
    IsMarkedMap (markedDiagram N D m) (markedDiagram N D m) (1 : Matrix _ _ (RatFunInt N)) where
  comm := by rw [Matrix.one_mul, Matrix.mul_one]
  degree x y h := by
    obtain rfl : x = y := by_contra fun hne => h (Matrix.one_apply_ne hne)
    rfl
  mark x y h a := by
    obtain rfl : x = y := by_contra fun hne => h (Matrix.one_apply_ne hne)
    exact le_rfl

/-- The identity carries every dot to itself. -/
theorem isCarried_identity : IsCarried (FoamKom.identity N D) m m π π := by
  refine ⟨FoamKom.identity N D, .refl _, ?_, fun p => slidesTo_of_agree fun x y h => ?_⟩ <;>
    rw [componentEntries_identity] at *
  · exact isMarkedMap_one
  · obtain rfl : x = y := by_contra fun hne => h (Matrix.one_apply_ne hne)
    rfl

/-- **Carried maps compose.** -/
theorem IsCarried.compose {f : GradedChainMap N D D' d} {f' : GradedChainMap N D' D'' d'}
    (h : IsCarried f m m' π π') (h' : IsCarried f' m' m'' π' π'') :
    IsCarried (FoamKom.compose f f') m m'' π π'' := by
  obtain ⟨g, hg, hmark, hslide⟩ := h
  obtain ⟨g', hg', hmark', hslide'⟩ := h'
  refine ⟨FoamKom.compose g g', (hg.compose_right f').trans (hg'.compose_left g), ?_, fun p => ?_⟩
  · rw [componentEntries_compose]
    exact hmark.mul hmark'
  · rw [componentEntries_compose]
    exact (hslide p).trans hmark hmark' (hslide' p)

/-- A map homotopic to a carried one is carried. -/
theorem IsCarried.of_isHomotopic {f g : GradedChainMap N D D' d}
    (hfg : FoamKom.IsHomotopic f g) (h : IsCarried g m m' π π') : IsCarried f m m' π π' := by
  obtain ⟨e, he, hmark, hslide⟩ := h
  exact ⟨e, hfg.trans he, hmark, hslide⟩

/-- **The tracked pieces move** to pieces to which their dots slide. -/
theorem IsCarried.move {f : GradedChainMap N D D' d} (h : IsCarried f m m' π π')
    {ρ : P → D.Piece} {ρ' : P → D'.Piece}
    (hρ : ∀ p, SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1
      (fun x => dotValue x (ρ p)) fun x => dotValue x (π p))
    (hρ' : ∀ p, SlidesTo (markedDiagram N D' m') (markedDiagram N D' m') 1
      (fun x => dotValue x (π' p)) fun x => dotValue x (ρ' p)) :
    IsCarried f m m' ρ ρ' := by
  obtain ⟨g, hg, hmark, hslide⟩ := h
  refine ⟨g, hg, hmark, fun p => ?_⟩
  have e := (((hρ p).trans isMarkedMap_one hmark (hslide p)).trans
    (isMarkedMap_one.mul hmark) isMarkedMap_one (hρ' p))
  rwa [Matrix.one_mul, Matrix.mul_one] at e

end FloerLinks.Sweep
