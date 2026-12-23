/-
Placed third moves with maps that keep the crossing of the standing strands.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TriangleRedrawn
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveModel
import Canon.Lemmas.FloerLinks.RootValue.MovePowers
import Canon.Lemmas.FloerLinks.TangleMaps.Moved
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves

/-!
# Placed third moves that keep the crossing of the standing strands

The sides of a positive third move in any position are redrawn over the standard ones, dilated,
so that a map of the move does not lower the degree at the crossings over that of the standing
strands: the middle with the bottom strand if the top one moves, the top with the middle one if
the bottom one does.

## Main definitions and results

* `FloerLinks.StagedLoops.standingLayer`: that crossing among the crossings by layers.
* `FloerLinks.StagedLoops.exists_standingRedrawn`: the redrawn sides with their map.
-/

open GlFoam GlFoam.Witness FoamCat
open FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.MovePlacement

noncomputable section

namespace FloerLinks.StagedLoops

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- The crossing of the standing strands among those of the top with the middle, the top with the
bottom and the middle with the bottom strand, the top one moving exactly if `top`. -/
def standingLayer (top : Bool) : Fin 3 :=
  if top then 2 else 0

/-- The standing crossing of a standard side is the one of its layers. -/
theorem val_standingCrossing (top l : Bool) :
    (standingCrossing top l : ℕ) = layerCrossing l (standingLayer top) := by
  cases top <;> cases l <;> rfl

/-- The layered crossings of a standard side are the standard ones. -/
theorem eq_layerCrossing {l : Bool} {x y z : Fin (side l).numCrossings}
    (h : IsLayered (side l) disc 0 x y z) (i : Fin 3) :
    (![x, y, z] i : ℕ) = layerCrossing l i := by
  obtain ⟨-, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h
  have a₁ := arcOf_eq_of_sameArc h₁
  have a₂ := arcOf_eq_of_sameArc h₂
  have a₃ := arcOf_eq_of_sameArc h₃
  have key : ∀ (l : Bool) (x y z : Fin (places l).length), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      arcOf l (diagonal l x true) = arcOf l (diagonal l y true) ∧
      arcOf l (diagonal l x false) = arcOf l (diagonal l z true) ∧
      arcOf l (diagonal l y false) = arcOf l (diagonal l z false) →
      x = layerCrossing l 0 ∧ y = layerCrossing l 1 ∧ z = layerCrossing l 2 := by
    decide +kernel
  obtain ⟨rfl, rfl, rfl⟩ := key l x y z ⟨hxy, hxz, hyz, a₁, a₂, a₃⟩
  fin_cases i <;> rfl

/-- Corresponding crossings have one degree at corresponding states. -/
theorem crossingDegree_diagram (A : OrientedAffine) (c : Fin D.numCrossings) (r : D.State) :
    crossingDegree (A.diagram D) c (A.stateEquiv D r) = crossingDegree D c r := by
  classical
  show -((A.diagram D).crossingSign c * _) = -(D.crossingSign c * _)
  rw [DrawnDiagram.crossingSign, DrawnDiagram.crossingSign, A.val_stateEquiv,
    if_congr (A.isPositive_diagram D c) rfl rfl]

set_option maxHeartbeats 1000000 in
-- the carried component is compared through the isomorphisms of state spaces
/-- A moved map keeps the degree where the map does. -/
theorem isMonotone_chainMap (A : OrientedAffine) {f : GradedChainMap N D D' d}
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : IsMonotone (crossingDegree D c) (crossingDegree D' c') f.component) :
    IsMonotone (crossingDegree (A.diagram D) c) (crossingDegree (A.diagram D') c')
      (A.chainMap f).component := by
  intro r r' hlt
  obtain ⟨r, rfl⟩ := (A.stateEquiv D).surjective r
  obtain ⟨r', rfl⟩ := (A.stateEquiv D').surjective r'
  rw [crossingDegree_diagram, crossingDegree_diagram] at hlt
  refine A.component_ext fun x => ?_
  rw [A.component_chainMap, h r r' hlt]
  simp

/-- **Maps of the moved standard move** that keep the crossing of the standing strands, in both
directions, whatever lies outside. -/
theorem exists_movedStandingMoves (N : ℕ) (top : Bool) (A : OrientedAffine)
    {E E' : DrawnDiagram} {m : ℕ} (hag : AgreeOutside E E' (A.map '' disc) m)
    (hs : SameInside (A.diagram (side true)) E (A.map '' disc) 0 m)
    (hs' : SameInside (A.diagram (side false)) E' (A.map '' disc) 0 m) :
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0),
      (TangleMaps.IsTangleMap (A.map '' disc) m f ∧ TangleMaps.IsTangleMap (A.map '' disc) m g) ∧
      ((∃ p, TangleMaps.IsRootBalanced p f) ∧ ∃ p, TangleMaps.IsRootBalanced p g) ∧
      ∀ (k : Fin E.numCrossings) (k' : Fin E'.numCrossings),
        (k : ℕ) = m + layerCrossing true (standingLayer top) →
        (k' : ℕ) = m + layerCrossing false (standingLayer top) →
        IsMonotone (crossingDegree E k) (crossingDegree E' k') f.component ∧
          IsMonotone (crossingDegree E' k') (crossingDegree E k) g.component := by
  have shape := isMoveShape_of_sameInside hs (A.isMoveShape_diagram (isMoveShape_side true))
  have shape' := isMoveShape_of_sameInside hs' (A.isMoveShape_diagram (isMoveShape_side false))
  obtain ⟨F, rfl⟩ : ∃ F, A.diagram F = E := ⟨A.symm.diagram E, A.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', A.diagram F' = E' := ⟨A.symm.diagram E', A.diagram_diagram_symm E'⟩
  have hU : A.symm.map '' (A.map '' disc) = disc := by
    rw [Set.image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, Set.image_id']
  have h₁ := A.symm.agreeOutside_diagram hag
  have h₂ := A.symm.sameInside_diagram hs
  have h₃ := A.symm.sameInside_diagram hs'
  rw [hU] at h₁ h₂ h₃
  simp only [A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨f, g, hfg, ⟨t, hid, ht⟩, tf, tg, mf, mg⟩ := exists_standingMoves N top h₁ h₂ h₃
  have ht' := A.isLocalMapWith_chainMap ht
  obtain ⟨T, hT, h0⟩ := A.isIdentity_map hid
  obtain ⟨p, hp⟩ := RootValue.exists_isRootBalanced_of_thirdShape hag shape shape' ht'
    (isNormalized_of_isLocalMapWith ht' hT h0)
  refine ⟨A.chainMap f, A.chainMap g, ⟨tf.moved A, tg.moved A⟩,
    ⟨⟨p, hp⟩, -p, hp.inverse (A.isHomotopyInverse_chainMap hfg)⟩, fun k k' hk hk' => ?_⟩
  obtain rfl : k = splitSide h₂ (.inr (standingCrossing top true)) :=
    Fin.ext (hk.trans (by rw [val_splitSide_inr, val_standingCrossing]))
  obtain rfl : k' = splitSide h₃ (.inr (standingCrossing top false)) :=
    Fin.ext (hk'.trans (by rw [val_splitSide_inr, val_standingCrossing]))
  exact ⟨isMonotone_chainMap A mf, isMonotone_chainMap A mg⟩

variable {c : ℝ × ℝ} {R : ℝ} {m : ℕ}

open Set Knot in
open scoped Manifold in
/-- **A redrawn third move that keeps the crossing of the standing strands.**  The sides of a
positive third move are redrawn with a map of the move and one made of pieces in its disc, with a
power of the value of a sphere, that does not lower the degree at crossings over that crossing. -/
theorem exists_standingRedrawn (N : ℕ) (top : Bool) (hR : 0 < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 3 3) (hk' : IsMoveShape D' (roundDisc c R) m 3 3)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    {x y z : Fin D.numCrossings} {x' y' z' : Fin D'.numCrossings}
    (hl : IsLayered D (roundDisc c R) m x y z) (hl' : IsLayered D' (roundDisc c R) m x' y' z')
    (s₁ : StartsTogether D D' (roundDisc c R) (D.overEdge x) (D'.overEdge x'))
    (s₂ : StartsTogether D D' (roundDisc c R) (D.underEdge x) (D'.underEdge x'))
    (s₃ : StartsTogether D D' (roundDisc c R) (D.underEdge y) (D'.underEdge y'))
    (hpos : CyclicThird.IsPositiveSigns (crossingDet D x) (crossingDet D y) (crossingDet D z))
    (hrev : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y) ↔
      Precedes D' (roundDisc c R) (D'.overEdge y') (D'.overEdge x')) :
    ∃ (E E' : DrawnDiagram) (ρ : ℝ) (h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (h.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (h'.trans χ)) ∧
      Set.EqOn h h' (interior (roundDisc c ρ))ᶜ ∧ h '' roundDisc c ρ = roundDisc c R ∧
      ∃ (f₀ f : GradedChainMap N E E' 0) (k : Fin E.numCrossings) (k' : Fin E'.numCrossings),
        IsReidemeisterMap (roundDisc c ρ) f₀ ∧ TangleMaps.IsTangleMap (roundDisc c ρ) m f ∧
        (∃ p, TangleMaps.IsRootBalanced p f) ∧
        (∀ p, Placement.IsCrossPoint E k p →
          Placement.IsCrossPoint D (![x, y, z] (standingLayer top)) (h p)) ∧
        (∀ p, Placement.IsCrossPoint E' k' p →
          Placement.IsCrossPoint D' (![x', y', z'] (standingLayer top)) (h' p)) ∧
        IsMonotone (crossingDegree E k) (crossingDegree E' k') f.component := by
  have hr : 0 < R / 2 := half_pos hR
  have hr₀ : (0 : ℝ) < 13 := by norm_num
  set A := dilation ((4, 12) : ℝ × ℝ) c hr₀ hr with hA
  have himg : A.map '' disc = roundDisc c (R / 2) := image_dilation hr₀ hr
  obtain ⟨a, κ, κ', hkind, hS₁, hS₂, hjS, -, h₃⟩ := isStepShape_diagram A isStepShape_side
  obtain rfl : a = 3 := by
    have := (A.isMoveShape_diagram (isMoveShape_side true)).2.1
    exact hS₁.2.1.symm.trans this
  obtain ⟨rfl, rfl⟩ : κ = 3 ∧ κ' = 3 := by
    rcases hkind with h | h | h | h | h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
      first | exact ⟨h₂, h₃⟩ | exact absurd h₁ (by norm_num)
  obtain ⟨u, v, w, u', v', w', hlS, hlS', q₁, q₂, q₃, -, o₁, -, -⟩ := h₃ rfl
  have hu := eq_layerCrossing ((isLayered_diagram A _ _ _).1 hlS)
  have hu' := eq_layerCrossing ((isLayered_diagram A _ _ _).1 hlS')
  have hag₀ := A.agreeOutside_diagram agreeOutside_side
  have hty : HasTriangleType (A.diagram (side true)) (A.map '' disc) 0 true true true := by
    intro x y z hl
    rw [precedes_diagram, OrientedAffine.isPositive_diagram, OrientedAffine.isPositive_diagram,
      OrientedAffine.isPositive_diagram]
    exact hasTriangleType_side x y z ((isLayered_diagram _ _ _ _).1 hl)
  have hts := touchesRimAtEnds_diagram A (touchesRimAtEnds_side true)
  have hts' := touchesRimAtEnds_diagram A (touchesRimAtEnds_side false)
  rw [himg] at hag₀ hty hts hts' hS₁ hS₂ hjS hlS hlS' q₁ q₂ q₃ o₁
  obtain ⟨E, E', h, h', hag', hap₁, -, hd, hd', heq, himg', -, hside⟩ :=
    exists_redrawn_triangle hr (half_lt_self hR) hag hap hap' hclean ht ht' hk hk' hj hl hl'
      s₁ s₂ s₃ hpos hrev hag₀ (crossingsApart_diagram A (crossingsApart_side true))
      (crossingsApart_diagram A (crossingsApart_side false)) hts hts' hS₁ hS₂ hjS hty hlS hlS'
      q₁ q₂ q₃ o₁
  refine ⟨E, E', R / 2, h, h', hr, hap₁, hd, hd', heq, himg', ?_⟩
  obtain ⟨-, -, -, -, -, hEf, hE'f, -, -⟩ := id hag'
  have hlt : ∀ {S F : DrawnDiagram} {U : Set (ℝ × ℝ)}, SameInside S F U 0 m →
      ∀ {i : ℕ}, i < S.numCrossings → m + i < F.numCrossings := by
    intro S F U hs i hi
    have := hs.2.1
    omega
  rcases hside with ⟨hin, hin', hto⟩ | ⟨hin, hin', hto⟩
  · obtain ⟨f₀, h₀⟩ := (hasLocalMaps_side N).1.moved A _ _ _ (himg.symm ▸ hag') (himg.symm ▸ hin)
      (himg.symm ▸ hin')
    obtain ⟨f, _, ⟨tf, -⟩, ⟨bf, -⟩, hmono⟩ :=
      exists_movedStandingMoves N top A (himg.symm ▸ hag') (himg.symm ▸ hin) (himg.symm ▸ hin')
    rw [himg] at h₀ tf
    let k : Fin E.numCrossings :=
      ⟨_, hlt hin (![u, v, w] (standingLayer top)).isLt⟩
    let k' : Fin E'.numCrossings :=
      ⟨_, hlt hin' (![u', v', w'] (standingLayer top)).isLt⟩
    exact ⟨f₀, f, k, k', h₀, tf, bf, (hto _).1 k rfl, (hto _).2 k' rfl,
      (hmono k k' (congrArg (m + ·) (hu _)) (congrArg (m + ·) (hu' _))).1⟩
  · obtain ⟨g₀, h₀⟩ := (hasLocalMaps_side N).2.moved A _ _ _ (himg.symm ▸ hag') (himg.symm ▸ hin)
      (himg.symm ▸ hin')
    obtain ⟨_, g, ⟨-, tg⟩, ⟨-, bg⟩, hmono⟩ :=
      exists_movedStandingMoves N top A (himg.symm ▸ hag'.symm) (himg.symm ▸ hin')
        (himg.symm ▸ hin)
    rw [himg] at h₀ tg
    let k : Fin E.numCrossings :=
      ⟨_, hlt hin (![u', v', w'] (standingLayer top)).isLt⟩
    let k' : Fin E'.numCrossings :=
      ⟨_, hlt hin' (![u, v, w] (standingLayer top)).isLt⟩
    exact ⟨g₀, g, k, k', h₀, tg, bg, (hto _).1 k rfl, (hto _).2 k' rfl,
      (hmono k' k (congrArg (m + ·) (hu _)) (congrArg (m + ·) (hu' _))).2⟩

end FloerLinks.StagedLoops
