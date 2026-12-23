/-
A cycle that a surface of the highest degree under a positive diagram tells apart by its dots.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalSteps
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordChains

/-!
# A cycle of a positive diagram and the surfaces under it

In the state without `1`-smoothings of a positive diagram take the sum over the circles, with the
sign of their colour, of the labelling by `1` on this circle and `x` on the others.  The two strands
at a crossing have different colours, so this is a cycle.  A surface with the Euler characteristic
of Seifert's algorithm has the highest degree, so its formal value there is a multiple of discs,
which see only the labelling by `x` alone.  So the value kills the cycle, but no dot on it.

## Main definitions

* `FurtherProofs.ExoticSurfaces.circleSum`: the cycle.

## Main results

* `FurtherProofs.ExoticSurfaces.khovanovDifferential_circleSum`;
* `FurtherProofs.ExoticSurfaces.exists_cycle_of_isPositive`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold
open Canon Canon.LinkHomology Canon.VirtualTangleDiagram Knot
open Canon.BarNatan (toKobUpToSign colourPairing Smoothing Cobordism cobordismCoeff)
open Canon.LinkCobordism (drawnBracket colouringCycles)
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing closedCircleEquiv closedCircleOf_eq_iff)

namespace FurtherProofs.ExoticSurfaces

/-- Discs under circles take the value one where all labels are `x`, and zero elsewhere. -/
theorem cobordismCoeff_of_isDiscs {S T : Smoothing 0} [IsEmpty T.Circle] {f : Cobordism S T}
    (hf : f.IsDiscs) (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    cobordismCoeff ℤ f x y = if ∀ C, x C = .x then 1 else 0 := by
  have hval : ∀ p ∈ f.components, ∃ C, p.boundary = {.inl C} ∧
      Canon.BarNatan.componentValue ℤ (Canon.BarNatan.labelWeight x y) p =
        if x C = .x then 1 else 0 := fun p hp => by
    obtain ⟨hd, hdots⟩ := hf p hp
    obtain ⟨hb, hdeg⟩ := Canon.BarNatan.isDisc_zero_iff.1 hd
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hb
    have hg : p.genus = 0 := by
      rw [Canon.BarNatan.ComponentData.genus, hb, hdeg]; rfl
    rcases a with C | C | i
    · refine ⟨C, ha, ?_⟩
      simp [Canon.BarNatan.componentValue, hdots, hg, ha, Canon.BarNatan.labelWeight]
    · exact isEmptyElim C
    · exact i.elim0
  rw [cobordismCoeff, Canon.BarNatan.stateValue]
  split_ifs with h
  · refine Multiset.prod_eq_one fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨C, -, hC⟩ := hval p hp
    rw [hC, if_pos (h C)]
  · push Not at h
    obtain ⟨C, hC⟩ := h
    obtain ⟨p, hp, hCp⟩ := Multiset.countP_pos.1
      (by rw [f.countP_eq_one (.inl C)]; exact Nat.one_pos)
    obtain ⟨C', hb, hC'⟩ := hval p hp
    obtain rfl : C = C' := by simpa [hb] using hCp
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨p, hp, by rw [hC', if_neg hC]⟩)

variable {D : LinkDiagram} {k : PointColouring D}

/-- The sign of a colour. -/
def colourSign (b : Bool) : ℤ := if b then -1 else 1

variable (k) in
/-- The sign of the colour of a circle of the state without `1`-smoothings. -/
def circleSign (C : D.Circle ∅) : ℤ :=
  colourSign (k (Function.surjInv (D.toUnorientedDiagram.circleOf_surjective ∅) C))

/-- It is the sign of the colour at each point of the circle. -/
theorem circleSign_markedCircle (hD : (ofLinkDiagram D).IsPlanar) (hk : IsColoured D ∅ k)
    (p : MarkedPoint D.toUnorientedDiagram) :
    circleSign k (markedCircle p ∅) = colourSign (k p) :=
  congrArg colourSign (hk.eq_of_closedCircleOf_eq (hD := hD) ((closedCircleOf_eq_iff hD _ _).2
    (Function.surjInv_eq (D.toUnorientedDiagram.circleOf_surjective ∅) _)))

/-- The labelling of the state without `1`-smoothings by `1` on one circle and `x` on the
others. -/
abbrev oneOn (C : D.Circle ∅) : KhovanovGenerator D.toUnorientedDiagram :=
  ⟨∅, Function.update (fun _ => .x) C .one⟩

variable (D k) in
/-- The sum over the circles of the state without `1`-smoothings, each with its sign, of the
labelling by `1` on this circle and `x` on the others. -/
def circleSum : Chains ℤ D :=
  ∑ C, circleSign k C • Pi.single (oneOn C) 1

/-- The sum over the circles has no coefficient at other labellings. -/
theorem circleSum_apply_eq_zero {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : ∀ C, g ≠ oneOn C) : circleSum D k g = 0 := by
  rw [circleSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun C _ => ?_
  rw [Pi.smul_apply, Pi.single_eq_of_ne (hg C), smul_zero]

/-- A dot takes the sum over the circles to the labelling by `x` alone, with the sign of the colour
at the dot. -/
theorem pointDot_circleSum (hD : (ofLinkDiagram D).IsPlanar) (hk : IsColoured D ∅ k)
    (p : MarkedPoint D.toUnorientedDiagram) :
    pointDot ℤ D p (circleSum D k) =
      colourSign (k p) • Pi.single ⟨∅, fun _ => .x⟩ 1 := by
  classical
  rw [circleSum, map_sum, Finset.sum_eq_single (markedCircle p ∅)]
  · rw [map_smul, pointDot_single, if_pos (Function.update_self _ _ _),
      circleSign_markedCircle hD hk]
    congr 3
    exact (Function.update_idem ..).trans (Function.update_eq_self_iff.2 rfl)
  · intro C _ hC
    rw [map_smul, pointDot_single, if_neg, smul_zero]
    show ¬Function.update (fun _ => KhovanovLabel.x) C .one (markedCircle p ∅) = .one
    simp [Function.update_of_ne (Ne.symm hC)]
  · simp

/-- Where different circles meet at a crossing, the edge of the cube there sees a labelling by one
`1` only if the `1` is on one of them, and equally so for both. -/
theorem edgeCoeff_oneOn {a : Fin D.numCrossings}
    (hne : D.circleThrough ∅ (a, 0) ≠ D.circleThrough ∅ (a, 2))
    (g' : KhovanovGenerator D.toUnorientedDiagram) :
    KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a (oneOn (D.circleThrough ∅ (a, 2))) g' =
        KhovanovGenerator.edgeCoeff 0 0 a (oneOn (D.circleThrough ∅ (a, 0))) g' ∧
      ∀ C, C ≠ D.circleThrough ∅ (a, 0) → C ≠ D.circleThrough ∅ (a, 2) →
        KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a (oneOn C) g' = 0 := by
  have he : ∀ C, KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a (oneOn C) g' =
      if KhovanovGenerator.AgreeAwayFrom a (oneOn C) g' then
        frobeniusMul 0 0 (Function.update (fun _ => KhovanovLabel.x) C .one
          (D.circleThrough ∅ (a, 0))) (Function.update (fun _ => KhovanovLabel.x) C .one
            (D.circleThrough ∅ (a, 2))) (g'.label (D.circleThrough g'.state (a, 0))) else 0 :=
    fun C => by
      rw [KhovanovGenerator.edgeCoeff]
      exact if_congr Iff.rfl (if_pos hne) rfl
  have hx : ∀ {C C' : D.Circle ∅}, C' ≠ C → (oneOn C).label C' = .x := fun h =>
    Function.update_of_ne h KhovanovLabel.one fun _ => KhovanovLabel.x
  refine ⟨?_, fun C h h' => ?_⟩
  · rw [he, he, Function.update_self, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne hne.symm]
    refine if_congr (and_congr (forall_congr' fun x => forall₂_congr fun h h' => ?_)
      (forall_congr' fun i => ?_)) (if_congr eq_comm rfl rfl) rfl
    · exact ⟨fun e => (hx h).trans ((hx h').symm.trans e),
        fun e => (hx h').trans ((hx h).symm.trans e)⟩
    · exact ⟨fun e => (hx Sum.inr_ne_inl).trans ((hx Sum.inr_ne_inl).symm.trans e),
        fun e => (hx Sum.inr_ne_inl).trans ((hx Sum.inr_ne_inl).symm.trans e)⟩
  · rw [he, Function.update_of_ne h.symm, Function.update_of_ne h'.symm]
    cases g'.label (D.circleThrough g'.state (a, 0)) <;> exact ite_self _

/-- **The sum over the circles is a cycle**, as the colour changes at every crossing. -/
theorem khovanovDifferential_circleSum (hD : (ofLinkDiagram D).IsPlanar)
    (hk : IsCanonicalColour D ∅ k) : khovanovDifferential ℤ D (circleSum D k) = 0 := by
  classical
  funext g'
  have hsum : khovanovDifferential ℤ D (circleSum D k) g' =
      ∑ C, circleSign k C * KhovanovGenerator.differentialCoeff 0 0 (oneOn C) g' := by
    rw [circleSum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, khovanovDifferential, bracketDifferential,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  rw [hsum]
  simp only [KhovanovGenerator.differentialCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hw : circleSign k (D.circleThrough ∅ (a, 0)) + circleSign k (D.circleThrough ∅ (a, 2)) = 0 ∧
      circleSign k (D.circleThrough ∅ (a, 0)) ≠ circleSign k (D.circleThrough ∅ (a, 2)) := by
    rw [show circleSign k (D.circleThrough ∅ (a, 0)) = _ from
      circleSign_markedCircle hD hk.toIsColoured (.inl (a, 0)),
      show circleSign k (D.circleThrough ∅ (a, 2)) = _ from
      circleSign_markedCircle hD hk.toIsColoured (.inl (a, 2))]
    have := hk.ne a
    revert this
    generalize k (.inl (a, 0)) = b, k (.inl (a, 2)) = b'
    revert b b'
    decide
  have hne : D.circleThrough ∅ (a, 0) ≠ D.circleThrough ∅ (a, 2) := fun h => hw.2 (congrArg _ h)
  obtain ⟨h₂, h₀⟩ := edgeCoeff_oneOn hne g'
  show ∑ C, circleSign k C * (if a ∉ (∅ : Finset (Fin D.numCrossings)) ∧
    g'.state = insert a ∅ then
      (-1) ^ ((∅ : Finset (Fin D.numCrossings)).filter fun b => a < b).card *
        KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a (oneOn C) g' else 0) = 0
  rw [Finset.sum_eq_add _ _ hne (fun C _ hC => by rw [h₀ C hC.1 hC.2, mul_zero, ite_self, mul_zero])
    (by simp) (by simp), h₂, ← add_mul, hw.1, zero_mul]

/-- **A formal map of the highest degree to the empty diagram** sees only the labelling by `x` of
the state without `1`-smoothings, if there are no negative crossings. -/
theorem exists_formalChains_eq {D' : LinkDiagram} [IsEmpty (Fin D'.numCrossings)]
    {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar}
    (hneg : D.numNegative = 0) (hfree : D'.numFreeCircles = 0)
    {φ : (ofLinkDiagram D).bracket ℤ hD ⟶
      (ofLinkDiagram D').bracket ℤ hD'}
    (hφ : Canon.BarNatan.IsHomogeneousMap (D.stateCircles ∅) φ) :
    ∃ c : ℤ, (c = 0 → φ.f 0 = 0) ∧ ∀ v g', formalChains ℤ φ v g' =
      c * v (⟨∅, fun _ => .x⟩ : KhovanovGenerator D.toUnorientedDiagram) := by
  classical
  have hE : IsEmpty (Fin (ofLinkDiagram D').numCrossings) := ‹_›
  let B₀ : (ofLinkDiagram D).Layer 0 := ⟨∅, by
    show ((∅ : Finset (Fin D.numCrossings)).card : ℤ) - D.numNegative = 0
    simp [hneg]⟩
  let B₁ := Canon.BarNatan.emptyLayer (ofLinkDiagram D')
  have hB₀ : ∀ B, B = B₀ := fun B => Subtype.ext (Finset.card_eq_zero.1 (by
    have : ((B.1.card : ℕ) : ℤ) - D.numNegative = 0 := B.2
    rw [hneg] at this
    omega))
  have hcirc := Canon.BarNatan.isEmpty_circle_of_isEmpty hD' hfree B₁.1
  obtain ⟨f, hf, hdeg⟩ := Cobordism.exists_isDiscs
    (stateSmoothing hD B₀.1)
    (stateSmoothing hD' B₁.1)
  have hdeg' : f.degree = D.stateCircles ∅ := by
    have hS : Fintype.card (stateSmoothing hD B₀.1).Circle =
        D.stateCircles ∅ := by
      refine (Fintype.card_congr
        (closedCircleEquiv hD ∅).symm).trans ?_
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      rfl
    rw [hdeg, Fintype.card_sum, Fintype.card_sum, hS, Fintype.card_eq_zero, Fintype.card_coe,
      Finset.eq_empty_of_isEmpty Finset.univ]
    simp [Smoothing.numArcs]
  obtain ⟨c, hc⟩ := Canon.BarNatan.UndottedCob.exists_smul_of_mem_homDegree hf
    (hdeg' ▸ hφ 0 B₀ B₁)
  refine ⟨c, fun h0 => ?_, fun v g' => ?_⟩
  · refine Mat_.hom_ext _ _ fun B B' => ?_
    obtain rfl := hB₀ B
    obtain rfl : B' = B₁ := Subtype.ext (Canon.BarNatan.layer_of_isEmpty _ B').1
    exact hc.trans (by rw [h0, zero_smul]; rfl)
  · have hsum : formalChains ℤ φ v g' =
        ∑ g, (familyCoeff (chainFamily φ) g g' : ℤ) * v g := rfl
    obtain ⟨B', y⟩ := g'
    obtain rfl : B' = ∅ := Finset.eq_empty_of_isEmpty B'
    have hcoeff : ∀ x : D.Circle ∅ → KhovanovLabel, familyCoeff (chainFamily φ)
        (⟨∅, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
        (⟨∅, y⟩ : KhovanovGenerator D'.toUnorientedDiagram) =
          c * if ∀ C, codeLabels hD ∅ x C = .x then 1 else 0 := fun x => by
      refine (familyCoeff_layer (chainFamily φ) B₀ B₁ x y).trans ?_
      rw [chainFamily_self, hc]
      refine (congrArg (_ * ·) ((entryValue_smul c _ x y).trans (congrArg (c * ·)
        ((entryValue_ofCobordism f hf.isUndotted x y).trans
          (cobordismCoeff_of_isDiscs hf _ _))))).trans ?_
      exact one_mul _
    have hterm : ∀ x : D.Circle ∅ → KhovanovLabel, (familyCoeff (chainFamily φ)
        (⟨∅, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
        (⟨∅, y⟩ : KhovanovGenerator D'.toUnorientedDiagram) : ℤ) * v ⟨∅, x⟩ =
          if x = fun _ => .x then c * v ⟨∅, fun _ => .x⟩ else 0 := fun x => by
      rw [hcoeff]
      split_ifs with h h' h'
      · rw [h', mul_one]
      · exact absurd ((codeLabels hD ∅).injective (funext h)) h'
      · exact absurd (fun _ => by rw [h']; rfl) h
      · rw [mul_zero, zero_mul]
    have hdeg₀ : KhovanovGenerator.homologicalDegree (D := D')
      (⟨∅, y⟩ : KhovanovGenerator D'.toUnorientedDiagram) = 0 := B₁.2
    rw [hsum, sum_generators_layer 0 _ fun g hg => by
      rw [familyCoeff_eq_zero (chainFamily φ) (chainFamily_of_ne φ fun e => hg (e.trans hdeg₀)),
        zero_mul], Fintype.sum_eq_single B₀ fun B hB => absurd (hB₀ B) hB]
    exact (Finset.sum_congr rfl fun x _ => hterm x).trans
      ((Finset.sum_ite_eq' Finset.univ _ _).trans (if_pos (Finset.mem_univ _)))

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-- A formal value is homotopic to a map whose degree is the Euler characteristic. -/
theorem exists_isHomogeneousMap (W : Knot.LinkCobordism F.link G.link)
    {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hφ : W.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ)) :
    ∃ φ₀, Nonempty (Homotopy φ φ₀) ∧ Canon.BarNatan.IsHomogeneousMap
      ((ofLinkDiagram F.drawnDiagram.diagram).signSum -
        (ofLinkDiagram G.drawnDiagram.diagram).signSum +
          AlgebraicTopology.eulerCharacteristic W.surface) φ₀ := by
  obtain ⟨T, J, -, hT, -, -⟩ := id hφ
  obtain ⟨φ₀, h₀, hd⟩ := Canon.LinkHomology.Movie.exists_isFormalMovieMap_isHomogeneousMap
    (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap ℤ hD hD') J
    F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram
  rw [Canon.LinkCobordism.degree_eq_eulerCharacteristic hT J,
    Knot.LinkCobordism.eulerCharacteristic_toSlab] at hd
  rcases Canon.BarNatan.homotopic_of_toKobUpToSign_map_eq
    (Canon.LinkCobordism.IsFormalValue.eq hφ ⟨T, J, φ₀, hT, h₀, rfl⟩) with h | h
  exacts [⟨φ₀, h, hd⟩, ⟨-φ₀, h, fun r B B' => neg_mem (hd r B B')⟩]

/-- **A cycle told apart by its dots.**  A cobordism from a positive diagram to the empty link with
the Euler characteristic of Seifert's algorithm has a formal value that kills a cycle in degree
zero, but none of the dots on it, if the value between the oriented resolutions is not zero. -/
theorem exists_cycle_of_isPositive (hX : ∀ c, X.1.sign X.2 c = 1) (hY : Y.1.numCrossings = 0)
    (hG : G.n = 0) (W : Knot.LinkCobordism F.link G.link)
    (hχ : AlgebraicTopology.eulerCharacteristic W.surface =
      X.1.numCircles (fun _ => false) - X.1.numCrossings)
    {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hφ : W.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ))
    (hne : colourPairing (colouringCycles isCanonicalColour_windingColour F.drawnDiagram)
      (colouringCycles isCanonicalColour_windingColour G.drawnDiagram) φ ≠ 0) :
    ∃ v ∈ heightChains ℤ F.drawnDiagram.diagram 0,
      khovanovDifferential ℤ F.drawnDiagram.diagram v = 0 ∧
        formalChains ℤ φ v = 0 ∧ ∀ p,
          formalChains ℤ φ (pointDot ℤ F.drawnDiagram.diagram p v) ≠ 0 := by
  set D : LinkDiagram := F.drawnDiagram.diagram
  set D' : LinkDiagram := G.drawnDiagram.diagram
  have hD : (ofLinkDiagram D).IsPlanar := F.toDrawing.isPlanar_ofLinkDiagram
  have hpos : ∀ c : Fin D.numCrossings, D.isPositive c = true := fun c => by
    by_contra hc
    exact absurd ((if_neg hc).symm.trans (hX c)) (by decide)
  have hempty : (Finset.univ.filter fun c : Fin D.numCrossings => D.isPositive c = false) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c _ => by rw [hpos c]; exact Bool.noConfusion
  have hneg : D.numNegative = 0 := Finset.card_eq_zero.2 hempty
  have hk : IsCanonicalColour D ∅ (windingColour F.drawnDiagram) :=
    (show (ofLinkDiagram D).orientedLayer.1 = ∅ from hempty) ▸
      isCanonicalColour_windingColour F.drawnDiagram
  have hE : IsEmpty (Fin D'.numCrossings) := by
    rw [show D'.numCrossings = 0 from hY]; infer_instance
  have hfree : D'.numFreeCircles = 0 := by
    by_contra h
    exact (Fin.cast hG (G.toDrawing.freeCircle ⟨0, Nat.pos_of_ne_zero h⟩).1).elim0
  obtain ⟨φ₀, ⟨h₀⟩, hd⟩ := exists_isHomogeneousMap W hφ
  have hdeg : (ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum +
      AlgebraicTopology.eulerCharacteristic W.surface = D.stateCircles ∅ := by
    have h₁ : (ofLinkDiagram D).signSum = X.1.numCrossings := by
      have hp : (ofLinkDiagram D).numPositive = X.1.numCrossings :=
        (congrArg Finset.card (Finset.filter_true_of_mem fun c _ => hpos c)).trans
          (Finset.card_fin _)
      have hn : (ofLinkDiagram D).numNegative = 0 := hneg
      rw [VirtualTangleDiagram.signSum, hp, hn, Nat.cast_zero, sub_zero]
    have h₂ : (ofLinkDiagram D').signSum = 0 := by
      have h : ∀ s : Finset (Fin (ofLinkDiagram D').numCrossings), s.card = 0 := fun s =>
        Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty (α := Fin D'.numCrossings) s)
      rw [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
        VirtualTangleDiagram.numNegative, h, h]
      rfl
    have h₃ : D.stateCircles ∅ = X.1.numCircles fun _ => false := by
      rw [show D.stateCircles ∅ = _ from X.1.stateCircles_toLinkDiagram X.2 ∅]
      congr 1
    rw [h₁, h₂, h₃, hχ]
    ring
  obtain ⟨c, hc, hval⟩ := exists_formalChains_eq hneg hfree (hdeg ▸ hd)
  have hc0 : c ≠ 0 := fun h => by
    refine hne ((Canon.BarNatan.colourPairing_eq_of_homotopy _ _ h₀).trans ?_)
    show Canon.BarNatan.undottedColour _ _ _ (φ₀.f 0 _ _) = 0
    rw [hc h]
    exact AddMonoidHom.map_zero _
  -- the two maps agree on cycles, as there are no boundaries in the empty diagram
  have hcycle : ∀ z, khovanovDifferential ℤ D z = 0 → ∀ g',
      formalChains ℤ φ z g' = c * z ⟨∅, fun _ => .x⟩ := fun z hz g' => by
    obtain ⟨l, hl⟩ := exists_formalChains_eq_add (R := ℤ) φ φ₀
      (isPlanar_diagram F.drawnDiagram) (isPlanar_diagram G.drawnDiagram) h₀
    have := LinearMap.congr_fun hl z
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show khovanovDifferential ℤ F.drawnDiagram.diagram z = 0 from hz,
      show khovanovDifferential ℤ G.drawnDiagram.diagram = 0 from
        khovanovDifferential_eq_zero D', map_zero,
      LinearMap.zero_apply, add_zero] at this
    rw [sub_eq_zero.1 this, hval]
  have hd' := khovanovDifferential_circleSum hD hk
  refine ⟨circleSum D (windingColour F.drawnDiagram), fun g hg =>
    circleSum_apply_eq_zero fun C hC => hg ?_, hd', funext fun g' => ?_, fun p hp => ?_⟩
  · rw [hC]
    show ((∅ : Finset (Fin D.numCrossings)).card : ℤ) - D.numNegative = 0
    simp [hneg]
  · rw [hcycle _ hd', circleSum_apply_eq_zero fun C hC => ?_, mul_zero]
    · rfl
    · have h := congrFun (eq_of_heq (KhovanovGenerator.mk.inj hC).2) C
      rw [Function.update_self] at h
      exact KhovanovLabel.noConfusion h
  · have hz : khovanovDifferential ℤ D
        (pointDot ℤ D p (circleSum D (windingColour F.drawnDiagram))) = 0 := by
      rw [← LinearMap.comp_apply, khovanovDifferential_comp_pointDot ℤ D
        (isPlanar_diagram F.drawnDiagram), LinearMap.comp_apply, hd', map_zero]
    have h := (hcycle _ hz ⟨∅, fun _ => .x⟩).symm.trans (congrFun hp _)
    rw [pointDot_circleSum hD hk.toIsColoured, Pi.smul_apply, Pi.single_eq_same] at h
    have hw : colourSign (windingColour F.drawnDiagram p) ≠ 0 := by
      cases windingColour F.drawnDiagram p <;> decide
    exact mul_ne_zero hc0 (mul_ne_zero hw one_ne_zero) h

end FurtherProofs.ExoticSurfaces

end
