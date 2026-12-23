import Canon.Lemmas.Links3.Proofs.Khovanov.BandSaddle.SmoothedCrossing
import Canon.Lemmas.Links3.Proofs.Khovanov.MorseIsotopy
import Canon.Lemmas.Links3.Proofs.Khovanov.OfficialMove
import Canon.Lemmas.Links3.Proofs.Khovanov.StepMap

/-!
# Every official step of a movie is one of the proofs

Up to isotopies of the two diagrams and a sign, an official chain map of a step of a movie induces
the same map of homology as the chain map of a step in the sense of the proofs.

## Main result

* `Published3.Links.StepMap.exists_isStepMap`: the official chain maps of steps.
-/

noncomputable section

namespace Published3.Links

open Canon.LinkHomology Diagram Diagram.PD KhovanovB
open Canon (LinkDiagram)
open Published3.Khovanov (CodeIsotopy KeepsDirections isotopyMap isotopyMap_symm)

universe u

/-- The directions of the strands, taken back along an isotopy. -/
def pullback {P P' : PD} (φ : CodeIsotopy P P') (o : P'.Orientation) : P.Orientation where
  out d := o.out (φ.isIsoVia.dartEquiv d)
  out_edge d := by rw [← φ.isIsoVia.edge_dartEquiv, o.out_edge]
  out_opp d := by rw [← φ.isIsoVia.opp_dartEquiv, o.out_opp]
  loopDir l := o.loopDir (φ.loop l)

namespace StepMap

variable {R : Type u} [CommRing R] {X Y : Σ D : PD, D.Orientation}

/-- Every oriented diagram is one of the proofs, up to an isotopy. -/
def model (X : Σ D : PD, D.Orientation) : DiagramModel X where
  diagram := StandardPositions.numbered X.1 X.2 (.refl _)
  isPlanar := StandardPositions.isPlanar_numbered X.1 X.2 (.refl _)
  isotopy := StandardPositions.slotIsotopy X.1 X.2 (.refl _)
  out_eq := StandardPositions.out_slotIsotopy X.1 X.2 (.refl _)

/-- The relabelling of a planar diagram by the identities does not change its chains. -/
theorem relabelChains_identityRelabelling {D : LinkDiagram} (hD : D.IsPlanar)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    relabelChains R (identityRelabelling D) v = v := by
  refine (Khovanov.chainsEquiv R D hD).injective ?_
  have h := LinearMap.congr_fun (relabelChains_agreement (identityRelabelling D) hD hD R)
    (Khovanov.chainsEquiv R D hD v)
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply] at h
  refine h.trans (funext fun S => ?_)
  refine (isotopyMap_apply_of_carries _ (S := S) ⟨fun _ => rfl, fun c i => ?_, fun _ => rfl⟩
    _).trans ((congrArg _ (congrArg Int.cast (MirrorPairing.reorderSign_refl S.state))).trans ?_)
  · exact congrArg (fun j => S.labelAt (.inl (c, j))) (add_zero i)
  · rw [Int.cast_one, mul_one]

/-- An isotopy back keeps the directions as well. -/
theorem keepsDirections_symm {φ : CodeIsotopy X.1 Y.1} (h : KeepsDirections φ) :
    KeepsDirections (X := Y) (Y := X) φ.symm := by
  refine ⟨fun c i => ?_, fun l => ?_⟩
  · refine (h.1 _ _).symm.trans (congrArg Y.2.out (Prod.ext (φ.crossing.apply_symm_apply c) ?_))
    exact neg_add_cancel_right i _
  · exact (h.2 _).symm.trans (congrArg Y.2.loopDir (φ.loop.apply_symm_apply l))

section Saddle

variable {Q : PD} {c : Q.Crossing} {o : (Q.resolve c false).Orientation}
  {o' : (Q.resolve c true).Orientation}

/-- A saddle at a crossing, if the lower strands run into the other crossings at the places `0`. -/
theorem exists_saddle_of_underInPos (ho : o'.out = o.out)
    (h₀ : ∀ k, (Q.resolve c false).underInPos o k = 0) :
    ∃ (A : DiagramModel ⟨_, o⟩) (B : DiagramModel ⟨_, o'⟩) (step : MovieStep A.diagram B.diagram)
      (φ : _), step.codeKind = .saddle ∧ step.IsStepMap R φ ∧
        ∀ v, saddleMap R Q c (A.chains R v) = B.chains R (φ v) := by
  obtain ⟨b, ρ₁, H⟩ := SmoothedCrossing.exists_isBand h₀ ho
  have hD := (Q.resolve c false).toLinkDiagram_isPlanar o
  have hD' := LinkDiagram.isPlanar_saddle hD b
  have hout : ∀ k i, o.out (k, i + 0) =
      ((Q.resolve c false).toLinkDiagram o).isOutgoing (k, i) := fun k i => by
    rw [add_zero]
    exact (congrArg o.out (SmoothedCrossing.slotDart_eq h₀ (k, i))).symm.trans
      ((Q.resolve c false).out_slotDart o (k, i))
  have hcross : ∀ k, ρ₁.crossing.symm k = k := fun k =>
    ρ₁.crossing.symm_apply_eq.2 (H.crossing_eq k).symm
  let A : DiagramModel ⟨_, o⟩ := ⟨_, hD, (SmoothedCrossing.reading h₀).isotopyBack hD, hout⟩
  let B : DiagramModel ⟨_, o'⟩ := ⟨_, hD', ρ₁.isotopyBack hD', fun k i =>
    (congrArg (fun k => o'.out (k, i + 0)) (hcross k)).trans ((congrFun ho _).trans (hout k i))⟩
  refine ⟨A, B, .saddle _ b, saddleChains R 0 0 b, rfl, rfl, fun v => ?_⟩
  have h := LinearMap.congr_fun (saddleChains_eq_comp (R := R) H hD hD')
    (Khovanov.chainsEquiv R _ hD v)
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply] at h
  refine Eq.trans ?_ (congrArg (isotopyMap R (ρ₁.isotopyBack hD')) h).symm
  have hs : ρ₁.isotopyBack hD' = (ρ₁.isotopy hD').symm := by
    have h0 : (fun _ => 0) = (ρ₁.isotopy hD').symm.turn := funext fun _ => neg_zero.symm
    unfold CodeReading.isotopyBack
    congr
  rw [hs]
  exact (isotopyMap_symm (ρ₁.isotopy hD') (saddleMap R Q c (A.chains R v))).symm

/-- A saddle at a crossing of a diagram that is isotopic to one in which the lower strands run into
the other crossings at the places `0`. -/
theorem exists_saddle_of_isotopy {P : PD} {d : P.Crossing} (φ : CodeIsotopy P Q)
    {o : (Q.resolve (φ.crossing d) false).Orientation}
    {o' : (Q.resolve (φ.crossing d) true).Orientation} (ho : o'.out = o.out)
    (hover : ∀ k, P.oddOver k = true)
    (hout : ∀ k, o.out (skipEquiv φ.crossing d k, 0 + φ.turn (skip d k)) = false) :
    ∃ (A : DiagramModel ⟨_, o⟩) (B : DiagramModel ⟨_, o'⟩) (step : MovieStep A.diagram B.diagram)
      (f : _), step.codeKind = .saddle ∧ step.IsStepMap R f ∧
        ∀ v, saddleMap R Q (φ.crossing d) (A.chains R v) = B.chains R (f v) := by
  obtain ⟨ψ, hψ, hmap⟩ := Published3.Khovanov.exists_saddleMap_isotopyMap (R := R) φ d
  have hdart : ∀ b k i, (ψ b).isIsoVia.dartEquiv (k, i) =
      (skipEquiv φ.crossing d k, i + φ.turn (skip d k)) := fun b k i =>
    Prod.ext (Equiv.congr_fun (hψ b).1 k) (congrArg (i + ·) (congrFun (hψ b).2 k))
  have ho₁ : (pullback (ψ true) o').out = (pullback (ψ false) o).out := funext fun x =>
    (congrArg o'.out (hdart true x.1 x.2)).trans ((congrFun ho _).trans
      (congrArg o.out (hdart false x.1 x.2)).symm)
  have h₀ : ∀ k, (P.resolve d false).underInPos (pullback (ψ false) o) k = 0 := fun k => by
    have h1 : (P.resolve d false).oddOver k = true := hover (skip d k)
    have h2 : (pullback (ψ false) o).out (k, 0) = false :=
      (congrArg o.out (hdart false k 0)).trans (hout k)
    rw [underInPos, h1, h2]
    rfl
  obtain ⟨A, B, step, f, hk, hf, hAB⟩ := exists_saddle_of_underInPos (R := R) ho₁ h₀
  have hA : KeepsDirections (X := ⟨_, pullback (ψ false) o⟩) (Y := ⟨_, o⟩) (ψ false) :=
    ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hB : KeepsDirections (X := ⟨_, pullback (ψ true) o'⟩) (Y := ⟨_, o'⟩) (ψ true) :=
    ⟨fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨A.trans (ψ false) hA, B.trans (ψ true) hB, step, f, hk, hf, fun v => ?_⟩
  rw [A.chains_trans _ hA, B.chains_trans _ hB, hmap, hAB]

/-- **A saddle** at a crossing. -/
theorem exists_saddle (ho : o'.out = o.out) :
    ∃ (A : DiagramModel ⟨_, o⟩) (B : DiagramModel ⟨_, o'⟩) (step : MovieStep A.diagram B.diagram)
      (f : _), step.codeKind = .saddle ∧ step.IsStepMap R f ∧
        ∀ v, saddleMap R Q c (A.chains R v) = B.chains R (f v) := by
  let t : Q.Crossing → ZMod 4 := fun k =>
    if h : k = c then Q.slotShift c else (Q.resolve c false).underInPos o (unskip c k h)
  have hskip : ∀ k, t (skip c k) = (Q.resolve c false).underInPos o k := fun k =>
    (dif_neg (skip_ne c k)).trans (congrArg _ (unskip_skip c k))
  have ht : ∀ k, Q.isOver (k, 1 + t k) = true := fun k => by
    by_cases h : k = c
    · subst h
      rw [show t k = Q.slotShift k from dif_pos rfl]
      exact Q.isOver_slotMap (k, 1)
    · rw [← skip_unskip c k h, hskip, add_comm]
      exact (Q.resolve c false).isOver_slotDart o (_, 1)
  let P := ofUnoriented (Q.slotCode t)
    ((Q.isIso_slotCode ht).isPlanar_iff.1 Q.isPlanar_toUnoriented)
  let φ : CodeIsotopy P Q := {
    crossing := Equiv.refl _
    turn := t
    loop := Equiv.refl _
    edge_eq := fun k i => by
      have h : ∀ x : Fin Q.numCrossings × ZMod 4, (x.1, x.2 + t x.1) = Q.slotAt t x := fun x =>
        Prod.ext rfl (add_comm _ _)
      exact (congrArg Q.edge (h (k, i))).trans ((Q.slotAt_edge t (k, i)).symm.trans (h _).symm)
    isOver_eq := fun k i => by
      have key : ∀ (o : Bool) (t i : ZMod 4), (decide (1 + t = 1 ∨ 1 + t = 3) == o) = true →
          (decide (i + t = 1 ∨ i + t = 3) == o) = (decide (i = 1 ∨ i = 3) == true) := by decide
      exact (Q.isOver_eq k _).trans (key _ _ i ((Q.isOver_eq k _).symm.trans (ht k))) }
  refine exists_saddle_of_isotopy (R := R) (P := P) (d := c) φ ho (fun _ => rfl) fun k => ?_
  have hc : skipEquiv (Equiv.refl _) c k = k := skip_injective c (skip_skipEquiv _ c k)
  refine (congrArg o.out (Prod.ext hc ?_)).trans ((Q.resolve c false).out_slotDart o (k, 0))
  exact (congrArg (0 + ·) (hskip k)).trans (add_comm _ _)

end Saddle

/-- **Every official step map** is the map of a step of the proofs, up to isotopies of the two
diagrams and a sign, on the classes of homology. -/
theorem exists_isStepMap {k : Knot.MoveKind}
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : Published3.Khovanov.IsStepMap R k X Y f) :
    ∃ (A : DiagramModel X) (B : DiagramModel Y) (step : MovieStep A.diagram B.diagram) (φ : _),
      step.codeKind = k ∧ step.IsStepMap R φ ∧ SameClasses A B φ f := by
  induction h with
  | @isotopy X Y φ hφ =>
    refine ⟨model X, (model X).trans φ hφ, .relabel (identityRelabelling _), _, rfl, rfl, 1,
      fun v _ => ⟨0, ?_⟩⟩
    rw [DiagramModel.chains_trans, relabelChains_identityRelabelling (model X).isPlanar, one_smul,
      map_zero, add_zero]
  | move h =>
    obtain ⟨A, B, m, φ, hφ, hf⟩ := exists_isMoveMap h
    exact ⟨A, B, .move m, φ, rfl, hφ, hf⟩
  | inverseMove h =>
    obtain ⟨A, B, m, φ, hφ, hf⟩ := exists_isInverseMoveMap h
    exact ⟨B, A, .unmove m, φ, rfl, hφ, hf⟩
  | birth D o o' ho hl =>
    let A := model ⟨D, o⟩
    let B : DiagramModel ⟨D.addLoop, o'⟩ := ⟨A.diagram.addCircle, A.isPlanar, A.isotopy.addLoop,
      fun c i => (congrFun ho _).trans (A.out_eq c i)⟩
    refine ⟨A, B, .birth A.diagram, _, rfl, rfl, 1, fun v _ => ⟨0, ?_⟩⟩
    rw [one_smul, map_zero, add_zero]
    exact (Published3.Khovanov.birthMap_isotopyMap A.isotopy _).trans
      (congrArg _ (birthChains_agreement A.diagram A.isPlanar R v).symm)
  | death D o o' ho hl =>
    let B := model ⟨D, o⟩
    let A : DiagramModel ⟨D.addLoop, o'⟩ := ⟨B.diagram.addCircle, B.isPlanar, B.isotopy.addLoop,
      fun c i => (congrFun ho _).trans (B.out_eq c i)⟩
    refine ⟨A, B, .death B.diagram, _, rfl, rfl, 1, fun v _ => ⟨0, ?_⟩⟩
    rw [one_smul, map_zero, add_zero]
    exact (Published3.Khovanov.deathMap_isotopyMap B.isotopy _).trans
      (congrArg _ (Khovanov.deathChains_agreement B.diagram B.isPlanar R v).symm)
  | saddle D c o o' ho hl =>
    obtain ⟨A, B, step, f, hk, hf, h⟩ := exists_saddle (R := R) (funext fun d => ho d.1 d.2)
    exact ⟨A, B, step, f, hk, hf, 1, fun v _ => ⟨0, by rw [h, one_smul, map_zero, add_zero]⟩⟩
  | conj φ ψ hφ hψ h ih =>
    obtain ⟨A, B, step, f, hk, hf, ε, hε⟩ := ih
    refine ⟨A.trans φ.symm (keepsDirections_symm hφ), B.trans ψ hψ, step, f, hk, hf, ε,
      fun v hv => ?_⟩
    obtain ⟨y, hy⟩ := hε v hv
    refine ⟨isotopyMap R ψ y, ?_⟩
    have h : isotopyMap R φ (isotopyMap R φ.symm (A.chains R v)) = A.chains R v :=
      (Published3.Khovanov.bijective_isotopyMap φ.symm).1 (isotopyMap_symm φ _)
    rw [DiagramModel.chains_trans, DiagramModel.chains_trans, LinearMap.comp_apply,
      LinearMap.comp_apply, h, hy, map_add, Published3.Khovanov.differential_isotopyMap,
      Units.smul_def, map_zsmul, Units.smul_def]

end StepMap

end Published3.Links
