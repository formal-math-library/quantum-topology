import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Links3.Proofs.Khovanov.BigonDirections
import Canon.Lemmas.Links3.Proofs.Khovanov.ReversedCode
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps
import Canon.Published3.Khovanov.BigonMap

/-!
# The chain map of the second Reidemeister move

The proofs describe Khovanov's chain map of a second Reidemeister move by a relation between the
chains of the two diagrams, for a move with data `M` from `D` to `D'`.  The official map belongs to
a code in which the two new crossings come first and form a bigon, and starts at the code in which
the bigon is undone.  The move `M` gives such a bigon in the code of `D'` with the crossings in the
opposite order, the code without it has the generators of `D` as its enhanced states, and the
relation is the official map.

## Main definitions

* `Published3.Links.BigonMap.isBigon`: the bigon of the move in the official code.
* `Published3.Links.BigonMap.smallGenerators`: the generators of the smaller diagram.

## Main results

* `Published3.Links.BigonMap.corresponds_iff`: the relation is the official chain map.
* `Published3.Links.BigonMap.exists_orientation`: the directions which this uses exist.
-/

noncomputable section

namespace Published3.Links.BigonMap

open Canon.LinkHomology KhovanovB Diagram Diagram.PD ReversedCode

variable {D D' : Canon.LinkDiagram} (M : ReidemeisterTwoData D D') (hD' : D'.IsPlanar)

/-- The official code of the larger diagram, in which the two new crossings come first. -/
abbrev big : PD := code D'.toUnorientedDiagram hD'

/-- The corner of the bigon at the over strand. -/
def dartA : (big hD').Dart := dart D'.toUnorientedDiagram hD' (M.crossingA, M.s + 3)

/-- The corner of the bigon at the under strand. -/
def dartB : (big hD').Dart := dart D'.toUnorientedDiagram hD' (M.crossingB, M.t)

/-- The crossing of the over corner is the second one. -/
theorem val_dartA : ((dartA M hD').1 : ℕ) = 1 := by
  have h := M.numCrossings_eq
  show D'.numCrossings - (D.numCrossings + 0 + 1) = 1
  omega

/-- The crossing of the under corner is the first one. -/
theorem val_dartB : ((dartB M hD').1 : ℕ) = 0 := by
  have h := M.numCrossings_eq
  show D'.numCrossings - (D.numCrossings + 1 + 1) = 0
  omega

/-- The two corners are at different crossings. -/
theorem dartA_ne : (dartA M hD').1 ≠ (dartB M hD').1 := fun h => by
  have := congrArg Fin.val h
  rw [val_dartA, val_dartB] at this
  exact one_ne_zero this

/-- The crossing of the over corner when the other one is smoothed. -/
def crossingA' : ((big hD').resolve (dartB M hD').1 true).Crossing :=
  PD.unskip (dartB M hD').1 (dartA M hD').1 (dartA_ne M hD')

/-- The crossing of the over corner, among those other than the crossing of the under corner. -/
theorem skip_crossingA' : PD.skip (dartB M hD').1 (crossingA' M hD') = (dartA M hD').1 :=
  PD.skip_unskip _ _ _

/-- **The bigon** of the move, in the official code. -/
theorem isBigon : Published3.Khovanov.IsBigon (big hD') (dartA M hD') (dartB M hD')
    (crossingA' M hD') := by
  refine ⟨?_, ?_, ?_, ?_, val_dartB M hD', val_dartA M hD', ?_⟩
  · have hs : M.s + 3 + 1 = M.s := by generalize M.s = u; revert u; decide
    have h := edge_dart D'.toUnorientedDiagram hD' (M.crossingA, M.s + 3 + 1)
    rw [hs, M.edge_s] at h
    refine Eq.trans (congrArg (big hD').edge ?_) h
    exact Prod.ext rfl hs
  · have h := edge_dart D'.toUnorientedDiagram hD' (M.crossingB, M.t + 1)
    rwa [M.edge_t_add_one] at h
  · have key : ∀ u : Fin 4, (u : ℕ) % 2 = 0 → decide (((u + 3 : Fin 4) : ℕ) % 2 = 1) = true := by
      decide
    exact (isOver_dart D'.toUnorientedDiagram hD' _).trans (key M.s M.s_even)
  · have key : ∀ u : Fin 4, (u : ℕ) % 2 = 0 → decide ((u : ℕ) % 2 = 1) = false := by decide
    exact (isOver_dart D'.toUnorientedDiagram hD' _).trans (key M.t M.t_even)
  · rw [crossingA', PD.unskip_val, val_dartA, val_dartB]
    rfl

/-- The official code of the diagram with the bigon undone. -/
abbrev small : PD := ((big hD').resolve (dartB M hD').1 true).resolve (crossingA' M hD') false

/-- How the two crossings of the move are smoothed. -/
theorem resolution_generators (S : EnhancedState (big hD')) :
    M.resolution (generators _ hD' S) = (S.state (dartA M hD').1, S.state (dartB M hD').1) := by
  have key : ∀ c, decide (c ∈ (generators _ hD' S).state) = S.state (Fin.rev c) := fun c =>
    Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (mem_state_generators S c))
  exact Prod.ext (key _) (key _)

variable {M hD'}

/-- The smoothings of an enhanced state that comes from the diagram with the bigon undone. -/
theorem resolution_lift (S : EnhancedState (small M hD')) :
    M.resolution (generators _ hD' S.lift.lift) = (false, true) := by
  rw [resolution_generators, ← skip_crossingA']
  exact Prod.ext ((S.lift.lift_state_skip _).trans S.lift_state_self) S.lift.lift_state_self

/-- Every enhanced state with these smoothings comes from that diagram. -/
theorem exists_lift_eq (S : EnhancedState (big hD'))
    (hS : M.resolution (generators _ hD' S) = (false, true)) :
    ∃ S' : EnhancedState (small M hD'), S'.lift.lift = S := by
  rw [resolution_generators] at hS
  have hb : S.state (dartB M hD').1 = true := congrArg Prod.snd hS
  have ha : (S.restrict (dartB M hD').1 true).state (crossingA' M hD') = false := by
    refine Eq.trans (congrArg S.state (skip_crossingA' M hD')) (congrArg Prod.fst hS :)
  exact ⟨_, by rw [EnhancedState.lift_restrict _ ha, S.lift_restrict hb]⟩

variable (M hD') in
/-- The enhanced states of the diagram with the bigon undone are the generators of the smaller
diagram. -/
def smallGenerators : EnhancedState (small M hD') ≃ KhovanovGenerator D.toUnorientedDiagram :=
  Equiv.ofBijective
    (fun S => (M.exists_isIdentified_of_resolution _ (resolution_lift S)).choose) (by
    have hc := fun S : EnhancedState (small M hD') =>
      (M.exists_isIdentified_of_resolution _ (resolution_lift S)).choose_spec
    constructor
    · intro S T hST
      have hT : M.IsIdentified (M.exists_isIdentified_of_resolution _ (resolution_lift S)).choose
          (generators _ hD' T.lift.lift) :=
        (congrArg (M.IsIdentified · (generators _ hD' T.lift.lift)) hST).mpr (hc T)
      have h := (generators _ hD').injective ((hc S).eq hT)
      have h1 := congrArg (fun U => U.restrict (dartB M hD').1 true) h
      have h2 := congrArg (fun U => U.restrict (crossingA' M hD') false) h1
      simpa only [EnhancedState.restrict_lift] using h2
    · intro g
      obtain ⟨k, hk, -⟩ := M.exists_isIdentified (R := ℤ) g
      obtain ⟨S, rfl⟩ := (generators _ hD').surjective k
      obtain ⟨S', rfl⟩ := exists_lift_eq S hk.resolution_eq
      exact ⟨S', (hc S').eq_left hk⟩)

/-- The generator of the smaller diagram and that of the larger one are identified by the move. -/
theorem isIdentified (S : EnhancedState (small M hD')) :
    M.IsIdentified (smallGenerators M hD' S) (generators _ hD' S.lift.lift) :=
  (M.exists_isIdentified_of_resolution _ (resolution_lift S)).choose_spec

variable {R : Type*} [CommRing R]

/-- The chains of the smaller diagram lie in those of the larger one in the same way. -/
theorem transfer_generators (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (S : EnhancedState (big hD')) :
    M.transfer R v (generators _ hD' S) =
      resolveIncl R (big hD') (dartB M hD').1 true
        (resolveIncl R _ (crossingA' M hD') false fun T => v (smallGenerators M hD' T)) S := by
  by_cases hS : M.resolution (generators _ hD' S) = (false, true)
  · obtain ⟨S', rfl⟩ := exists_lift_eq S hS
    rw [M.transfer_apply v (isIdentified S'), resolveIncl_apply_lift, resolveIncl_apply_lift]
  · rw [M.transfer_apply_eq_zero v hS, resolveIncl_apply]
    rw [resolution_generators] at hS
    split_ifs with hb
    · rw [resolveIncl_apply, if_neg]
      intro ha
      exact hS (Prod.ext ((congrArg S.state (skip_crossingA' M hD')).symm.trans ha) hb)
    · rfl

/-- The component of the differential at the first crossing of the move. -/
theorem differentialComponent_generators (z : KhovanovGenerator D'.toUnorientedDiagram → R)
    (hz : ∀ k, M.resolution k ≠ (false, true) → z k = 0) (S : EnhancedState (big hD')) :
    Canon.LinkHomology.differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
        {M.crossingB} {M.crossingA, M.crossingB} z (generators _ hD' S) =
      KhovanovB.differentialComponent R (big hD') (dartA M hD').1
        (fun T => z (generators _ hD' T)) S := by
  have hB := fun g => M.resolved_ft ▸ M.inter_eq_resolved_iff g (false, true)
  have hAB := M.resolved_tt ▸ M.inter_eq_resolved_iff (generators _ hD' S) (true, true)
  have hz' : supportProjection R D'.toUnorientedDiagram
      (fun g => g.state ∩ {M.crossingA, M.crossingB} = {M.crossingB}) z = z := funext fun g => by
    rw [supportProjection_apply]
    split_ifs with hg
    · rfl
    · exact (hz g fun h => hg ((hB g).2 h)).symm
  rw [resolution_generators, Prod.mk.injEq] at hAB
  simp only [Canon.LinkHomology.differentialComponent, LinearMap.comp_apply, hz',
    supportProjection_apply, hAB]
  simp only [bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, KhovanovB.differentialComponent, Matrix.vecMulLinear_apply, Matrix.vecMul]
  rw [← Equiv.sum_comp (generators _ hD')]
  have hT : ∀ T, ¬ (T.state (dartA M hD').1 = false ∧ T.state (dartB M hD').1 = true) →
      z (generators _ hD' T) = 0 := fun T h => hz _ fun e => h (by
    rwa [resolution_generators, Prod.mk.injEq] at e)
  split_ifs with hS
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.state (dartA M hD').1 = false ∧ T.state (dartB M hD').1 = true
    · rw [if_pos ⟨h.1, hS.1⟩, cast_differentialCoeff_generators, mul_comm]
    · rw [hT T h, mul_zero, zero_mul]
  · refine (Finset.sum_eq_zero fun T _ => ?_).symm
    by_cases h : T.state (dartA M hD').1 = false ∧ T.state (dartB M hD').1 = true
    · split_ifs with ha
      · have hb : S.state (dartB M hD').1 = false :=
          Bool.eq_false_iff.2 fun hb => hS ⟨ha.2, hb⟩
        rw [KhovanovB.differentialCoeff, incidence_eq_zero_of_state _ h.2 hb, Int.cast_zero,
          mul_zero]
      · exact mul_zero _
    · rw [hT T h, zero_mul]

/-- The darts on the small circle. -/
theorem dartCircle_small {S : EnhancedState (big hD')}
    (hS : M.resolution (generators _ hD' S) = (true, false))
    (x : Fin D'.numCrossings × Fin 4) :
    (big hD').dartCircle S.state (dart _ hD' x) = (big hD').dartCircle S.state (dartA M hD') ↔
      M.IsInner x := by
  have hA : M.crossingA ∈ (generators _ hD' S).state ∧
      M.crossingB ∉ (generators _ hD' S).state := by
    simpa [ReidemeisterTwoData.resolution] using hS
  have hp : ∀ y : Fin D'.numCrossings × Fin 4, M.IsInnerPoint (.inl y) ↔ M.IsInner y := fun y =>
    ⟨fun ⟨_, e, h⟩ => Sum.inl.inj e ▸ h, fun h => ⟨y, rfl, h⟩⟩
  have h3 := (M.markedCircle_small hA.1 hA.2 (p := .inl (M.crossingA, M.s + 3))).2
    ((hp _).2 (Or.inr (Or.inl rfl)))
  refine (dartCircle_eq_iff S x (M.crossingA, M.s + 3)).trans ?_
  rw [h3, M.markedCircle_small hA.1 hA.2, hp]

/-- Splitting off the small circle, for the two kinds of generators. -/
theorem isSplitOff_iff {S T : EnhancedState (big hD')}
    (hT : M.resolution (generators _ hD' T) = (true, true)) :
    IsSplitOff (big hD') (dartB M hD').1 (dartA M hD') false T S ↔
      M.IsSmallLift .one (generators _ hD' T) (generators _ hD' S) := by
  have hinner : M.IsInner (M.crossingA, M.s) := Or.inl rfl
  rw [resolution_generators, Prod.mk.injEq] at hT
  have hdart : ∀ d : (big hD').Dart, ∃ x, dart _ hD' x = d := fun d =>
    ⟨(Fin.rev d.1, d.2), Prod.ext (Fin.rev_rev d.1) rfl⟩
  constructor
  · rintro ⟨-, hs, -, hl, hd, hloop⟩
    have hS : M.resolution (generators _ hD' S) = (true, false) := by
      rw [resolution_generators, hs, Function.update_self,
        Function.update_of_ne (dartA_ne M hD'), hT.1]
    refine ⟨hS, ?_, ?_, fun q hq => ?_⟩
    · ext c
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
        mem_state_generators, hs]
      refine and_congr_left fun hc => ?_
      rw [Function.update_of_ne]
      exact fun e => hc.2 (Fin.rev_injective e)
    · rw [label_generators, (dartCircle_small hS _).2 hinner, hl]
      rfl
    · rcases q with x | l
      · rw [label_generators, label_generators, hd]
        exact fun e => hq ⟨x, rfl, (dartCircle_small hS x).1 e⟩
      · rw [label_generators_inr, label_generators_inr]
        exact congrArg labelEquiv (hloop l)
  · intro h
    have hS := h.resolution_eq
    have hS' := hS
    rw [resolution_generators, Prod.mk.injEq] at hS'
    refine ⟨hT.2, ?_, ⟨dartB M hD', rfl, ?_, ?_⟩, ?_, fun d hd => ?_, fun l => ?_⟩
    · funext k
      obtain ⟨c, rfl⟩ : ∃ c : Fin D'.numCrossings, Fin.rev c = k := ⟨Fin.rev k, Fin.rev_rev k⟩
      by_cases hb : c = M.crossingB
      · subst hb
        exact hS'.2.trans (Function.update_self (dartB M hD').1 false T.state).symm
      have hne : Fin.rev c ≠ (dartB M hD').1 := fun e => hb (Fin.rev_injective e)
      refine Eq.trans ?_ (Function.update_of_ne hne false T.state).symm
      by_cases ha : c = M.crossingA
      · subst ha
        exact hS'.1.trans hT.1.symm
      · have hc := Finset.ext_iff.1 h.sdiff_eq c
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
          mem_state_generators, ha, hb, not_false_eq_true, and_true] at hc
        exact Bool.eq_iff_iff.2 hc
    · exact (dartCircle_small hS _).2 (Or.inr (Or.inr (Or.inl rfl)))
    · intro e
      refine M.not_isInner_b₂ ((dartCircle_small hS _).1 e)
    · refine labelEquiv.injective ?_
      rw [← (dartCircle_small hS _).2 hinner, ← label_generators, h.label_small]
      rfl
    · obtain ⟨x, rfl⟩ := hdart d
      refine labelEquiv.injective ?_
      rw [← label_generators, ← label_generators, h.label_eq]
      rintro ⟨y, e, hy⟩
      exact hd ((dartCircle_small hS x).2 (Sum.inl.inj e ▸ hy))
    · refine labelEquiv.injective ((label_generators_inr S l).symm.trans
        ((h.label_eq _ ?_).trans (label_generators_inr T l)))
      rintro ⟨y, e, -⟩
      exact absurd e Sum.inr_ne_inl

/-- The small circle with the label `1`. -/
theorem onSmallCircle_generators (u : KhovanovGenerator D'.toUnorientedDiagram → R)
    (hu : ∀ k, M.resolution k ≠ (true, true) → u k = 0) (S : EnhancedState (big hD')) :
    M.onSmallCircle R .one u (generators _ hD' S) =
      splitOff R (big hD') (dartB M hD').1 (dartA M hD') false
        (fun T => u (generators _ hD' T)) S := by
  have hAB := fun g => M.resolved_tt ▸ M.inter_eq_resolved_iff g (true, true)
  have hA := fun g => M.resolved_tf ▸ M.inter_eq_resolved_iff g (true, false)
  simp only [ReidemeisterTwoData.onSmallCircle, adjoinCircle, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, splitOff, Matrix.vecMulLinear_apply, Matrix.vecMul]
  rw [← Equiv.sum_comp (generators _ hD')]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : M.resolution (generators _ hD' T) = (true, true)
  · rw [mul_comm]
    refine congrArg (_ * ·) (if_congr ?_ rfl rfl)
    rw [isSplitOff_iff hT]
    constructor
    · rintro ⟨-, h2, h3, h4, h5⟩
      have hm := M.inter_eq_singleton_iff.1 h2
      exact ⟨(hA _).1 h2, h3, h4, fun q hq =>
        h5 q fun e => hq ((M.markedCircle_small hm.1 hm.2).1 e)⟩
    · intro h
      exact ⟨(hAB _).2 hT, (hA _).2 h.resolution_eq, h.sdiff_eq, h.label_small, fun q hq =>
        h.label_eq q fun hi => hq ((M.markedCircle_small h.mem.1 h.mem.2).2 hi)⟩
  · rw [hu _ hT, mul_zero, zero_mul]

/-- The height of a generator of the smaller diagram is the homological degree of the enhanced
state, for directions with equally many negative crossings. -/
theorem negOnePow_homologicalDegree (o : (small M hD').Orientation)
    (ho : (Finset.univ.filter fun k => (small M hD').sign o k = -1).card = D.numNegative)
    (S : EnhancedState (small M hD')) :
    (((S.homologicalDegree o).negOnePow : ℤ) : R) =
      (-1) ^ ((smallGenerators M hD' S).state.card + D.numNegative) := by
  have hcard : S.height = (smallGenerators M hD' S).state.card := by
    have h := (isIdentified S).degree_eq.1
    rw [bracketHeight_generators, S.lift.height_lift, S.height_lift] at h
    simpa [KhovanovGenerator.bracketHeight] using h
  have hdeg : S.homologicalDegree o =
      ((smallGenerators M hD' S).state.card : ℤ) - (D.numNegative : ℤ) :=
    congrArg₂ (· - ·) hcard (congrArg Nat.cast ho)
  rw [hdeg, Int.negOnePow_sub, ← Int.negOnePow_add]
  norm_cast

/-- Directions of the smaller diagram in its official form. -/
theorem exists_orientation : ∃ o : (small M hD').Orientation,
    (Finset.univ.filter fun k => (small M hD').sign o k = -1).card = D.numNegative := by
  obtain ⟨o, ho⟩ := BigonDirections.exists_orientation (isBigon M hD')
    (directions D' hD')
  refine ⟨o, ?_⟩
  have hn := M.numCrossings_eq
  have hnum : (small M hD').numCrossings = D.numCrossings := by
    show D'.numCrossings - 1 - 1 = _
    omega
  -- the crossings of the smaller diagram, in the opposite order
  have hskip : ∀ c : Fin D.numCrossings, PD.skip (dartB M hD').1 (PD.skip (crossingA' M hD')
      (Fin.cast hnum.symm (Fin.rev c))) = Fin.rev (M.old c) := fun c => by
    have h0 : ((crossingA' M hD' : Fin _) : ℕ) = 0 := (isBigon M hD').val_resolve
    have hc := c.isLt
    refine Fin.ext ((PD.skip_val _ _).trans ?_)
    rw [val_dartB, if_neg (Nat.not_lt_zero _)]
    refine (congrArg (· + 1) (PD.skip_val _ _)).trans ?_
    rw [h0, if_neg (Nat.not_lt_zero _)]
    show D.numCrossings - (c + 1) + 1 + 1 = D'.numCrossings - (c + 1)
    omega
  have hsign : ∀ c : Fin D.numCrossings,
      (small M hD').sign o (Fin.cast hnum.symm (Fin.rev c)) = -1 ↔
        D.isPositive c = false := fun c => by
    rw [M.isPositive_eq, ho, ← sign_directions_eq_neg_one_iff D' hD']
    exact iff_of_eq (congrArg (fun k => (big hD').sign (directions D' hD') k = -1) (hskip c))
  refine (Finset.card_bij (fun c _ => Fin.cast hnum.symm (Fin.rev c)) (fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsign c).2 (Finset.mem_filter.1 hc).2⟩)
      (fun c _ d _ h => Fin.rev_injective (Fin.cast_injective _ h)) fun k hk => ?_).symm
  have hk' : Fin.cast hnum.symm (Fin.rev (Fin.rev (Fin.cast hnum k))) = k := by
    rw [Fin.rev_rev]
    rfl
  exact ⟨Fin.rev (Fin.cast hnum k), Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsign _).1
    (by rw [hk']; exact (Finset.mem_filter.1 hk).2)⟩, hk'⟩

/-- **Khovanov's map of the second Reidemeister move.** -/
theorem corresponds_iff (o : (small M hD').Orientation)
    (ho : (Finset.univ.filter fun k => (small M hD').sign o k = -1).card = D.numNegative)
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) :
    M.Corresponds R v w ↔ (fun S => w (generators _ hD' S)) =
      Published3.Khovanov.bigonMap R (isBigon M hD') o fun S => v (smallGenerators M hD' S) := by
  have hz : (fun S => M.transfer R (heightSign R D v) (generators _ hD' S)) =
      resolveIncl R (big hD') (dartB M hD').1 true (resolveIncl R _ (crossingA' M hD') false
        fun T => ((T.homologicalDegree o).negOnePow : ℤ) • v (smallGenerators M hD' T)) := by
    funext S
    rw [transfer_generators]
    refine congrArg (fun f => resolveIncl R (big hD') (dartB M hD').1 true
      (resolveIncl R _ (crossingA' M hD') false f) S) (funext fun T => ?_)
    rw [zsmul_eq_mul, negOnePow_homologicalDegree o ho]
    rfl
  have hres : ∀ k, M.resolution k ≠ (false, true) → M.transfer R (heightSign R D v) k = 0 :=
    fun k => M.transfer_apply_eq_zero _
  have hres' : ∀ k, M.resolution k ≠ (true, true) → Canon.LinkHomology.differentialComponent R
      D'.toUnorientedDiagram {M.crossingA, M.crossingB} {M.crossingB} {M.crossingA, M.crossingB}
        (M.transfer R (heightSign R D v)) k = 0 := fun k hk => by
    rw [Canon.LinkHomology.differentialComponent, LinearMap.comp_apply, supportProjection_apply,
      if_neg]
    exact fun h => hk ((M.resolved_tt ▸ M.inter_eq_resolved_iff k (true, true)).1 h)
  have hw : (fun S => (M.transfer R (heightSign R D v) - M.onSmallCircle R .one
      (Canon.LinkHomology.differentialComponent R D'.toUnorientedDiagram
        {M.crossingA, M.crossingB} {M.crossingB} {M.crossingA, M.crossingB}
        (M.transfer R (heightSign R D v)))) (generators _ hD' S)) =
      Published3.Khovanov.bigonMap R (isBigon M hD') o fun S => v (smallGenerators M hD' S) := by
    refine Eq.trans (funext fun S => ?_) (congrArg (fun x => x - splitOff R (big hD')
      (dartB M hD').1 (dartA M hD') false
        (KhovanovB.differentialComponent R (big hD') (dartA M hD').1 x)) hz)
    rw [Pi.sub_apply, onSmallCircle_generators _ hres', Pi.sub_apply]
    simp only [differentialComponent_generators _ hres]
  rw [← hw, ReidemeisterTwoData.Corresponds]
  refine ⟨fun h => by rw [h], fun h => funext fun k => ?_⟩
  obtain ⟨S, rfl⟩ := (generators _ hD').surjective k
  exact congrFun h S

end Published3.Links.BigonMap
