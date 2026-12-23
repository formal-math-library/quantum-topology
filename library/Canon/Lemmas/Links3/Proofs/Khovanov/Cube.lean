import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.BracketDifferential
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.RankTwoCube
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange
import Canon.Lemmas.Links3.PartInclusion
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The cube of resolutions, on the two codes of a link diagram

A code `Canon.UnorientedDiagram` may describe a virtual diagram; the planar ones are the official
codes `Diagram.PD`, and the generators of the bracket of a planar code `E` are the enhanced states
of the official code read from it (`KhovanovB.generatorEquiv`).  The proofs' version of the cube
works over any commutative ring for the algebra `R[X]/(X² - hX - t)` and gives an edge the sign
`-1` to the number of 1-smoothed crossings *after* the one that changes, the official one counts
those *before* it.  So the two differentials differ at height `r` by the sign `(-1)^r`.

## Main results

* `Published3.Links.KhovanovCube.edgeMap_single`: the edge maps agree.
* `Published3.Links.KhovanovCube.differentialCoeff_eq`: the differentials of all the algebras.
* `Published3.Links.KhovanovCube.bracketDifferential_agreement`: the Khovanov differential.
-/

noncomputable section

open Canon.LinkHomology Diagram Diagram.PD KhovanovB

namespace Published3.Links.KhovanovCube

variable {R : Type*} [CommRing R] (E : Canon.UnorientedDiagram) (hE : E.IsPlanar)

/-- The structure constants of the product, at the labels of the two versions. -/
theorem frobeniusMul_labelEquiv (h t : R) (a b c : Bool) :
    frobeniusMul h t (labelEquiv a) (labelEquiv b) (labelEquiv c) = rankTwoMulCoeff h t a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The structure constants of the comultiplication, at the labels of the two versions. -/
theorem frobeniusComul_labelEquiv (h t : R) (a b c : Bool) :
    frobeniusComul h t (labelEquiv a) (labelEquiv b) (labelEquiv c) =
      rankTwoComulCoeff h t a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The crossings of the generator of an enhanced state are those that carry the 1-smoothing. -/
theorem mem_state_generatorEquiv (x : EnhancedState (ofUnoriented E hE)) (c : Fin E.numCrossings) :
    c ∈ (generatorEquiv E hE x).state ↔ x.state c = true := by
  change c ∈ trueSet (n := E.numCrossings) x.state ↔ _
  simp [trueSet]

/-- Two generators are the ends of an edge of the cube that changes `c` exactly when the enhanced
states are. -/
theorem edge_generatorEquiv_iff (x y : EnhancedState (ofUnoriented E hE))
    (c : Fin E.numCrossings) :
    c ∉ (generatorEquiv E hE x).state ∧
        (generatorEquiv E hE y).state = insert c (generatorEquiv E hE x).state ↔
      x.state c = false ∧ y.state = Function.update x.state c true := by
  rw [mem_state_generatorEquiv, Bool.not_eq_true]
  refine and_congr_right fun _ => ?_
  rw [state_generatorEquiv, state_generatorEquiv]
  exact ⟨fun h => trueSet_injective (h.trans (trueSet_update _ _).symm),
    fun h => (congrArg trueSet h).trans (trueSet_update _ _)⟩

/-- The generators of two enhanced states agree away from a crossing exactly when the labels of the
circles that do not pass through it agree. -/
theorem agreeAwayFrom_generatorEquiv_iff (x y : EnhancedState (ofUnoriented E hE))
    (c : Fin E.numCrossings) :
    KhovanovGenerator.AgreeAwayFrom c (generatorEquiv E hE x) (generatorEquiv E hE y) ↔
      (∀ d,
        (ofUnoriented E hE).dartCircle x.state d ≠ (ofUnoriented E hE).dartCircle x.state (c, 0) →
        (ofUnoriented E hE).dartCircle x.state d ≠ (ofUnoriented E hE).dartCircle x.state (c, 2) →
        y.label ((ofUnoriented E hE).dartCircle y.state d) =
          x.label ((ofUnoriented E hE).dartCircle x.state d)) ∧
      ∀ l, y.label ((ofUnoriented E hE).loopCircle y.state l) =
        x.label ((ofUnoriented E hE).loopCircle x.state l) := by
  refine and_congr (forall_congr' fun d => ?_) (forall_congr' fun i => ?_)
  · rw [label_generatorEquiv, label_generatorEquiv, labelEquiv.injective.eq_iff,
      state_generatorEquiv]
    exact imp_congr (not_congr (dartCircle_ofUnoriented_eq_iff E hE x.state d (c, 0)).symm)
      (imp_congr (not_congr (dartCircle_ofUnoriented_eq_iff E hE x.state d (c, 2)).symm) eq_comm)
  · rw [label_generatorEquiv_inr, label_generatorEquiv_inr, labelEquiv.injective.eq_iff]
    exact eq_comm

/-- **The entries of the edge maps agree**, for all the algebras `R[X]/(X² - hX - t)`: the guarded
coefficient between two generators is the official one between the enhanced states. -/
theorem edgeCoeff_eq (h t : R) (c : Fin E.numCrossings)
    (x y : EnhancedState (ofUnoriented E hE)) :
    (if c ∉ (generatorEquiv E hE x).state ∧
        (generatorEquiv E hE y).state = insert c (generatorEquiv E hE x).state then
      KhovanovGenerator.edgeCoeff h t c (generatorEquiv E hE x) (generatorEquiv E hE y) else 0) =
      rankTwoEdgeCoeff h t (ofUnoriented E hE) c x y := by
  by_cases he : x.state c = false ∧ y.state = Function.update x.state c true
  swap
  · rw [if_neg fun H => he ((edge_generatorEquiv_iff E hE x y c).1 H)]
    exact (if_neg fun H => he ⟨H.1, H.2.1⟩).symm
  rw [if_pos ((edge_generatorEquiv_iff E hE x y c).2 he)]
  obtain ⟨hc, hy⟩ := he
  have hag := agreeAwayFrom_generatorEquiv_iff E hE x y c
  have hms : (ofUnoriented E hE).dartCircle x.state (c, 0) ≠
        (ofUnoriented E hE).dartCircle x.state (c, 2) →
      (ofUnoriented E hE).dartCircle y.state (c, 0) =
        (ofUnoriented E hE).dartCircle y.state (c, 2) := fun hne => by
    rcases (ofUnoriented E hE).isPlanar.circleOf_merge_or_split x.state c hc with hm | hm
    · rw [hy]; exact hm.2.1
    · exact absurd hm.1 hne
  have hx02 : E.circleThrough (generatorEquiv E hE x).state (c, 0) =
      E.circleThrough (generatorEquiv E hE x).state (c, 2) ↔
      (ofUnoriented E hE).dartCircle x.state (c, 0) =
        (ofUnoriented E hE).dartCircle x.state (c, 2) :=
    (dartCircle_ofUnoriented_eq_iff E hE x.state (c, 0) (c, 2)).symm
  have hy02 : E.circleThrough (generatorEquiv E hE y).state (c, 0) =
      E.circleThrough (generatorEquiv E hE y).state (c, 2) ↔
      (ofUnoriented E hE).dartCircle y.state (c, 0) =
        (ofUnoriented E hE).dartCircle y.state (c, 2) :=
    (dartCircle_ofUnoriented_eq_iff E hE y.state (c, 0) (c, 2)).symm
  unfold KhovanovGenerator.edgeCoeff rankTwoEdgeCoeff
  dsimp only
  by_cases hA : KhovanovGenerator.AgreeAwayFrom c (generatorEquiv E hE x) (generatorEquiv E hE y)
  · rw [if_pos hA, label_generatorEquiv, label_generatorEquiv, label_generatorEquiv,
      label_generatorEquiv]
    refine Eq.trans ?_ (if_pos ⟨hc, hy, hag.1 hA⟩).symm
    by_cases h0 : E.circleThrough (generatorEquiv E hE x).state (c, 0) =
        E.circleThrough (generatorEquiv E hE x).state (c, 2)
    · refine (if_neg (not_not.2 h0)).trans (Eq.trans ?_ (if_neg fun H => H.1 (hx02.1 h0)).symm)
      by_cases h1 : E.circleThrough (generatorEquiv E hE y).state (c, 0) =
          E.circleThrough (generatorEquiv E hE y).state (c, 2)
      · exact (if_neg (not_not.2 h1)).trans (if_neg fun H => H.2 (hy02.1 h1)).symm
      · exact (if_pos h1).trans ((frobeniusComul_labelEquiv h t _ _ _).trans
          (if_pos ⟨hx02.1 h0, mt hy02.2 h1⟩).symm)
    · exact (if_pos h0).trans ((frobeniusMul_labelEquiv h t _ _ _).trans
        (if_pos ⟨mt hx02.2 h0, hms (mt hx02.2 h0)⟩).symm)
  · exact (if_neg hA).trans (if_neg fun H => hA (hag.2 H.2.2)).symm

/-- At `h = t = 0` the official entries are those of Khovanov's algebra. -/
theorem rankTwoEdgeCoeff_zero (D : PD) (c : D.Crossing) (x y : EnhancedState D) :
    rankTwoEdgeCoeff (0 : R) 0 D c x y = (edgeIncidence mulCoeff comulCoeff D c x y : R) := by
  have hm : ∀ a b c, rankTwoMulCoeff (0 : R) 0 a b c = (mulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoMulCoeff, mulCoeff]
  have hΔ : ∀ a b c, rankTwoComulCoeff (0 : R) 0 a b c = (comulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoComulCoeff, comulCoeff]
  unfold rankTwoEdgeCoeff edgeIncidence
  split_ifs <;> simp [hm, hΔ]

/-- **The edge maps agree.**  The official map of the edges that change the crossing `c` sends an
enhanced state to the sum of the enhanced states whose generators are at the other end of such an
edge, each with the coefficient `Canon.LinkHomology.KhovanovGenerator.edgeCoeff` of the two
generators at `h = t = 0`. -/
theorem edgeMap_single (c : Fin E.numCrossings) (x y : EnhancedState (ofUnoriented E hE)) :
    KhovanovB.edgeMap R (ofUnoriented E hE) c (Pi.single x 1) y =
      if c ∉ (generatorEquiv E hE x).state ∧
          (generatorEquiv E hE y).state = insert c (generatorEquiv E hE x).state then
        KhovanovGenerator.edgeCoeff (0 : R) 0 c (generatorEquiv E hE x) (generatorEquiv E hE y)
      else 0 := by
  refine Eq.trans ?_ ((edgeCoeff_eq E hE 0 0 c x y).trans (rankTwoEdgeCoeff_zero _ c x y)).symm
  exact congrFun (Matrix.single_one_vecMul _ _) y

/-- The sign of the proofs' version at an edge that leaves a vertex of height `r` is the official
one times `(-1)^r`. -/
theorem edgeSign_eq (x : EnhancedState (ofUnoriented E hE)) {c : Fin E.numCrossings}
    (hc : x.state c = false) :
    (-1 : R) ^ ((generatorEquiv E hE x).state.filter fun b => c < b).card =
      (-1) ^ (generatorEquiv E hE x).state.card * (edgeSign x.state c : R) := by
  set B := (generatorEquiv E hE x).state with hB
  have hcB : c ∉ B := fun hm => Bool.false_ne_true (hc.symm.trans
    ((mem_state_generatorEquiv E hE x c).1 hm))
  have hlo : edgeSign x.state c = (-1 : ℤ) ^ (B.filter fun b => b < c).card := by
    refine congrArg ((-1 : ℤ) ^ ·) (Finset.card_bij (fun k _ => k) (fun k hk => ?_)
      (fun _ _ _ _ h => h) fun k hk => ⟨k, ?_, rfl⟩)
    · exact Finset.mem_filter.2 ⟨(mem_state_generatorEquiv E hE x k).2
        (Finset.mem_filter.1 hk).2.2, (Finset.mem_filter.1 hk).2.1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2,
        (mem_state_generatorEquiv E hE x k).1 (Finset.mem_filter.1 hk).1⟩
  have hsplit : B.card = (B.filter fun b => c < b).card + (B.filter fun b => b < c).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2
      fun (a : Fin E.numCrossings) _ (h : c < a) => h.le.not_gt)]
    refine congrArg Finset.card (Finset.ext fun a => ?_)
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ha => ?_, fun ha => ha.elim And.left And.left⟩
    rcases lt_trichotomy a c with h | rfl | h
    exacts [Or.inr ⟨ha, h⟩, absurd ha hcB, Or.inl ⟨ha, h⟩]
  rw [hlo, hsplit, pow_add, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **The differentials agree up to the sign `(-1)^r` at height `r`**, for all the algebras
`R[X]/(X² - hX - t)`. -/
theorem differentialCoeff_eq (h t : R) (hσ : IsSignAssignment (ofUnoriented E hE) edgeSign)
    (x y : EnhancedState (ofUnoriented E hE)) :
    KhovanovGenerator.differentialCoeff h t (generatorEquiv E hE x) (generatorEquiv E hE y) =
      (-1) ^ (generatorEquiv E hE x).state.card *
        rankTwoIncidence h t (ofUnoriented E hE) edgeSign hσ x y := by
  rw [KhovanovGenerator.differentialCoeff, rankTwoIncidence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← edgeCoeff_eq E hE h t c x y]
  split_ifs with he
  · rw [edgeSign_eq E hE x ((edge_generatorEquiv_iff E hE x y c).1 he).1, mul_assoc]
  · rw [mul_zero, mul_zero]

/-- The standard signs of the cube anticommute on every square. -/
theorem isSignAssignment_edgeSign (D : PD) : IsSignAssignment D edgeSign :=
  ⟨fun _ _ => neg_one_pow_eq_or ℤ _, fun s _ _ hne hc hc' =>
    CubeCommutes.edgeSign_antisymm s hne hc hc'⟩

/-- The entries of the proofs' differential at `h = t = 0` are the official ones times the sign of
the height. -/
theorem bracketDifferential_single_generatorEquiv (x y : EnhancedState (ofUnoriented E hE)) :
    Canon.LinkHomology.bracketDifferential R E 0 0 (Pi.single (generatorEquiv E hE x) 1)
        (generatorEquiv E hE y) =
      (-1) ^ (generatorEquiv E hE x).state.card *
        (KhovanovB.differentialCoeff (ofUnoriented E hE) y x : R) := by
  rw [Canon.LinkHomology.bracketDifferential_single,
    differentialCoeff_eq E hE 0 0 (isSignAssignment_edgeSign _),
    RankTwo.rankTwoIncidence_zero_zero]
  rfl

/-- The proofs' differential of a generator is a sum of generators one higher. -/
theorem bracketDifferential_single_eq_zero {h t : R} {g k : KhovanovGenerator E}
    (hgk : k.bracketHeight ≠ g.bracketHeight + 1) :
    Canon.LinkHomology.bracketDifferential R E h t (Pi.single g 1) k = 0 := by
  rw [Canon.LinkHomology.bracketDifferential_single]
  refine differentialCoeff_eq_zero_of_forall fun c hc hk => hgk ?_
  rw [KhovanovGenerator.bracketHeight, hk, Finset.card_insert_of_notMem hc]
  push_cast
  rfl

/-- The official chains of height `r` of a planar diagram, as chains on all the generators of the
bracket: an enhanced state of height `r` goes to its generator. -/
def ofHeight (r : ℤ) :
    ({x : EnhancedState (ofUnoriented E hE) // x.height = r} → R) →ₗ[R]
      (KhovanovGenerator E → R) :=
  partIncl (generatorEquiv E hE) fun x => x.height = r

/-- **The Khovanov differentials agree.**  The official chains of height `r` of a planar diagram are
the chains on its generators of height `r`, and on them the proofs' differential at `h = t = 0` is
`(-1)^r` times the official one. -/
theorem bracketDifferential_agreement (r : ℤ) :
    Function.Injective (ofHeight (R := ℚ) E hE r) ∧
      LinearMap.range (ofHeight (R := ℚ) E hE r) =
        supportedChains ℚ E (fun g => g.bracketHeight = r) ∧
      ∀ v, Canon.LinkHomology.bracketDifferential ℚ E 0 0 (ofHeight E hE r v) =
        r.negOnePow • ofHeight E hE (r + 1)
          (KhovanovB.bracketDifferential (ofUnoriented E hE) r v) := by
  refine ⟨injective_partIncl _ _, SetLike.ext fun w => (mem_range_partIncl _ _ w).trans
    ((generatorEquiv E hE).forall_congr (q := fun g => ¬ g.bracketHeight = r → w g = 0)
      fun _ => Iff.rfl), fun v => ?_⟩
  refine (map_partIncl (ε := ((r.negOnePow : ℤ) : ℚ)) (fun x y hy => ?_) (fun x y hy => ?_) v).trans
    (Int.cast_smul_eq_zsmul ℚ _ _)
  · rw [bracketDifferential_single_generatorEquiv, ← Int.cast_negOnePow_natCast]
    refine congrArg₂ (fun a b => ((Int.negOnePow a : ℤ) : ℚ) * b) x.2 ?_
    simp [KhovanovB.bracketDifferential]
  · exact bracketDifferential_single_eq_zero E fun h => hy (h.trans (congrArg (· + 1) x.2))

end Published3.Links.KhovanovCube
