/-
The second Reidemeister move on the Khovanov chains of a diagram: the bridge to the cube of
circles.
-/
import Canon.Khovanov.SplitOff
import Canon.Lemmas.Khovanov.BigonDiagram
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.ReidemeisterIIAssembly

/-!
# The second Reidemeister move on the Khovanov chains of a diagram

The chains of `Canon.Khovanov.Homology` are functions on enhanced states, while the cube of
circles of `Canon.Lemmas.Khovanov.BigonCube` is indexed by pairs of a state and a labelling of
its circles.  This file carries the hypotheses of the homological core of the type II move from
the second model to the first and proves the facts about a diagram with a bigon that the
statement of the invariance of Khovanov homology under the move needs.

## Main results

* `KhovanovB.sigmaChains`: the linear equivalence between the two models of the chains;
* `KhovanovB.structure_equations_differential`: the hypotheses of the homological core for
  `KhovanovB.differential`;
* `KhovanovB.isGraded_bracketPiece`: the maps of the homological core respect the bigrading;
* `KhovanovB.splitOff_conj_part`: on the part of the cube where both corners of the bigon carry
  the 1-resolution, `KhovanovB.splitOff` is the unit map of the cube of circles;
* `KhovanovB.range_resolveIncl_comp`, `KhovanovB.resolveIncl_comp_mem_bracketPiece_iff`,
  `KhovanovB.part_differential_resolveIncl_comp`: the chains of the diagram smoothed at the two
  corners, as a part of the cube, with its bigrading and its differential;
* `KhovanovB.card_sign_bigon`: a bigon adds one positive and one negative crossing.
-/

namespace KhovanovB

open Diagram ReidemeisterII

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- The chains on pairs of a state and a labelling of its circles, as chains on enhanced
states. -/
def sigmaChains : ((Σ s : D.State, D.Circle s → Bool) → R) ≃ₗ[R] (EnhancedState D → R) :=
  LinearEquiv.funCongrLeft R R (EnhancedState.equivSigma D)

variable {R D}

theorem sigmaChains_apply (f : (Σ s : D.State, D.Circle s → Bool) → R) (S : EnhancedState D) :
    sigmaChains R D f S = f (EnhancedState.equivSigma D S) :=
  rfl

theorem sigmaChains_conj_apply (g : Module.End R ((Σ s : D.State, D.Circle s → Bool) → R))
    (f : EnhancedState D → R) (S : EnhancedState D) :
    (sigmaChains R D).conj g f S =
      g (fun x => f ((EnhancedState.equivSigma D).symm x)) (EnhancedState.equivSigma D S) :=
  rfl

/-- The differential, carried to the chains on pairs, has the incidence numbers of the cube of
resolutions as its matrix. -/
theorem sigmaChains_symm_conj_differential (hD : D.IsPlanar)
    (f : (Σ s : D.State, D.Circle s → Bool) → R) (y : Σ s : D.State, D.Circle s → Bool) :
    (sigmaChains R D).symm.conj (differential R D) f y =
      ∑ x, f x * (PlanarCube.incidence D x y : R) := by
  show differential R D (sigmaChains R D f) ((EnhancedState.equivSigma D).symm y) = _
  rw [differential_apply]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
  rw [incidence_eq_planarCube hD, Equiv.apply_symm_apply]
  rfl

theorem sigmaChains_conj_symm_conj (g : Module.End R (EnhancedState D → R)) :
    (sigmaChains R D).conj ((sigmaChains R D).symm.conj g) = g := by
  ext f S
  rfl

section Bigon

variable {a b : D.Dart}

/-- The projection of the chains of `D` onto the chains over the states with the value `ε` at the
crossing of `a` and `δ` at the crossing of `b`. -/
theorem sigmaChains_conj_part_apply (ε δ : Bool) (f : EnhancedState D → R)
    (S : EnhancedState D) :
    (sigmaChains R D).conj (part R a.1 b.1 ε δ) f S =
      if S.state a.1 = ε ∧ S.state b.1 = δ then f S else 0 :=
  rfl

/-- The range of the projection onto a part of the cube. -/
theorem mem_range_sigmaChains_conj_part {ε δ : Bool} {f : EnhancedState D → R} :
    f ∈ LinearMap.range ((sigmaChains R D).conj (part R a.1 b.1 ε δ)) ↔
      ∀ S, f S ≠ 0 → S.state a.1 = ε ∧ S.state b.1 = δ := by
  constructor
  · rintro ⟨g, rfl⟩ S hS
    by_contra h
    exact hS (by rw [sigmaChains_conj_part_apply, if_neg h])
  · intro h
    refine ⟨f, funext fun S => ?_⟩
    rw [sigmaChains_conj_part_apply]
    by_cases hS : f S = 0
    · rw [hS, ite_self]
    · rw [if_pos (h S hS)]

open Classical in
/-- The value of the unit map of the bigon on the chains of `D`. -/
theorem sigmaChains_conj_unitMap_apply (W : Set D.Edge) (f : EnhancedState D → R)
    (S : EnhancedState D) :
    (sigmaChains R D).conj (unitMap R D.circleOf a.1 b.1 W) f S =
      ∑ T : EnhancedState D, if UnitLift D.circleOf a.1 b.1 W (EnhancedState.equivSigma D T)
        (EnhancedState.equivSigma D S) then f T else 0 := by
  rw [sigmaChains_conj_apply, unitMap_apply]
  exact (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun T => by
    rw [Equiv.symm_apply_apply]).symm

open Classical in
/-- The value of the counit map of the bigon on the chains of `D`. -/
theorem sigmaChains_conj_counitMap_apply (W : Set D.Edge) (f : EnhancedState D → R)
    (T : EnhancedState D) :
    (sigmaChains R D).conj (counitMap R D.circleOf a.1 b.1 W) f T =
      ∑ S : EnhancedState D, if CounitLift D.circleOf a.1 b.1 W (EnhancedState.equivSigma D T)
        (EnhancedState.equivSigma D S) then f S else 0 := by
  rw [sigmaChains_conj_apply, counitMap_apply]
  exact (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun T => by
    rw [Equiv.symm_apply_apply]).symm

/-- The hypotheses of the homological core of the type II move, for the chains of a planar
diagram with a bigon whose corners are the first two crossings. -/
theorem structure_equations_differential (hD : D.IsPlanar) (hab : D.edge (D.rot a) = b)
    (hba : D.edge (D.rot b) = a) (hoa : D.isOver a = true) (hob : D.isOver b = false)
    (hb : (b.1 : ℕ) = 0) (ha : (a.1 : ℕ) = 1) :
    IsParts (fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ)) ∧
      IsCubeDifferential (differential R D)
        (fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ)) ∧
      IsUnitMap (differential R D) (fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ))
        ((sigmaChains R D).conj
          (unitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b})) ∧
      IsCoefficientMap (differential R D)
        (fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ))
        ((sigmaChains R D).conj
          (unitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b}))
        ((sigmaChains R D).conj
          (counitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b})) := by
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  obtain ⟨h1, h2, h3, h4⟩ := structure_equations (R := R) hD hne hab hba hoa hob hb ha
    (sigmaChains_symm_conj_differential hD)
  have e := sigmaChains_conj_symm_conj (differential R D)
  refine ⟨h1.conj (sigmaChains R D), ?_, ?_, ?_⟩
  · have := h2.conj (sigmaChains R D)
    rwa [e] at this
  · have := h3.conj (sigmaChains R D)
    rwa [e] at this
  · have := h4.conj (sigmaChains R D)
    rwa [e] at this

/-- The parts of the cube, the differential, the unit map and the counit map of the bigon respect
the bigrading of the chains: the projections keep the height and the degree, the differential
raises the height by one, and the unit and counit maps lower it by one. -/
theorem isGraded_bracketPiece (hD : D.IsPlanar) (hab : D.edge (D.rot a) = b)
    (hba : D.edge (D.rot b) = a) (hoa : D.isOver a = true) (hob : D.isOver b = false)
    (hb : (b.1 : ℕ) = 0) (ha : (a.1 : ℕ) = 1) (j : ℤ) :
    IsGraded (fun i => bracketPiece R D i j) (differential R D)
      (fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ))
      ((sigmaChains R D).conj
        (unitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b}))
      ((sigmaChains R D).conj
        (counitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b})) := by
  classical
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  obtain ⟨A, B, hB⟩ := exists_isBigon hD hne hab hba hoa hob
  have hI : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff CubeCommutes.edgeSign
      (PlanarCube.incidence D) :=
    CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _
  have hS := isBigonSign_edgeSign hb ha
  have hU := isUnital_mulCoeff_comulCoeff
  refine ⟨fun ε δ i x hx S hS' => hx S fun h0 => hS' ?_,
    fun i x hx => differential_mem_bracketPiece R hD hx, fun i x hx S hS' => ?_,
    fun i x hx T hT' => ?_⟩
  · rw [sigmaChains_conj_part_apply, h0, ite_self]
  · rw [sigmaChains_conj_unitMap_apply] at hS'
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
    have hlift : UnitLift D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b}
        (EnhancedState.equivSigma D T) (EnhancedState.equivSigma D S) := by
      by_contra h
      exact hT (if_neg h)
    rw [if_pos hlift] at hT
    obtain ⟨h1, h2⟩ := hx T hT
    have hinc : incidence D S T ≠ 0 := by
      rw [incidence_eq_planarCube hD, inc_unitLift_of_b hB hI hS hU hlift _ hlift.left_b,
        if_pos rfl]
      exact one_ne_zero
    obtain ⟨h3, h4⟩ := incidence_ne_zero hD hinc
    exact ⟨by omega, by omega⟩
  · rw [sigmaChains_conj_counitMap_apply] at hT'
    obtain ⟨S, -, hS'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT'
    have hlift : CounitLift D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b}
        (EnhancedState.equivSigma D T) (EnhancedState.equivSigma D S) := by
      by_contra h
      exact hS' (if_neg h)
    rw [if_pos hlift] at hS'
    obtain ⟨h1, h2⟩ := hx S hS'
    have hinc : incidence D T S ≠ 0 := by
      rw [incidence_eq_planarCube hD, inc_counitLift_of_a hB hI hS hU hlift _ hlift.left_a,
        if_pos rfl]
      exact one_ne_zero
    obtain ⟨h3, h4⟩ := incidence_ne_zero hD hinc
    exact ⟨by omega, by omega⟩

/-- For the bigon with corners `a` and `b`, the relation `KhovanovB.IsSplitOff` at the crossing of
`b`, for the circle through `a` and the label `1`, is the relation "unit lift" of the cube of
circles, on the enhanced states with the 1-resolution at the crossing of `a`. -/
theorem isSplitOff_iff_unitLift (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hne : a.1 ≠ b.1)
    {T S : EnhancedState D} (hTa : T.state a.1 = true) :
    IsSplitOff D b.1 a false T S ↔
      UnitLift D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b}
        (EnhancedState.equivSigma D T) (EnhancedState.equivSigma D S) := by
  have e5 : D.edge a = D.rot b := by rw [← hba, D.edge_edge]
  have e6 : D.edge b = D.rot a := by rw [← hab, D.edge_edge]
  constructor
  · rintro ⟨hTb, hS, -, hlab, hd, hl⟩
    have hSa : S.state a.1 = true := by rw [hS, Function.update_of_ne hne, hTa]
    have hSb : S.state b.1 = false := by rw [hS, Function.update_self]
    have hbig := fun d => dartCircle_bigon_iff hab hba hoa hob hSa hSb d
    refine ⟨hSa, hSb, ?_, ?_, ?_⟩
    · show T.state = Function.update S.state b.1 true
      rw [hS, Function.update_idem, Function.update_eq_self_iff.2 hTb.symm]
    · rintro w (rfl | rfl)
      · exact hlab
      · show S.label (D.dartCircle S.state b) = false
        rw [← (hbig b).2 (Or.inr (Or.inr (Or.inl rfl)))]
        exact hlab
    · intro x hx
      induction x using D.edge_cases with
      | dart d =>
        refine hd d fun h => hx ?_
        rcases (hbig d).1 h.symm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ((edgeOf_eq_edgeOf_iff _ _).2 (Or.inr e6.symm)).symm
        · exact Or.inr rfl
        · exact Or.inl ((edgeOf_eq_edgeOf_iff _ _).2 (Or.inr e5.symm)).symm
      | loop l => exact hl l
  · rintro ⟨hSa, hSb, hT, hW, hN⟩
    have hSa' : S.state a.1 = true := hSa
    have hSb' : S.state b.1 = false := hSb
    have hT' : T.state = Function.update S.state b.1 true := hT
    have hbig := fun d => dartCircle_bigon_iff hab hba hoa hob hSa' hSb' d
    refine ⟨by rw [hT', Function.update_self], ?_,
      ⟨b, rfl, ((hbig b).2 (Or.inr (Or.inr (Or.inl rfl)))).symm, fun h => ?_⟩,
      hW _ (Or.inl rfl), fun d hd => ?_, fun l => hN (Sum.inr l) ?_⟩
    · rw [hT', Function.update_idem, Function.update_eq_self_iff.2 hSb'.symm]
    · rcases (hbig (D.opp b)).1 h.symm with h | h | h | h
      · exact hne (congrArg Prod.fst h).symm
      · exact hne (congrArg Prod.fst h).symm
      · have h2 : b.2 + 2 = b.2 := congrArg Prod.snd h
        exact absurd (add_eq_left.1 h2) (by decide)
      · have h2 : b.2 + 2 = b.2 + 1 := congrArg Prod.snd h
        exact absurd (add_left_cancel h2) (by decide)
    · refine hN (D.edgeOf d) ?_
      rintro (h | h)
      · rcases (edgeOf_eq_edgeOf_iff _ _).1 h with rfl | rfl
        · exact hd rfl
        · exact hd (D.dartCircle_edge _ _).symm
      · have hab' : D.dartCircle S.state b = D.dartCircle S.state a :=
          ((hbig b).2 (Or.inr (Or.inr (Or.inl rfl)))).symm
        rcases (edgeOf_eq_edgeOf_iff _ _).1 h with rfl | rfl
        · exact hd hab'
        · exact hd ((D.dartCircle_edge _ _).symm.trans hab')
    · rintro (h | h) <;> exact Sum.inr_ne_inl h

/-- On the chains over the states with the 1-resolution at both corners of the bigon, the map
`KhovanovB.splitOff` at the crossing of `b`, for the circle through `a` and the label `1`, is the
unit map of the cube of circles. -/
theorem splitOff_conj_part (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hne : a.1 ≠ b.1)
    (y : EnhancedState D → R) :
    splitOff R D b.1 a false ((sigmaChains R D).conj (part R a.1 b.1 true true) y) =
      (sigmaChains R D).conj
        (unitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b})
        ((sigmaChains R D).conj (part R a.1 b.1 true true) y) := by
  classical
  funext S
  rw [sigmaChains_conj_unitMap_apply]
  show ∑ T, (sigmaChains R D).conj (part R a.1 b.1 true true) y T *
    (if IsSplitOff D b.1 a false T S then (1 : R) else 0) = _
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T.state a.1 = true ∧ T.state b.1 = true
  · by_cases h : IsSplitOff D b.1 a false T S
    · rw [if_pos h, if_pos ((isSplitOff_iff_unitLift hab hba hoa hob hne hT.1).1 h), mul_one]
    · rw [if_neg h, if_neg fun h' => h ((isSplitOff_iff_unitLift hab hba hoa hob hne hT.1).2 h'),
        mul_zero]
  · rw [sigmaChains_conj_part_apply, if_neg hT, zero_mul, ite_self]

end Bigon

section Resolve

variable {c : D.Crossing} {e : Bool} {k : (D.resolve c e).Crossing} {e' : Bool}

/-- The chains of a diagram smoothed at two crossings are the chains of the diagram over the
states with the given smoothings at the two crossings. -/
theorem mem_range_resolveIncl_comp {f : EnhancedState D → R} :
    f ∈ LinearMap.range (resolveIncl R D c e ∘ₗ resolveIncl R (D.resolve c e) k e') ↔
      ∀ S, f S ≠ 0 → S.state c = e ∧ S.state (PD.skip c k) = e' := by
  constructor
  · rintro ⟨y, rfl⟩ S hS
    have h1 : S.state c = e := (mem_range_resolveIncl R).1 ⟨_, rfl⟩ S hS
    refine ⟨h1, ?_⟩
    rw [LinearMap.comp_apply, resolveIncl_apply, if_pos h1] at hS
    exact (mem_range_resolveIncl R).1 ⟨y, rfl⟩ (S.restrict c e) hS
  · intro h
    obtain ⟨g, rfl⟩ := (mem_range_resolveIncl R).2 fun S hS => (h S hS).1
    obtain ⟨y, rfl⟩ := (mem_range_resolveIncl R (D := D.resolve c e) (c := k) (e := e')).2
      fun x hx => by
        have := (h x.lift (by rwa [resolveIncl_apply_lift])).2
        rwa [EnhancedState.lift_state_skip] at this
    exact ⟨y, rfl⟩

/-- The chains of a diagram smoothed at two crossings form the corresponding part of the cube. -/
theorem range_resolveIncl_comp (a : D.Crossing) (hk : PD.skip c k = a) :
    LinearMap.range (resolveIncl R D c e ∘ₗ resolveIncl R (D.resolve c e) k e') =
      LinearMap.range ((sigmaChains R D).conj (part (Circ := D.Circle) R a c e' e)) := by
  ext f
  rw [mem_range_resolveIncl_comp, hk]
  show _ ↔ f ∈ LinearMap.range
    ((sigmaChains R D).conj (part R (a, (0 : ZMod 4)).1 (c, (0 : ZMod 4)).1 e' e))
  rw [mem_range_sigmaChains_conj_part]
  exact forall_congr' fun S => imp_congr_right fun _ => and_comm

/-- The bigrading of a chain of the diagram smoothed by `1` at a crossing and by `0` at a second
one: the height and the degree go up by one. -/
theorem resolveIncl_comp_mem_bracketPiece_iff (k : (D.resolve c true).Crossing)
    (z : EnhancedState ((D.resolve c true).resolve k false) → R) (i j : ℤ) :
    resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z) ∈
        bracketPiece R D (i + 1) (j + 1) ↔
      z ∈ bracketPiece R ((D.resolve c true).resolve k false) i j := by
  have h1 := resolveIncl_mem_bracketPiece_iff R (D := D) (c := c) (e := true)
    (resolveIncl R (D.resolve c true) k false z) i j
  have h2 := resolveIncl_mem_bracketPiece_iff R (D := D.resolve c true) (c := k) (e := false)
    z i j
  rw [if_pos rfl] at h1
  rw [if_neg Bool.false_ne_true, add_zero, add_zero] at h2
  exact h1.trans h2

/-- The component of the differential of `D` on the chains over the states with the
1-resolution at the first crossing `c` and the 0-resolution at the next crossing is minus the
differential of the diagram smoothed at the two crossings. -/
theorem part_differential_resolveIncl_comp (hD : IsMergeSplit D) (hc : ∀ k', c ≤ k')
    (k : (D.resolve c true).Crossing) (hk : ∀ k', k ≤ k') (a : D.Crossing)
    (hka : PD.skip c k = a) (z : EnhancedState ((D.resolve c true).resolve k false) → R) :
    (sigmaChains R D).conj (part (Circ := D.Circle) R a c false true)
        (differential R D (resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z))) =
      -(resolveIncl R D c true (resolveIncl R (D.resolve c true) k false
        (differential R ((D.resolve c true).resolve k false) z))) := by
  funext T
  have hpart : ∀ f : EnhancedState D → R,
      (sigmaChains R D).conj (part (Circ := D.Circle) R a c false true) f T =
        if T.state a = false ∧ T.state c = true then f T else 0 := fun f => rfl
  rw [hpart, Pi.neg_apply]
  by_cases hT : T.state a = false ∧ T.state c = true
  · have hT' : (T.restrict c true).state k = false := by
      show T.state (PD.skip c k) = false
      rw [hka]
      exact hT.1
    rw [if_pos hT, differential_resolveIncl_apply_of_first R hD hc _ hT.2, if_pos rfl,
      neg_one_mul, resolveIncl_apply, if_pos hT.2, resolveIncl_apply, if_pos hT.2,
      differential_resolveIncl_apply_of_first R (hD.resolve c true) hk z hT',
      if_neg Bool.false_ne_true, one_mul]
  · rw [if_neg hT, resolveIncl_apply]
    by_cases h1 : T.state c = true
    · rw [if_pos h1, resolveIncl_apply, if_neg, neg_zero]
      show ¬ T.state (PD.skip c k) = false
      rw [hka]
      exact fun h2 => hT ⟨h2, h1⟩
    · rw [if_neg h1, neg_zero]

/-- Every chain is a sum of chains of fixed height and degree. -/
theorem iSup_bracketPiece : ⨆ q : ℤ × ℤ, bracketPiece R D q.1 q.2 = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ => ?_
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun S _ => ?_
  refine Submodule.mem_iSup_of_mem (S.height, S.qDegree) fun T hT => ?_
  have hTS : T = S := by
    by_contra h
    exact hT (Pi.single_eq_of_ne h _)
  rw [hTS]
  exact ⟨rfl, rfl⟩

end Resolve

section Sign

/-- The sign of a crossing, read at any of its darts. -/
theorem sign_eq_of_dart (o : D.Orientation) (d : D.Dart) :
    D.sign o d.1 = if (o.out d == o.out (D.rot d)) != D.isOver (D.rot d) then 1 else -1 := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → (∀ j, g (j + 1) = !g j) →
      ∀ r, ((f r == f (r + 1)) != g (r + 1)) = ((f 0 == f 1) != g 1) := by decide
  obtain ⟨c, r⟩ := d
  have h := key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) (fun j => o.out_opp (c, j))
    (fun j => D.isOver_rot c j) r
  unfold PD.sign PD.oddOver
  show _ = if (o.out (c, r) == o.out (c, r + 1)) != D.isOver (c, r + 1) then (1 : ℤ) else -1
  rw [h]

/-- The two crossings of a bigon have opposite signs, for every orientation. -/
theorem sign_bigon (o : D.Orientation) {a b : D.Dart} (hab : D.edge (D.rot a) = b)
    (hba : D.edge (D.rot b) = a) (hoa : D.isOver a = true) (hob : D.isOver b = false) :
    D.sign o b.1 = -D.sign o a.1 := by
  have h1 : o.out b = !o.out (D.rot a) := by rw [← hab, o.out_edge]
  have h2 : o.out a = !o.out (D.rot b) := by rw [← hba, o.out_edge]
  have h3 : D.isOver (D.rot a) = false := by
    have := D.isOver_rot a.1 a.2
    rw [hoa] at this
    exact this
  have h4 : D.isOver (D.rot b) = true := by
    have := D.isOver_rot b.1 b.2
    rw [hob] at this
    exact this
  rw [sign_eq_of_dart o a, sign_eq_of_dart o b, h1, h2, h3, h4]
  cases o.out (D.rot a) <;> cases o.out (D.rot b) <;> decide

/-- Counting the indices with a property among `n + 2` indices: the first two, and the others. -/
theorem card_filter_add_two {n m : ℕ} (hm : m = n + 2) (P : Fin m → Prop) [DecidablePred P]
    (Q : Fin n → Prop) [DecidablePred Q]
    (h : ∀ (k : Fin n) (k' : Fin m), (k' : ℕ) = k + 2 → (P k' ↔ Q k)) (c₀ c₁ : Fin m)
    (h₀ : (c₀ : ℕ) = 0) (h₁ : (c₁ : ℕ) = 1) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter Q).card + (if P c₀ then 1 else 0) + (if P c₁ then 1 else 0) := by
  subst hm
  have e0 : c₀ = 0 := Fin.ext h₀
  have e1 : c₁ = Fin.succ 0 := Fin.ext h₁
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1]
  have : ∑ k : Fin n, (if P k.succ.succ then 1 else 0) = ∑ k : Fin n, if Q k then 1 else 0 :=
    Finset.sum_congr rfl fun k _ => by
      rw [if_congr (h k k.succ.succ rfl) rfl rfl]
  rw [this]
  omega

/-- The position among `n` indices of the index `k` among those left after the first index has
been removed. -/
theorem skip_val_of_eq_zero {n : ℕ} (c : Fin n) (k : Fin (n - 1)) (hc : (c : ℕ) = 0) :
    ((PD.skip c k : Fin n) : ℕ) = k + 1 := by
  rw [PD.skip_val]
  split_ifs <;> omega

/-- The position among `n` indices of the index `k` among those left after the first index has
been removed twice. -/
theorem skip_skip_val_of_eq_zero {n : ℕ} (c : Fin n) (c' : Fin (n - 1)) (k : Fin (n - 1 - 1))
    (hc : (c : ℕ) = 0) (hc' : (c' : ℕ) = 0) : ((PD.skip c (PD.skip c' k) : Fin n) : ℕ) = k + 2 := by
  rw [PD.skip_val, PD.skip_val]
  split_ifs <;> omega

/-- The numbers of positive and of negative crossings of a diagram with a bigon at its first two
crossings: one more of each than in the diagram with the two crossings smoothed, for
orientations that agree at the other crossings. -/
theorem card_sign_bigon {a b : D.Dart} (hab : D.edge (D.rot a) = b)
    (hba : D.edge (D.rot b) = a) (hoa : D.isOver a = true) (hob : D.isOver b = false)
    (hb : (b.1 : ℕ) = 0) (ha : (a.1 : ℕ) = 1) (a' : (D.resolve b.1 true).Crossing)
    (ha' : (a' : ℕ) = 0) (o' : D.Orientation)
    (o : ((D.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing)
      (r : ZMod 4), (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r)) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o' c = ε).card =
      (Finset.univ.filter fun c : Fin ((D.resolve b.1 true).resolve a' false).numCrossings =>
        ((D.resolve b.1 true).resolve a' false).sign o c = ε).card + 1 := by
  have hn : D.numCrossings = ((D.resolve b.1 true).resolve a' false).numCrossings + 2 := by
    show D.numCrossings = D.numCrossings - 1 - 1 + 2
    have := a.1.isLt
    omega
  have hsign : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing),
      (k' : ℕ) = k + 2 → D.sign o' k' = ((D.resolve b.1 true).resolve a' false).sign o k := by
    intro k k' hk
    have hskip : PD.skip b.1 (PD.skip a' k) = k' :=
      Fin.ext ((skip_skip_val_of_eq_zero b.1 a' k hb ha').trans hk.symm)
    have hover : ((D.resolve b.1 true).resolve a' false).oddOver k = D.oddOver k' := by
      show D.isOver (PD.skip b.1 (PD.skip a' k), 1) = D.isOver (k', 1)
      rw [hskip]
    unfold PD.sign
    rw [hover, ho k k' 0 hk, ho k k' 1 hk]
  have key := card_filter_add_two hn (fun c => D.sign o' c = ε)
    (fun c => ((D.resolve b.1 true).resolve a' false).sign o c = ε)
    (fun k k' hk => by rw [hsign k k' hk]) b.1 a.1 hb ha
  rw [key, sign_bigon o' hab hba hoa hob]
  have hs : D.sign o' a.1 = 1 ∨ D.sign o' a.1 = -1 := by
    unfold PD.sign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hs with hs | hs <;> rcases hε with rfl | rfl <;> rw [hs] <;> simp

end Sign

end KhovanovB
