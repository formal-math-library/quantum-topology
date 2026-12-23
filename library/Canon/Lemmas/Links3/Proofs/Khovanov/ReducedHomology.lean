import Canon.Bridge.Proofs.LinkHomology.CodeChains
import Canon.Khovanov.Reduced
import Canon.Khovanov.ReducedComplex
import Canon.Other.Proofs.LinkHomology.Khovanov.Reduced

/-!
# Reduced Khovanov homology of the two codes of link diagrams

A marked point of a code `Canon.LinkDiagram` lies at a slot of a crossing or on a circle without
crossings; an official marked point is an arc.  On planar codes, which up to relabelling are all
official ones, the slots at the two ends of an arc are the marked points on it, and the reduced
complexes correspond: the signs of the two cubes differ by a sign of each state, and the chain
group of bidegree `(i, j)` is the part of degree `j + 1 - n₊ + 2 n₋` of the official chain group of
height `i + n₋`.  So the reduced homologies are isomorphic, in the same bidegrees.

## Main results

* `Published3.Links.ReducedKhovanov.pointEdge_surjective`, `pointEdge_eq_iff`,
  `circleEquiv_circleOf`: the marked points and their circles.
* `Published3.Links.ReducedKhovanov.chainsEquiv`, `chainsEquiv_differential`: the chain groups,
  with their differentials.
* `Published3.Links.ReducedKhovanov.homologyEquiv`, `homologyEquiv_mk`: the homology groups.
-/

noncomputable section

namespace Published3.Links.ReducedKhovanov

open Diagram Diagram.PD Canon.LinkHomology KhovanovB

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-! ### Marked points -/

/-- Every arc is the arc of a marked point. -/
theorem pointEdge_surjective : Function.Surjective (pointEdge D h) := by
  intro z
  induction z using (ofUnoriented D.toUnorientedDiagram h).edge_cases with
  | dart d => exact ⟨.inl d, rfl⟩
  | loop l => exact ⟨.inr l, rfl⟩

/-- Two marked points are on one arc exactly when they are equal or at its two ends. -/
theorem pointEdge_eq_iff (p q : MarkedPoint D.toUnorientedDiagram) :
    pointEdge D h p = pointEdge D h q ↔
      q = p ∨ ∃ x, p = .inl x ∧ q = .inl (D.edge x) := by
  rcases p with x | i <;> rcases q with y | j
  · refine Sum.inl_injective.eq_iff.trans (Quotient.eq.trans ?_)
    refine ((ofUnoriented D.toUnorientedDiagram h).edgeSetoid_iff x y).trans ?_
    refine or_congr Sum.inl_injective.eq_iff.symm ⟨fun hy => ⟨x, rfl, congrArg _ hy⟩, ?_⟩
    rintro ⟨_, hx, hy⟩
    cases hx
    exact Sum.inl.inj hy
  · refine iff_of_false Sum.inl_ne_inr ?_
    rintro (hq | ⟨_, -, hq⟩) <;> cases hq
  · refine iff_of_false Sum.inr_ne_inl ?_
    rintro (hq | ⟨_, hp, -⟩)
    exacts [Sum.inl_ne_inr hq, Sum.inr_ne_inl hp]
  · refine Sum.inr_injective.eq_iff.trans ⟨fun hij => Or.inl (congrArg _ hij.symm), ?_⟩
    rintro (hq | ⟨_, hp, -⟩)
    exacts [(Sum.inr.inj hq).symm, absurd hp Sum.inr_ne_inl]

/-- The circle that carries a marked point in a state is the circle through its arc. -/
theorem circleEquiv_circleOf (p : MarkedPoint D.toUnorientedDiagram)
    (s : (ofUnoriented D.toUnorientedDiagram h).State) :
    circleEquivOfUnoriented D.toUnorientedDiagram h s
        ((ofUnoriented D.toUnorientedDiagram h).circleOf s (pointEdge D h p)) =
      markedCircle p (trueSet s) := by
  rcases p with d | l
  · exact ((Equiv.symm_apply_eq _).1
      (circleEquivOfUnoriented_symm_circleThrough D.toUnorientedDiagram h s d)).symm
  · exact ((Equiv.symm_apply_eq _).1
      (circleEquivOfUnoriented_symm_inr D.toUnorientedDiagram h s l)).symm

/-- The marked circle of a generator carries the label `1` exactly when that of the enhanced
state does. -/
theorem label_markedCircle_eq_one_iff (p : MarkedPoint D.toUnorientedDiagram)
    (S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)) :
    (generatorEquiv _ h S).label (markedCircle p (generatorEquiv _ h S).state) = .one ↔
      S.label ((ofUnoriented D.toUnorientedDiagram h).circleOf S.state (pointEdge D h p)) =
        false := by
  have key : ∀ b, labelEquiv b = .one ↔ b = false := fun b => by cases b <;> simp [labelEquiv]
  exact (iff_of_eq (congrArg (fun C => labelEquiv (S.label C) = .one)
    ((Equiv.symm_apply_eq _).2 (circleEquiv_circleOf D h p S.state).symm))).trans (key _)

/-! ### Differentials -/

universe u

variable (R : Type u) [CommRing R]

/-- The sign between the two cubes at a state. -/
def sign {E : Canon.UnorientedDiagram} {hE : E.IsPlanar}
    (S : EnhancedState (ofUnoriented E hE)) : Rˣ :=
  (-1) ^ (trueSet S.state).card.choose 2

/-- Up to the signs of the states, the differential of the bracket has the official incidence
numbers as its entries. -/
theorem sign_mul_khovanovDifferential (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)) :
    sign R S * khovanovDifferential R D v (generatorEquiv _ h S) =
      ∑ T, sign R T * v (generatorEquiv _ h T) * (incidence _ T S : R) := by
  have hσ : ∀ T : EnhancedState (ofUnoriented D.toUnorientedDiagram h),
      (sign R T : R) = (stateTwist _ h T : ℤ) := fun T => by simp [sign, stateTwist]
  have hcast : ∀ g g' : KhovanovGenerator D.toUnorientedDiagram,
      KhovanovGenerator.differentialCoeff (0 : R) 0 g g' =
        (KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' : ℤ) := fun g g' => by
    simp only [KhovanovGenerator.differentialCoeff, Int.cast_sum]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp [Canon.LinkHomology.cast_edgeCoeff]
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (generatorEquiv _ h)]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hd := congrArg (Int.cast : ℤ → R) (differentialCoeff_generatorEquiv _ h T S)
  push_cast at hd
  rw [hcast, hσ, hσ]
  linear_combination v (generatorEquiv D.toUnorientedDiagram h T) * hd

/-- For a chain supported on the generators with a property, the terms of the differential are
those of the enhanced states that have the corresponding property. -/
theorem sign_mul_khovanovDifferential_of_supported (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (Q : EnhancedState (ofUnoriented D.toUnorientedDiagram h) → Prop) [Fintype {T // Q T}]
    (hv : ∀ T, ¬ Q T → v (generatorEquiv _ h T) = 0)
    (S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)) :
    sign R S * khovanovDifferential R D v (generatorEquiv _ h S) =
      ∑ T : {T // Q T}, sign R T.1 * v (generatorEquiv _ h T.1) * (incidence _ T.1 S : R) := by
  classical
  rw [sign_mul_khovanovDifferential, ← Finset.sum_filter_of_ne (p := Q)]
  · exact Finset.sum_subtype _ (fun T => by simp) _
  · intro T _ hT
    by_contra hQ
    exact hT (by rw [hv T hQ, mul_zero, zero_mul])

/-- The functions supported on the generators with a property are the functions on the enhanced
states that have the corresponding property; the coefficients agree up to the signs of the
states. -/
def supportedEquiv {E : Canon.UnorientedDiagram} (hE : E.IsPlanar) (P : KhovanovGenerator E → Prop)
    (Q : EnhancedState (ofUnoriented E hE) → Prop) (hPQ : ∀ S, P (generatorEquiv E hE S) ↔ Q S) :
    supportedChains R E P ≃ₗ[R] ({S // Q S} → R) := by
  classical
  exact
  { toFun := fun v S => sign R S.1 * v.1 (generatorEquiv E hE S.1)
    map_add' := fun v w => funext fun S => mul_add _ _ _
    map_smul' := fun a v => funext fun S => mul_left_comm _ _ _
    invFun := fun w =>
      ⟨fun g => if hg : P g then ↑(sign R ((generatorEquiv E hE).symm g))⁻¹ *
          w ⟨(generatorEquiv E hE).symm g, (hPQ _).1 (by rwa [Equiv.apply_symm_apply])⟩ else 0,
        fun _ hg => dif_neg hg⟩
    left_inv := fun v => Subtype.ext <| funext fun g => by
      by_cases hg : P g
      · exact (dif_pos hg).trans (by simp)
      · exact (dif_neg hg).trans (v.2 g hg).symm
    right_inv := fun w => funext fun S => by
      refine (congrArg _ (dif_pos ((hPQ _).2 S.2))).trans ?_
      simp }

/-! ### Chain groups -/

variable (p : MarkedPoint D.toUnorientedDiagram)

/-- The generators of the reduced chain group of homological degree `r - n₋` and quantum degree `j`
are the enhanced states of height `r` and degree `j + 1 - n₊ + 2 n₋` whose marked circle carries
the label `1`. -/
theorem isReducedGenerator_iff (r j : ℤ)
    (S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)) :
    ((generatorEquiv _ h S).homologicalDegree (D := D) = r - D.numNegative ∧
        (generatorEquiv _ h S).quantumDegree (D := D) = j + 1 ∧
        (generatorEquiv _ h S).label (markedCircle p (generatorEquiv _ h S).state) = .one) ↔
      S.label ((ofUnoriented D.toUnorientedDiagram h).circleOf S.state (pointEdge D h p)) =
          false ∧
        S.height = r ∧ S.qDegree = j + 1 - D.numPositive + 2 * D.numNegative := by
  have hh : (generatorEquiv _ h S).bracketHeight = S.height := rfl
  rw [label_markedCircle_eq_one_iff, KhovanovGenerator.homologicalDegree,
    KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv, hh]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₃, by omega, by omega⟩
  · rintro ⟨h₃, h₁, h₂⟩
    exact ⟨by omega, by omega, h₃⟩

/-- **The reduced chain groups agree**: the group of homological degree `r - n₋` and quantum degree
`j` is the part of degree `j + 1 - n₊ + 2 n₋` of the official chain group of height `r`. -/
def chainsEquiv (r j : ℤ) : reducedKhovanovChains R D p (r - D.numNegative) j ≃ₗ[R]
    reducedChainsPart R (ofUnoriented D.toUnorientedDiagram h) (pointEdge D h p) r
      (j + 1 - D.numPositive + 2 * D.numNegative) :=
  supportedEquiv R h _ _ (isReducedGenerator_iff D h p r j)

/-- The coefficients of corresponding chains agree up to the signs of the states. -/
theorem chainsEquiv_apply (r j : ℤ) (v : reducedKhovanovChains R D p (r - D.numNegative) j) (S) :
    chainsEquiv D h R p r j v S = sign R S.1 * v.1 (generatorEquiv _ h S.1) :=
  rfl

/-- The reduced differential takes the values of the differential at the generators whose marked
circle carries the label `1`, and vanishes at the others. -/
theorem reducedDifferential_generatorEquiv (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)) :
    Canon.LinkHomology.reducedDifferential R D p v (generatorEquiv _ h S) =
      if S.label ((ofUnoriented D.toUnorientedDiagram h).circleOf S.state (pointEdge D h p)) =
        false then khovanovDifferential R D v (generatorEquiv _ h S) else 0 := by
  rw [← if_congr (label_markedCircle_eq_one_iff D h p S) rfl rfl]
  simp only [Canon.LinkHomology.reducedDifferential, LinearMap.pi_apply]
  split <;> rfl

/-- **The differentials of the reduced chain groups agree.** -/
theorem chainsEquiv_differential (r j : ℤ)
    (v : reducedKhovanovChains R D p (r - D.numNegative) j) :
    ∃ w : reducedKhovanovChains R D p (r + 1 - D.numNegative) j,
      w.1 = Canon.LinkHomology.reducedDifferential R D p v.1 ∧
      reducedChainDifferential R _ (pointEdge D h p) r
          (DirectSum.lof R ℤ _ _ (chainsEquiv D h R p r j v)) =
        DirectSum.lof R ℤ _ _ (chainsEquiv D h R p (r + 1) j w) := by
  have hv : ∀ T, ¬ _ → v.1 (generatorEquiv _ h T) = 0 := fun T hT =>
    v.2 _ (mt (isReducedGenerator_iff D h p r j T).1 hT)
  have hd := sign_mul_khovanovDifferential_of_supported D h R v.1 _ hv
  refine ⟨⟨Canon.LinkHomology.reducedDifferential R D p v.1, fun g hg => ?_⟩, rfl, ?_⟩
  · obtain ⟨S, rfl⟩ := (generatorEquiv D.toUnorientedDiagram h).surjective g
    replace hg := mt (isReducedGenerator_iff D h p (r + 1) j S).2 hg
    rw [reducedDifferential_generatorEquiv]
    split_ifs with hone
    · refine (sign R S).mul_right_eq_zero.1 ((hd S).trans (Finset.sum_eq_zero fun T _ => ?_))
      have h0 : incidence _ T.1 S = 0 := by
        by_contra hne
        obtain ⟨h₁, h₂⟩ := incidence_ne_zero (ofUnoriented D.toUnorientedDiagram h).isPlanar hne
        exact hg ⟨hone, h₁.trans (congrArg (· + 1) T.2.2.1), h₂.trans T.2.2.2⟩
      rw [h0, Int.cast_zero, mul_zero]
    · rfl
  · refine (DirectSum.lmap_lof _ _ _).trans (congrArg _ (funext fun S => ?_))
    refine Eq.trans ?_ ((hd S.1).symm.trans (congrArg _ ?_))
    · rfl
    · exact ((reducedDifferential_generatorEquiv D h R p v.1 S.1).trans (if_pos S.2.1)).symm

/-! ### Homology -/

/-- The chains on the generators whose marked circle carries the label `1` are the chains of the
official reduced complex. -/
def markedEquiv :
    supportedChains R D.toUnorientedDiagram (fun g => g.label (markedCircle p g.state) = .one) ≃ₗ[R]
      (ReducedState (ofUnoriented D.toUnorientedDiagram h) (pointEdge D h p) → R) :=
  supportedEquiv R h (fun g => g.label (markedCircle p g.state) = .one) _
    (label_markedCircle_eq_one_iff D h p)

/-- The chains of the official reduced complex as chains on all generators. -/
def extend : (ReducedState (ofUnoriented D.toUnorientedDiagram h) (pointEdge D h p) → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R) :=
  Submodule.subtype _ ∘ₗ (markedEquiv D h R p).symm.toLinearMap

/-- The coefficients of corresponding chains agree up to the signs of the states. -/
theorem sign_mul_extend (w) (S : ReducedState (ofUnoriented D.toUnorientedDiagram h)
    (pointEdge D h p)) : sign R S.1 * extend D h R p w (generatorEquiv _ h S.1) = w S :=
  congrFun ((markedEquiv D h R p).apply_symm_apply w) S

/-- The chains vanish at the generators whose marked circle carries the label `x`. -/
theorem extend_eq_zero (w) {S : EnhancedState (ofUnoriented D.toUnorientedDiagram h)}
    (hS : ¬ S.label ((ofUnoriented D.toUnorientedDiagram h).circleOf S.state (pointEdge D h p)) =
      false) : extend D h R p w (generatorEquiv _ h S) = 0 :=
  ((markedEquiv D h R p).symm w).2 _ (mt (label_markedCircle_eq_one_iff D h p S).1 hS)

/-- The differentials of the reduced complexes agree. -/
theorem extend_reducedDifferential (w) :
    extend D h R p (KhovanovB.reducedDifferential R _ _ w) =
      Canon.LinkHomology.reducedDifferential R D p (extend D h R p w) := by
  funext g
  obtain ⟨S, rfl⟩ := (generatorEquiv D.toUnorientedDiagram h).surjective g
  rw [reducedDifferential_generatorEquiv]
  split_ifs with hone
  · refine (sign R S).isUnit.mul_left_cancel ?_
    refine Eq.trans ?_ (sign_mul_khovanovDifferential_of_supported D h R _ _
      (fun T hT => extend_eq_zero D h R p w hT) S).symm
    refine (sign_mul_extend D h R p _ ⟨S, hone⟩).trans (Finset.sum_congr rfl fun T _ => ?_)
    exact congrArg (· * _) (sign_mul_extend D h R p w T).symm
  · exact extend_eq_zero D h R p _ hone

/-- The chains of corresponding bidegrees agree. -/
theorem map_extend_reducedPiece (i j : ℤ) :
    (reducedPiece R _ (pointEdge D h p) (i + D.numNegative)
      (j - D.numPositive + 2 * D.numNegative)).map (extend D h R p) =
      reducedKhovanovChains R D p i j := by
  have hiff := isReducedGenerator_iff D h p (i + D.numNegative) j
  rw [add_sub_cancel_right] at hiff
  refine Submodule.ext fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨w, hw, rfl⟩ g hg
    obtain ⟨S, rfl⟩ := (generatorEquiv D.toUnorientedDiagram h).surjective g
    by_cases hS : S.label ((ofUnoriented D.toUnorientedDiagram h).circleOf S.state
        (pointEdge D h p)) = false
    · refine (sign R S).mul_right_eq_zero.1 ((sign_mul_extend D h R p w ⟨S, hS⟩).trans ?_)
      by_contra hne
      have hdeg := hw ⟨S, hS⟩ hne
      dsimp only at hdeg
      exact hg ((hiff S).2 ⟨hS, hdeg.1, by omega⟩)
    · exact extend_eq_zero D h R p w hS
  · let v' : supportedChains R D.toUnorientedDiagram fun g =>
      g.label (markedCircle p g.state) = .one := ⟨v, fun g hg => hv g fun hP => hg hP.2.2⟩
    refine ⟨markedEquiv D h R p v', fun S hS => ?_,
      congrArg Subtype.val ((markedEquiv D h R p).symm_apply_apply v')⟩
    have hne : v (generatorEquiv _ h S.1) ≠ 0 := fun h0 => hS ((congrArg _ h0).trans (mul_zero _))
    obtain ⟨-, h₁, h₂⟩ := (hiff S.1).1 (not_not.1 fun hP => hne (hv _ hP))
    exact ⟨h₁, by omega⟩

/-- A linear injection that commutes with two differentials and carries two groups of chains to two
others induces an isomorphism of the homology groups. -/
def subquotientEquiv {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f) {d : N →ₗ[R] N} {d' : M →ₗ[R] M}
    (hd : ∀ n, f (d n) = d' (f n)) {P P₁ : Submodule R N} {Q Q₁ : Submodule R M}
    (hP : P.map f = Q) (hP₁ : P₁.map f = Q₁) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (P₁.map d).comap (LinearMap.ker d ⊓ P).subtype) ≃ₗ[R]
      ↥(Q ⊓ LinearMap.ker d') ⧸ (Q₁.map d').comap (Q ⊓ LinearMap.ker d').subtype := by
  have hker : (LinearMap.ker d ⊓ P).map f = Q ⊓ LinearMap.ker d' := by
    subst hP
    refine Submodule.ext fun m => ⟨?_, ?_⟩
    · rintro ⟨n, ⟨hn, hnP⟩, rfl⟩
      exact ⟨⟨n, hnP, rfl⟩, (hd n).symm.trans ((congrArg f hn).trans (map_zero f))⟩
    · rintro ⟨⟨n, hnP, rfl⟩, hn⟩
      exact ⟨n, ⟨hf (((hd n).trans hn).trans (map_zero f).symm), hnP⟩, rfl⟩
  refine Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective f hf _).trans (LinearEquiv.ofEq _ _ hker)) ?_
  subst hP₁
  refine Submodule.ext fun m => ⟨?_, ?_⟩
  · rintro ⟨n, ⟨k, hk, hkn⟩, rfl⟩
    exact ⟨f k, ⟨k, hk, rfl⟩, (hd k).symm.trans (congrArg f hkn)⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hkm⟩
    obtain ⟨n, rfl⟩ := ((Submodule.equivMapOfInjective f hf _).trans
      (LinearEquiv.ofEq _ _ hker)).surjective m
    exact ⟨n, ⟨k, hk, hf ((hd k).trans hkm)⟩, rfl⟩

/-- **The reduced Khovanov homologies agree** in every bidegree, for a planar code with a marked
point: corresponding classes are represented by corresponding cycles. -/
def homologyEquiv (i j : ℤ) :
    reducedHomology R _ (ofLinkOrientation D h) (pointEdge D h p) i j ≃ₗ[R]
      reducedKhovanovHomology R D p i j :=
  subquotientEquiv R (extend D h R p)
    (Subtype.val_injective.comp (markedEquiv D h R p).symm.injective)
    (extend_reducedDifferential D h R p)
    (by
      rw [card_sign_eq_neg_one_ofLinkOrientation, card_sign_eq_one_ofLinkOrientation]
      exact map_extend_reducedPiece D h R p i j)
    (by
      rw [card_sign_eq_neg_one_ofLinkOrientation, card_sign_eq_one_ofLinkOrientation,
        add_sub_right_comm]
      exact map_extend_reducedPiece D h R p (i - 1) j)

/-- The isomorphism takes the class of a cycle to the class of the corresponding cycle. -/
theorem homologyEquiv_mk (i j : ℤ) (z : ↥(LinearMap.ker (KhovanovB.reducedDifferential R _ _) ⊓ _)) :
    ∃ z' : reducedKhovanovCycles R D p i j, z'.1 = extend D h R p z.1 ∧
      homologyEquiv D h R p i j (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  ⟨_, rfl, rfl⟩

end Published3.Links.ReducedKhovanov
