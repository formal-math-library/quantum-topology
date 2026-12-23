import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.KhovanovRozansky.KinkMove

/-!
# The step map of a first Reidemeister move

When the marks are erased, the inclusion of the arc inside in the crossing of a kink takes cycles
over zero to boundaries.  So it induces a map of link homology, which is the map of homology of an
isomorphism assigned to the move.

## Main results

* `KhovanovRozansky.KinkMove.exists_induces_moveMap`: the map of homology of the move.
* `KhovanovRozansky.KinkMove.exists_induces_assigned`: an assigned map of the matching of the move
  induces a morphism.
-/

noncomputable section

open MatrixFactorization
open scoped DirectSum

namespace KhovanovRozansky.KinkMove

variable {n : ℕ}

/-- The value at which the two marks of the boundary are one variable. -/
def joinBoundary : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun _ => Polynomial.X

/-- The polynomial of the arc between the marks of the boundary at one variable. -/
theorem joinBoundary_arcPoly (a b : Fin 2) :
    joinBoundary (arcPoly n (MvPolynomial.X a) (MvPolynomial.X b)) =
      Polynomial.C ((n : ℚ) + 1) * Polynomial.X ^ n := by
  rw [show joinBoundary (arcPoly n _ _) = _ from map_arcPoly joinBoundary.toRingHom n _ _]
  simp [joinBoundary, arcPoly_diagonal]

/-! ### The minimal markings -/

/-- The circle is the one factor of its minimal marking. -/
theorem minimal_circle_position : ∀ r : (minimalMarking circle).Position,
    r = .inr (.inr (Fin.cast (by decide +kernel) (0 : Fin 1))) := by
  rintro (c | a | q)
  · exact c.elim0
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · refine congrArg (fun q => Sum.inr (Sum.inr q)) (Fin.ext ?_)
    have h : (minimalMarking circle).marklessLoops.length = 1 := by decide +kernel
    have := q.isLt
    simp only [Fin.val_cast, Fin.val_zero]
    omega

/-- The power of `X` in a basis element of the minimal marking of the circle. -/
def power (μ : (minimalMarking circle).Index n) : Fin n :=
  μ (.inr (.inr (Fin.cast (by decide +kernel) (0 : Fin 1))))

/-- The basis element of a power of `X`. -/
def powerIndex (k : Fin n) : (minimalMarking circle).Index n
  | .inl c => c.elim0
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr _) => k

/-- The basis elements are the powers. -/
def powerEquiv : (minimalMarking circle).Index n ≃ Fin n where
  toFun := power
  invFun := powerIndex
  left_inv μ := funext fun r => by rw [minimal_circle_position r]; rfl
  right_inv k := rfl

/-- The exponent of a basis element is its power. -/
theorem loopExponent_circle (μ : (minimalMarking circle).Index n) :
    LinkMarking.loopExponent n μ = Finsupp.single (0 : Fin 1) (power μ : ℕ) := by
  refine Finsupp.ext fun l => ?_
  obtain ⟨q, hq⟩ := (LinkMarking.get_marklessLoops_bijective (X := circle)).2 l
  subst hq
  rw [LinkMarking.loopExponent_get]
  obtain rfl : q = Fin.cast (by decide +kernel) (0 : Fin 1) :=
    Sum.inr_injective (Sum.inr_injective (minimal_circle_position (.inr (.inr q))))
  exact (Finsupp.single_eq_same).symm

/-- The parity and the degrees of a power. -/
theorem degrees_power (μ : (minimalMarking circle).Index n) :
    ∑ r, LinkMarking.genParity n ((minimalMarking circle).kind r) (μ r) = 1 ∧
      ∑ r, LinkMarking.genHeight n ((minimalMarking circle).kind r) (μ r) = 0 ∧
      ∑ r, LinkMarking.genDeg n ((minimalMarking circle).kind r) (μ r) =
        2 * ((power μ : ℕ) : ℤ) + 1 - n := by
  have h : ∀ {M : Type} [AddCommMonoid M] (F : (minimalMarking circle).Position → M),
      ∑ r, F r = F (.inr (.inr (Fin.cast (by decide +kernel) (0 : Fin 1)))) := fun F =>
    Fintype.sum_eq_single _ fun r hr => absurd (minimal_circle_position r) hr
  rw [h, h, h]
  exact ⟨rfl, rfl, rfl⟩

/-- The surviving element over a power has `1` outside and the odd generator inside. -/
theorem survivor_circle (μ : (minimalMarking circle).Index n) :
    circleMarks.survivor n (fun _ => two_pos) μ = circleIndex n 0 1 := by
  have h : ∀ i, circleMarks.IsClosingArc (circleArc i) ↔ i = 1 := fun i => by
    constructor
    · rintro ⟨l, first, last, hf, hl, he⟩
      have hl' : (last : ℕ) + 1 = 2 := hl
      by_contra hi
      obtain rfl : i = 0 := by omega
      rw [linkArcs_get.1] at he
      have h' := congrArg (fun p => (circleMarkNumber p.1 : ℕ)) he
      simp [circleMark, circleMarkNumber, Marking.loopMark] at h'
      omega
    · rintro rfl
      exact ⟨(0 : Fin 1), (0 : Fin 2), (1 : Fin 2), rfl, rfl, rfl⟩
  funext r
  obtain ⟨i, rfl⟩ := circle_position r
  by_cases hi : i = 1
  · subst hi
    exact if_pos ((h 1).2 rfl)
  · refine (if_neg (mt (h i).1 hi)).trans ?_
    obtain rfl : i = 0 := by omega
    rfl

/-- An erased chain of the circle: the coefficients of its coordinate with `1` outside, at one
variable. -/
theorem forget_circle (v : circleMarks.Chain n) (μ : (minimalMarking circle).Index n) :
    circleMarks.forget n v μ =
      MvPolynomial.C ((joinBoundary (circleCoord n 0 v 1)).coeff (power μ : ℕ)) := by
  have h : circleMarks.collapse = ((Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) :
      Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin circle.1.loops)
        (MvPolynomial (minimalMarking circle).MarkVar ℚ)).comp
      joinBoundary).comp circleRing.toAlgHom := by
    refine MvPolynomial.algHom_ext fun x => ?_
    obtain ⟨r, rfl⟩ := circle_mark x
    simp [LinkMarking.collapse, circleMark, joinBoundary, circleRing]
  rw [LinkMarking.forget_apply (m := circleMarks) (fun _ => two_pos), survivor_circle,
    loopExponent_circle, h]
  simp only [AlgHom.comp_apply]
  change MvPolynomial.coeff _ (Polynomial.aeval _ (joinBoundary (circleCoord n 0 v 1))) = _
  induction joinBoundary (circleCoord n 0 v 1) using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial a b =>
    simp [Polynomial.aeval_monomial, Polynomial.coeff_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, (Finsupp.single_injective _).eq_iff, apply_ite MvPolynomial.C]

/-- The mark at the outside of the kink when the marks are erased. -/
def outerVariable : (minimalMarking kink).MarkVar :=
  (minimalMarking kink).arcMark _ ⟨.inl (crossing, 3), by decide +kernel⟩
    ⟨0, minimalMarking_marks_pos kink ⟨.inl (crossing, 3), by decide +kernel⟩⟩

/-- The surviving element over a basis element of the minimal marking of the kink. -/
theorem survivor_kink (μ : (minimalMarking kink).Index n) :
    kinkMarks.survivor n (fun l => l.elim0) μ = kinkIndex n (μ (.inl crossing)) 0 := by
  funext r
  rcases kink_position r with rfl | rfl
  · rfl
  · exact if_neg fun ⟨l, _⟩ => l.elim0

/-- Erasing the marks of the kink makes the two marks of the boundary one variable. -/
theorem collapse_incl (s : MvPolynomial (Fin 2) ℚ) :
    kinkMarks.collapse (MvPolynomial.rename boundary s) =
      MvPolynomial.C (Polynomial.aeval (MvPolynomial.X outerVariable) (joinBoundary s)) := by
  suffices h : kinkMarks.collapse.comp (MvPolynomial.rename boundary) =
      ((Algebra.ofId (MvPolynomial (minimalMarking kink).MarkVar ℚ)
        (MvPolynomial (Fin kink.1.loops)
          (MvPolynomial (minimalMarking kink).MarkVar ℚ))).restrictScalars ℚ).comp
        ((Polynomial.aeval (MvPolynomial.X outerVariable)).comp joinBoundary) from
    AlgHom.congr_fun h s
  refine MvPolynomial.algHom_ext fun r => ?_
  simp [LinkMarking.collapse, boundary, outerMark, Marking.arcMark, joinBoundary, outerVariable]

/-! ### Cycles of the circle -/

/-- The coordinate without the odd generator inside of a cycle vanishes at one variable. -/
theorem joinBoundary_cycle {v : circleMarks.Chain n}
    (hv : circleMarks.factorDifferential n v = 0) :
    joinBoundary (circleCoord n 0 v 0) = 0 := by
  have h := congrFun (congrArg (circleCoord n 0) hv) 1
  rw [circleCoord_factorDifferential] at h
  have h' := congrArg joinBoundary h
  simp [outerEntry, innerDifferential, Curl.LoopData.dArc, Curl.loopData, Fin.sum_univ_two,
    MatrixFactorization.paritySign, circleCoord_apply] at h'
  rw [joinBoundary_arcPoly] at h'
  simp [joinBoundary, Nat.cast_add_one_ne_zero] at h'
  simpa [joinBoundary, circleCoord_apply] using h'

/-- A cycle of the minimal marking of the circle comes from one of the marked circle. -/
theorem exists_lift {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking circle).Chain n}
    (hv : (minimalMarking circle).IsCycle n ε i j v) :
    ∃ u, circleMarks.IsCycle n ε i j u ∧ circleMarks.forget n u = v := by
  have : IsEmpty (minimalMarking circle).MarkVar := by
    refine ⟨fun x => ?_⟩
    rcases x with p | e | ⟨l, r⟩
    · exact isEmptyElim p
    · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
    · exact r.elim0
  set a : Fin n → ℚ := fun k => MvPolynomial.constantCoeff (v (powerIndex k))
  set p : MvPolynomial (Fin 2) ℚ :=
    ∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) with hp
  refine ⟨ofCircleCoord n fun e x => if e = x then 0 else p, ⟨?_, ?_, ?_⟩,
    Finsupp.ext fun μ => ?_⟩
  · have hk : ∀ k, a k ≠ 0 → ε = 1 ∧ i = 0 ∧ j = 2 * ((k : ℕ) : ℤ) + 1 - n :=
      fun k hk => by
      have hne : v (powerIndex k) ≠ 0 := fun e => hk (by simp [a, e])
      obtain ⟨h₁, h₂⟩ := (hasTridegree_iff n _ ε i j v).1 hv.1 (powerIndex k)
      obtain ⟨d₁, d₂, d₃⟩ := degrees_power (powerIndex k)
      refine ⟨(h₁ hne).1.symm.trans d₁, (h₁ hne).2.symm.trans d₂, ?_⟩
      have := h₂ (show MvPolynomial.coeff 0 (v (powerIndex k)) ≠ 0 from hk)
      rw [map_zero, d₃] at this
      have e : power (powerIndex k) = k := rfl
      rw [e] at this
      omega
    refine (circle_hasTridegree_iff n ε i j _).2 fun e x => ?_
    rw [circleCoord_ofCircleCoord]
    by_cases hex : e = x
    · rw [if_pos hex]
      exact ⟨fun h => absurd rfl h, fun d hd => absurd (MvPolynomial.coeff_zero d) hd⟩
    · rw [if_neg hex]
      have hsum : ((e : ℕ) : ℤ) + (x : ℕ) = 1 ∧ ((e : ℕ) : ZMod 2) + (x : ℕ) = 1 := by
        revert hex; revert e x; decide
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨k, -, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨h₁, h₂, -⟩ := hk k fun e => hk' (by simp [e])
        exact ⟨hsum.2.trans h₁.symm, h₂.symm⟩
      · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
        by_cases h : a k = 0
        · rw [h, map_zero, zero_mul]
          exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
        · obtain ⟨-, -, h₃⟩ := hk k h
          have := ((MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 0).pow
            (k : ℕ)).C_mul (a k)
          convert this using 1
          rw [hsum.1, h₃, nsmul_eq_mul]
          ring
  · refine circle_ext n fun e => funext fun x => ?_
    rw [circleCoord_factorDifferential, map_zero]
    fin_cases e <;> fin_cases x <;>
      simp [outerEntry, innerDifferential, Curl.LoopData.dArc, Curl.loopData, Fin.sum_univ_two,
        MatrixFactorization.paritySign, arcPoly_comm]
    all_goals ring
  · rw [circle_edgeDifferential]
    exact zero_mem _
  · rw [forget_circle, circleCoord_ofCircleCoord, if_neg (by decide)]
    simp only [hp, map_sum, map_mul, map_pow]
    conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty (v μ), ← MvPolynomial.constantCoeff_eq]
    refine congrArg _ ?_
    simp [joinBoundary, Fin.val_inj, a]
    exact congrArg (fun γ => MvPolynomial.constantCoeff (v γ)) (powerEquiv.symm_apply_apply μ)

/-- A chain of the minimal marking of the circle that represents zero is zero. -/
theorem eq_zero_of_represents_zero {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking circle).Chain n}
    (hv : (minimalMarking circle).HasTridegree n ε i j v)
    (h : Represents n circle ε i j v 0) : v = 0 := by
  have hdeg : ∀ w, (minimalMarking circle).IsInDegree n 0 w := fun w μ _ =>
    ((minimalMarking circle).degrees_indexEquiv n μ).2.1.trans (degrees_power μ).2.1
  by_cases hi : i = 0
  swap
  · refine Finsupp.ext fun γ => MvPolynomial.ext _ _ fun a => ?_
    by_contra ha
    exact hi ((hv γ a (MvPolynomial.mem_support_iff.2 ha)).2.1.symm.trans
      (hdeg v γ fun e => ha (by simp [e])))
  subst hi
  obtain ⟨hx, c, hc, hc'⟩ := h
  have hneg : ∀ y : (linkTerm n circle (-1)).Gen →₀ ℚ, y = 0 := fun y => by
    obtain ⟨u, hu, rfl⟩ := (linkCoordinates_bijOn n circle (-1)).2.2 (Set.mem_univ y)
    obtain rfl : u = 0 := Finsupp.ext fun γ => by_contra fun hne =>
      absurd ((hu γ hne).symm.trans (hdeg u γ hne)) (by decide)
    exact linkCoordinates_zero n circle (-1)
  have hK : (linkComplex n circle.1 circle.2 ε j).d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    obtain ⟨x, rfl⟩ := (linkTerm n circle (-1)).cohomologyClass_surjective ε j a
    obtain rfl : x = 0 := Subtype.ext (hneg x.1)
    exact (congrArg ((linkComplex n circle.1 circle.2 ε j).d (-1) 0).hom (map_zero _)).trans
      (map_zero _)
  have := (linkComplex n circle.1 circle.2 ε j).isIso_homologyπ (-1) 0 (by simp) hK
  have hc0 : c = 0 := (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (CategoryTheory.Mono ((linkComplex n circle.1 circle.2 ε j).homologyπ 0)))
    ((DiscMatching.parityInclusion_injective ε 0 j (hc'.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  rw [hc0, map_zero] at hc
  obtain ⟨y, hy⟩ := (GradedFactorization.cohomologyClass_eq_zero_iff _ _ _ _).1 hc.symm
  obtain ⟨u, -, rfl⟩ := (linkCoordinates_bijOn n circle 0).2.2 (Set.mem_univ y)
  have hd : (minimalMarking circle).factorDifferential n u = 0 := by
    refine Finsupp.ext fun μ => ?_
    rw [LinkMarking.factorDifferential_apply, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain rfl := minimal_circle_position r
    simp [LinkMarking.dEntry]
  refine (linkCoordinates_bijOn n circle 0).2.1 (hdeg v) (hdeg 0) ?_
  exact hy.symm.trans ((linkCoordinates_factorDifferential (n := n) (X := circle) 0 u).symm.trans
    (congrArg (linkCoordinates n circle 0) hd))

/-! ### The map of homology -/

/-- The image of a cycle over zero is a boundary once the marks are erased. -/
theorem exists_forget_moveMap_eq {v : circleMarks.Chain n}
    (hv : circleMarks.factorDifferential n v = 0) (h0 : circleMarks.forget n v = 0) :
    ∃ w, kinkMarks.forget n (moveMap n v) =
      kinkMarks.forget n (kinkMarks.factorDifferential n w) := by
  have hdvd : Polynomial.X ^ n ∣ joinBoundary (circleCoord n 0 v 1) := by
    refine Polynomial.X_pow_dvd_iff.2 fun k hk => ?_
    have h := DFunLike.congr_fun h0 (powerIndex ⟨k, hk⟩)
    rw [forget_circle, Finsupp.zero_apply, MvPolynomial.C_eq_zero] at h
    exact h
  obtain ⟨R, hR⟩ := hdvd
  set R' : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (-((n : ℚ) + 1)⁻¹) * Polynomial.aeval (MvPolynomial.X 0) R
  have hR' : joinBoundary R' = Polynomial.C (-((n : ℚ) + 1)⁻¹) * R := by
    have h : ∀ P : Polynomial ℚ,
        joinBoundary (Polynomial.aeval (MvPolynomial.X 0) P) = P := fun P => by
      rw [← Polynomial.aeval_algHom_apply]
      simp [joinBoundary]
    rw [map_mul, h]
    simp [joinBoundary]
  refine ⟨ofKinkCoord n fun b e => if b = false ∧ e = 0 then Curl.vec 0 0 ((loop n).incl R') 0
    else 0, ?_⟩
  refine sub_eq_zero.1 (Finsupp.ext fun μ => ?_)
  rw [← map_sub, LinkMarking.forget_apply (m := kinkMarks) (fun l => l.elim0), survivor_kink,
    Finsupp.sub_apply, Finsupp.zero_apply]
  rcases hμ : (μ (.inl crossing) : Bool × (Fin 2 ⊕ Fin 2)) with ⟨b, y⟩
  rw [← kinkCoord_apply, ← kinkCoord_apply, kinkCoord_moveMap, kinkCoord_factorDifferential]
  have e₁ := joinBoundary_cycle hv
  cases b
  · rcases y with y | y <;> fin_cases y <;>
      simp [Curl.LoopData.negIncl, Curl.LoopData.dZero, Curl.LoopData.dOne, Curl.vec,
        Fin.sum_univ_two, outerEntry, swapSign, MatrixFactorization.paritySign, Curl.loopData]
    · rw [collapse_incl, collapse_incl, collapse_incl, joinBoundary_arcPoly, hR, hR']
      have h1 : ((n : ℚ) + 1) * -((n : ℚ) + 1)⁻¹ = -1 := by field_simp
      simp only [← map_mul, ← MvPolynomial.coeff_neg, ← map_neg, ← MvPolynomial.coeff_sub,
        ← map_sub]
      rw [mul_mul_mul_comm, ← Polynomial.C_mul, h1, Polynomial.C_neg, Polynomial.C_1, neg_one_mul,
        sub_neg_eq_add, neg_add_cancel, map_zero, map_zero, MvPolynomial.coeff_zero]
    · rw [collapse_incl, e₁]
      simp
  · rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.dOne, Curl.vec]

/-- The map of the move induces a map of link homology, of bidegree zero. -/
theorem exists_induces_moveMap :
    ∃ φ, GradedModule.IsHomogeneous φ (0, 0) ∧ matching.Induces n 1 0 0 (moveMap n) φ := by
  refine DiscMatching.exists_induces (L := matching) (fun l => l.elim0)
    (isInsideMap_moveMap n).isChainMap
    (fun ε i j v hv => exists_lift hv) fun ε i j v hv => ?_
  obtain ⟨w, hw⟩ := exists_forget_moveMap_eq (n := n) hv.2.1
    (eq_zero_of_represents_zero (hv.1.forget (m := circleMarks) fun _ => two_pos) hv.2.2.2)
  obtain ⟨ht, hd, -⟩ := DiscMatching.isCycle_map (isInsideMap_moveMap n).isChainMap
    (show matching.marking.IsCycle n ε i j v from ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  refine represents_zero_of_eq (x := kinkMarks.forget n w) (z := 0)
    (ht.forget fun l => l.elim0) ?_ (fun γ a ha => by simp at ha) (map_zero _) ?_
  · rw [← LinkMarking.forget_factorDifferential (fun l => l.elim0), hd, map_zero]
  · rw [← LinkMarking.forget_factorDifferential (fun l => l.elim0), map_zero, add_zero]
    exact hw

/-- On the matching of the move some isomorphism inside the disc induces a morphism of degree
zero. -/
theorem exists_induces_assigned :
    ∃ f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d},
      GradedModule.IsHomogeneous f.1 ((0 : ℤ), (0 : ℤ)) ∧
      ∃ g, matching.IsLocalEquivalence n 1 g ∧ matching.Induces n 1 0 0 g f.1 := by
  obtain ⟨φ, hh, hφ⟩ := exists_induces_moveMap (n := n)
  exact ⟨⟨φ, _, hh⟩, hh, moveMap n, isLocalEquivalence_moveMap n, hφ⟩

end KhovanovRozansky.KinkMove
