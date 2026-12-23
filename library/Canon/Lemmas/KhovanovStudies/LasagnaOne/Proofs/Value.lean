/-
Values of foams into oriented resolutions with one pigment.
-/
import Canon.Lemmas.FloerLinks.OnePigment.FoamValues

/-!
# Values with one pigment

With one pigment every weight of a colouring is a sign.  So the chains of degree zero of a diagram
of strands of colour one are the polynomials in one variable, by the value at the oriented
resolution in the factor of the diagram, and chains of non-zero quantum degree have values
without constant term.

## Main definitions

* `KhovanovStudies.LasagnaOne.chainPoly hD`: the polynomial of a chain of degree zero.

## Main results

* `KhovanovStudies.LasagnaOne.bijective_chainPoly`
* `KhovanovStudies.LasagnaOne.colourVector_monochrome_of_thin`
* `KhovanovStudies.LasagnaOne.constantCoeff_chainPoly_eq_zero`
-/

noncomputable section

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.OnePigment

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The polynomials inside the rational functions of one variable. -/
abbrev toFraction : MvPolynomial (Fin 1) ℤ →+* RatFunInt 1 :=
  algebraMap (MvPolynomial (Fin 1) ℤ) (RatFunInt 1)

/-- A value that is one or minus one. -/
def IsPlusMinus (z : RatFunInt 1) : Prop := z = 1 ∨ z = -1

theorem IsPlusMinus.zpow_neg_one (n : ℤ) : IsPlusMinus ((-1 : RatFunInt 1) ^ n) := by
  rcases Int.even_or_odd n with h | h
  · exact .inl h.neg_one_zpow
  · exact .inr h.neg_one_zpow

theorem IsPlusMinus.div {z w : RatFunInt 1} (hz : IsPlusMinus z) (hw : IsPlusMinus w) :
    IsPlusMinus (z / w) := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [IsPlusMinus]

theorem IsPlusMinus.mem_range {z : RatFunInt 1} (hz : IsPlusMinus z) : z ∈ toFraction.range := by
  rcases hz with rfl | rfl
  · exact one_mem _
  · exact neg_mem (one_mem _)

/-- With one pigment a weight is a sign. -/
theorem isPlusMinus_colourWeight {α : Type} [DecidableEq α] {F : Foam α} (c : Colouring 1 F) :
    IsPlusMinus c.colourWeight := by
  have : (Finset.univ.filter fun p : Fin 1 × Fin 1 => p.1 < p.2) = ∅ := by decide
  rw [Colouring.colourWeight, Colouring.denominator, this, Finset.prod_empty, div_one]
  exact .zpow_neg_one _

/-- With one pigment an open weight is a sign. -/
theorem isPlusMinus_openWeight {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring 1 F)
    (L₀ L₁ : LevelData 1) : IsPlusMinus (c.openWeight L₀ L₁) := by
  have : pigmentPairs 1 = ∅ := by decide
  rw [Colouring.openWeight, Colouring.openDenominator, this, Finset.prod_empty, div_one]
  exact .zpow_neg_one _

variable {Γ : PlaneWeb}

/-- With one pigment an upper factor is a sign or zero. -/
theorem upperWeight_mem_range (G : FoamBetween Γ PlaneWeb.empty) (c : Colouring 1 G.toFoam) :
    upperWeight G c ∈ toFraction.range := by
  classical
  rw [upperWeight]
  split_ifs
  · exact (isPlusMinus_colourWeight _).mem_range
  · exact zero_mem _

/-- With one pigment a lower factor is a sign or zero. -/
theorem lowerWeight_mem_range (F : FoamBetween PlaneWeb.empty Γ) (c : Colouring 1 F.toFoam) :
    lowerWeight F c ∈ toFraction.range := by
  classical
  rw [lowerWeight]
  split_ifs
  · exact ((isPlusMinus_colourWeight _).div (isPlusMinus_colourWeight _)).mem_range
  · exact zero_mem _

/-- With one pigment colour vectors are polynomial. -/
theorem colourVector_mem_range (F : FoamBetween PlaneWeb.empty Γ)
    (γ : Fin Γ.numEdges → Finset (Fin 1)) : colourVector 1 F γ ∈ toFraction.range :=
  Subring.sum_mem _ fun c _ => mul_mem (RingHom.mem_range_self _ _) (lowerWeight_mem_range F c)

/-- With one pigment colour covectors are polynomial. -/
theorem colourCovector_mem_range (G : FoamBetween Γ PlaneWeb.empty)
    (γ : Fin Γ.numEdges → Finset (Fin 1)) : colourCovector 1 G γ ∈ toFraction.range :=
  Subring.sum_mem _ fun c _ => mul_mem (RingHom.mem_range_self _ _) (upperWeight_mem_range G c)

/-- With one pigment the factor of a web that can be filled is a sign. -/
theorem isPlusMinus_rootGauge
    (h : IsFillable (monochrome (Γ := Γ) (0 : Fin 1))) : IsPlusMinus (rootGauge Γ (0 : Fin 1)) := by
  classical
  unfold monochrome at h
  rw [rootGauge, SlabFoam.levelGauge, dif_pos h]
  refine (isPlusMinus_openWeight _ _ _).div ?_
  have h' : IsFillable ((filling _ h).2.1.bottomPigments
      ((filling _ h).1.upperColouring _ (filling _ h).2.2.1)) := by
    rw [← topPigments_lowerColouring, (filling _ h).2.2.2]
    exact h
  rw [upperWeight, dif_pos h']
  exact isPlusMinus_colourWeight _

/-- A foam with a thick facet has no colouring by one pigment. -/
theorem colourVector_eq_zero_of_thick (F : FoamBetween PlaneWeb.empty Γ)
    (hF : ¬ ∀ f, F.thickness f = 1) (γ : Fin Γ.numEdges → Finset (Fin 1)) :
    colourVector 1 F γ = 0 := by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 hF
  refine Finset.sum_eq_zero fun c _ => ?_
  have h1 : (c.1 f).card ≤ 1 := by simpa using Finset.card_le_univ (c.1 f)
  have h2 := c.2.1 f
  have h3 := F.thickness_pos f
  omega

/-- **The value of a thin foam into a web.** -/
theorem colourVector_monochrome_of_thin (F : FoamBetween PlaneWeb.empty Γ)
    (hF : ∀ f, F.thickness f = 1) (hfill : IsFillable (monochrome (Γ := Γ) (0 : Fin 1))) :
    colourVector 1 F (monochrome (0 : Fin 1)) =
      toFraction (F.numerator (singleColouring hF 0)) * rootGauge Γ (0 : Fin 1) *
        (-1) ^ ((eulerChar F.vertex Finset.univ + Γ.circlesOf Finset.univ) / 2) := by
  classical
  have hc : ∀ f, (singleColouring (N := 1) hF 0).1 f = {0} := fun f => rfl
  have htop : F.topPigments (singleColouring (N := 1) hF 0) = monochrome 0 := funext fun _ => rfl
  have hempty : LevelData.empty 1 = rootLevel (0 : Fin 1) 0 := by
    simp [LevelData.empty, rootLevel, funext_iff]
  rw [colourVector, Finset.sum_eq_single (singleColouring (N := 1) hF 0)
    (fun y _ hne => absurd (eq_singleColouring hF y) hne)
    (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, htop⟩)).elim),
    SlabFoam.lowerWeight_eq_levelGauge_mul F _ htop hfill (hasParity_rootLevel 0)
      (fitsReferences_of_single hc 0 _).upper, hempty, openWeight_of_single hc, sphereRoot_eq,
    rootGauge, sub_zero]
  exact (mul_assoc _ _ _).symm

/-- A thin foam has degree zero for one pigment. -/
theorem degree_eq_zero_of_thin (F : FoamBetween PlaneWeb.empty Γ)
    (hF : ∀ f, F.thickness f = 1) : F.toFoam.degree 1 = 0 := by
  classical
  have hthick : ∀ s, ¬ IsThick F.toFoam.vertex F.toFoam.prev s := fun s =>
    not_thickSide (a := (0 : Fin 1)) (c := singleColouring hF 0) (fun _ => rfl) s
  have htop : ∀ A, F.toFoam.topWeight 1 A = 0 := fun A => by
    have hle : (A.sup fun t => F.toFoam.thickness (F.toFoam.facet t)) ≤ 1 :=
      Finset.sup_le fun t _ => (hF _).le
    unfold Foam.topWeight
    interval_cases (A.sup fun t => F.toFoam.thickness (F.toFoam.facet t)) <;> simp
  simp [Foam.degree, Foam.edgeWeight, Foam.vertexWeight, htop, hthick]

/-- Homogeneous polynomials of positive degree have no constant term. -/
theorem constantCoeff_eq_zero_of_isHomogeneous {σ R : Type} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (h : p.IsHomogeneous d) (hd : d ≠ 0) :
    MvPolynomial.constantCoeff p = 0 :=
  h.coeff_eq_zero (by simpa using hd.symm)

/-- A numerator of positive degree has no constant term. -/
theorem constantCoeff_numerator {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (c : Colouring 1 F.toFoam) (hF : F.IsHomogeneous) {f : Facet F.vertex}
    (hf : (F.decoration f).1.totalDegree ≠ 0) :
    MvPolynomial.constantCoeff (F.numerator c) = 0 := by
  unfold DecoratedFoam.numerator
  rw [map_prod]
  refine Finset.prod_eq_zero (i := f) (by simp) ?_
  obtain ⟨d, hd⟩ := hF f
  have hne : (F.decoration f).1 ≠ 0 := fun e => hf (by rw [e, MvPolynomial.totalDegree_zero])
  exact constantCoeff_eq_zero_of_isHomogeneous hd.rename_isHomogeneous
    (by rwa [← hd.totalDegree hne])

section Chain

variable {D : DrawnDiagram} (hD : D.IsUncoloured)

/-- With one pigment every polynomial is symmetric. -/
theorem isSymmetric_one (p : MvPolynomial (Fin 1) ℤ) : p.IsSymmetric := fun e => by
  rw [Subsingleton.elim e (Equiv.refl _), Equiv.coe_refl, MvPolynomial.rename_id_apply]

/-- The factor of the oriented resolution is a sign. -/
theorem isPlusMinus_gauge {D : DrawnDiagram} (hD : D.IsUncoloured) :
    IsPlusMinus (rootGauge (D.resolution (orientedState D)) (0 : Fin 1)) :=
  isPlusMinus_rootGauge (isFillable_monochrome hD 0)

include hD in
/-- The ratio of a chain is a polynomial. -/
theorem rootRatio_mem_range (x : D.Chain 1 ℤ 0) :
    rootRatio D (0 : Fin 1) x ∈
      LinearMap.range (Algebra.linearMap (SymPoly 1 ℤ) (RatFunInt 1)) := by
  have hx : rootValue D (0 : Fin 1) x ∈ toFraction.range := by
    rw [rootValue_apply]
    have hm := stateVector_mem (N := 1) (x ⟨orientedState D, stateDegree_orientedState D⟩)
    generalize stateVector 1 D (orientedState D)
      (x ⟨orientedState D, stateDegree_orientedState D⟩) = z at hm ⊢
    induction hm using Submodule.span_induction with
    | mem z hz => obtain ⟨F, rfl⟩ := hz; exact colourVector_mem_range F _
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul p a _ ha =>
      rw [Pi.smul_apply, Algebra.smul_def]
      exact mul_mem ⟨p.1, rfl⟩ ha
  obtain ⟨q, hq⟩ : rootRatio D (0 : Fin 1) x ∈ toFraction.range := by
    rw [rootRatio_apply]
    refine mul_mem hx ?_
    rcases isPlusMinus_gauge hD with h | h <;> rw [h] <;> simp
  exact ⟨⟨q, isSymmetric_one q⟩, hq⟩

/-- The polynomial of a chain of degree zero: its value in the factor of the diagram. -/
def chainPoly : D.Chain 1 ℤ 0 →ₗ[SymPoly 1 ℤ] SymPoly 1 ℤ :=
  (LinearEquiv.ofInjective (Algebra.linearMap (SymPoly 1 ℤ) (RatFunInt 1))
      algebraMap_injective).symm.toLinearMap.comp
    ((rootRatio D (0 : Fin 1)).codRestrict _ (rootRatio_mem_range hD))

/-- Its value. -/
theorem algebraMap_chainPoly (x : D.Chain 1 ℤ 0) :
    toFraction (chainPoly hD x).1 = rootRatio D (0 : Fin 1) x := by
  show Algebra.linearMap (SymPoly 1 ℤ) (RatFunInt 1) _ = _
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (Algebra.linearMap (SymPoly 1 ℤ) (RatFunInt 1))
      algebraMap_injective).apply_symm_apply _)

/-- **A chain of degree zero is its polynomial.** -/
theorem bijective_chainPoly : Function.Bijective (chainPoly hD) := by
  classical
  have n0 := rootGauge_ne_zero (isFillable_monochrome (N := 1) hD 0)
  refine ⟨fun x y h => rootValue_injective hD ?_, fun q => ?_⟩
  · have := congrArg (fun p : SymPoly 1 ℤ => toFraction p.1) h
    simp only [algebraMap_chainPoly, rootRatio_apply] at this
    exact mul_right_cancel₀ (inv_ne_zero n0) this
  let g := rootGauge (D.resolution (orientedState D)) (0 : Fin 1)
  let z : ColourFunction 1 (D.resolution (orientedState D)) :=
    fun γ => if γ = monochrome 0 then g else 0
  have hcol : (D.resolution (orientedState D)).IsColouring (monochrome (0 : Fin 1)) :=
    isColouring_monochrome (thickness_orientedState hD) 0
  have hz : z ∈ colourLattice 1 (D.resolution (orientedState D)) := by
    refine (D.hasIntegralSplitting_resolution 1 _).mem_colourLattice
      (fun γ hγ => if_neg fun e : γ = monochrome 0 => hγ (e.symm ▸ hcol)) fun G => ?_
    obtain ⟨r, hr⟩ : z ⬝ᵥ colourCovector 1 G ∈ toFraction.range := by
      refine Subring.sum_mem _ fun γ _ => mul_mem ?_ (colourCovector_mem_range G γ)
      by_cases e : γ = monochrome 0
      · simp only [z, e, if_true]
        exact (isPlusMinus_gauge hD).mem_range
      · simp only [z, e, if_false]
        exact zero_mem _
    exact ⟨⟨r, isSymmetric_one r⟩, hr⟩
  obtain ⟨v, hv⟩ := exists_stateVector_eq hz
  refine ⟨q • Pi.single (orientedIndex D) v, ?_⟩
  rw [map_smul]
  refine (congrArg (q • ·) (?_ : chainPoly hD _ = 1)).trans (mul_one q)
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_)
  show toFraction _ = toFraction (1 : SymPoly 1 ℤ).1
  rw [algebraMap_chainPoly, rootRatio_apply, rootValue_apply]
  erw [Pi.single_eq_same]
  rw [hv, OneMemClass.coe_one, map_one]
  simp only [z, if_true]
  exact mul_inv_cancel₀ n0

include hD in
/-- The oriented resolution has no shift. -/
theorem stateShift_orientedState : D.stateShift 1 (orientedState D) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _,
    orientedState]

/-- **A chain of non-zero quantum degree has no constant term.** -/
theorem constantCoeff_chainPoly_eq_zero {j : ℤ} (hj : j ≠ 0) {x : D.Chain 1 ℤ 0}
    (hx : x ∈ D.chainPart 1 ℤ 0 j) : MvPolynomial.constantCoeff (chainPoly hD x).1 = 0 := by
  classical
  have hmem := (Submodule.mem_pi.1 hx) (orientedIndex D) (Set.mem_univ _)
  have hshift : D.stateShift 1 (orientedIndex D).1 = 0 := stateShift_orientedState hD
  rw [hshift, sub_zero] at hmem
  have hval : rootRatio D (0 : Fin 1) x = stateVector 1 D (orientedState D) (x (orientedIndex D))
      (monochrome 0) * (rootGauge (D.resolution (orientedState D)) (0 : Fin 1))⁻¹ := rfl
  suffices h : ∀ v ∈ StateSpace.part 1 ℤ (D.resolution (orientedState D)) j,
      ∃ q : MvPolynomial (Fin 1) ℤ, MvPolynomial.constantCoeff q = 0 ∧
        toFraction q = stateVector 1 D (orientedState D) v (monochrome 0) *
          (rootGauge (D.resolution (orientedState D)) (0 : Fin 1))⁻¹ by
    obtain ⟨q, hq, e⟩ := h _ hmem
    rw [← hval, ← algebraMap_chainPoly hD] at e
    rwa [← IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) e]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p, d, F, hp, hF, hdeg, rfl⟩ := hv
    rw [map_smul, Pi.smul_apply, stateVector_foamClass, Algebra.smul_def]
    by_cases hthin : ∀ f, F.thickness f = 1
    swap
    · exact ⟨0, map_zero _, by
        rw [map_zero, colourVector_eq_zero_of_thick F hthin, mul_zero, zero_mul]⟩
    have hfill := isFillable_monochrome (N := 1) hD 0
    rw [colourVector_monochrome_of_thin F hthin hfill]
    obtain ⟨s, hs⟩ := (IsPlusMinus.zpow_neg_one
      ((eulerChar F.vertex Finset.univ +
        (D.resolution (orientedState D)).circlesOf Finset.univ) / 2)).mem_range
    refine ⟨p.1 * F.numerator (singleColouring hthin 0) * s, ?_, ?_⟩
    · rw [map_mul, map_mul]
      rcases eq_or_ne d 0 with rfl | hd
      · have h0 : F.toDecoratedFoam.degree 1 = j := by simpa using hdeg
        rw [DecoratedFoam.degree, degree_eq_zero_of_thin F hthin, zero_add] at h0
        obtain ⟨f, hf⟩ : ∃ f, (F.decoration f).1.totalDegree ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hj (h0.symm.trans (finsum_eq_zero_of_forall_eq_zero fun f => by
            show 2 * ((F.decoration f).1.totalDegree : ℤ) = 0
            rw [hall f]
            rfl))
        rw [constantCoeff_numerator F.toDecoratedFoam _ hF hf, mul_zero, zero_mul]
      · rw [constantCoeff_eq_zero_of_isHomogeneous hp hd, zero_mul, zero_mul]
    · rw [map_mul, map_mul, hs]
      have n0 := rootGauge_ne_zero hfill
      show _ = toFraction p.1 * _ * _
      field_simp
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨q, hq, e⟩ := ha
    obtain ⟨q', hq', e'⟩ := hb
    exact ⟨q + q', by rw [map_add, hq, hq', add_zero],
      by rw [map_add, e, e', map_add, Pi.add_apply, add_mul]⟩
  | smul m a _ ha =>
    obtain ⟨q, hq, e⟩ := ha
    exact ⟨m • q, by rw [map_zsmul, hq, smul_zero],
      by rw [map_zsmul, e, map_zsmul, Pi.smul_apply, smul_mul_assoc]⟩

end Chain

end KhovanovStudies.LasagnaOne

end
