import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Number
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Proofs.StemPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.StemTurning

/-!
# The number of a pure symmetry

For a symmetry that keeps every standard circle with its direction the turns at the base angles
and those along the moved stems together are, for every choice of orientations, the turns of the
shift along the moved stems continued back along the circles.  So four times the number is, in
turns, the sum over the loops of the angles about the centres of the right sides less that about
the centre of the own left side.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.velocityRatio_orient`:
  orientations do not matter.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.im_tetherTurns_add_baseTurns`:
  the turns.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.symmetryNumber_mul_two_pi`:
  **the number**. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n} {s : Symmetry M} {ε : Fin n → Bool}
  {Y : Set (Symmetry M)} {I : IndexData M.Surface}

/-- The ratio of an oriented circle against a section is that of the circle. -/
theorem velocityRatio_orient (ε : Fin n → Bool) (k : Fin n) (x : ℝ) :
    velocityRatio M.sect (orient ε M.circle k) (Circle.exp x) =
      velocityRatio M.sect (M.circle k) (Circle.exp ((signOf (ε k) : ℝ) * x)) := by
  rw [velocityRatio, velocityRatio, velocity_orient M.circle_attaching.isCurveFamily, orient_exp]
  cases h : ε k <;> simp [signOf, Circle.exp_neg, Even.neg_pow (show Even 4 by decide)]

/-- **The turns at the base angles with those along the moved stems**, for every orientation. -/
theorem im_tetherTurns_add_baseTurns (hperm : s.perm = 1)
    (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k)) (hI : IsChangeData ε Y I) :
    ((M.tetherTurns s.map + baseTurns I (orient ε M.circle) (orientTether ε 1) (orientTether ε s) :
        ℤ) : ℝ) * (2 * π) =
      ∑ k, ((increment (fun t => shiftRatio s.map M.sect (s.map (M.stem k t))) 0 1).im +
        4 * (velocityQuotient s.map (M.circle k) (Circle.exp (M.baseAngle k))).arg +
        (increment (fun x => velocityRatio M.sect (M.circle k) (Circle.exp x)) (s.base k)
          (M.baseAngle k)).im) := by
  have hg := M.circle_attaching.isCurveFamily
  have hsect : ∀ k t, M.sect (M.circle k t) ≠ 0 := fun k t e =>
    disjoint_left.1 (M.disc_off k).1
      (interior_subset (M.zeros_subset ((M.zero_iff _).1 e))) (mem_range_self t)
  have hR := fun k => (continuous_velocityRatio M.sect_continuous (hg.contMDiff k) (hsect k)).comp
    Circle.exp.continuous
  have hR0 := fun k => velocityRatio_ne_zero (hg.velocity_ne_zero k) (hsect k)
  have e₁ := tetherTurns_mul_two_pi s.mem
  have e₂ := baseTurns_mul_velocity hI.index hI.system (orientTether ε 1) (orientTether ε s)
  rw [hI.sect_eq] at e₂
  have hsum := congrArg Complex.im (congrArg₂ (· + ·) e₁ e₂)
  have hsgn : ∀ k, (signOf (ε k) : ℝ) * signOf (ε k) = 1 := fun k => by
    cases ε k <;> simp [signOf]
  have hinc : ∀ k,
      increment (fun t => velocityRatio M.sect (orient ε M.circle k) (Circle.exp t))
        ((orientTether ε s).base k) ((orientTether ε (1 : Symmetry M)).base k) =
      increment (fun x => velocityRatio M.sect (M.circle k) (Circle.exp x)) (s.base k)
        (M.baseAngle k) := fun k => by
    simp only [velocityRatio_orient]
    set c := (signOf (ε k) : ℝ)
    set p := (orientTether ε s).base k
    set q := (orientTether ε (1 : Symmetry M)).base k
    obtain ⟨u, v, huv⟩ := bddBelow_bddAbove_iff_subset_Icc.1
      ⟨(isCompact_uIcc (a := p) (b := q)).bddBelow_image (f := fun x => c * x) (by fun_prop),
        (isCompact_uIcc (a := p) (b := q)).bddAbove_image (f := fun x => c * x) (by fun_prop)⟩
    rw [increment_comp (f := fun x => velocityRatio M.sect (M.circle k) (Circle.exp x))
      (α := fun x => c * x) (by fun_prop) (fun x hx => huv (mem_image_of_mem _ hx))
      (hR k).continuousOn fun x _ => hR0 k _]
    simp only [p, q, c, orientTether, signAngle_eq_mul, ← mul_assoc, hsgn, one_mul]
    rfl
  have harg : ∀ k, (Complex.log (velocityRatio M.sect (s.map ∘ M.circle k)
      (Circle.exp (M.baseAngle k)))).im =
      (Complex.log (velocityRatio M.sect (M.circle k) (Circle.exp (s.base k)))).im := fun k => by
    set l := deriv (s.lift k) (M.baseAngle k)
    have e := s.isReparametrised.velocity_eq hg (M.isCurveFamily_movedCircle s.map) k
      (M.baseAngle k)
    rw [hperm] at e
    rw [base_eq hperm, velocityRatio, velocityRatio,
      show velocity (s.map ∘ M.circle k) (Circle.exp (M.baseAngle k)) = _ from e, Function.comp_apply,
      map_circle hperm, Complex.log_im, Complex.log_im, Complex.real_smul, mul_pow, mul_div_assoc,
      ← Complex.ofReal_pow, Complex.arg_real_mul _ (pow_pos (hpos k) 4)]
    rfl
  have hbase : ∀ (c : Symmetry M) (k : Fin n),
      velocityRatio M.sect (orient ε M.circle k) (Circle.exp ((orientTether ε c).base k)) =
        velocityRatio M.sect (M.circle k) (Circle.exp (c.base k)) := fun c k => by
    simp only [velocityRatio_orient, orientTether, signAngle_eq_mul, ← mul_assoc, hsgn, one_mul]
  simp only [hinc, hbase] at hsum
  simp only [shiftedTurns, baseShift, Tether.map, GradingModel.tether, signAngle_true,
    show (1 : Symmetry M).base = M.baseAngle from rfl, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, map_sum, chainIncrement, Finsupp.linearCombination_single, one_smul,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.im_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, harg, Function.comp_apply] at hsum
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hsum
  push_cast
  simp only [Finset.sum_add_distrib, Complex.log_im] at hsum ⊢
  linarith

/-- **The number of a pure symmetry**: in turns, the angles of the drawn loops about the centres of
the right sides less those about the centres of their own left sides. -/
theorem symmetryNumber_mul_two_pi (C : CutDrawing M.base M.disc M.circle M.sect M.stem M.baseAngle)
    (hperm : s.perm = 1) (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k)) {u₀ : Fin n → ℝ}
    (hu₀ : ∀ k, u₀ k ∈ Ioo (0 : ℝ) 1)
    (heq : ∀ k, EqOn (s.map ∘ M.stem k) (M.stem k) (Icc 0 (u₀ k))) :
    (s.symmetryNumber : ℝ) * (2 * π) =
      (∑ i, ∑ j, C.loopAngle i (s.map ∘ M.stem i) (u₀ i) (s.base i) (C.centre (sideB j))) -
        ∑ i, C.loopAngle i (s.map ∘ M.stem i) (u₀ i) (s.base i) (C.centre (sideA i)) := by
  have hg := M.circle_attaching.isCurveFamily
  have hsect : ∀ k t, M.sect (M.circle k t) ≠ 0 := fun k t e =>
    disjoint_left.1 (M.disc_off k).1
      (interior_subset (M.zeros_subset ((M.zero_iff _).1 e))) (mem_range_self t)
  have hbase : s.map M.base = M.base := s.mem.2 (mem_of_mem_nhds M.disc_mem)
  have hcut : ∀ x ∈ cutDomain M.base M.circle, s.map x ∈ cutDomain M.base M.circle := by
    rintro x hx (h | h)
    · exact hx (Or.inl (s.map.injective (h.trans hbase.symm)))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain ⟨l, rfl⟩ := s.perm.surjective j
      rw [← image_range_circle] at hj
      obtain ⟨q, hq, e⟩ := hj
      exact hx (Or.inr (mem_iUnion.2 ⟨l, s.map.injective e ▸ hq⟩))
  have hside : ∀ k, ∀ᶠ t in 𝓝[<] (1 : ℝ), s.map (C.track k t) ∈ C.sideSet (sideA k) ∧
      C.radius (sideA k) < ‖C.sideMap (sideA k) (s.map (C.track k t)) - C.centre (sideA k)‖ :=
    fun k => C.eventually_side_map hg k (s.map.contMDiff.of_le (by simp)) s.mem.1
      (map_circle hperm k)
      ((s.isReparametrised.contDiff k).differentiable one_ne_zero _).hasDerivAt (hpos k)
      (C.track_smooth k).continuous (C.track_one k) (C.track_side k)
  have hvel : ∀ k, velocity (s.map ∘ M.circle k) (Circle.exp (M.baseAngle k)) =
      ((deriv (s.lift k) (M.baseAngle k) : ℝ) : ℂ) *
        velocity (M.circle k) (Circle.exp (s.base k)) := fun k => by
    have e := s.isReparametrised.velocity_eq hg (M.isCurveFamily_movedCircle s.map) k
      (M.baseAngle k)
    rw [hperm, Complex.real_smul] at e
    rw [base_eq hperm]
    simpa using e
  choose u hu hfix hturn using fun k => C.exists_im_turns_stem (φ := s.map) (i := k) hg.contMDiff
    hg.velocity_ne_zero M.sect_continuous hsect
    (M.zeros.finite_toSet.subset fun x hx => (M.zero_iff x).1 hx) M.turning_circle s.mem.1
    (M.isFixedNearZeros s.mem) s.mem.2 hcut (θ := s.base k)
    (by rw [map_circle hperm, base_eq hperm]) (hpos k) (hvel k) (hside k)
  have htrack : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, C.track k t = M.stem k t := C.track_eq
  set a : Fin n → Fin (n * 2) → ℝ := fun i q =>
    C.loopAngle i (s.map ∘ C.track i) (u i) (s.base i) (C.centre q) with ha
  have hloop : ∀ i q, C.loopAngle i (s.map ∘ M.stem i) (u₀ i) (s.base i) (C.centre q) = a i q :=
    fun i q => by
      have hcur : ∀ i, Continuous (M.circle i) := fun i => (M.circle_attaching.1 i).contMDiff.continuous
      have hγ : Continuous (s.map ∘ C.track i) := s.map.continuous.comp (C.track_smooth i).continuous
      have h1 : (s.map ∘ C.track i) 1 = M.circle i (Circle.exp (s.lift i (M.baseAngle i))) := by
        rw [Function.comp_apply, C.track_one, map_circle hperm]
      have hmem : ∀ w : ℝ, 0 < w → ∀ t ∈ Ico w 1, s.map (C.track i t) ∈
          cutDomain M.base M.circle := fun w hw t ht =>
        hcut _ (C.track_mem i t ⟨hw.trans_le ht.1, ht.2⟩)
      have hext : C.loopAngle i (s.map ∘ C.track i) (u₀ i) (s.base i) (C.centre q) = a i q := by
        rcases le_total (u i) (u₀ i) with h | h
        · exact (C.loopAngle_eq_of_eqOn hcur hγ (hu i).1 h (hu₀ i).2 (hmem _ (hu i).1) h1 (hside i)
            (fun t ht => by
              have hIcc : t ∈ Icc (0 : ℝ) 1 :=
                ⟨(hu i).1.le.trans ht.1, ht.2.trans (hu₀ i).2.le⟩
              rw [Function.comp_apply, htrack i t hIcc]
              exact heq i ⟨hIcc.1, ht.2⟩) q).symm
        · exact C.loopAngle_eq_of_eqOn hcur hγ (hu₀ i).1 h (hu i).2 (hmem _ (hu₀ i).1) h1 (hside i)
            (fun t ht => hfix i t ⟨(hu₀ i).1.trans_le ht.1, ht.2⟩) q
      rw [← hext, CutDrawing.loopAngle, CutDrawing.loopAngle]
      rw [increment_congr (f := fun t => C.sideDrawn i ((s.map ∘ M.stem i) t) - C.centre q)
        (g := fun t => C.sideDrawn i ((s.map ∘ C.track i) t) - C.centre q) fun t ht => by
          rw [uIcc_of_le (hu₀ i).2.le] at ht
          simp only [Function.comp_apply, htrack i t ⟨(hu₀ i).1.le.trans ht.1, ht.2⟩]]
  have horient : ∀ ε, (orientNumber ε s : ℝ) * (2 * π) + (M.tetherTurns s.map : ℝ) * (-1 / 4) *
      (2 * π) = (∑ i, ∑ j, a i (sideB j)) - ∑ i, a i (sideA i) := fun ε => by
    obtain ⟨I, hI⟩ := exists_isChangeData ε (toFinite ({1, s} : Set (Symmetry M)))
    have h₁ := changePair_add_baseTurns C hperm hpos hu₀ heq hI (Or.inl rfl) (Or.inr rfl)
    have h₂ := im_tetherTurns_add_baseTurns hperm hpos hI
    rw [← orientNumber_eq hI (Or.inl rfl) (Or.inr rfl)] at h₁
    have hT : ∀ k, (increment (fun t => shiftRatio s.map M.sect (s.map (M.stem k t))) 0 1).im +
        4 * (velocityQuotient s.map (M.circle k) (Circle.exp (M.baseAngle k))).arg +
        (increment (fun x => velocityRatio M.sect (M.circle k) (Circle.exp x)) (s.base k)
          (M.baseAngle k)).im = -4 * ∑ q ∈ Finset.univ.erase (sideA k), a k q := fun k => by
      rw [← hturn k, increment_congr (f := fun t => shiftRatio s.map M.sect (s.map (M.stem k t)))
        (g := fun t => shiftRatio s.map M.sect (s.map (C.track k t))) fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          simp only [htrack k t ht]]
    have hsides : ∀ f : Fin (n * 2) → ℝ, ∑ q, f q = ∑ j, (f (sideA j) + f (sideB j)) := fun f => by
      rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => Fin.sum_univ_two _
    simp only [hT, Finset.sum_erase_eq_sub (Finset.mem_univ _), hsides] at h₂
    simp only [hloop] at h₁
    push_cast at h₁ h₂
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h₁ h₂ ⊢
    linarith
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hall := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n → Bool)) = _)
    fun ε _ => horient ε
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul] at hall
  simp only [hloop]
  rw [← mul_right_inj' hcard, ← hall, symmetryNumber]
  push_cast
  field_simp
  ring

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
