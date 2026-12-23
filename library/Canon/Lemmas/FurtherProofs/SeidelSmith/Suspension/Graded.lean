/-
The suspension of a graded motion is graded.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCongr
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.VolumeForm

/-!
# The grading of the suspension

Complex volume forms on a manifold and lifts of their phases on a subset and on a moving one give
such forms and lifts on the suspension.  To the phase of the moving subset one adds the angles
between the tangent vectors of the circles and the real axis, which have a continuous choice on the
circles without `-i`.  Over the corners, the degree of a common point grows by the number of
coordinates `-1`.

## Main definitions

* `SeidelSmith.IsGradedMotion ν F L₀ L₁ g₀ g`: gradings of a subset and a moving one.

## Main results

* `SeidelSmith.IsGradedMotion.exists_isPhasedPair`: the gradings of the suspension and the degrees.
-/

open FarFloer.Signs FloerAnalysis FloerAnalysis.Orientation Function HeegaardFloer Set
open SeidelSmith.StripIndex (IsPhasedPair IsEndBasis degree)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The phases of the circles -/

/-- The phase of the tangent vectors of the two circles, in units of `π`. -/
def circlePhase (ζ : PlanePair) : ℝ :=
  ((-Complex.I * ζ.1.1 0).arg + (-Complex.I * ζ.2.1 0).arg) / Real.pi

/-- On the circle without `-i` the argument of `-iz` is continuous. -/
theorem mem_slitPlane_of_mem_unitCircle {ζ : puncturedPlane} (h : ζ ∈ unitCircle) :
    -Complex.I * ζ.1 0 ∈ Complex.slitPlane := by
  have h1 : ‖ζ.1 0‖ = 1 := h
  rw [Complex.mem_slitPlane_iff]
  by_contra! h2
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.neg_im, Complex.I_mul_im,
    neg_eq_zero] at h2
  have h3 := Complex.sq_norm (ζ.1 0)
  rw [h1, Complex.normSq_apply, h2.2] at h3
  exact ζ.2 (Complex.ext (by simp [h2.2]) (by simp; nlinarith [h2.1]))

/-- The phase is continuous on the circles. -/
theorem continuousOn_circlePhase : ContinuousOn circlePhase (unitCircle ×ˢ unitCircle) := by
  have h : ContinuousOn (fun ζ : puncturedPlane => (-Complex.I * ζ.1 0).arg) unitCircle :=
    fun ζ hζ => (ContinuousAt.comp (f := fun ζ : puncturedPlane => -Complex.I * ζ.1 0)
      (Complex.continuousAt_arg (mem_slitPlane_of_mem_unitCircle hζ))
      (continuous_const.mul continuous_coordinate).continuousAt).continuousWithinAt
  exact ((h.comp continuousOn_fst fun ζ hζ => hζ.1).add
    (h.comp continuousOn_snd fun ζ hζ => hζ.2)).div_const _

/-- The product of the tangent vectors `iz` of the circles has the phase `circlePhase`. -/
theorem mul_eq_exp_circlePhase {ζ : PlanePair} (h : ζ ∈ unitCircle ×ˢ unitCircle) :
    Complex.I * ζ.1.1 0 * (Complex.I * ζ.2.1 0) =
      Complex.exp ((Real.pi * circlePhase ζ : ℝ) * Complex.I) := by
  have h1 : ∀ z : ℂ, ‖z‖ = 1 → -Complex.I * z = Complex.exp ((-Complex.I * z).arg * Complex.I) :=
    fun z hz => by simpa [hz] using (Complex.norm_mul_exp_arg_mul_I (-Complex.I * z)).symm
  rw [circlePhase, mul_div_cancel₀ _ Real.pi_ne_zero, Complex.ofReal_add, add_mul, Complex.exp_add,
    ← h1 _ h.1, ← h1 _ h.2]
  ring

/-- The phases at the corners. -/
theorem circlePhase_corners (b : Bool × Bool) :
    circlePhase (corners b) = (if b.1 then 0 else 1) + (if b.2 then 0 else 1) - 1 := by
  have h : ∀ b, (-Complex.I * (corner b).1 0).arg / Real.pi = (if b then 0 else 1) - 1 / 2 := by
    have hpi := Real.pi_ne_zero
    rintro (_ | _)
    · simp [corner, leftCorner]
      field_simp
      norm_num
    · simp [corner, rightCorner]
      field_simp
  rw [circlePhase, add_div]
  refine (congrArg₂ _ (h b.1) (h b.2)).trans ?_
  ring

/-- A real linear function agrees with a complex linear one on the real multiples of the vectors of
a basis. -/
theorem exists_linearMap_eq {n : ℕ} (A : (Fin n → ℂ) →L[ℝ] ℝ) {e : Fin n → ℂ} (he : ∀ j, e j ≠ 0) :
    ∃ f : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ x : Fin n → ℝ, f (fun j => x j * e j) = A fun j => x j * e j := by
  refine ⟨∑ j, (A (Pi.single j (e j)) / e j : ℂ) • LinearMap.proj j, fun x => ?_⟩
  have h : (fun j => (x j : ℂ) * e j) = ∑ j, x j • Pi.single j (e j) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc (∑ j, (A (Pi.single j (e j)) / e j : ℂ) • LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (fun j => x j * e j) = ∑ j, (x j * A (Pi.single j (e j)) : ℂ) := by
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := he j
        simp
        field_simp
    _ = A fun j => x j * e j := by
      rw [h, map_sum]
      push_cast
      simp

/-! ### Tangent vectors at the corners -/

/-- At the corners real vectors are tangent to the axis. -/
theorem mem_tangentVectors_realLine (b : Bool) {w : Fin 1 → ℂ} (hw : (w 0).im = 0) :
    w ∈ tangentVectors realLine (corner b) := by
  have e : realLine = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.realAxisTorus :=
    ext mem_realLine_iff
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val]
  cases b
  · exact (tangentVectors_realAxisTorus (z := -1) (by simp)).symm ▸ hw
  · exact (tangentVectors_realAxisTorus (z := 1) (by simp)).symm ▸ hw

/-- At the corners imaginary vectors are tangent to the circle. -/
theorem mem_tangentVectors_unitCircle (b : Bool) {w : Fin 1 → ℂ} (hw : (w 0).re = 0) :
    w ∈ tangentVectors unitCircle (corner b) := by
  have e : unitCircle = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.puncturedCircleTorus :=
    ext mem_unitCircle_iff
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val]
  cases b
  · exact (tangentVectors_puncturedCircleTorus (z := -1) (by simp) leftCorner.2).symm ▸
      by simpa using hw
  · exact (tangentVectors_puncturedCircleTorus (z := 1) (by simp) rightCorner.2).symm ▸
      by simpa using hw

section Tangent

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {F : ℝ → M → M}
  {L₀ L₁ : Set M} {x : M}

/-- Near a corner the moving subset is a product. -/
theorem tangentVectors_movingSet_corners (b : Bool × Bool) :
    tangentVectors (movingSet F L₁) (x, corners b) = tangentVectors (d := d + (1 + 1))
      ((F (bend (corners b)) '' L₁) ×ˢ (unitCircle ×ˢ unitCircle)) (x, corners b) := by
  refine tangentVectors_congr ?_
  filter_upwards [(continuous_snd.tendsto (x, corners b)).eventually (eventually_bend_eq b)]
    with q hq
  have h := hq.trans (eventually_bend_eq b).self_of_nhds.symm
  exact ⟨fun hp => ⟨h ▸ hp.2.2, hp.1, hp.2.1⟩, fun hp => ⟨hp.2.1, hp.2.2, h ▸ hp.1⟩⟩

/-- The angles of the suspension at a corner. -/
def cornerAngles (θ : Fin d → ℝ) : Fin (d + (1 + 1)) → ℝ := Fin.append θ fun _ => Real.pi / 2

/-- The first part of the rotation by these angles. -/
theorem fst_endRotation_cornerAngles (θ : Fin d → ℝ) (v : Fin (d + (1 + 1)) → ℂ) :
    (joinSplitting d (1 + 1)).fst (TR.endRotation (cornerAngles θ) 1 v) =
      TR.endRotation θ 1 ((joinSplitting d (1 + 1)).fst v) := funext fun k =>
  congrArg (fun a : ℝ => Complex.exp (a * Complex.I * (1 : ℝ)) * v (Fin.castAdd (1 + 1) k))
    (Fin.append_left θ _ k)

/-- The second part of the rotation by these angles. -/
theorem snd_endRotation_cornerAngles (θ : Fin d → ℝ) (v : Fin (d + (1 + 1)) → ℂ) :
    (joinSplitting d (1 + 1)).snd (TR.endRotation (cornerAngles θ) 1 v) =
      Complex.I • (joinSplitting d (1 + 1)).snd v := funext fun k =>
  (congrArg (fun a : ℝ => Complex.exp (a * Complex.I * (1 : ℝ)) * v (Fin.natAdd d k))
    (Fin.append_right θ _ k)).trans (by
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
        Complex.ofReal_one, mul_one]
      rfl)

/-- At a corner a complex basis for the two subsets gives one for the suspension. -/
theorem isEndBasis_corners {b : Bool × Bool} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}
    (h : IsEndBasis L₀ (F (bend (corners b)) '' L₁) x B θ) :
    IsEndBasis (restingSet L₀) (movingSet F L₁) (x, corners b)
      (blockMap (joinSplitting d (1 + 1)) B (Gauge.mulI (1 + 1))) (cornerAngles θ) where
  isUnit := (inverse_blockMap h.isUnit (Units.mk (Gauge.mulI (1 + 1)) (-Gauge.mulI (1 + 1))
    (by ext; simp [← mul_assoc]) (by ext; simp [← mul_assoc])).isUnit).1
  commute := by
    rw [← blockMap_mulI (joinSplitting d (1 + 1)), Commute, SemiconjBy, blockMap_mul, blockMap_mul,
      h.commute.eq]
  isGeneric := by
    refine Fin.addCases (fun k => ?_) fun k n hn => ?_
    · rw [cornerAngles, Fin.append_left]
      exact h.isGeneric k
    · rw [cornerAngles, Fin.append_right] at hn
      have h1 : (1 : ℝ) = 2 * n := by
        have := Real.pi_pos
        field_simp at hn
        exact hn
      have h2 : (1 : ℤ) = 2 * n := mod_cast h1
      omega
  snd v hv := by
    obtain ⟨h1, h2⟩ := (joinSplitting d (1 + 1)).fst_snd_mem_realVectors hv
    rw [tangentVectors_movingSet_corners, tangentVectors_prod, blockMap_eq_join]
    refine mem_image_of_mem _ ⟨h.snd _ h1, ?_⟩
    rw [tangentVectors_prod]
    refine ⟨(joinEquiv 1 1).symm _, ⟨mem_tangentVectors_unitCircle b.1 ?_,
      mem_tangentVectors_unitCircle b.2 ?_⟩, (joinEquiv 1 1).apply_symm_apply _⟩
    · show (Complex.I * (joinSplitting d (1 + 1)).snd v 0).re = 0
      simpa using h2 0
    · show (Complex.I * (joinSplitting d (1 + 1)).snd v 1).re = 0
      simpa using h2 1
  fst v hv := by
    obtain ⟨h1, h2⟩ := (joinSplitting d (1 + 1)).fst_snd_mem_realVectors hv
    rw [restingSet, tangentVectors_prod, blockMap_eq_join, fst_endRotation_cornerAngles,
      snd_endRotation_cornerAngles]
    refine mem_image_of_mem _ ⟨h.fst _ h1, ?_⟩
    rw [tangentVectors_prod]
    refine ⟨(joinEquiv 1 1).symm _, ⟨mem_tangentVectors_realLine b.1 ?_,
      mem_tangentVectors_realLine b.2 ?_⟩, (joinEquiv 1 1).apply_symm_apply _⟩
    · show (Complex.I * (Complex.I * (joinSplitting d (1 + 1)).snd v 0)).im = 0
      simpa using h2 0
    · show (Complex.I * (Complex.I * (joinSplitting d (1 + 1)).snd v 1)).im = 0
      simpa using h2 1

end Tangent

/-! ### The gradings -/

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The moving subset is graded, continuously in the time. -/
structure IsGradedMotion (ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (F : ℝ → M → M) (L₀ L₁ : Set M)
    (g₀ : M → ℝ) (g : ℝ → M → ℝ) : Prop where
  isPhasedPair : ∀ r ∈ Icc (0 : ℝ) 1, IsPhasedPair ν L₀ (F r '' L₁) g₀ (g r)
  continuousOn : ContinuousOn (fun q : ℝ × M => g q.1 (F q.1 q.2)) (Icc 0 1 ×ˢ L₁)

namespace IsGradedMotion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E}
  {F F' : ℝ → M → M} {L₀ L₁ : Set M} (hF : IsExactMotion (d := d) ι F F' L₁)
  {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ} {g : ℝ → M → ℝ}
  (hg : IsGradedMotion ν F L₀ L₁ g₀ g)

include hF hg

/-- The phases on the moving subset. -/
theorem exists_volume_eq {p : M × PlanePair} (hp : p ∈ movingSet F L₁)
    {V : Fin (d + (1 + 1)) → Fin (d + (1 + 1)) → ℂ}
    (hV : ∀ i, V i ∈ tangentVectors (movingSet F L₁) p) : ∃ c : ℝ, suspendedVolume (ν p.1) V =
      c * Complex.exp ((Real.pi * (g (bend p.2) p.1 + circlePhase p.2) : ℝ) * Complex.I) := by
  obtain ⟨m, ζ⟩ := p
  obtain ⟨hζ, hζ', l, hl, rfl : F (bend ζ) l = m⟩ := hp
  choose u hu x t ht hVt using fun i => exists_of_mem_tangentVectors_movingSet hF.contMDiff
    hF.contMDiff_inv hF.leftInverse (hV i)
  set D := motionDerivative (d := d) F (bend ζ) l
  set e : Fin (1 + 1) → ℂ := fun j => Complex.I * joinEquiv 1 1 (ζ.1.1, ζ.2.1) j
  have he0 : e 0 = Complex.I * ζ.1.1 0 :=
    congrArg (Complex.I * ·) (joinEquiv_castAdd (ζ.1.1, ζ.2.1) 0)
  have he1 : e 1 = Complex.I * ζ.2.1 0 :=
    congrArg (Complex.I * ·) (joinEquiv_natAdd (ζ.1.1, ζ.2.1) 0)
  have hem := mul_eq_exp_circlePhase (ζ := ζ) ⟨hζ, hζ'⟩
  rw [← he0, ← he1] at hem
  have he : ∀ j, e j ≠ 0 :=
    Fin.forall_fin_two.2 (mul_ne_zero_iff.1 (hem ▸ Complex.exp_ne_zero _))
  obtain ⟨f, hf⟩ := exists_linearMap_eq (derivAt bend ζ) he
  have ht' : ∀ i, t i = fun j => x i j * e j := fun i => funext (ht i)
  have hV' : V = fun i => joinEquiv d (1 + 1) (D (0, u i) + f (t i) • D (1, 0), t i) :=
    funext fun i => by
      rw [hVt i, ht', hf, Complex.coe_smul, ← map_smul, ← map_add]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, zero_add, add_zero]
      rfl
  obtain ⟨c, hc⟩ := exists_suspendedVolume_eq (ν (F (bend ζ) l)) _ e (w := fun i => D (0, u i)) x
    fun k => (hg.isPhasedPair (bend ζ) (bend_mem ζ)).phase_snd _ (mem_image_of_mem _ hl) _ fun i =>
      motionDerivative_mem_tangentVectors hF.contMDiff _ (hu (k i))
  refine ⟨c, ?_⟩
  rw [hV', suspendedVolume_shear]
  simp only [ht']
  rw [hc, hem, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The suspended volume forms have continuous phases on the two subsets of the suspension. -/
theorem isPhasedPair_suspension :
    IsPhasedPair (fun p : M × PlanePair => suspendedVolume (ν p.1)) (restingSet L₀) (movingSet F L₁)
      (fun p => g₀ p.1) fun p => g (bend p.2) p.1 + circlePhase p.2 := by
  have h0 := hg.isPhasedPair 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨continuousOn_volumeInChart_suspendedVolume h0.continuousOn,
    fun p => suspendedVolume_ne_zero (h0.ne_zero p.1),
    h0.continuousOn_fst.comp continuousOn_fst fun p hp => hp.1, ?_, fun p hp V hV => ?_,
    fun p hp V hV => hg.exists_volume_eq hF hp hV⟩
  · have h1 : Continuous fun p : M × PlanePair => (bend p.2, F' (bend p.2) p.1) :=
      have h2 := contMDiff_bend.continuous.comp (continuous_snd (X := M))
      h2.prodMk (hF.contMDiff_inv.continuous.comp (h2.prodMk continuous_fst))
    refine ContinuousOn.add ((hg.continuousOn.comp h1.continuousOn ?_).congr fun p _ => ?_)
      (continuousOn_circlePhase.comp continuousOn_snd fun p hp => ⟨hp.1, hp.2.1⟩)
    · rintro p ⟨-, -, l, hl, hlp⟩
      refine ⟨bend_mem _, ?_⟩
      simp only [← hlp]
      rwa [hF.leftInverse]
    · exact congrArg (g (bend p.2)) (hF.rightInverse _ p.1).symm
  · choose w hw x hx using fun i => exists_of_mem_tangentVectors_restingSet (hV i)
    obtain ⟨c, hc⟩ := exists_suspendedVolume_eq (ν p.1) _ (fun _ => 1) x fun k =>
      h0.phase_fst p.1 hp.1 _ fun i => hw (k i)
    refine ⟨c, ?_⟩
    simpa only [mul_one, ← hx] using hc

/-- **The suspension is graded**, and a corner adds one to the degree for each coordinate `-1`. -/
theorem exists_isPhasedPair :
    ∃ (ν' : M × PlanePair → (Fin (d + (1 + 1)) → ℂ) [⋀^Fin (d + (1 + 1))]→ₗ[ℂ] ℂ)
      (gα gβ : M × PlanePair → ℝ),
      IsPhasedPair ν' (restingSet L₀) (movingSet F L₁) gα gβ ∧
      ∀ (b : Bool × Bool), ∀ x ∈ L₀ ∩ F (bend (corners b)) '' L₁,
        ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
          IsEndBasis L₀ (F (bend (corners b)) '' L₁) x B θ →
          ∃ (B' : (Fin (d + (1 + 1)) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ))
            (θ' : Fin (d + (1 + 1)) → ℝ),
            IsEndBasis (restingSet L₀) (movingSet F L₁) (x, corners b) B' θ' ∧
            degree gα gβ θ' (x, corners b) = degree g₀ (g (bend (corners b))) θ x +
              (if b.1 then 0 else 1) + (if b.2 then 0 else 1) := by
  refine ⟨_, _, _, hg.isPhasedPair_suspension hF, fun b x _ B θ h =>
    ⟨_, _, isEndBasis_corners h, ?_⟩⟩
  have h1 : Int.fract (Real.pi / 2 / Real.pi) = 1 / 2 := by
    rw [div_div_cancel_left' Real.pi_ne_zero, Int.fract_eq_self.2] <;> norm_num
  simp only [degree, cornerAngles, circlePhase_corners, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

end IsGradedMotion

end SeidelSmith
