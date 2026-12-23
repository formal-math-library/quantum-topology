/-
Gradings along the shift of the planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Graded
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Shift

/-!
# Gradings along the shift

A subset of the product of a manifold with planes that lies over the axes, except near the origins
of the planes, is shifted along the diagonals.  On its tangent vectors the derivative of the shift
is multiplication by complex numbers that are never negative, one for each plane.  So the gradings
go along, by the arguments of these numbers.

## Main definitions and results

* `SymplecticKhovanov.turn r ζ`: the number by which the shift multiplies tangent vectors of the
  axes.
* `SymplecticKhovanov.hasDerivAt_diagonalShift`: the derivative along a curve in the axes.
* `SymplecticKhovanov.exists_isGradedMotion_shiftPlanes`: the gradings.
-/

open EmbeddedKahler Function HeegaardFloer SeidelSmith Set Topology
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

/-- The number by which the shift multiplies the tangent vectors of the axes at `ζ`. -/
def turn (r : ℝ) (ζ : ℂ) : ℂ :=
  1 + (2 * r * deriv Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) : ℝ) * ((1 + Complex.I) * conj ζ)

/-- The smooth transition is constant where it is complete. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (h : 1 < t) : deriv Real.smoothTransition t = 0 :=
  (Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun _ hy =>
    Real.smoothTransition.one_of_one_le (le_of_lt hy))).trans (deriv_const t (1 : ℝ))

/-- Near the diagonal the shift is a translation. -/
theorem turn_eq_one (r : ℝ) {ζ : ℂ} (h : (ζ.re - ζ.im) ^ 2 < 8) : turn r ζ = 1 := by
  rw [turn, deriv_smoothTransition_eq_zero (by linarith)]
  simp

/-- The factor is never negative. -/
theorem turn_mem_slitPlane (r : ℝ) (ζ : ℂ) : turn r ζ ∈ Complex.slitPlane := by
  by_cases h : (ζ.re - ζ.im) ^ 2 < 8
  · rw [turn_eq_one r h]
    exact Complex.one_mem_slitPlane
  rw [turn]
  generalize 2 * r * deriv Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) = c
  have h1 : (1 + (c : ℂ) * ((1 + Complex.I) * conj ζ)).im = c * (ζ.re - ζ.im) := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.mul_im]
    simp only [Complex.one_im, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.mem_slitPlane_iff, h1]
  rcases eq_or_ne c 0 with rfl | h3
  · simp
  · exact Or.inr (mul_ne_zero h3 fun h4 => h (by simp [h4]))

/-- The factor is continuous. -/
theorem continuous_turn : Continuous fun q : ℝ × ℂ => turn q.1 q.2 := by
  have h : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have h1 : Continuous fun q : ℝ × ℂ => 9 - (q.2.re - q.2.im) ^ 2 := by fun_prop
  have h2 := h.comp h1
  have h3 : Continuous fun q : ℝ × ℂ =>
      2 * q.1 * deriv Real.smoothTransition (9 - (q.2.re - q.2.im) ^ 2) :=
    (continuous_const.mul continuous_fst).mul h2
  exact continuous_const.add ((Complex.continuous_ofReal.comp h3).mul
    (continuous_const.mul (Complex.continuous_conj.comp continuous_snd)))

/-- On the tangent vectors of the axes the derivative of the shift is a multiplication. -/
theorem hasDerivAt_diagonalShift {c : ℝ → ℂ} {t : ℝ} {v : ℂ} (hc : HasDerivAt c v t)
    (h : ∀ s, c s ∈ cross) (r : ℝ) :
    HasDerivAt (fun s => diagonalShift r (c s)) (turn r (c t) * v) t := by
  have hre : HasDerivAt (fun s => (c s).re) v.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun s => (c s).im) v.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  set σ := deriv Real.smoothTransition (9 - ((c t).re - (c t).im) ^ 2) with hσ
  have h1 : HasDerivAt Real.smoothTransition σ (9 - ((c t).re - (c t).im) ^ 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h2 := (h1.comp t (((hre.sub him).pow 2).const_sub 9)).const_mul r
  have h3 := hc.sub (h2.ofReal_comp.mul_const (1 + Complex.I))
  refine h3.congr_deriv ?_
  rw [turn, ← hσ]
  by_cases h4 : ‖c t‖ ≤ 1 / 2
  · have h5 : σ = 0 := deriv_smoothTransition_eq_zero (by
      have h6 := Complex.normSq_eq_norm_sq (c t)
      rw [Complex.normSq_apply] at h6
      nlinarith [norm_nonneg (c t), sq_nonneg ((c t).re + (c t).im)])
    simp [h5]
  have h5 : ∀ᶠ s in 𝓝 t, (c s).re * (c s).im = 0 := by
    filter_upwards [hc.continuousAt.norm.eventually (lt_mem_nhds (not_le.1 h4))] with s hs
    exact (h s).2 hs.le
  have h6 : (c t).re * (c t).im = 0 := h5.self_of_nhds
  have h7 : v.re * (c t).im + (c t).re * v.im = 0 :=
    (hre.mul him).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h5)
  have h8 : (c t).re = 0 ∧ v.re = 0 ∨ (c t).im = 0 ∧ v.im = 0 := by
    have h9 : c t ≠ 0 := fun h9 => h4 (by simp [h9])
    rcases mul_eq_zero.1 h6 with h10 | h10
    · refine Or.inl ⟨h10, ?_⟩
      rw [h10, zero_mul, add_zero] at h7
      exact (mul_eq_zero.1 h7).resolve_right fun h11 => h9 (Complex.ext h10 h11)
    · refine Or.inr ⟨h10, ?_⟩
      rw [h10, mul_zero, zero_add] at h7
      exact (mul_eq_zero.1 h7).resolve_left fun h11 => h9 (Complex.ext h11 h10)
  rcases h8 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> refine Complex.ext ?_ ?_ <;> simp [h9, h10] <;> ring

variable {d N : ℕ} {M : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Volume forms of tuples, after a multiplication of the coordinates. -/
theorem volume_mul {n : ℕ} (ν : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) (c : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) : ν (fun i k => c k * v i k) = (∏ k, c k) * ν v := by
  rw [ν.eq_smul_basis_det (Pi.basisFun ℂ (Fin n)), AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, Pi.basisFun_det_apply, Pi.basisFun_det_apply]
  exact (congrArg _ (Matrix.det_mul_row c (Matrix.of v))).trans (mul_left_comm _ _ _)

variable [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {s : ℝ}

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  (hι : IsKahlerEmbedding (d := d + N) (planesEmbedding s N ι)) (hs : 0 < s)

include hs

/-- The volume forms are the same at all points over one point. -/
theorem pullbackVolume_planeVolume (m : M) (ζ ζ' : Fin N → ℂ) :
    pullbackVolume hι (planeVolume N η) (m, ζ) = pullbackVolume hι (planeVolume N η) (m, ζ') := by
  have h1 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι :=
    ((WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff (n := ∞)).contMDiff.comp
      (hι.1.contMDiff.comp (contMDiff_toJoined.comp (contMDiff_id.prodMk
        (contMDiff_const (c := (0 : Fin N → ℂ))))))
  have h2 : differentialAt (d := d + N) (planesEmbedding s N ι) (m, ζ) =
      differentialAt (d := d + N) (planesEmbedding s N ι) (m, ζ') :=
    (hasMFDerivAt_planesEmbedding hs.ne' h1 (m, ζ)).mfderiv.trans
      (hasMFDerivAt_planesEmbedding hs.ne' h1 (m, ζ')).mfderiv.symm
  ext v
  show planeVolume N η (planePoint (ι m) _) (fun i => differentialAt _ _ (v i)) =
    planeVolume N η (planePoint (ι m) _) (fun i => differentialAt _ _ (v i))
  rw [h2]
  rfl

omit hs in
/-- Tangent vectors of the shifted subset are the multiples of tangent vectors of the subset. -/
theorem exists_mem_tangentVectors_shiftPlanes {V : Set (M × (Fin N → ℂ))}
    (hV : ∀ p ∈ V, ∀ k, p.2 k ∈ cross) (r : ℝ) {p : M × (Fin N → ℂ)} {v : Fin (d + N) → ℂ}
    (hv : v ∈ tangentVectors (d := d + N) (shiftPlanes r '' V) (shiftPlanes r p)) :
    ∃ u ∈ tangentVectors (d := d + N) V p,
      v = fun k => Fin.append (fun _ : Fin d => (1 : ℂ)) (fun k => turn r (p.2 k)) k * u k := by
  obtain ⟨c, hc, hcV, hc0, rfl⟩ := hv
  let b (t : ℝ) : M × (Fin N → ℂ) := shiftPlanes (-r) (c t)
  have hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞ b :=
    contMDiff_shiftPlanes.comp (contMDiff_const.prodMk hc)
  have hcb (t : ℝ) : c t = shiftPlanes r (b t) := by
    simpa using (shiftPlanes_neg_shiftPlanes (-r) (c t)).symm
  have hbV (t : ℝ) : b t ∈ V := by
    obtain ⟨q, hq, h⟩ := hcV (mem_range_self t)
    rwa [show b t = q from (congrArg _ h.symm).trans (shiftPlanes_neg_shiftPlanes r q)]
  have hb0 : b 0 = p := (congrArg _ hc0).trans (shiftPlanes_neg_shiftPlanes r p)
  refine ⟨_, ⟨b, hb, range_subset_iff.2 hbV, hb0, rfl⟩, ?_⟩
  let D (e : ℝ → M × (Fin N → ℂ)) : ℝ →L[ℝ] (Fin (d + N) → ℂ) :=
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) e 0
  have h1 {e : ℝ → M × (Fin N → ℂ)} (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞ e) (k : Fin N) :
      HasDerivAt (fun t => (e t).2 k) (D e 1 (Fin.natAdd d k)) 0 := by
    have h : HasFDerivAt (fun t => (e t).2) ((joinSplitting d N).snd.comp (D e)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_joinSnd (d := d) (n := N)
        (e 0)).comp 0 ((he 0).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact hasDerivAt_pi.1 h.hasDerivAt k
  have h2 {e : ℝ → M × (Fin N → ℂ)} (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞ e) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => (e t).1) 0 = (joinSplitting d N).fst.comp (D e) :=
    ((hasMFDerivAt_joinFst (d := d) (n := N) (e 0)).comp 0
      ((he 0).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine funext (Fin.addCases (fun k => ?_) fun k => ?_)
  · rw [Fin.append_left, one_mul]
    have h3 := h2 hb
    exact congrFun (DFunLike.congr_fun ((h2 hc).symm.trans h3) (1 : ℝ)) k
  · rw [Fin.append_right]
    refine (h1 hc k).unique ?_
    rw [← hb0]
    exact (hasDerivAt_diagonalShift (h1 hb k) (fun t => hV _ (hbV t) k) r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrFun (congrArg Prod.snd (hcb t)) k)

/-- **The gradings go along with the shift.** -/
theorem exists_isGradedMotion_shiftPlanes {T V : Set (M × (Fin N → ℂ))}
    {gα gβ : M × (Fin N → ℂ) → ℝ} (hV : ∀ p ∈ V, ∀ k, p.2 k ∈ cross)
    (h : IsPhasedPair (pullbackVolume hι (planeVolume N η)) T V gα gβ) :
    ∃ g, IsGradedMotion (pullbackVolume hι (planeVolume N η)) shiftPlanes T V gα g ∧
      (∀ p, g 0 p = gβ p) ∧ ∀ S m, g 1 (m, vertex S) = gβ (m, corner 2 S) := by
  have hF : Continuous (uncurry (shiftPlanes : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ))) :=
    (contMDiff_shiftPlanes (d := d)).continuous
  have h1 (k : Fin N) : Continuous fun q : ℝ × (M × (Fin N → ℂ)) => turn q.1 (q.2.2 k) :=
    continuous_turn.comp (f := fun q : ℝ × (M × (Fin N → ℂ)) => (q.1, q.2.2 k)) (by fun_prop)
  have ht : Continuous fun q : ℝ × (M × (Fin N → ℂ)) => (∑ k, (turn q.1 (q.2.2 k)).arg) / Real.pi :=
    (continuous_finsetSum _ fun k _ => continuous_iff_continuousAt.2 fun q =>
      (Complex.continuousAt_arg (turn_mem_slitPlane _ _)).comp
        (f := fun q : ℝ × (M × (Fin N → ℂ)) => turn q.1 (q.2.2 k)) (h1 k).continuousAt).div_const _
  refine ⟨fun r q => gβ (shiftPlanes (-r) q) +
    (∑ k, (turn r ((shiftPlanes (-r) q).2 k)).arg) / Real.pi, ⟨fun r _ => ⟨h.continuousOn,
      h.ne_zero, h.continuousOn_fst, ?_, h.phase_fst, ?_⟩, ?_⟩, fun p => ?_, fun S m => ?_⟩
  · have h1 : Continuous (shiftPlanes (-r) : M × (Fin N → ℂ) → M × (Fin N → ℂ)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    refine (h.continuousOn_snd.comp h1.continuousOn ?_).add
      (ht.comp (continuous_const.prodMk h1)).continuousOn
    rintro _ ⟨p, hp, rfl⟩
    rwa [shiftPlanes_neg_shiftPlanes]
  · rintro _ ⟨p, hp, rfl⟩ v hv
    choose u hu huv using fun i => exists_mem_tangentVectors_shiftPlanes hV r (hv i)
    obtain ⟨a, ha⟩ := h.phase_snd p hp u hu
    refine ⟨(∏ k, ‖turn r (p.2 k)‖) * a, ?_⟩
    have h2 : ∏ k, turn r (p.2 k) = (∏ k, ‖turn r (p.2 k)‖ : ℝ) *
        Complex.exp ((∑ k, (turn r (p.2 k)).arg : ℝ) * Complex.I) := by
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => (Complex.norm_mul_exp_arg_mul_I _).symm
    rw [show shiftPlanes r p = (p.1, (shiftPlanes r p).2) from rfl,
      pullbackVolume_planeVolume hι hs p.1 _ p.2, funext huv, volume_mul, ha, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul]
    rw [h2, show (p.1, (shiftPlanes r p).2) = shiftPlanes r p from rfl, shiftPlanes_neg_shiftPlanes,
      mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring
  · refine ((h.continuousOn_snd.comp continuousOn_snd fun q hq => hq.2).add
      ht.continuousOn).congr fun q _ => ?_
    simp only [shiftPlanes_neg_shiftPlanes]
    rfl
  · have h2 : shiftPlanes 0 p = p :=
      Prod.ext rfl (funext fun k => by simp [shiftPlanes, diagonalShift])
    simp [h2, turn]
  · have h2 : shiftPlanes (-1) (m, vertex S) = (m, corner 2 S) :=
      shiftPlanes_neg_shiftPlanes 1 (m, corner 2 S)
    have h3 (k : Fin N) : turn 1 (corner 2 S k) = 1 :=
      turn_eq_one 1 (by cases h : S k <;> simp [corner, h] <;> norm_num)
    simp [h2, h3]

end SymplecticKhovanov
