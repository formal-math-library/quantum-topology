/-
Forms on manifolds which share a half, carried from one to the other.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Inverse
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ModelTransfer

/-!
# Forms on a common half

Let two manifolds with long necks share a half, and let connections on them be gauge equivalent on
this half.  The gauge transformation and a cut-off on the neck carry forms from one manifold to the
other, and the linearised equation up to the slope of the cut-off.

## Main definitions

* `FurtherProofs.PropertyP.halfTransfer i k χ w f`: the form `f` carried along.

## Main results

* `FurtherProofs.PropertyP.IsNeckHalf.exists_piece`: the linearised equation on a half.
* `FurtherProofs.PropertyP.IsNeckHalf.exists_transfer`: forms of class `L²_1` and `L²`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

section Quotient

variable {u v : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (hv : v ∈ gaugeGroup I q)
include hu hv

/-- Quotients of gauge transformations. -/
theorem inv_mul_mem_gaugeGroup : (fun x => (v x)⁻¹ * u x) ∈ gaugeGroup I q :=
  (gaugeGroup I q).mul_mem (inv_mem_gaugeGroup hv) hu

/-- Two transforms of one connection. -/
theorem gaugeTransform_quotient (B : Fin 4 → M → ℍ[ℝ]) :
    gaugeTransform e (fun x => ((v x)⁻¹ * u x)⁻¹) (gaugeTransform e u B) =
      gaugeTransform e v B := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp)) ((inv_mem_gaugeGroup
    (inv_mul_mem_gaugeGroup hu hv)).1.mdifferentiable (by simp)) h0]
  congr 1
  funext x
  simp [h0]

private theorem norm_frameDeriv_quotient_le {m : ℝ} (hum : ∀ j x, ‖frameDeriv e j u x‖ ≤ m)
    (hvm : ∀ j x, ‖frameDeriv e j v x‖ ≤ m) (j : Fin 4) (x : M) :
    ‖frameDeriv e j (fun x => (v x)⁻¹ * u x) x‖ ≤ 2 * m := by
  have hd := hv.1.mdifferentiable (by simp) x
  rw [frameDeriv_fun_mul e j ((inv_mem_gaugeGroup hv).1.mdifferentiable (by simp) x)
    (hu.1.mdifferentiable (by simp) x), frameDeriv_inv hd (ne_zero_of_mem_gaugeGroup hv x)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, norm_inv, hu.2.1, hv.2.1, inv_one, one_mul, mul_one]
  linarith [hum j x, hvm j x]

end Quotient

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {he : IsLocalFrameOn I E ∞ e univ}

section Norm

variable {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (hb : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C)

/-- Conjugation does not increase the norm of forms of class `L²`. -/
theorem norm_conjugateLp_le (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    ‖conjugateLp hu hb F‖ ≤ ‖F‖ := by
  refine Lp.norm_le_norm_of_ae_le (f := (conjugateLp hu hb F).1) (g := F.1) ?_
  filter_upwards [coeFn_conjugateLp hu hb F] with x hx
  rw [hx, norm_twistForm_apply (hu.2.1 x)]

variable [BoundarylessManifold I M] [T2Space M]

/-- The norm of conjugates of forms of class `L²_1`. -/
theorem norm_conjugateJets_le (ht : IsTwist e q) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i x, ‖frameDeriv e i u x‖ ≤ m) (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖conjugateJets he hu hb ht J‖ ≤ (1 + 2 * m) * ‖J‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (f := (conjugateJets he hu hb ht J).1.1) (g := J.1.1) ?_
  filter_upwards [coeFn_conjugateJets hu hb ht J] with x hx
  have h1 := norm_fst_le (J.1.1 x)
  have h2 := norm_snd_le (J.1.1 x)
  rw [hx]
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  · rw [norm_twistForm_apply (hu.2.1 x)]
    nlinarith [norm_nonneg (J.1.1 x)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_twistForm_apply (hu.2.1 x)]
    have h3 := (frameDeriv e i (twistForm u) x).le_of_opNorm_le
      ((norm_frameDeriv_twistForm_le (hu.1 x) (hu.2.1 x) i).trans
        (mul_le_mul_of_nonneg_left (hm i x) zero_le_two)) (J.1.1 x).1
    have h4 := (norm_le_pi_norm (J.1.1 x).2 i).trans h2
    nlinarith [mul_le_mul_of_nonneg_left h1 hm0]

end Norm

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L] [MulAction G L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ} [Fintype G]
  {i : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T D : ℝ} {p : ℝ → ℝ}
  {P : Perturbation (I := I) e q} {P₁ : Perturbation (I := I) e' q} {A : Fin 4 → M → ℍ[ℝ]}
  {B : Fin 4 → L → ℍ[ℝ]} {K K₁ : ℝ≥0}

/-- **The linearised equation on a half**, with a cut-off which is a function of the time. -/
theorem IsNeckHalf.exists_piece (h : IsNeckHalf G e' e i s σ T) (hs : IsNeckTimeFunction G e' s)
    (hσ : IsNeckTimeFunction G e σ) (hT : 0 < T) (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1)
    (hp0 : ∀ t, 1 / 2 ≤ t → p t = 0) (hpc : ∀ t ≤ -1 / 2, p t = p (-1)) (hD : ∀ t, |deriv p t| ≤ D)
    (hDT : D ≤ T) (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x))
    (hPP₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hK : IsEmbedded he q K)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (ht₁ : IsTwist e' q)
    (hB : IsConnection I q B) (hm₁ : MemLp (deformationPotential he' B) ∞ (frameVolume e'))
    (hK₁ : IsEmbedded he' q K₁) (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B l x) : ∃ cut cutF glue glueF,
      IsPiece (sliceDeriv P ht hA hm hK hd 0) (sliceDeriv P₁ ht₁ hB hm₁ hK₁ hd₁ 0) cut cutF glue
        glueF (‖symbolSum‖ * (D / T)) ∧ CutsJets i (fun x => p (s x / T - 1)) cut ∧
      CutsFunctions i (fun x => p (s x / T - 1)) cutF ∧
      CutsJets i.symm (fun y => p (σ y / T)) glue ∧
      CutsFunctions i.symm (fun y => p (σ y / T)) glueF := by
  have hi := h.isTwistedCutoff hs hσ hT hp hp1 hp0 hD
  have h1 : ∀ u, p (max (-T) (min T u) / T) = p (u / T) := fun u => by
    rcases le_total u (-T) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, neg_div, div_self hT.ne',
        hpc (u / T) (by rw [div_le_iff₀ hT]; linarith)]
    rcases le_total u T with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by linarith), div_self hT.ne', hp0 1 (by norm_num),
        hp0 (u / T) (by rw [le_div_iff₀ hT]; linarith)]
  have h2 : ∀ u, p (max 0 u / T - 1) = p (u / T - 1) := fun u => by
    rcases le_total u 0 with h | h
    · rw [max_eq_left h, zero_div, zero_sub, hpc (u / T - 1)]
      have := div_nonpos_of_nonpos_of_nonneg h hT.le
      linarith
    · rw [max_eq_right h]
  have hM := fun x y (hxy : max (-T) (min T (σ y)) = max (-T) (min T (σ x))) =>
    show p (σ y / T) = p (σ x / T) by rw [← h1, hxy, h1]
  have hL := fun x y (hxy : max 0 (s y) = max 0 (s x)) =>
    show p (s y / T - 1) = p (s x / T - 1) by rw [← h2, hxy, h2]
  have hb := commutesUpTo_slicePotential ht hA hm hK hd ht₁ hB hm₁ hK₁ hd₁ hi hP hP₁ hM hL hPP₁
    fun x hx => hAB x (lt_of_not_ge fun h' => hx (hp0 _ (by
      linarith [(le_div_iff₀ hT).2 h'])))
  have hb' := commutesUpTo_slicePotential ht₁ hB hm₁ hK₁ hd₁ ht hA hm hK hd hi.symm hP₁ hP hL hM
    (hPP₁.symm fun x hx y => h.clamp_eq hT hx) fun y hy => h.apply_symm hT hAB
      (lt_of_not_ge fun h' => hy (hp0 _ h'))
  have h3 := exists_isPiece (hasSymbol_sliceDeriv P ht hA hm hK hd)
    (hasSymbol_sliceDeriv P₁ ht₁ hB hm₁ hK₁ hd₁) ht ht₁ hi hb hb' (by rwa [div_le_one hT])
  rwa [add_zero] at h3

section Transfer

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M'] [SigmaCompactSpace M']
  [T2Space M'] [MulAction G M'] {f : Fin 4 → (x : M') → TangentSpace I x}
  {hf : IsLocalFrameOn I E ∞ f univ} {k : OpenPartialHomeomorph L M'} {τ : M' → ℝ}
  {P' : Perturbation (I := I) f q} {A' : Fin 4 → M' → ℍ[ℝ]} {K' : ℝ≥0} {u v : L → ℍ[ℝ]}

/-- The form `φ` on `M`, carried along the common half `L` to `M'`, with the cut-off `χ` and the
conjugation by `w`. -/
def halfTransfer (i : OpenPartialHomeomorph L M) (k : OpenPartialHomeomorph L M') (χ : M' → ℝ)
    (w : L → ℍ[ℝ]) (φ : M → FormSpace) (y : M') : FormSpace :=
  χ y • twistForm w (k.symm y) (φ (i (k.symm y)))

/-- The operators `l` and `lF` carry forms on `M` of class `L²_1` and `L²` along the common half `L`
to `M'`, where `τ` is the time, with the cut-off `p` and the conjugation by `w`. -/
structure IsHalfTransfer (e' : Fin 4 → (x : L) → TangentSpace I x) (i : OpenPartialHomeomorph L M)
    (k : OpenPartialHomeomorph L M') (τ : M' → ℝ) (T : ℝ) (p : ℝ → ℝ) (w : L → ℍ[ℝ])
    (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms hf)
    (lF : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) : Prop where
  value_eq (J : TwistedJets (twistForm q) imaginaryForms he) : (fun y => ((l J).1.1 y).1)
    =ᵐ[frameVolume f] halfTransfer i k (fun y => p (τ y / T)) w fun x => (J.1.1 x).1
  function_eq (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    (lF F).1 =ᵐ[frameVolume f] halfTransfer i k (fun y => p (τ y / T)) w F.1
  jet_eq (J : TwistedJets (twistForm q) imaginaryForms he) : ∀ᵐ y ∂frameVolume f,
    τ y / T < -1 / 2 → (l J).1.1 y = prolong e' (twistForm w) (k.symm y) (J.1.1 (i (k.symm y)))
  jet_eq_zero (J : TwistedJets (twistForm q) imaginaryForms he) : ∀ᵐ y ∂frameVolume f,
    1 / 2 < τ y / T → (l J).1.1 y = 0
  norm_le (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) : ‖lF F‖ ≤ ‖F‖

/-- The cut-off which is one where the others do not vanish. -/
private def outerProfile (t : ℝ) : ℝ := neckLeft (3 * t - 1)

private theorem contDiff_outerProfile : ContDiff ℝ ∞ outerProfile :=
  contDiff_neckLeft.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem outerProfile_eq_one {t : ℝ} (ht : t ≤ 1 / 6) : outerProfile t = 1 :=
  neckLeft_eq_one (by linarith)

private theorem abs_deriv_outerProfile_le {D : ℝ} (hD : ∀ t, |deriv neckLeft t| ≤ D) (t : ℝ) :
    |deriv outerProfile t| ≤ 3 * D := by
  have h1 : HasDerivAt outerProfile (deriv neckLeft (3 * t - 1) * (3 * 1)) t :=
    ((contDiff_neckLeft.differentiable (by simp)) (3 * t - 1)).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 3).sub_const 1)
  rw [h1.deriv, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  exact mul_le_mul_of_nonneg_left (hD _) (by norm_num)

/-- **Forms on a common half are carried along** by the gauge transformation of the connections, and
so is the linearised equation up to the slope of the cut-off. -/
theorem IsNeckHalf.exists_transfer (h : IsNeckHalf G e' e i s σ T) (h' : IsNeckHalf G e' f k s τ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : IsNeckTimeFunction G e σ)
    (hτ : IsNeckTimeFunction G f τ) (hT : 0 < T) (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1)
    (hp0 : ∀ t, 1 / 6 ≤ t → p t = 0) (hpc : ∀ t ≤ -1 / 2, p t = 1)
    (hpD : ∀ t, |deriv p t| ≤ 3 * D) (hD : ∀ t, |deriv neckLeft t| ≤ D) (hDT : 3 * D ≤ T)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP' : P'.IsLocalOver fun y => max (-T) (min T (τ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hPP₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (hPP₁' : P₁.IsCarriedBy P' (fun x => max 0 (s x)) k) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK : IsEmbedded he q K) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (ht' : IsTwist f q) (hA' : IsConnection I q A')
    (hm' : MemLp (deformationPotential hf A') ∞ (frameVolume f)) (hK' : IsEmbedded hf q K')
    (hd' : DenseRange (smoothJet (twistForm q) imaginaryForms hf)) (ht₁ : IsTwist e' q)
    (hK₁ : IsEmbedded he' q K₁) (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hB : IsConnection I q B) (hu : u ∈ gaugeGroup I q) (hv : v ∈ gaugeGroup I q)
    {m : ℝ} (hm0 : 0 ≤ m) (hum : ∀ j x, ‖frameDeriv e' j u x‖ ≤ m)
    (hvm : ∀ j x, ‖frameDeriv e' j v x‖ ≤ m)
    (hm₁ : MemLp (deformationPotential he' (gaugeTransform e' u B)) ∞ (frameVolume e'))
    (hm₂ : MemLp (deformationPotential he' (gaugeTransform e' v B)) ∞ (frameVolume e'))
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = gaugeTransform e' u B l x)
    (hAB' : ∀ x, s x < 3 / 2 * T → ∀ l, A' l (k x) = gaugeTransform e' v B l x) :
    ∃ (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedJets (twistForm q) imaginaryForms hf)
      (lF : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)),
      IsHalfTransfer e' i k τ T p (fun x => (v x)⁻¹ * u x) l lF ∧
        ∀ J, ‖sliceDeriv P' ht' hA' hm' hK' hd' 0 (l J) - lF (sliceDeriv P ht hA hm hK hd 0 J)‖ ≤
          ‖symbolSum‖ * (3 * D / T) * (3 + 8 * m) * ‖J‖ := by
  have hw := inv_mul_mem_gaugeGroup hu hv
  have hwm := norm_frameDeriv_quotient_le hu hv hum hvm
  have hB₁ := hB.gaugeTransform ht₁ he' hu
  have hB₂ := hB.gaugeTransform ht₁ he' hv
  have hBB := gaugeTransform_quotient (e := e') hu hv B
  set w : L → ℍ[ℝ] := fun x => (v x)⁻¹ * u x
  have hq := h.isTwistedCutoff hs hσ hT contDiff_outerProfile (fun _ => Real.abs_cos_le_one _)
    (fun t ht => neckLeft_eq_zero (by linarith)) (abs_deriv_outerProfile_le hD)
  obtain ⟨cut, cutF, _, _, hp₁, hc, hcF, -⟩ := h.exists_piece hs hσ hT contDiff_outerProfile
    (fun _ => Real.abs_cos_le_one _) (fun t ht => neckLeft_eq_zero (by linarith))
    (fun t ht => (outerProfile_eq_one (by linarith)).trans (outerProfile_eq_one (by norm_num)).symm)
    (abs_deriv_outerProfile_le hD) hDT hP hP₁ hPP₁ ht hA hm hK hd ht₁ hB₁ hm₁ hK₁ hd₁ hAB
  obtain ⟨_, _, glue, glueF, hp₂, -, -, hg, hgF⟩ := h'.exists_piece hs hτ hT hp hp1
    (fun t ht => hp0 t (by linarith)) (fun t ht => (hpc t ht).trans (hpc _ (by norm_num)).symm) hpD
    hDT hP' hP₁ hPP₁' ht' hA' hm' hK' hd' ht₁ hB₂ hm₂ hK₁ hd₁ hAB'
  set U := conjugateJets he' hw ⟨2 * m, hwm⟩ ht₁
  set V := conjugateLp (q := q) hw ⟨2 * m, hwm⟩
  have hk : ∀ {y}, τ y / T < 1 / 2 → y ∈ k.symm.source ∧ s (k.symm y) / T - 1 = τ y / T :=
    fun {y} hy => by
      rw [div_lt_iff₀ hT] at hy
      have h1 : y ∈ k.target := by
        rw [h'.target_eq]
        exact hy.trans (by linarith)
      have h2 := k.map_target h1
      rw [h'.source_eq] at h2
      have h3 := h'.apply_eq _ h2
      rw [k.right_inv h1] at h3
      exact ⟨h1, by rw [h3, sub_div, div_self hT.ne']⟩
  have hk' : ∀ {y}, p (τ y / T) ≠ 0 → y ∈ k.symm.source ∧ outerProfile (s (k.symm y) / T - 1) = 1 :=
    fun {y} hy => by
      have h1 : τ y / T < 1 / 6 := lt_of_not_ge fun h => hy (hp0 _ h)
      obtain ⟨h2, h3⟩ := hk (h1.trans (by norm_num))
      exact ⟨h2, outerProfile_eq_one (h3 ▸ h1.le)⟩
  refine ⟨glue ∘L U ∘L cut, glueF ∘L V ∘L cutF, ⟨fun J => ?_, fun F => ?_, fun J => ?_, fun J => ?_,
    fun F => ?_⟩, fun J => ?_⟩
  · filter_upwards [hg (U (cut J)), ae_comp_of_isFrameIdentification h'.identification.symm
      (coeFn_conjugateJets hw ⟨2 * m, hwm⟩ ht₁ (cut J)),
      ae_comp_of_isFrameIdentification h'.identification.symm (hc J)] with y h1 h2 h3
    refine (congrArg Prod.fst h1).trans ?_
    by_cases hy : p (τ y / T) = 0
    · simp only [halfTransfer, hy, zero_smul]
    obtain ⟨h4, h5⟩ := hk' hy
    refine congrArg (p (τ y / T) • ·) ((congrArg Prod.fst (h2 h4)).trans
      (congrArg (twistForm w (k.symm y)) ((congrArg Prod.fst (h3 h4)).trans ?_)))
    exact (congrArg (· • _) h5).trans (one_smul ℝ _)
  · filter_upwards [hgF (V (cutF F)), ae_comp_of_isFrameIdentification h'.identification.symm
      (coeFn_conjugateLp hw ⟨2 * m, hwm⟩ (cutF F)),
      ae_comp_of_isFrameIdentification h'.identification.symm (hcF F)] with y h1 h2 h3
    refine h1.trans ?_
    by_cases hy : p (τ y / T) = 0
    · simp only [halfTransfer, hy, zero_smul]
    obtain ⟨h4, h5⟩ := hk' hy
    refine congrArg (p (τ y / T) • ·) ((h2 h4).trans
      (congrArg (twistForm w (k.symm y)) ((h3 h4).trans ?_)))
    exact (congrArg (· • _) h5).trans (one_smul ℝ _)
  · have hU := hc.ae_eq (U := {x | s x / T - 1 < -1 / 2}) (fun x hx => by
      filter_upwards [((hs.contMDiff.continuous.div_const T).sub continuous_const).isOpen_preimage _
        isOpen_Iio |>.mem_nhds hx] with z hz
      exact outerProfile_eq_one (le_of_lt (lt_trans hz (by norm_num)))) J
    filter_upwards [hg.ae_eq (U := {y | τ y / T < -1 / 2}) (fun y hy => by
      filter_upwards [(hτ.contMDiff.continuous.div_const T).isOpen_preimage _ isOpen_Iio
        |>.mem_nhds hy] with z hz
      exact hpc _ (le_of_lt hz)) (U (cut J)),
      ae_comp_of_isFrameIdentification h'.identification.symm
        (coeFn_conjugateJets hw ⟨2 * m, hwm⟩ ht₁ (cut J)),
      ae_comp_of_isFrameIdentification h'.identification.symm hU] with y h1 h2 h3 hy
    obtain ⟨h4, h5⟩ := hk (lt_trans hy (by norm_num))
    refine (h1 hy).trans ((h2 h4).trans ?_)
    rw [h3 h4 (h5 ▸ hy)]
    rfl
  · filter_upwards [hg (U (cut J))] with y h1 hy
    have h2 : (fun y => p (τ y / T)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hτ.contMDiff.continuous.div_const T).isOpen_preimage _ isOpen_Ioi
        |>.mem_nhds hy] with z hz
      exact hp0 _ (le_of_lt (lt_trans (by norm_num) hz))
    have h3 : ∀ j, frameDeriv f j (fun y => p (τ y / T)) y = 0 := fun j => by
      unfold frameDeriv
      rw [h2.mfderiv_eq, mfderiv_const]
      rfl
    refine h1.trans ?_
    simp only [h2.self_of_nhds, h3, zero_smul, add_zero]
    rfl
  · exact (hp₂.norm_glueF _).trans ((norm_conjugateLp_le hw ⟨2 * m, hwm⟩ _).trans (hp₁.norm_cutF F))
  · set S := sliceDeriv P ht hA hm hK hd 0
    set S' := sliceDeriv P' ht' hA' hm' hK' hd' 0
    set S₁ := sliceDeriv P₁ ht₁ hB₁ hm₁ hK₁ hd₁ 0
    set S₁' := sliceDeriv P₁ ht₁ hB₂ hm₂ hK₁ hd₁ 0
    have h1 : S₁' (U (cut J)) = V (S₁ (cut J)) := by
      have h1 := sliceDeriv_conjugateJets (P := P₁) ht₁ hB₁ hm₁ hK₁ hd₁ hw ⟨2 * m, hwm⟩
      rw [hBB] at h1
      exact DFunLike.congr_fun (h1 hB₂ hm₂) (cut J)
    have h2 : ‖U (cut J)‖ ≤ (1 + 2 * (2 * m)) * (2 * ‖J‖) :=
      (norm_conjugateJets_le hw ⟨2 * m, hwm⟩ ht₁ (by positivity) hwm _).trans
        (mul_le_mul_of_nonneg_left (hc.norm_le_two hq ht₁ ((div_le_one hT).2 hDT) J)
          (by positivity))
    have h3 : ‖glueF (V (S₁ (cut J) - cutF (S J)))‖ ≤ ‖symbolSum‖ * (3 * D / T) * ‖J‖ :=
      (hp₂.norm_glueF _).trans ((norm_conjugateLp_le hw ⟨2 * m, hwm⟩ _).trans (hp₁.comm_cut J))
    have h4 := hp₂.comm_glue (U (cut J))
    have h0 : 0 ≤ 3 * D := (abs_nonneg _).trans (hpD 0)
    have hε : 0 ≤ ‖symbolSum‖ * (3 * D / T) := by positivity
    have h5 : S' (glue (U (cut J))) - glueF (V (cutF (S J))) =
        (S' (glue (U (cut J))) - glueF (S₁' (U (cut J)))) +
          glueF (V (S₁ (cut J) - cutF (S J))) := by
      rw [h1, map_sub, map_sub]
      abel
    refine (congrArg norm h5).trans_le ((norm_add_le _ _).trans ?_)
    have h6 := mul_le_mul_of_nonneg_left h2 hε
    calc _ ≤ ‖symbolSum‖ * (3 * D / T) * ((1 + 2 * (2 * m)) * (2 * ‖J‖)) +
          ‖symbolSum‖ * (3 * D / T) * ‖J‖ := add_le_add (h4.trans h6) h3
      _ = _ := by ring

end Transfer

end FurtherProofs.PropertyP
