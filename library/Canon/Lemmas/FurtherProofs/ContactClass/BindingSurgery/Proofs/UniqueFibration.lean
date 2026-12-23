/-
The fibration of a surgery on a binding is unique up to isotopy.
-/
import Canon.Lemmas.HeegaardFloer.SpinClassIsotopy
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.SolidTorusIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.Straightening

/-!
# Uniqueness of the fibration of a surgery on a binding

Two maps to the circle without critical points that continue the pages over the solid torus of a
page-framed surgery differ by a diffeomorphism that is isotopic to the identity.

## Main results

* `FurtherProofs.ContactClass.exists_isotopic_of_tube`: one map without critical points and the
  projection of a solid torus;
* `FurtherProofs.ContactClass.exists_isotopic_of_isExtendedFibration`: two extended fibrations.
-/

open Set Function Filter Topology Metric FloerAnalysis HeegaardFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {q : M → ℂ}

/-- A map to the circle without critical points that is the projection off the closed tube has an
angle on the universal cover of the solid torus. -/
theorem exists_isCoverAngle (T : Knot.Tube L) (j : Fin n) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q)
    (h1 : ∀ x, ‖q x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0)
    (ho : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → q (T j p) = Complex.exp (-(p.1 : ℂ) * Complex.I)) :
    ∃ Q : ℝ × ℂ → ℝ, IsCoverAngle Q 2 ∧
      ∀ p, q (T j p) = Complex.exp (-(Q p : ℂ) * Complex.I) := by
  have hqT : ContDiff ℝ ∞ fun p => q (T j p) := (hq.comp (T.contMDiff_self j)).contDiff
  let X : ℝ × ℂ → ℂ := fun p => q (T j p) * Complex.exp ((p.1 : ℂ) * Complex.I)
  have hX : ContDiff ℝ ∞ X :=
    hqT.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hX1 (p) : ‖X p‖ = 1 := by rw [norm_mul, (h1 _).1, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hXo (t : ℝ) (w : ℂ) (hw : 1 ≤ ‖w‖) : X (t, w) = 1 := by
    have hcl : IsClosed {w | X (t, w) = 1} :=
      isClosed_eq (hX.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
    refine closure_minimal (s := (closedBall (0 : ℂ) 1)ᶜ) (fun w hw => ?_) hcl ?_
    · have hw' : 1 < ‖w‖ := by simpa using hw
      show q (T j (t, w)) * Complex.exp ((t : ℂ) * Complex.I) = 1
      rw [ho (t, w) hw', ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    · rw [closure_compl, interior_closedBall _ one_ne_zero]
      simpa using hw
  obtain ⟨L, hL, hLX, hLo⟩ := StableMappingClass.DiscDiffeo.exists_log hX
    (fun p => norm_ne_zero_iff.1 (by rw [hX1]; exact one_ne_zero)) fun t w hw => hXo t w
      (hw.elim (fun h => h.trans (Complex.abs_re_le_norm w)) fun h =>
        h.trans (Complex.abs_im_le_norm w))
  have hLim (p) : L p = (L p).im * Complex.I := by
    have h := hX1 p
    rw [← hLX, Complex.norm_exp, Real.exp_eq_one_iff] at h
    exact Complex.ext (by simp [h]) (by simp)
  have hLt (p) : L (p + coverTurn) = L p := by
    refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq
      (hL.continuous.comp (continuous_id.add continuous_const)) hL.continuous
      (funext fun p => Subtype.ext ?_) (0, 10) ?_) p
    · show Complex.exp (L (p + coverTurn)) = Complex.exp (L p)
      rw [hLX, hLX]
      show q (T j (p.1 + 2 * Real.pi, p.2 + 0)) *
        Complex.exp (((p.1 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = X p
      rw [add_zero, T.periodic, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
    · show L (0 + 2 * Real.pi, 10 + 0) = L (0, 10)
      rw [hLo _ _ (.inl (by norm_num)), hLo _ _ (.inl (by norm_num))]
  have hqQ (p) : q (T j p) = Complex.exp (-((p.1 - (L p).im : ℝ) : ℂ) * Complex.I) := by
    rw [show -((p.1 - (L p).im : ℝ) : ℂ) * Complex.I = (L p).im * Complex.I - p.1 * Complex.I by
      push_cast; ring, ← hLim, Complex.exp_sub, hLX,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  refine ⟨fun p => p.1 - (L p).im, ⟨contDiff_fst.sub (Complex.imCLM.contDiff.comp hL),
    fun p h0 => ?_, fun p => ?_, fun p hp => ?_⟩, hqQ⟩
  · have hQ : HasFDerivAt (fun p : ℝ × ℂ => p.1 - (L p).im) (0 : ℝ × ℂ →L[ℝ] ℝ) p := h0 ▸
      ((contDiff_fst.sub (Complex.imCLM.contDiff.comp hL)).differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun p => q (T j p)) (0 : ℝ × ℂ →L[ℝ] ℂ) p := by
      rw [funext hqQ]
      exact ((Complex.ofRealCLM.hasFDerivAt.comp p hQ).neg.mul_const Complex.I).cexp.congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    refine (h1 (T j p)).2 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (T.mfderiv_self_bijective j p).surjective v
    have h3 := mfderiv_comp_apply p (hq.mdifferentiable (by simp) (T j p))
      ((T.contMDiff_self j).mdifferentiable (by simp) p) u
    rw [mfderiv_eq_fderiv, show fderiv ℝ (q ∘ T j) p = 0 from h2.fderiv] at h3
    exact h3.symm
  · show p.1 + 2 * Real.pi - (L (p + coverTurn)).im = _
    rw [hLt]
    ring
  · show p.1 - (L (p.1, p.2)).im = p.1
    rw [hLo, Complex.zero_im, sub_zero]
    by_contra! h
    linarith [Complex.norm_le_abs_re_add_abs_im p.2]

/-- **A map without critical points is the projection of the solid torus up to isotopy** if it is
the projection off the closed tube. -/
theorem exists_isotopic_of_tube [T2Space M] [IsManifold (𝓡 3) ∞ M] (T : Knot.Tube L) (j : Fin n)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q)
    (h1 : ∀ x, ‖q x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0)
    (ho : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → q (T j p) = Complex.exp (-(p.1 : ℂ) * Complex.I)) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl f ∧
      (∀ p, q (f (T j p)) = Complex.exp (-(p.1 : ℂ) * Complex.I)) ∧ ∀ y ∉ range (T j), f y = y := by
  obtain ⟨Q, hQ, hqQ⟩ := exists_isCoverAngle T j hq h1 ho
  obtain ⟨B, B', hB, hB', hB'B, hBB', hQB, hBt, R, hBo⟩ := hQ.exists_straightening two_pos
  have hB't (p) : B' (p + coverTurn) = B' p + coverTurn := by
    rw [← hB'B (B' p + coverTurn), hBt, hBB']
  have hk (k : ℤ) (t : ℝ) (w : ℂ) : (t + k * (2 * Real.pi), w) = (t, w) + k • coverTurn := by
    simp [coverTurn]
  have hsolid {E : ℝ × ℂ → ℝ × ℂ} (hE : ContDiff ℝ ∞ E)
      (hEt : ∀ p, E (p + coverTurn) = E p + coverTurn) (hEo : ∀ p : ℝ × ℂ, R ≤ ‖p.2‖ → E p = p) :
      Knot.IsSolidFamily R fun _ => E :=
    ⟨hE.comp contDiff_snd, fun _ t w k => by
      rw [hk, hk]
      exact AddConstMapClass.map_add_zsmul (AddConstMap.mk E hEt) (t, w) k,
      fun _ t w hw => hEo (t, w) hw.le⟩
  obtain ⟨f, hf, hfT, hfo⟩ := exists_isotopic_tube T j (hsolid hB hBt hBo) (hsolid hB' hB't
    fun p hp => by rw [← hBo p hp, hB'B, hBo p hp]) hB'B hBB'
  exact ⟨f, hf, fun p => by rw [hfT, hqQ, hQB], hfo⟩

/-- **The extended fibration is unique up to isotopy**: two fibrations that continue the pages over
a page-framed surgery differ by a diffeomorphism isotopic to the identity. -/
theorem exists_isotopic_of_isExtendedFibration {X X₀ : BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
    {c : X.carrier × unitInterval → W.bordism.carrier} {π : X.carrier → ℂ}
    (hW : W.IsTwoHandle T c) (hT : Manifold3.IsPageFramed K π T) {π₀ π₁ : X₀.carrier → ℂ}
    (h₀ : IsExtendedFibration W T c π π₀) (h₁ : IsExtendedFibration W T c π π₁) :
    ∃ f : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier, Manifold.IsSmoothlyIsotopicRefl f ∧
      ∀ y, π₁ (f y) = π₀ y := by
  obtain ⟨D, hD⟩ := exists_dualTube_of_isTwoHandle hW
  have ho {ρ : X₀.carrier → ℂ} (h : IsExtendedFibration W T c π ρ) (y : X₀.carrier)
      (hy : y ∉ D.tube.closedTube) : ρ y = π (D.toBase y) :=
    have hy' := mt (D.toBase_mem_closedTube_iff y).1 hy
    h.2.2 _ hy' y (hD y hy')
  have hp {ρ : X₀.carrier → ℂ} (h : IsExtendedFibration W T c π ρ) (p : ℝ × ℂ) (hp : 1 < ‖p.2‖) :
      ρ (D.tube 0 p) = Complex.exp (-(p.1 : ℂ) * Complex.I) := by
    have hy : D.tube 0 p ∉ D.tube.closedTube := fun h => by
      obtain ⟨p', hp', he⟩ := D.tube.mem_closedTube_iff_one.1 h
      rw [(D.tube.apply_eq_iff.1 he).2.1] at hp'
      exact hp'.not_gt hp
    have hc : D.tube 0 p ∉ range (D.knot 0) := fun h =>
      norm_ne_zero_iff.1 (one_pos.trans hp).ne' (D.tube.apply_mem_range_core_iff.1 h)
    rw [ho h _ hy, ← dualAngle_of_notMem (π := π) D hc, dualAngle_apply D hT]
  obtain ⟨f₀, hf₀, hf₀p, hf₀o⟩ := exists_isotopic_of_tube D.tube 0 h₀.1 h₀.2.1 (hp h₀)
  obtain ⟨f₁, hf₁, hf₁p, hf₁o⟩ := exists_isotopic_of_tube D.tube 0 h₁.1 h₁.2.1 (hp h₁)
  refine ⟨f₀.symm.trans f₁, hf₀.symm.trans hf₁, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := f₀.surjective y
  show π₁ (f₁ (f₀.symm (f₀ z))) = π₀ (f₀ z)
  rw [f₀.symm_apply_apply]
  by_cases hz : z ∈ range (D.tube 0)
  · obtain ⟨p, rfl⟩ := hz
    rw [hf₁p, hf₀p]
  · have hz' : z ∉ D.tube.closedTube := fun h => by
      obtain ⟨p, -, rfl⟩ := D.tube.mem_closedTube_iff_one.1 h
      exact hz ⟨p, rfl⟩
    rw [hf₁o z hz, hf₀o z hz, ho h₁ z hz', ho h₀ z hz']

/-- Fields that cross the fibres of one map positively have one class, by the straight homotopy. -/
theorem mk_eq_mk_of_isPositive [IsManifold (𝓡 3) ∞ M] {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hqu : BindingSurgery.IsPositive (𝓡 3) q u) (hqv : BindingSurgery.IsPositive (𝓡 3) q v) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv := by
  refine Quotient.sound fun _ => ⟨fun t y => (1 - t) • u y + t • v y,
    Manifold.continuousOn_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (hu.1.comp continuous_snd).continuousOn (hv.1.comp continuous_snd).continuousOn (by fun_prop)
      (by fun_prop), fun t ht y _ => ⟨fun h => ?_, fun h => absurd h
        (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩, fun y _ => ⟨by simp, by simp⟩⟩
  -- the speed across the fibres
  let l : TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ
    LinearMap.mulLeft ℝ (starRingEnd ℂ (q y)) ∘ₗ (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q y).toLinearMap
  have hlu : 0 < l (u y) := hqu y
  have hlv : 0 < l (v y) := hqv y
  have hl : 0 < (1 - t) * l (u y) + t * l (v y) := by
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hlu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hlu.le) (mul_pos h0 hlv)
  refine hl.ne' ?_
  simpa using congrArg l h

/-- **The canonical structure of a surgery on a binding** is that of every field that crosses the
fibres of any extended fibration positively. -/
theorem canonicalClass_eq_mk {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {π : X.carrier → ℂ} (S : BindingSurgery X K π) {ρ : S.result.carrier → ℂ}
    (hρ : IsExtendedFibration S.cobordism S.tube.1 S.cylinder π ρ)
    {u : ∀ x : S.result.carrier, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hpos : BindingSurgery.IsPositive (𝓡 3) ρ u) :
    S.canonicalClass = SmoothEulerStructure.mk u hu := by
  obtain ⟨f, hf, hfρ⟩ :=
    exists_isotopic_of_isExtendedFibration S.isTwoHandle S.tube.2 S.isExtended hρ
  refine (mk_pushField_eq_of_isCarriedBy f (isCarriedBy_self_of_isSmoothlyIsotopicRefl hf _)
    S.normal.2.1 rfl).symm.trans (mk_eq_mk_of_isPositive (q := ρ) _ hu (fun x => ?_) hpos)
  obtain ⟨y, rfl⟩ := f.surjective x
  have hd (w : TangentSpace (𝓡 3) y) : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S.fibration y w : ℂ) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (f y) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    rw [show S.fibration = ρ ∘ f from funext fun y => (hfρ y).symm]
    exact mfderiv_comp_apply y (hρ.1.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _) w
  refine (S.normal.2.2 y).trans_eq (congrArg Complex.im (congrArg₂ (fun z w : ℂ =>
    starRingEnd ℂ z * w) (hfρ y).symm ((hd _).trans (congrArg _ ?_))))
  exact (pushField_diffeomorph_apply f S.normal.1 y).symm

end FurtherProofs.ContactClass

end
