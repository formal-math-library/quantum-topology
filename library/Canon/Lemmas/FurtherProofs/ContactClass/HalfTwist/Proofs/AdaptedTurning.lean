/-
A contact form supported by an open book is isotopic to one against which its function turns.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.TurningPath
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedBook

/-!
# The turning form of a supporting open book

* `ContactClass.exists_isContactIsotopic_crossTerm_turningForm`: if an open book supports a contact
  form, then the form is isotopic to one with positive cross term with the turning form of a
  function whose regular zeros are the binding and which has the angle of the book elsewhere.
-/

open Set Function Filter Module GaugeAnalysis.ContactExistence Manifold3 FarFloer.Contact
open FurtherProofs.ContactClass FurtherProofs.ContactClass.HalfTwist
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {F : M → ℂ} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A linear function of the square of the modulus is smooth. -/
theorem contMDiff_normSq (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (N : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 1 + N * Complex.normSq (F y) :=
  contMDiff_const.add (contMDiff_const.mul (((contMDiff_re hF).mul (contMDiff_re hF)).add
    ((contMDiff_im hF).mul (contMDiff_im hF))))

/-- The differential of a linear function of the square of the modulus. -/
theorem differential_normSq_apply (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (N : ℝ) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    Manifold.differential (𝓡 3) (fun y => 1 + N * Complex.normSq (F y)) x ![v] =
      N * (2 * (conj (F x) * dC F x v).re) := by
  have hd : HasFDerivAt (fun z : ℂ => 1 + N * Complex.normSq z)
      (N • (F x).re • (2 : ℝ) • Complex.reCLM + N • (F x).im • (2 : ℝ) • Complex.imCLM) (F x) := by
    have h := (((Complex.reCLM.hasFDerivAt (x := F x)).mul Complex.reCLM.hasFDerivAt).add
      ((Complex.imCLM.hasFDerivAt (x := F x)).mul Complex.imCLM.hasFDerivAt)).const_mul N
    refine (h.const_add 1).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    ring
  have h := mfderiv_comp_apply x hd.differentiableAt.mdifferentiableAt
    (hF.mdifferentiable (by simp) x) v
  rw [mfderiv_eq_fderiv, hd.fderiv] at h
  rw [Manifold.differential_apply ((contMDiff_normSq hF N).mdifferentiable (by simp) x)]
  refine h.trans ?_
  change N * ((F x).re * (2 * (dC F x v).re)) + N * ((F x).im * (2 * (dC F x v).im)) = _
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The cross term of a turning form with a form multiplied by a function of the modulus. -/
theorem crossTerm_one_add_smul (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (N : ℝ) (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    crossTerm (fun y => (1 + N * Complex.normSq (F y)) • α y) (turningForm F) x v =
      crossTerm α (turningForm F) x v + N * (Complex.normSq (F x) *
        Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (turningForm F)
          (Manifold.extDeriv (𝓡 3) α) x v) := by
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, crossTerm_turningForm_apply hF,
    crossTerm_turningForm_apply hF, Manifold.wedgeOne_apply_two,
    Manifold.extDeriv_fun_smul (contMDiff_normSq hF N) hα]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Manifold.wedgeOne_apply_one, smul_eq_mul, ContinuousLinearMap.mul_apply',
    differential_normSq_apply hF, turningForm_apply hF]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- Off the zeros of the function the product of its turning form and the differential of an adapted
form is positive. -/
theorem isPositiveAt_wedgeOne_turningForm [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsSupportingOpenBook.IsAdapted o L π α) (hF : IsBookFunction L π F) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) :
    IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (turningForm F)
      (Manifold.extDeriv (𝓡 3) α)) x := by
  have h0 : ∀ y ∉ ⋃ i, range (L i), F y ≠ 0 := fun y hy h => hy ((hF.eq_zero_iff y).1 h)
  have he : π =ᶠ[𝓝 x] fun y => F y / (‖F y‖ : ℂ) := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 y hy)))
      ((mul_comm _ _).trans (hF.eq_mul y hy).symm)
  have hd : ∀ v, (conj (π x) * dC π x v).im = (conj (F x) * dC F x v).im / ‖F x‖ ^ 2 := fun v => by
    rw [dC, he.mfderiv_eq, he.self_of_nhds]
    exact im_conj_unit_mfderiv hF.contMDiff (h0 x hx) v
  have hn : 0 < ‖F x‖ ^ 2 := pow_pos (norm_pos_iff.2 (h0 x hx)) 2
  let θ : Space3 →ₗ[ℝ] ℝ := (Complex.imLm.comp
    ((LinearMap.mulLeft ℝ (conj (F x))).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x).toLinearMap))
  have hθ0 : θ ≠ 0 := fun h => (hB.1 x hx).2.2 (ContinuousLinearMap.ext fun v =>
    dC_eq_zero_of_im_eq_zero hB hx ((hd v).trans (by
      rw [show (conj (F x) * dC F x v).im = 0 from LinearMap.congr_fun h v, zero_div])))
  obtain ⟨b, hb, b0, b1, b2⟩ : ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x ∧ (conj (F x) * dC F x (frame b 0)).im = 0 ∧
      (conj (F x) * dC F x (frame b 1)).im = 0 ∧ 0 < (conj (F x) * dC F x (frame b 2)).im :=
    exists_orientation_frame (o.toFun x) hθ0
  have hpos := hα.2 x hx b hb (fun k hk => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact (hd (frame b 0)).trans (by rw [b0, zero_div])
    · exact (hd (frame b 1)).trans (by rw [b1, zero_div]))
      (lt_of_lt_of_eq (div_pos b2 hn) (hd _).symm)
  refine (isPositiveAt_iff _ hb).2 ?_
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    Manifold.wedgeOne_apply_two]
  simp only [turningForm_apply hF.contMDiff, ContinuousLinearMap.mul_apply', b0, b1, zero_mul,
    sub_zero, zero_add]
  exact mul_pos b2 hpos

/-- At the zeros of the function its turning form has positive cross term with an adapted form. -/
theorem isPositiveAt_crossTerm_of_eq_zero [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hF : IsBookFunction L π F) {x : M} (hx : F x = 0) :
    IsPositiveAt o (crossTerm α (turningForm F)) x := by
  obtain ⟨T, hT, hπ⟩ := hB.2.2
  obtain ⟨i, t, ht, rfl⟩ : ∃ i, ∃ t ∈ Icc 0 (2 * Real.pi), T i (t, 0) = x := by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hF.eq_zero_iff x).1 hx)
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
    rw [zero_add, zsmul_eq_mul] at hm
    exact ⟨i, _, ⟨hm.1, hm.2.le⟩, (T.apply_add_int_mul i s m 0).trans (T.core i s)⟩
  have hpos := (eventually_pos_tube hα T hα'.1).self_of_nhds i t ht
  -- the function in the tube
  have hTF : ∀ r w, ∃ c : ℝ, 0 < c ∧ F (T i (r, w)) = c • w := fun r w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨1, one_pos, by
        rw [smul_zero, hF.eq_zero_iff, T.core]
        exact mem_iUnion.2 ⟨i, r, rfl⟩⟩
    · have h := notMem_iUnion_range_of_ne_zero T i r hw
      refine ⟨‖F (T i (r, w))‖ / ‖w‖, div_pos (norm_pos_iff.2 fun h0 => h ((hF.eq_zero_iff _).1 h0))
        (norm_pos_iff.2 hw), (hF.eq_mul _ h).trans ?_⟩
      rw [hπ i r w hw, Complex.real_smul]
      push_cast
      ring
  let d : ℝ × ℂ → TangentSpace (𝓡 3) (T i (t, 0)) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0)
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) :=
    (T.contMDiff_self i).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F (T i (t, 0)) :=
    (hF.contMDiff _).mdifferentiableAt (by simp)
  have hd : ∀ v, dC F (T i (t, 0)) (d v) = fderiv ℝ (F ∘ T i) (t, 0) v := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp_apply (t, 0) hFd hTd v).symm
  have hD := (mdifferentiableAt_iff_differentiableAt.1 (hFd.comp (t, 0) hTd)).hasFDerivAt
  have hu : dC F (T i (t, 0)) (d (1, 0)) = 0 := by
    rw [hd]
    refine (hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).unique ?_
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun r => ?_)
    obtain ⟨c, -, hc⟩ := hTF r 0
    simpa using hc
  have hray : ∀ w : ℂ, w ≠ 0 → ∃ c : ℝ, 0 < c ∧ dC F (T i (t, 0)) (d (0, w)) = c • w :=
    fun w hw => by
    have hw' := ContactOpenBook.exists_pos_fderiv_eq_smul
      (hD.comp (0 : ℂ) ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))) (hTF t)
      (fun z => ?_) hw
    · obtain ⟨c, hc, h⟩ := hw'
      exact ⟨c, hc, (hd _).trans h⟩
    · obtain ⟨v, rfl⟩ := hF.surjective _ hx z
      obtain ⟨A, hA, -⟩ := hT i (t, 0)
      obtain ⟨y, rfl⟩ : ∃ y, d y = v := ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩
      refine ⟨y.2, Eq.trans ?_ (hd y).symm⟩
      have h1 := (hd (1, 0)).symm.trans hu
      rw [show y = y.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), y.2) by ext <;> simp, map_add, map_smul, h1]
      simp
  obtain ⟨p, hp, hpe⟩ := hray 1 one_ne_zero
  obtain ⟨q, hq, hqe⟩ := hray (Complex.I * 1) (by simp)
  obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i (t, 0) one_ne_zero
  refine (isPositiveAt_iff _ hb).2 ?_
  rw [hbe, crossTerm_turningForm_apply hF.contMDiff, hx]
  change 0 < 2 * (α (T i (t, 0)) ![d (1, 0)] * (conj (dC F (T i (t, 0)) (d (0, 1))) *
    dC F (T i (t, 0)) (d (0, Complex.I * 1))).im - α (T i (t, 0)) ![d (0, 1)] *
      (conj (dC F (T i (t, 0)) (d (1, 0))) * dC F (T i (t, 0)) (d (0, Complex.I * 1))).im +
    α (T i (t, 0)) ![d (0, Complex.I * 1)] * (conj (dC F (T i (t, 0)) (d (1, 0))) *
      dC F (T i (t, 0)) (d (0, 1))).im) + _
  rw [hu, hpe, hqe]
  simpa using mul_pos hpos (mul_pos hp hq)

/-- **The turning form of a supporting open book.**  A contact form that an open book supports is
isotopic to one with positive cross term with the turning form of a function of the book. -/
theorem exists_isContactIsotopic_crossTerm_turningForm (hα : IsSupportingOpenBook o α L π)
    (hF : IsBookFunction L π F) :
    ∃ μ, IsContactIsotopic o α μ ∧ ∀ x, IsPositiveAt o (crossTerm μ (turningForm F)) x := by
  obtain ⟨-, hB, α', hαα', hα'⟩ := hα
  have hc : IsContactForm o α' := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := hαα'
    exact h1 ▸ hA 1
  obtain ⟨hcompact, hT2, -⟩ := id hαα'
  have hη := isSmoothForm_turningForm hF.contMDiff
  have hn := contMDiff_normSq hF.contMDiff
  let Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ := fun x => Complex.normSq (F x) •
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (turningForm F)
      (Manifold.extDeriv (𝓡 3) α') x
  have hΩ : ∀ x ∉ ⋃ i, range (L i), IsPositiveAt o Ω x := fun x hx b hb =>
    mul_pos (Complex.normSq_pos.2 fun h => hx ((hF.eq_zero_iff x).1 h))
      (isPositiveAt_wedgeOne_turningForm hB hα' hF hx b hb)
  obtain ⟨N, hN0, hN⟩ := exists_isPositiveAt_add_smul_of_nonneg (o := o)
    (isSmoothForm_crossTerm hc.1 hη) (Ω' := Ω)
    ((Manifold.IsSmoothForm.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hη hc.1.extDeriv).fun_smul
      (by simpa using (hn 1).sub (contMDiff_const (c := 1))))
    (fun x b hb => by
      by_cases hx : x ∈ ⋃ i, range (L i)
      · simp [Ω, (hF.eq_zero_iff x).2 hx]
      · exact (hΩ x hx b hb).le) fun x => by
      by_cases hx : x ∈ ⋃ i, range (L i)
      · exact Or.inl (isPositiveAt_crossTerm_of_eq_zero hB hc.1 hα' hF ((hF.eq_zero_iff x).2 hx))
      · exact Or.inr (hΩ x hx)
  refine ⟨fun x => (1 + N * Complex.normSq (F x)) • α' x,
    FloerTheory.ContactIsotopy.isContactIsotopic_trans hαα' (ContactOpenBook.isContactIsotopic_smul hc
      (hn N) fun x => by linarith [mul_nonneg hN0 (Complex.normSq_nonneg (F x))]), fun x b hb => ?_⟩
  rw [crossTerm_one_add_smul hF.contMDiff hc.1]
  exact hN x b hb

end ContactClass
