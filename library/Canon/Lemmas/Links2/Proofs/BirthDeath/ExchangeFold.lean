import Canon.Lemmas.Links2.Analysis.SecondDerivativeComm
import Canon.Lemmas.Links2.FramedFunction.Coordinates
import Canon.Lemmas.Links2.Morse.NormalForm
import Canon.Lemmas.Links2.Proofs.CobordismGeneral.Frames
import Canon.Published2.FramedFunction.Point
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldModels

/-!
# Births among the members of the exchange

A birth of the exchange is read by the second and third derivatives of a function of the plane, with
a given side of the kernel; the point need not be critical.  Once the linear part of the function is
taken away, it is a birth–death singularity of index zero, framed by a vector on the positive side
of the covector `(2, -1)`.

## Main results

* `Published2.Links.BirthDeath.hasExchangeFold_iff`: the births of the exchange are framed births of
  the function without its linear part.
* `Published2.Links.BirthDeath.exists_isFramedBirthDeathPoint_iff`: framed births are critical
  points and births of the exchange.
* `Published2.Links.BirthDeath.hasExchangeFold_iff_exists`: the same for functions that need not be
  smooth.
* `Published2.Links.BirthDeath.isSingularity_iff_exists_hasExchangeFold`: birth–death singularities.
-/

open Filter Topology TangleGeneral.Values Published2.BirthDeath Published2.Links.Analysis
open Published2.FramedFunction (IsFramedBirthDeathPoint thirdDerivative_smul)
open scoped Manifold ContDiff

namespace Published2.Links.BirthDeath

/-- The third derivative along a line is homogeneous. -/
theorem iteratedDeriv_three_smul (f : (Fin 2 → ℝ) → ℝ) (x v : Fin 2 → ℝ) (c : ℝ) :
    iteratedDeriv 3 (fun r : ℝ => f (x + r • c • v)) 0 =
      c ^ 3 * iteratedDeriv 3 (fun r : ℝ => f (x + r • v)) 0 :=
  thirdDerivative_smul (I := 𝓘(ℝ, Fin 2 → ℝ)) (f := f) (p := x) c v

/-- Coordinates of the plane along a vector on which the covector `(2, -1)` is one and along the
zero line of the covector. -/
theorem exists_eq_smul_add {v : Fin 2 → ℝ} (hv : 2 * v 0 - v 1 = 1) (u : Fin 2 → ℝ) :
    ∃ b : ℝ, u = (2 * u 0 - u 1) • v + b • ![1, 2] :=
  ⟨u 0 - (2 * u 0 - u 1) * v 0, funext (Fin.forall_fin_two.2
    ⟨by simp, by simp; linear_combination (2 * u 0 - u 1) * hv⟩)⟩

variable {E : Type} {z : Fin 2 → ℝ}

/-- **Framed births of index zero in the plane.**  A function of the plane that is smooth near `z`
has at `z` a birth–death singularity of index zero, framed by a vector on which the covector
`(2, -1)` is positive, exactly if `z` is a critical point and a birth of the exchange. -/
theorem exists_isFramedBirthDeathPoint_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → ℝ} {pt : E} (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) :
    (∃ v : Fin 1 → Fin 2 → ℝ, IsFramedBirthDeathPoint 𝓘(ℝ, Fin 2 → ℝ) f z v ∧
      0 < 2 * v 0 0 - v 0 1) ↔
      Manifold.IsCriticalPoint 𝓘(ℝ, Fin 2 → ℝ) f z ∧ HasExchangeFold (fun w => f w.1) z pt := by
  have hs := isSingularity_iff (I := 𝓘(ℝ, Fin 2 → ℝ)) (m := 0)
    (hf.mono fun y hy => contMDiffAt_iff_contDiffAt.2 hy) BoundarylessManifold.isInteriorPoint
  have hsymm := fderiv_fderiv_comm f z
  simp only [Manifold.chartHessian_eq_fderiv_fderiv, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    Manifold.morseIndex_eq_sigNeg_fderiv] at hs
  simp only [IsFramedBirthDeathPoint, hs, HasExchangeFold, Manifold.chartHessian_eq_fderiv_fderiv]
  set B := fderiv ℝ (fderiv ℝ f) z
  constructor
  · rintro ⟨v, ⟨⟨hc, hi, v', hv', hker, -⟩, -, hk, h3⟩, hl⟩
    change ∀ w, B (v 0) w = 0 at hk
    set c := 2 * v 0 0 - v 0 1 with hc0
    have hn := (CobordismGeneral.sigNeg_eq_iff hsymm (v := (Fin.elim0 : Fin 0 → Fin 2 → ℝ))
      fun i => i.elim0).1 hi
    refine ⟨hc, c⁻¹ • v 0, ?_, fun w => by rw [map_smul, smul_apply, hk, smul_zero], ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← inv_mul_cancel₀ hl.ne', hc0]
      ring
    · -- the form is not zero on the zero line of the covector
      refine lt_of_le_of_ne (hn _ fun i => i.elim0) fun he => ?_
      have h1 : ![1, 2] ∈ ℝ ∙ v' := hker ▸ ContinuousLinearMap.ext
        (CobordismGeneral.form_eq_zero hsymm (v := (Fin.elim0 : Fin 0 → Fin 2 → ℝ))
          (fun i => i.elim0) hn (fun i => i.elim0) he.symm)
      have h2 : v 0 ∈ ℝ ∙ v' := hker ▸ ContinuousLinearMap.ext hk
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
      have h3 : a * v' 0 = 1 := congrFun ha 0
      have h4 : a * v' 1 = 2 := congrFun ha 1
      have h5 : b * v' 0 = v 0 0 := congrFun hb 0
      have h6 : b * v' 1 = v 0 1 := congrFun hb 1
      have h7 : a * c = 0 := by
        rw [hc0, ← h5, ← h6]
        linear_combination 2 * b * h3 - b * h4
      rw [(mul_eq_zero.1 h7).resolve_right hl.ne', zero_mul] at h3
      exact zero_ne_one h3
    · rw [iteratedDeriv_three_smul]
      exact mul_pos (by positivity) h3
  · rintro ⟨hc, v, hv, hk, hpos, h3⟩
    have hBv : B v = 0 := ContinuousLinearMap.ext hk
    have hBu (u : Fin 2 → ℝ) : ∃ b : ℝ, u = (2 * u 0 - u 1) • v + b • ![1, 2] ∧
        ∀ w, B u w = b * B ![1, 2] w := by
      obtain ⟨b, hb⟩ := exists_eq_smul_add hv u
      refine ⟨b, hb, fun w => ?_⟩
      conv_lhs => rw [hb, map_add, map_smul, map_smul, hBv, smul_zero, zero_add]
      rfl
    refine ⟨fun _ => v, ⟨⟨hc, Manifold.sigNeg_eq_zero_of_nonneg fun u => ?_, v, fun h => ?_,
      le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hBv), h3.ne'⟩,
      fun i => i.elim0, hk, h3⟩, by rw [hv]; exact one_pos⟩
    · obtain ⟨b, -, hb⟩ := hBu u
      change 0 ≤ B u u
      rw [hb, hsymm, hb, ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg b) hpos.le
    · rw [h] at hv
      simp at hv
    · obtain ⟨b, hu', hb⟩ := hBu u
      have h1 : b * B ![1, 2] ![1, 2] = 0 := by
        rw [← hb]
        exact DFunLike.congr_fun (show B u = 0 from hu) _
      rw [hu', (mul_eq_zero.1 h1).resolve_right hpos.ne', zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The births of the exchange are framed births of index zero.**  Let the function
`w ↦ q (w, pt)` of the plane be smooth near `z`, which need not be a critical point.  Then `q` has a
birth of the exchange at `z` exactly if this function, its linear part at `z` taken away, has there
a birth–death singularity of index zero, framed by a vector on which the covector `(2, -1)` is
positive.  For functions that are not smooth see `hasExchangeFold_iff_exists`. -/
theorem hasExchangeFold_iff [NormedAddCommGroup E] [NormedSpace ℝ E] {q : (Fin 2 → ℝ) × E → ℝ}
    {pt : E} (hq : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => q (w, pt)) w) :
    HasExchangeFold q z pt ↔ ∃ v : Fin 1 → Fin 2 → ℝ, IsFramedBirthDeathPoint 𝓘(ℝ, Fin 2 → ℝ)
      (fun w => q (w, pt) - fderiv ℝ (fun w => q (w, pt)) z w) z v ∧ 0 < 2 * v 0 0 - v 0 1 := by
  suffices key : ∀ f : (Fin 2 → ℝ) → ℝ, (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) →
      (HasExchangeFold (fun w => f w.1) z pt ↔ ∃ v : Fin 1 → Fin 2 → ℝ, IsFramedBirthDeathPoint
        𝓘(ℝ, Fin 2 → ℝ) (fun w => f w - fderiv ℝ f z w) z v ∧ 0 < 2 * v 0 0 - v 0 1) from
    key (fun w => q (w, pt)) hq
  intro f hq
  set L := fderiv ℝ f z
  have hd {w} (hw : ContDiffAt ℝ ∞ f w) : DifferentiableAt ℝ f w := hw.differentiableAt (by simp)
  have h1 {w} (hw : ContDiffAt ℝ ∞ f w) : fderiv ℝ (fun w => f w - L w) w = fderiv ℝ f w - L :=
    ((hd hw).hasFDerivAt.sub L.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ fun w => f w - L w) z = fderiv ℝ (fderiv ℝ f) z := by
    rw [EventuallyEq.fderiv_eq (hq.mono fun w hw => h1 hw), fderiv_sub_const]
  have h3 (v : Fin 2 → ℝ) : iteratedDeriv 3 (fun r : ℝ => f (z + r • v) - L (z + r • v)) 0 =
      iteratedDeriv 3 (fun r : ℝ => f (z + r • v)) 0 := by
    have hc : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
      have h : Continuous fun r : ℝ => z + r • v := by fun_prop
      simpa using h.tendsto 0
    have h4 : deriv (fun r : ℝ => f (z + r • v) - L (z + r • v)) =ᶠ[𝓝 0] fun r =>
        deriv (fun r : ℝ => f (z + r • v)) r - L v := by
      filter_upwards [hc.eventually hq] with r hr
      have h5 : HasDerivAt (fun r : ℝ => z + r • v) v r := by
        simpa using ((hasDerivAt_id r).smul_const v).const_add z
      exact (((hd hr).hasFDerivAt.comp_hasDerivAt r h5).differentiableAt.hasDerivAt.sub
        (L.hasFDerivAt.comp_hasDerivAt r h5)).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h4.deriv.iteratedDeriv_eq]
    simp only [deriv_sub_const_fun]
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
  have h5 : Manifold.IsCriticalPoint 𝓘(ℝ, Fin 2 → ℝ) (fun w => f w - L w) z :=
    Manifold.isCriticalPoint_iff_fderiv.2
      ⟨(hd hq.self_of_nhds).sub L.differentiableAt, by rw [h1 hq.self_of_nhds, sub_self]⟩
  rw [exists_isFramedBirthDeathPoint_iff (pt := pt)
    (hq.mono fun w hw => hw.sub L.contDiff.contDiffAt), and_iff_right h5]
  simp only [HasExchangeFold, h2, h3]

/-- **The births of the exchange of any function.**  There is a birth of the exchange at `z` exactly
if the second derivative, and the third derivatives along its kernel, are those of a smooth function
that has a framed birth at `z`. -/
theorem hasExchangeFold_iff_exists [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : (Fin 2 → ℝ) × E → ℝ} {pt : E} :
    HasExchangeFold q z pt ↔ ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧
      (∃ v : Fin 1 → Fin 2 → ℝ, IsFramedBirthDeathPoint 𝓘(ℝ, Fin 2 → ℝ) f z v ∧
        0 < 2 * v 0 0 - v 0 1) ∧
      fderiv ℝ (fderiv ℝ f) z = fderiv ℝ (fderiv ℝ fun w => q (w, pt)) z ∧
      ∀ v, fderiv ℝ (fderiv ℝ f) z v = 0 → iteratedDeriv 3 (fun r : ℝ => f (z + r • v)) 0 =
        iteratedDeriv 3 (fun r : ℝ => q (z + r • v, pt)) 0 := by
  constructor
  · rintro ⟨v, hv, hk, hpos, h3⟩
    have hsymm := fderiv_fderiv_comm (fun w => q (w, pt)) z
    set B := fderiv ℝ (fderiv ℝ fun w => q (w, pt)) z
    set t := iteratedDeriv 3 (fun r : ℝ => q (z + r • v, pt)) 0
    have hBv : B v = 0 := ContinuousLinearMap.ext hk
    let l : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      (2 : ℝ) • ContinuousLinearMap.proj 0 - ContinuousLinearMap.proj 1
    have hl (u : Fin 2 → ℝ) : l u = 2 * u 0 - u 1 := rfl
    let f (w : Fin 2 → ℝ) : ℝ := 1 / 2 * B (w - z) (w - z) + t / 6 * l (w - z) ^ 3
    have hf (w : Fin 2 → ℝ) :
        HasFDerivAt f (B (w - z) + (t / 2 * l (w - z) ^ 2) • l) w := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) w).sub_const z
      refine (((B.hasFDerivAt_of_bilinear h1 h1).const_mul (1 / 2)).add
        (((l.hasFDerivAt.comp w h1).pow 3).const_mul (t / 6))).congr_fderiv ?_
      ext u
      simp [hsymm u]
      ring
    have hfs : ContDiff ℝ ∞ f := by fun_prop
    have hf' : fderiv ℝ f = fun w => B (w - z) + (t / 2 * l (w - z) ^ 2) • l :=
      funext fun w => (hf w).fderiv
    have hf2 : fderiv ℝ (fderiv ℝ f) z = B := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const z
      rw [hf']
      refine ((B.hasFDerivAt.comp z h1).add ((((l.hasFDerivAt.comp z h1).pow 2).const_mul
        (t / 2)).smul_const l)).fderiv.trans ?_
      ext u w
      simp
    have hf3 (u : Fin 2 → ℝ) (hu : B u = 0) : iteratedDeriv 3 (fun r : ℝ => f (z + r • u)) 0 =
        iteratedDeriv 3 (fun r : ℝ => q (z + r • u, pt)) 0 := by
      obtain ⟨b, hb⟩ := exists_eq_smul_add hv u
      set c := 2 * u 0 - u 1 with hc
      obtain rfl : b = 0 := by
        have h1 := DFunLike.congr_fun hu ![1, 2]
        rw [hb, map_add, map_smul, map_smul, hBv, smul_zero, zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_right hpos.ne'
      have h1 := iteratedDeriv_three_smul (fun w => q (w, pt)) z v c
      rw [zero_smul, add_zero] at hb
      rw [← hb] at h1
      rw [h1, show (fun r : ℝ => f (z + r • u)) = fun r => t / 6 * c ^ 3 * r ^ 3 from
        funext fun r => by simp [f, hu, hl, hc]; ring, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_pow_zero]
      simp [Nat.factorial]
      ring
    refine ⟨f, hfs, (exists_isFramedBirthDeathPoint_iff (pt := pt)
      (.of_forall fun w => hfs.contDiffAt)).2 ⟨Manifold.isCriticalPoint_iff_fderiv.2
        ⟨(hf z).differentiableAt, by simp [hf']⟩, v, hv, ?_, ?_, ?_⟩, hf2, fun u hu =>
          hf3 u (hf2 ▸ hu)⟩
    · simpa [hf2] using hk
    · simpa [hf2] using hpos
    · exact (hf3 v hBv).symm ▸ h3
  · rintro ⟨f, hfs, hf, h2, h3'⟩
    obtain ⟨-, v, hv, hk, hpos, h3⟩ := (exists_isFramedBirthDeathPoint_iff (pt := pt)
      (.of_forall fun w => hfs.contDiffAt)).1 hf
    refine ⟨v, hv, ?_, ?_, ?_⟩
    · rwa [← h2]
    · rwa [← h2]
    · rwa [← h3' v (ContinuousLinearMap.ext hk)]

/-- **Birth–death singularities of index zero in the plane** are the critical points that are births
of the exchange in some linear coordinates. -/
theorem isSingularity_iff_exists_hasExchangeFold [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → ℝ} {pt : E} (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) :
    IsSingularity 𝓘(ℝ, Fin 2 → ℝ) f z 0 ↔ Manifold.IsCriticalPoint 𝓘(ℝ, Fin 2 → ℝ) f z ∧
      ∃ A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ), HasExchangeFold (fun w => f (A w.1)) (A.symm z) pt := by
  have hfA (A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
      ∀ᶠ w in 𝓝 (A.symm z), ContDiffAt ℝ ∞ (fun w => f (A w)) w := by
    have h := A.continuous.tendsto (A.symm z)
    rw [A.apply_symm_apply] at h
    exact (h.eventually hf).mono fun w hw => hw.comp w A.contDiff.contDiffAt
  have hA (A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (v : Fin 1 → Fin 2 → ℝ) :
      IsFramedBirthDeathPoint 𝓘(ℝ, Fin 2 → ℝ) (fun w => f (A w)) (A.symm z) v ↔
        IsFramedBirthDeathPoint 𝓘(ℝ, Fin 2 → ℝ) f z fun i => A (v i) := by
    have h0 : A.toDiffeomorph.toPartialDiffeomorph (A.symm z) = z := A.apply_symm_apply z
    have h := FramedFunction.isFramedBirthDeathPoint_coord_iff (I := 𝓘(ℝ, Fin 2 → ℝ))
      (φ := A.toDiffeomorph.toPartialDiffeomorph) (p := A.symm z) (f := fun w => f (A w)) (g := f)
      (Set.mem_univ _) (fun _ _ => rfl) (by rw [h0]; exact hf.self_of_nhds) v
    rw [h0] at h
    refine h.trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
    exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans A.fderiv) (v i)
  constructor
  · intro h
    obtain ⟨v, hv⟩ := FramedFunction.exists_isFramedBirthDeathPoint h
    obtain ⟨A, hA'⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := (![1, 1] : Fin 2 → ℝ)) (y := v 0) (by simp) (hv.linearIndependent.ne_zero 0)
    refine ⟨h.exists_ker_eq_span.1, A, ((exists_isFramedBirthDeathPoint_iff (hfA A)).1
      ⟨fun _ => ![1, 1], (hA A _).2 ?_, by norm_num⟩).2⟩
    rwa [hA', show (fun _ => v 0) = v from funext fun i => congrArg v (Fin.fin_one_eq_zero i).symm]
  · rintro ⟨hc, A, h⟩
    have h0 : A.toDiffeomorph.toPartialDiffeomorph (A.symm z) = z := A.apply_symm_apply z
    obtain ⟨v, hv, -⟩ := (exists_isFramedBirthDeathPoint_iff (hfA A)).2
      ⟨(Morse.isCriticalPoint_coord_iff (I := 𝓘(ℝ, Fin 2 → ℝ))
        (φ := A.toDiffeomorph.toPartialDiffeomorph) (Set.mem_univ _)
        (by rw [h0]; exact hf.self_of_nhds.differentiableAt (by simp)) .rfl).2 (by rwa [h0]), h⟩
    exact ((hA A v).1 hv).1

end Published2.Links.BirthDeath
