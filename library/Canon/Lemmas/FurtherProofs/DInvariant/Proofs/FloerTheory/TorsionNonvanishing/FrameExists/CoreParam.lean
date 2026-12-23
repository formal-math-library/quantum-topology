import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripReparam
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.FrameExists.DualBands

/-!
# A parameter along a radius

When a radius of a band lies on a circle, the circle has a parameter which on the arc of the
radius is a given increasing function of the height.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_coreParam`: the parameter.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open _root_.FloerAnalysis FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {b : Fin d → Circle → S} {z : S}

/-- **A parameter of a circle along a radius.**  A circle on which the radius at the angle zero of
a band lies has a parameter which at an angle of at most one gives the point of the radius at the
height `T` of the angle. -/
theorem exists_coreParam (hb : IsAttachingFamily b z) {j : Fin d} {H : ℝ × ℝ → S}
    (hH : IsBand H) (hr : ∀ t : ℝ, |t| < 1 → H (0, t) ∈ range (b j)) {T : ℝ → ℝ}
    (hT : ContDiff ℝ ∞ T) (hT' : ∀ t, 0 < deriv T t) (hT1 : ∀ t : ℝ, |t| < 3 / 2 → |T t| < 1) :
    ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ Periodic γ (2 * π) ∧
      (∀ s t, γ s = γ t → ∃ l : ℤ, s - t = l * (2 * π)) ∧ range γ = range (b j) ∧
      (∀ t : ℝ, |t| ≤ 1 → γ t = H (0, T t)) ∧
      ∀ θ, ∃ (u : Circle) (c : ℝ), c ≠ 0 ∧ γ θ = b j u ∧
        curveVelocity γ θ = c • velocity (b j) u := by
  obtain ⟨B, hB, hB0, -, -⟩ := exists_familyBands hb (k := 1)
    ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩ isClosed_empty fun _ => disjoint_empty _
  replace hB0 : ∀ i s, B i (s, 0) = b j (Circle.exp s) := hB0
  obtain ⟨u, hu, hueq, hsign⟩ := exists_radiusLift hH (hB 0) fun t ht => by
    obtain ⟨w, hw⟩ := hr t ht
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    exact ⟨s, (hB0 0 s).trans hw⟩
  obtain ⟨ρ, hρ, hρu⟩ : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < (ρ : ℝ) * deriv u t := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, fun t ht => by simpa using h t ht⟩
    · exact ⟨-1, Or.inr rfl, fun t ht => by simpa using h t ht⟩
  have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hTm : StrictMono T := strictMono_of_deriv_pos hT'
  set v : ℝ → ℝ := fun t => ρ * u (T t) with hv'
  have hTin : MapsTo T (Ioo (-(3 / 2)) (3 / 2)) (Ioo (-1) 1) := fun t ht =>
    abs_lt.1 (hT1 t (abs_lt.2 ht))
  have hv : ContDiffOn ℝ ∞ v (Ioo (-(3 / 2)) (3 / 2)) :=
    contDiffOn_const.mul (hu.comp hT.contDiffOn hTin)
  have hvd : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), 0 < deriv v t := fun t ht => by
    have h1 : DifferentiableAt ℝ u (T t) :=
      (hu.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hTin ht))
    have h2 : HasDerivAt v (ρ * (deriv u (T t) * deriv T t)) t :=
      ((h1.hasDerivAt.comp t ((hT.differentiable (by simp)) t).hasDerivAt)).const_mul _
    rw [h2.deriv, ← mul_assoc]
    exact mul_pos (hρu _ (hTin ht)) (hT' t)
  have hvB : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), b j (Circle.exp (ρ * v t)) = H (0, T t) := by
    intro t ht
    rw [hv', ← mul_assoc, hρ2, one_mul, ← hueq _ (hTin ht), hB0]
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ioo (-(3 / 2)) (3 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hper : ∀ (x : ℝ) (l : ℤ), Circle.exp (ρ * (x + l * (2 * π))) = Circle.exp (ρ * x) :=
    fun x l => Circle.exp_eq_exp.2 ⟨ρ * l, by push_cast; ring⟩
  have hrise : v 1 < v (-1) + 2 * π := by
    by_contra hle
    push Not at hle
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (hv.continuousOn.mono hsub)
      (show v (-1) + 2 * π ∈ Icc _ _ from ⟨by linarith [Real.pi_pos], hle⟩)
    have e : H (0, T t) = H (0, T (-1)) := by
      rw [← hvB t (hsub ht), ← hvB (-1) (hsub ⟨le_rfl, by norm_num⟩), hte,
        show v (-1) + 2 * π = v (-1) + ((1 : ℤ) : ℝ) * (2 * π) by simp, hper]
    have h2 := (hH.injective (0, T t) (0, T (-1)) (abs_lt.2 (hTin (hsub ht)))
      (abs_lt.2 (hTin (hsub ⟨le_rfl, by norm_num⟩))) e).1
    rw [hTm.injective h2] at hte
    linarith [Real.pi_pos]
  obtain ⟨U, hU, hU', hUp, hUv⟩ := exists_circleLift hv hvd (a := -1) (b := 1) (by norm_num)
    (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) hrise
  have hUl : ∀ (x : ℝ) (l : ℤ), U (x + l * (2 * π)) = U x + l * (2 * π) := fun x l => by
    have h : Periodic (fun x => U x - x) (2 * π) := fun x => by simp [hUp]
    have : U (x + l * (2 * π)) - (x + l * (2 * π)) = U x - x := h.int_mul l x
    linarith
  refine ⟨fun θ => b j (Circle.exp (ρ * U θ)),
    ((hb.1 j).contMDiff.comp contMDiff_circleExp).comp
      (contDiff_const.mul hU).contMDiff, fun θ => ?_, fun s t e => ?_, ?_, fun t ht => ?_,
    fun θ => ⟨Circle.exp (ρ * U θ), ρ * deriv U θ, ?_, rfl, ?_⟩⟩
  · show b j _ = b j _
    rw [hUp, show U θ + 2 * π = U θ + ((1 : ℤ) : ℝ) * (2 * π) by simp, hper]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.isCurveFamily.injective j e)
    refine ⟨ρ * m, ?_⟩
    have h1 : U s = U (t + ((ρ * m : ℤ) : ℝ) * (2 * π)) := by
      rw [hUl]
      push_cast
      linear_combination (ρ : ℝ) * hm + (U t - U s) * hρ2
    have h2 := (strictMono_of_deriv_pos hU').injective h1
    linarith
  · refine subset_antisymm (range_subset_iff.2 fun θ => mem_range_self _) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective w
    obtain ⟨y', hy', e⟩ := Periodic.exists_mem_Ico (f := fun x => Circle.exp (ρ * x))
      (fun x => by simp [show x + 2 * π = x + ((1 : ℤ) : ℝ) * (2 * π) by simp, hper])
        Real.two_pi_pos (ρ * y) (U 0)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc Real.two_pi_pos.le hU.continuous.continuousOn
      (show y' ∈ Icc (U 0) (U (2 * π)) from
        ⟨hy'.1, by rw [← zero_add (2 * π), hUp]; exact hy'.2.le⟩)
    refine ⟨x, ?_⟩
    simp only at e ⊢
    rw [hx, ← e, ← mul_assoc, hρ2, one_mul]
  · have h1 := abs_le.1 ht
    show b j _ = _
    rw [hUv h1, hvB t (hsub h1)]
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one hρ2) (hU' θ).ne'
  · have hq : HasDerivAt (fun s => ((ρ : ℝ) * U s, (0 : ℝ))) ((ρ : ℝ) * deriv U θ, 0) θ :=
      (((hU.differentiable (by simp)) θ).hasDerivAt.const_mul _).prodMk (hasDerivAt_const θ 0)
    rw [(hB 0).curveVelocity_eq (γ := fun s => b j (Circle.exp (ρ * U s))) hq
      (Eventually.of_forall fun s => (hB0 0 _).symm),
      show ((ρ : ℝ) * deriv U θ, (0 : ℝ)) = ((ρ : ℝ) * deriv U θ) • ((1 : ℝ), (0 : ℝ)) by simp,
      map_smul, ← curveVelocity_level (hB 0)]
    simp only [hB0]
    rw [RegionIndex.curveVelocity_comp_exp (hb.isCurveFamily.contMDiff j)]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
