/-
A ball which sees the born sphere as a round one.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Radial
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Surface
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The ball of a born sphere

The box around the middle of the born sphere, put into the handle, is the image of `ℝ⁴`.  In it a
ball sees the born sphere as the round sphere of radius `1 / 2` in `x₃ = 0`; it misses the cores
of half the radius and their ball.

## Main results

* `Lasagna.HandleChart.exists_bornBall`: **the ball**.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna

open BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

omit [T2Space W] in
/-- A smooth injective map of `ℝ⁴` into the interior with injective differentials is, or becomes
after the reflection in `x₃ = 0`, a ball in both of whose parametrisations the points of that
hyperplane have the same images. -/
theorem exists_ball_eqOn_hyperplane {f : EuclideanSpace ℝ (Fin 4) → W}
    (hf : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ f) (hinj : Function.Injective f)
    (hint : ∀ x, (𝓡∂ 4).IsInteriorPoint (f x))
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 4) (𝓡∂ 4) f x)) :
    ∃ b : Ball o, range b.toFun = range f ∧
      ∀ x : EuclideanSpace ℝ (Fin 4), x 3 = 0 → b.toFun x = f x := by
  have hloc : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 4))),
      IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ f x := fun x _ =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf y)
      ⟨hd x, LinearMap.surjective_of_injective
        (f := show EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
          (mfderiv (𝓡 4) (𝓡∂ 4) f x).toLinearMap)
        (hd x)⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.euclidean 4) o (n := ∞) (by simp) isPreconnected_univ hloc with h | h
  · exact ⟨{ toFun := f
             exists_open' := ⟨univ, isOpen_univ, subset_univ _, hf.contMDiffOn, hinj.injOn,
               fun p hp => h p hp, fun p _ => hint p⟩ }, rfl, fun _ _ => rfl⟩
  · set e₃ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
    set R₃ := (Submodule.span ℝ {e₃})ᗮ.reflection with hR₃
    have hR₃s : ContMDiff (𝓡 4) (𝓡 4) ∞ R₃ :=
      (R₃.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).contMDiff
    refine ⟨{ toFun := f ∘ R₃
              exists_open' := ⟨univ, isOpen_univ, subset_univ _, (hf.comp hR₃s).contMDiffOn,
                (hinj.comp R₃.injective).injOn, fun p _ => ?_, fun p _ => hint _⟩ },
      R₃.surjective.range_comp f, fun x hx => congrArg f ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (g := f) (f := R₃)
        (Manifold.Orientation.PreservesAt.of_neg_right (h (R₃ p) (mem_univ _)))
        (Manifold.Orientation.euclidean_reverses_reflection e₃ (by simp [e₃]) p)
        ((hf _).mdifferentiableAt (by simp)) ((hR₃s p).mdifferentiableAt (by simp))
    · refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e₃, EuclideanSpace.inner_single_left, hx]

namespace HandleChart

omit [T2Space W] in
/-- **The ball of the born sphere.** -/
theorem exists_bornBall (H : HandleChart o g η T) (h : IsHandleMaps o T g η)
    (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m) :
    ∃ b : Ball o, b.toFun '' {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} = H.bornCarrier k i r ∧
      H.bornCarrier k i r ⊆ b.toFun '' ball 0 1 ∧
      Disjoint b.image (H.coreCarrier k (r / 2)) ∧ ∀ p, ‖p‖ ≤ r / 2 → g p ∉ b.image := by
  obtain ⟨δ, θ, hbox⟩ := exists_arcBox k i
  set R := 2 - r / 2 with hRdef
  set l := 1 / 2 + δ / 2 with hldef
  have hR : 2 - 3 * r / 4 < R := by linarith [hr.1]
  have hR0 : 0 < R := by linarith [hr.2]
  have hl : l ∈ Ioo (1 / 2 : ℝ) (3 / 4) :=
    ⟨by linarith [hbox.pos], by linarith [hbox.lt_quarter]⟩
  have hl0 : l ≠ 0 := by linarith [hl.1]
  obtain ⟨Φ, hΦ, hΦb, hΦd, hΦS⟩ := exists_roundMap hr hR hl
  set J : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, arcTube k i q.2)
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk ((contDiff_arcTube k i).comp contDiff_snd)
  set U : Set (ℂ × ℂ) := ball (0 : ℂ) R ×ˢ arcBox δ θ
  have hlt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E),
      ‖OpenPartialHomeomorph.univUnitBall z‖ < 1 := fun z =>
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z))
  have hmapU : ∀ y, boxMap R l θ y ∈ U := fun y => by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      simp only [boxMap, boxSlice, norm_smul, Real.norm_of_nonneg hR0.le]
      exact mul_lt_of_lt_one_right hR0 (hlt _)
    · have := boxSlice_time_mem (R := R) hl y
      rw [hldef] at this
      simp only [boxMap, mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul, sub_self, add_zero]
      constructor <;> linarith [this.1, this.2, hbox.pos]
    · have := abs_lt.1 (Real.norm_eq_abs _ ▸ hlt (y 3))
      simp only [boxMap, mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
      constructor <;> nlinarith [hbox.thick_pos]
  have hUdom : ∀ q ∈ U, J q ∈ handleDomain := fun q hq =>
    mem_handleDomain (by linarith [mem_ball_zero_iff.1 hq.1, hr.1]) (hbox.norm_lt hq.2)
  set G : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun x => J (boxMap R l θ (Φ x)) with hG
  have hGs : ContDiff ℝ ∞ G := hJ.comp ((contDiff_boxMap R l θ).comp hΦ)
  have hGdom : ∀ x, G x ∈ handleDomain := fun x => hUdom _ (hmapU _)
  set f : EuclideanSpace ℝ (Fin 4) → W := fun x => H i (G x) with hf
  have hfs : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ f := fun x =>
    ((H.contMDiffOn i).contMDiffAt (isOpen_handleDomain.mem_nhds (hGdom x))).comp x
      (hGs.contMDiff x)
  have hfinj : Function.Injective f := fun x y e => by
    obtain ⟨-, e'⟩ := H.injective' i i _ (hGdom x) _ (hGdom y) e
    have e'' : boxMap R l θ (Φ x) = boxMap R l θ (Φ y) := Prod.ext (congrArg Prod.fst e' :)
      (hbox.injOn (hmapU _).2 (hmapU _).2 (congrArg Prod.snd e' :))
    exact hΦb.1 (by
      rw [← boxBack_boxMap hR0.ne' hl0 hbox.thick_pos.ne' (Φ x), e'',
        boxBack_boxMap hR0.ne' hl0 hbox.thick_pos.ne'])
  have hGd : ∀ x, Function.Injective (fderiv ℝ G x) := fun x => by
    have hb := (contDiff_boxMap R l θ).differentiable (by simp) (Φ x)
    have hp := hΦ.differentiable (by simp) x
    have hJd : HasFDerivAt J ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((fderiv ℝ (arcTube k i) (boxMap R l θ (Φ x)).2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
        (boxMap R l θ (Φ x)) :=
      hasFDerivAt_fst.prodMk (((contDiff_arcTube k i).differentiable (by simp)
        (boxMap R l θ (Φ x)).2).hasFDerivAt.comp _ hasFDerivAt_snd)
    have hd : HasFDerivAt G (((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((fderiv ℝ (arcTube k i) (boxMap R l θ (Φ x)).2).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
        ((fderiv ℝ (boxMap R l θ) (Φ x)).comp (fderiv ℝ Φ x))) x :=
      hJd.comp x (hb.hasFDerivAt.comp x hp.hasFDerivAt)
    rw [hd.fderiv]
    intro a c e
    refine (hΦd x).1 (injective_fderiv_boxMap hR0.ne' hl0 hbox.thick_pos.ne' (Φ x) ?_)
    exact Prod.ext (congrArg Prod.fst e :)
      ((hbox.bijective_fderiv (hmapU (Φ x)).2).1 (congrArg Prod.snd e :))
  obtain ⟨b, hbr, hb⟩ := exists_ball_eqOn_hyperplane (o := o) hfs hfinj
    (fun x => H.isInteriorPoint' i _ (hGdom x)) fun x => by
      have e := mfderiv_comp x (H.mdifferentiableAt i (hGdom x))
        (hGs.differentiable (by simp) x).mdifferentiableAt
      rw [mfderiv_eq_fderiv] at e
      rw [show f = H i ∘ G from rfl, e]
      exact (H.mfderiv_injective i (hGdom x)).comp (hGd x)
  have hS : b.toFun '' {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} = H.bornCarrier k i r := by
    rw [image_congr fun x hx => hb x hx.2,
      show f = (fun y => H i (J (boxMap R l θ y))) ∘ Φ from rfl, image_comp, hΦS]
    ext x
    constructor
    · rintro ⟨y, ⟨hy3, hy⟩, rfl⟩
      have hs := boxSlice_time_mem (R := R) hl y
      rw [hldef] at hs
      refine ⟨boxSlice R l y, ⟨hy, (mem_of_bornLevel_eq_zero hy
        ⟨by linarith [hs.1, hbox.lt_quarter], by linarith [hs.2, hbox.lt_quarter]⟩).1⟩, ?_⟩
      simp [J, boxMap, bornPoint, hy3, arcTube_ofReal, OpenPartialHomeomorph.univUnitBall_apply]
    · rintro ⟨q, hq, rfl⟩
      have hw := norm_le_of_bornDepth_le hr.1
        (mem_of_bornLevel_eq_zero hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
      set y := boxBack R l θ (q.1, (q.2 : ℂ)) with hy
      have h1 : OpenPartialHomeomorph.univUnitBall
          (OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • q.1)) = R⁻¹ • q.1 :=
        OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0]
          linarith))
      have h2 : OpenPartialHomeomorph.univUnitBall
          (OpenPartialHomeomorph.univUnitBall.symm ((q.2 - 1 / 2) / l)) = (q.2 - 1 / 2) / l :=
        OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 (by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hl.1] : 0 < l),
            div_lt_one (by linarith [hl.1]), abs_lt]
          constructor <;> linarith [hq.2.1, hq.2.2, hl.1]))
      have hplane : planePart y = OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • q.1) := by
        apply Complex.ext <;> simp [planePart_re, planePart_im, hy, boxBack]
      have hy2 : y 2 = OpenPartialHomeomorph.univUnitBall.symm ((q.2 - 1 / 2) / l) := by
        simp [hy, boxBack]
      have hy3 : y 3 = 0 := by
        have h0 : OpenPartialHomeomorph.univUnitBall.symm (0 : ℝ) = 0 := by
          conv_lhs => rw [show (0 : ℝ) = OpenPartialHomeomorph.univUnitBall (0 : ℝ) by
            simp [OpenPartialHomeomorph.univUnitBall_apply]]
          exact symm_univUnitBall (0 : ℝ)
        simp [hy, boxBack, h0]
      have hslice : boxSlice R l y = q := by
        refine Prod.ext ?_ ?_
        · simp only [boxSlice, hplane, h1, smul_inv_smul₀ hR0.ne']
        · simp only [boxSlice, hy2, h2]
          field_simp
          ring
      refine ⟨y, ⟨hy3, hslice.symm ▸ hq.1⟩, ?_⟩
      simp [J, boxMap, bornPoint, hy3, hslice, arcTube_ofReal,
        OpenPartialHomeomorph.univUnitBall_apply]
  have himg : ∀ x ∈ b.image, ∃ q : ℂ × ℂ, q ∈ U ∧ x = H i (J q) := fun x hx => by
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨p', e⟩ := hbr.subset (mem_range_self p)
    exact ⟨_, hmapU (Φ p'), e.symm⟩
  refine ⟨b, hS, ?_, disjoint_left.2 fun x hx hx' => ?_, fun p hp hx => ?_⟩
  · rw [← hS]
    refine image_mono fun x hx => mem_ball_zero_iff.2 ?_
    rw [hx.1]
    norm_num
  · obtain ⟨q, hq, rfl⟩ := himg x hx
    obtain ⟨a, w, hw, e⟩ := hx'
    obtain ⟨hia, e'⟩ := H.injective' i a.1 _ (hUdom q hq) _
      (mem_handleDomain (by linarith [hr.1]) a.norm_point_lt) e
    exact hbox.ne_point q.2 hq.2 a hia.symm (congrArg Prod.snd e' :)
  · obtain ⟨q, hq, e⟩ := himg _ hx
    obtain ⟨-, -, hn⟩ := H.radialTube_of_eq h i (hUdom q hq) (by linarith [hr.2]) e.symm
    have hq1 := mem_ball_zero_iff.1 hq.1
    simp only [J] at hn
    linarith

end HandleChart

end Lasagna

end
