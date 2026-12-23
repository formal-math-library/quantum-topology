/-
The handle fills a hole of a disc in the boundary of a 4-manifold.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideDisc

/-!
# A disc over a 2-handle

A disc with two holes is embedded in the boundary of a 4-manifold, and a 2-handle is attached along
a half tube whose band is the ring round one of the holes.  In the boundary of the new 4-manifold
this hole is filled by a disc of the handle.  So the ring round the other hole may be moved over the
handle to the outer boundary of the disc.

## Main definitions and results

* `FurtherNotions.RelativeHandlebody.IsBoundaryPiece`: a piece of the plane in the boundary.
* `FurtherNotions.RelativeHandlebody.exists_filledDisc`: the filled disc.
-/

open Set Function Metric Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FurtherNotions.KirbySlide (wideDisc)
open Kirby.UnknotZeroTrace (Disc)

/-! ### The circles of the band -/

/-- The radius of the circle at the place `t` in the band of the second handle.  It grows from `1`
to `2`, and it is `2 t` for `t` near `1`. -/
def rim (t : ℝ) : ℝ :=
  5 / 4 + t / 4 + Real.smoothTransition (10 * t - 8) * (7 / 4 * t - 5 / 4)

/-- The radius of the circles is a smooth function of the place in the band. -/
theorem contDiff_rim : ContDiff ℝ ∞ rim := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  unfold rim
  fun_prop

/-- The radius up to the place `4 / 5`. -/
theorem rim_of_le {t : ℝ} (ht : t ≤ 4 / 5) : rim t = 5 / 4 + t / 4 := by
  rw [rim, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The radius from the place `9 / 10` on. -/
theorem rim_of_ge {t : ℝ} (ht : 9 / 10 ≤ t) : rim t = 2 * t := by
  rw [rim, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The radius grows at least as fast as `t / 4`. -/
theorem monotone_rim_sub : Monotone fun t => rim t - t / 4 := by
  have h : ∀ t, rim t - t / 4 =
      5 / 4 + Real.smoothTransition (10 * t - 8) * max (7 / 4 * t - 5 / 4) 0 := fun t => by
    rcases le_total t (4 / 5) with ht | ht
    · rw [rim_of_le ht, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · rw [rim, max_eq_left (by linarith)]
      ring
  intro s t hst
  simp only [h]
  refine add_le_add_right (mul_le_mul (Real.smoothTransition.monotone (by linarith))
    (max_le_max_right _ (by linarith)) (le_max_right _ _) (Real.smoothTransition.nonneg _)) _

/-- The radius is strictly increasing. -/
theorem strictMono_rim : StrictMono rim := fun s t hst => by
  have := monotone_rim_sub hst.le
  simp only at this
  linarith

/-- The derivative of the radius is positive. -/
theorem deriv_rim_pos (t : ℝ) : 0 < deriv rim t := by
  have h1 := monotone_rim_sub.deriv_nonneg (x := t)
  rw [deriv_fun_sub (contDiff_rim.differentiable (by simp) t) (by fun_prop), deriv_div_const,
    deriv_id''] at h1
  linarith

/-- The radius at the place `1` is `2`. -/
theorem rim_one : rim 1 = 2 := by
  rw [rim_of_ge (by norm_num), mul_one]

/-- The radius at the place `-1` is `1`. -/
theorem rim_neg_one : rim (-1) = 1 := by
  rw [rim_of_le (by norm_num)]
  norm_num

/-! ### Planar pieces of the boundary -/

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The map `p` embeds the set `V` of the plane in the boundary of a 4-manifold. -/
structure IsBoundaryPiece (p : ℂ → B) (V : Set ℂ) : Prop where
  contMDiffAt : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ p z
  injective_mfderiv : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) p z)
  injOn : InjOn p V
  isBoundaryPoint : ∀ z ∈ V, (𝓡∂ 4).IsBoundaryPoint (p z)

/-- The open disc without the hole at `-3`. -/
def wideRing (ε : ℝ) : Set ℂ :=
  {z | ‖z‖ < 7 + ε ∧ 1 - ε < ‖z + 3‖}

/-- The disc without the hole at `-3` is open. -/
theorem isOpen_wideRing (ε : ℝ) : IsOpen (wideRing ε) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.add continuous_const).norm)

/-- The point of the half-space on the boundary plane, at the place `t` of the band. -/
def side (t : ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[0, t, 0], le_rfl⟩

/-- At the place `0` of the band the point is the origin. -/
theorem side_zero : side 0 = ⟨0, le_rfl⟩ := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [side]

/-- The point of the disc on the side of the band. -/
def edge : Disc :=
  .mk (EuclideanSpace.single 0 1) (by simp)

/-- The half-sphere of radius `r` meets the side of the band at the place `r`. -/
theorem bowl_edge (r : ℝ) : bowl r edge.val = side r := by
  rw [edge, Disc.val_mk]
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simp [bowl, side]
  · simp [bowl, side]
    ring
  · simp [bowl, side]

/-- A local diffeomorphism keeps the differential of a map injective. -/
theorem injective_mfderiv_comp {E H E' H' E₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M N P : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace P] [ChartedSpace H₀ P] {g : M → N} {k : P → M} {z : P}
    (hg : IsLocalDiffeomorphAt I I' ∞ g (k z)) (hk : MDifferentiableAt I₀ I k z)
    (hi : Injective (mfderiv I₀ I k z)) : Injective (mfderiv I₀ I' (g ∘ k) z) := by
  rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) hk]
  exact (hg.mfderivToContinuousLinearEquiv (by simp)).injective.comp hi

/-- The product of `t ≥ 0` and a point of the unit circle has absolute value `t`. -/
theorem norm_mul_circle (u : Circle) {t : ℝ} (ht : 0 ≤ t) : ‖(t * u : ℂ)‖ = t := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Circle.norm_coe, mul_one]

/-- The circles round `3` with the radii of the band lie in the disc with two holes. -/
theorem add_rim_mul_mem_wideDisc {ε : ℝ} (hε : 0 < ε) (u : Circle) {t : ℝ} (ht : |t| < 1) :
    (3 + rim t * u : ℂ) ∈ wideDisc ε := by
  have h1 := rim_neg_one ▸ strictMono_rim (abs_lt.1 ht).1
  have h2 := rim_one ▸ strictMono_rim (abs_lt.1 ht).2
  have h0 := norm_mul_circle u (show 0 ≤ rim t by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have := norm_add_le (3 : ℂ) (rim t * u)
    rw [h0, show ‖(3 : ℂ)‖ = 3 by norm_num] at this
    linarith
  · have := norm_sub_norm_le (6 : ℂ) (-(rim t * u))
    rw [norm_neg, h0, show ‖(6 : ℂ)‖ = 6 by norm_num,
      show (6 : ℂ) - -(rim t * u) = 3 + rim t * u + 3 by ring] at this
    linarith
  · rw [add_sub_cancel_left, h0]
    linarith

variable {T : Fin 1 → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin 1 → ℂ × Disc → X} {p : ℂ → B} {ε : ℝ}

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- The attaching circle lies in the disc. -/
theorem attachingCircles_subset (hε : 0 < ε)
    (hTp : ∀ (u : Circle) t, |t| ≤ 1 → T 0 (u, side t) = p (3 + rim t * u)) :
    attachingCircles T ⊆ p '' wideDisc ε := by
  rintro _ ⟨i, u, rfl⟩
  rw [Subsingleton.elim i 0, ← side_zero, hTp u 0 (by simp)]
  exact mem_image_of_mem p (add_rim_mul_mem_wideDisc hε u (by simp))

/-- **The hole at `3` is filled by the handle.** -/
theorem exists_filledDisc (hX : IsTwoHandleAttachment T f h) (hp : IsBoundaryPiece p (wideDisc ε))
    (hε : 0 < ε) (hTp : ∀ (u : Circle) t, |t| ≤ 1 → T 0 (u, side t) = p (3 + rim t * u)) :
    ∃ q : ℂ → X, IsBoundaryPiece q (wideRing ε) ∧ (∀ z, 2 ≤ ‖z - 3‖ → q z = f (p z)) ∧
      ∀ z ∈ wideRing ε,
        q z ∈ f '' (p '' wideDisc ε \ attachingCircles T) ∨ q z = h 0 (0, edge) := by
  let q : ℂ → X := fun z => if ‖z - 3‖ < 2 then h 0 ((z - 3) / 2, edge) else f (p z)
  have hmem : ∀ (u : Circle) t, |t| < 1 → (3 + rim t * u : ℂ) ∈ wideDisc ε := fun u t ht =>
    add_rim_mul_mem_wideDisc hε u ht
  -- off the centre the disc lies in the old manifold
  have hq : ∀ z ∈ wideRing ε, z ≠ 3 → ∃ u : Circle, z = 3 + ‖z - 3‖ * u ∧
      (3 + rim (‖z - 3‖ / 2) * u : ℂ) ∈ wideDisc ε ∧
      p (3 + rim (‖z - 3‖ / 2) * u) ∉ attachingCircles T ∧
      q z = f (p (3 + rim (‖z - 3‖ / 2) * u)) := fun z hz hz3 => by
    have hpos : 0 < ‖z - 3‖ := norm_pos_iff.2 (sub_ne_zero.2 hz3)
    have hn : ‖(z - 3) / 2‖ = ‖z - 3‖ / 2 := by rw [norm_div, Complex.norm_two]
    let u := Circle.exp ((z - 3) / 2).arg
    have hzu : z = 3 + ‖z - 3‖ * u := by
      have h1 := Complex.norm_mul_exp_arg_mul_I ((z - 3) / 2)
      rw [hn] at h1
      push_cast at h1
      rw [Circle.coe_exp]
      linear_combination -2 * h1
    have hV : (3 + rim (‖z - 3‖ / 2) * u : ℂ) ∈ wideDisc ε := by
      rcases lt_or_ge ‖z - 3‖ 2 with h2 | h2
      · exact hmem u _ (by rw [abs_of_pos (by positivity)]; linarith)
      · rw [rim_of_ge (by linarith), mul_div_cancel₀ _ two_ne_zero, ← hzu]
        exact ⟨hz.1, hz.2, by linarith⟩
    refine ⟨u, hzu, hV, ?_, ?_⟩
    · rintro ⟨i, v, e⟩
      rw [Subsingleton.elim i 0, ← side_zero, hTp v 0 (by simp)] at e
      have h1 := congrArg (fun w => ‖w - 3‖) (hp.injOn (hmem v 0 (by simp)) hV e)
      have h2 := strictMono_rim (show 0 < ‖z - 3‖ / 2 by positivity)
      have h3 := rim_neg_one ▸ strictMono_rim (show (-1 : ℝ) < 0 by norm_num)
      simp only [add_sub_cancel_left] at h1
      rw [norm_mul_circle _ (by linarith), norm_mul_circle _ (by linarith)] at h1
      exact h2.ne h1
    · rcases lt_or_ge ‖z - 3‖ 2 with h2 | h2
      · rw [← hTp u _ (by rw [abs_of_pos (by positivity)]; linarith), ← hn, ← bowl_edge,
          ← hX.handle_eq_of_ne_zero (div_ne_zero (sub_ne_zero.2 hz3) two_ne_zero)]
        exact if_pos h2
      · rw [rim_of_ge (by linarith), mul_div_cancel₀ _ two_ne_zero, ← hzu]
        exact if_neg (not_lt.2 h2)
  have hq3 : q 3 = h 0 (0, edge) := by simp [q]
  have hq' : ∀ z ∈ wideRing ε, 9 / 5 ≤ ‖z - 3‖ →
      z ∈ wideDisc ε ∧ p z ∉ attachingCircles T ∧ q z = f (p z) := fun z hz h2 => by
    obtain ⟨u, h3, h4⟩ := hq z hz (by rintro rfl; norm_num at h2)
    rwa [rim_of_ge (by linarith), mul_div_cancel₀ _ two_ne_zero, ← h3] at h4
  have hfar : ∀ z ∈ wideRing ε, 2 ≤ ‖z - 3‖ → q =ᶠ[𝓝 z] f ∘ p := fun z hz h2 => by
    filter_upwards [(isOpen_wideRing ε).mem_nhds hz, (isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm).mem_nhds (show 9 / 5 < ‖z - 3‖ by linarith)]
      with w hw hw'
    exact (hq' w hw (le_of_lt hw')).2.2
  have hnear : ∀ z, ‖z - 3‖ < 2 → q =ᶠ[𝓝 z] h 0 ∘ fun z => ((z - 3) / 2, edge) := fun z hz => by
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
      hz] with w hw
    exact if_pos hw
  have hk : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) ∞ fun z : ℂ => ((z - 3) / 2, edge) := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => (z - 3) / 2 := by fun_prop
    exact h1.contMDiff.prodMk contMDiff_const
  refine ⟨q, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩,
    fun z hz => if_neg (not_lt.2 hz), fun z hz => ?_⟩
  · rcases lt_or_ge ‖z - 3‖ 2 with h2 | h2
    · exact ((hX.handle_isLocalDiffeomorph 0).contMDiff.comp hk z).congr_of_eventuallyEq
        (hnear z h2)
    · obtain ⟨h3, h4, -⟩ := hq' z hz (by linarith)
      exact (((hX.isLocalDiffeomorphAt _ h4).contMDiffAt).comp z
        (hp.contMDiffAt z h3)).congr_of_eventuallyEq (hfar z hz h2)
  · rcases lt_or_ge ‖z - 3‖ 2 with h2 | h2
    · rw [(hnear z h2).mfderiv_eq]
      refine injective_mfderiv_comp (hX.handle_isLocalDiffeomorph 0 _)
        (hk.mdifferentiable (by simp) z) ?_
      have h3 : HasFDerivAt (fun z : ℂ => (z - 3) / 2)
          ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
        simpa [div_eq_inv_mul] using ((hasFDerivAt_id z).sub_const (3 : ℂ)).const_mul (2 : ℂ)⁻¹
      rw [mfderiv_prodMk h3.hasMFDerivAt.mdifferentiableAt mdifferentiableAt_const]
      intro v w e
      rw [h3.hasMFDerivAt.mfderiv] at e
      exact smul_right_injective ℂ (inv_ne_zero (two_ne_zero' ℂ)) (congrArg Prod.fst e)
    · obtain ⟨h3, h4, -⟩ := hq' z hz (by linarith)
      rw [(hfar z hz h2).mfderiv_eq]
      exact injective_mfderiv_comp (hX.isLocalDiffeomorphAt _ h4)
        ((hp.contMDiffAt z h3).mdifferentiableAt (by simp)) (hp.injective_mfderiv z h3)
  · by_cases h3 : z = 3
    · by_cases h4 : w = 3
      · rw [h3, h4]
      · obtain ⟨u, -, -, h5, h6⟩ := hq w hw h4
        rw [h3, hq3, h6] at e
        exact absurd e (hX.handle_zero_ne h5 _ _)
    · obtain ⟨v, h1, h1', h5, h6⟩ := hq z hz h3
      by_cases h4 : w = 3
      · rw [h4, hq3, h6] at e
        exact absurd e.symm (hX.handle_zero_ne h5 _ _)
      · obtain ⟨u, h2, h2', h7, h8⟩ := hq w hw h4
        rw [h6, h8] at e
        have h9 := add_left_cancel (hp.injOn h1' h2' (hX.injOn h5 h7 e))
        have h10 : ∀ x : ℂ, 0 < rim (‖x - 3‖ / 2) := fun x =>
          (zero_lt_one' ℝ).trans
            (rim_neg_one ▸ strictMono_rim (by linarith [norm_nonneg (x - 3)]))
        have h11 := congrArg norm h9
        rw [norm_mul_circle _ (h10 z).le, norm_mul_circle _ (h10 w).le] at h11
        have h12 : ‖z - 3‖ = ‖w - 3‖ := by linarith [strictMono_rim.injective h11]
        rw [h11] at h9
        rw [h1, h2, h12, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h10 w).ne') h9]
  · rcases lt_or_ge ‖z - 3‖ 2 with h2 | h2
    · rw [show q z = h 0 ((z - 3) / 2, edge) from if_pos h2,
        ← (hX.handle_isLocalDiffeomorph 0 _).isBoundaryPoint_iff (by simp)]
      have h3 : ((z - 3) / 2, edge) ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 2)).boundary (ℂ × Disc) := by
        rw [ModelWithCorners.boundary_of_boundaryless_left]
        exact ⟨mem_univ _, (Disc.norm_val_eq_one_iff _).1 (by simp [edge, Disc.val_mk])⟩
      exact h3
    · obtain ⟨h3, h4, h5⟩ := hq' z hz (by linarith)
      rw [h5]
      exact ((hX.isLocalDiffeomorphAt _ h4).isBoundaryPoint_iff (by simp)).1
        (hp.isBoundaryPoint z h3)
  · by_cases h3 : z = 3
    · exact Or.inr (h3 ▸ hq3)
    · obtain ⟨u, -, h4, h5, h6⟩ := hq z hz h3
      exact Or.inl ⟨_, ⟨⟨_, h4, rfl⟩, h5⟩, h6.symm⟩

end FurtherNotions.RelativeHandlebody

end
