/-
A torus with a hole and two marked points in a surface with a crossing map.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscPairs
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.MarkedPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CappedCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.HoledTorus
import Canon.Lemmas.Surface.TypeCompact

/-!
# The marked torus of a crossing map

The surface cut along the circle of a crossing map and capped contains a torus with a hole.  The two
discs can be moved into the torus, so the surface contains a torus with a hole and without two
points, next to which the crossing map is known.

## Main results

* `FurtherProofs.PropertyP.exists_diffeomorph_discs`: pairs of discs correspond.
* `FurtherProofs.PropertyP.IsCrossing.exists_markedTorus`: the torus.
-/

open Set Function Metric Complex BordismPresentation.Generation
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.PropertyP

section Discs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- The disc of radius one in a disc of radius two lies in a positive plane. -/
private theorem exists_plane (o : Manifold.Orientation (𝓡 2) X) {A : ℂ → X}
    (hA : ∀ w ∈ ball 0 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ A w) (hi : InjOn A (ball 0 2)) :
    ∃ (d : EuclideanSpace ℝ (Fin 2) → X) (ρ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ range d ⊆ A '' ball 0 2 ∧
      (Manifold.Orientation.euclidean 2).Preserves o d ∧ ∀ w, ‖w‖ ≤ 1 → d (ρ w) = A w := by
  obtain ⟨κ, σ, hκ, hσ, hκb, hσκ, hκσ, hκ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one one_lt_two
  have hκb' : ∀ w, κ w ∈ ball 0 2 := fun w => mem_ball_zero_iff.2 (hκb w)
  have hκd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ := fun w => ⟨{
    toFun := κ
    invFun := σ
    source := univ
    target := ball 0 2
    map_source' := fun v _ => hκb' v
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun v _ => hσκ v
    right_inv' := fun v hv => hκσ v (mem_ball_zero_iff.1 hv)
    open_source := isOpen_univ
    open_target := isOpen_ball
    contMDiffOn_toFun := hκ.contMDiff.contMDiffOn
    contMDiffOn_invFun := hσ.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr
  let e : EuclideanSpace ℝ (Fin 2) → X := fun v => A (κ (L.symm v))
  have he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun v =>
    ((L.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp 𝓘(ℝ, ℂ) ℂ
      (hκd _)).comp (𝓡 2) X (hA _ (hκb' _))
  have hei : Injective e := fun v v' h => L.symm.injective
    (LeftInverse.injective hσκ (hi (hκb' _) (hκb' _) h))
  have her : range e ⊆ A '' ball 0 2 := range_subset_iff.2 fun v => ⟨_, hκb' _, rfl⟩
  have heL : ∀ w, ‖w‖ ≤ 1 → e (L w) = A w := fun w hw => by
    simp only [e, L.symm_apply_apply, hκ1 w hw]
  rcases preserves_or_preserves_comp_reflectPlane o he with h | h
  · exact ⟨e, L, he, hei, her, h, heL⟩
  · refine ⟨e ∘ Canon.Cone.reflectPlane,
      L.trans ⟨Canon.Cone.reflectPlane.toLinearEquiv, norm_reflectPlane⟩, fun v =>
      (Canon.Cone.reflectPlane.toDiffeomorph.isLocalDiffeomorph v).comp (𝓡 2) X (he _),
      hei.comp Canon.Cone.reflectPlane.injective, (range_comp_subset_range _ _).trans her, h,
      fun w hw => (congrArg e (reflectPlane_reflectPlane _)).trans (heL w hw)⟩

/-- **Pairs of discs** in a connected surface correspond up to isometries of the plane. -/
theorem exists_diffeomorph_discs [T2Space X] [PreconnectedSpace X]
    (o : Manifold.Orientation (𝓡 2) X) {A B : Bool → ℂ → X}
    (hA : ∀ i, ∀ w ∈ ball 0 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (A i) w)
    (hAi : ∀ i, InjOn (A i) (ball 0 2)) (hAd : Disjoint (A false '' ball 0 2) (A true '' ball 0 2))
    (hB : ∀ i, ∀ w ∈ ball 0 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (B i) w)
    (hBi : ∀ i, InjOn (B i) (ball 0 2))
    (hBd : Disjoint (B false '' ball 0 2) (B true '' ball 0 2)) :
    ∃ (ψ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X) (ρ : Bool → ℂ ≃ₗᵢ[ℝ] ℂ),
      ∀ i w, ‖w‖ ≤ 1 → ψ (A i w) = B i (ρ i w) := by
  choose d α hd hdi hdr hdo hdA using fun i => exists_plane o (hA i) (hAi i)
  choose e β he hei her heo heB using fun i => exists_plane o (hB i) (hBi i)
  obtain ⟨ψ, -, hψ⟩ := exists_diffeomorph_eqOn_two_discs o hd hdi (hAd.mono (hdr _) (hdr _)) hdo he
    hei (hBd.mono (her _) (her _)) heo fun i => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _
  refine ⟨ψ, fun i => (α i).trans (β i).symm, fun i w hw => ?_⟩
  rw [← hdA i w hw, hψ i _ (mem_closedBall_zero_iff.2 (((α i).norm_map w).trans_le hw)), ← heB]
  · simp
  · simpa using hw

end Discs

/-! ### The two discs -/

private theorem abs_arcsin_div_lt {x : ℝ} (hx : |x| < 2) :
    |Real.arcsin (x / 8) / Real.pi| < 1 / 8 := by
  have hp := Real.pi_pos
  have h1 := Real.mul_le_sin (x := Real.pi / 8) (by positivity) (by linarith)
  rw [show 2 / Real.pi * (Real.pi / 8) = 1 / 4 by field_simp; norm_num] at h1
  obtain ⟨h2, h3⟩ := abs_lt.1 hx
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
  constructor
  · rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      show -(1 / 8 * Real.pi) = -(Real.pi / 8) by ring, Real.sin_neg]
    linarith
  · rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      show 1 / 8 * Real.pi = Real.pi / 8 by ring]
    linarith

private theorem abs_sineDisc_lt {w : ℂ} (hw : w ∈ ball 0 2) :
    |(sineDisc w).re| < 1 / 8 ∧ |(sineDisc w).im| < 1 / 8 := by
  have h := mem_ball_zero_iff.1 hw
  exact ⟨abs_arcsin_div_lt ((Complex.abs_re_le_norm w).trans_lt h),
    abs_arcsin_div_lt ((Complex.abs_im_le_norm w).trans_lt h)⟩

private theorem sin_pi_mul_arcsin {x : ℝ} (hx : |x| < 8) :
    8 * Real.sin (Real.pi * (Real.arcsin (x / 8) / Real.pi)) = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (by linarith) (by linarith),
    mul_div_cancel₀ _ (by norm_num)]

private theorem arcsin_sin_pi_mul {x : ℝ} (hx : |x| < 1 / 2) :
    Real.arcsin (8 * Real.sin (Real.pi * x) / 8) / Real.pi = x := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [mul_div_cancel_left₀ _ (by norm_num), Real.arcsin_sin (by nlinarith) (by nlinarith),
    mul_div_cancel_left₀ _ hp.ne']

private theorem contDiffAt_arcsin_div {x : ℝ} (hx : |x| < 8) :
    ContDiffAt ℝ ∞ (fun x => Real.arcsin (x / 8) / Real.pi) x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have h3 : ContDiffAt ℝ ∞ Real.arcsin (x / 8) :=
    Real.contDiffAt_arcsin (fun h => by linarith) fun h => by linarith
  exact (h3.comp x (contDiffAt_id.div_const 8)).div_const Real.pi

private theorem abs_arcsin_div_lt_half {x : ℝ} (hx : |x| < 8) :
    |Real.arcsin (x / 8) / Real.pi| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos, abs_lt,
    show 1 / 2 * Real.pi = Real.pi / 2 by ring]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (by linarith), Real.arcsin_lt_pi_div_two.2 (by linarith)⟩

private theorem abs_sin_pi_mul_lt {x : ℝ} (hx : |x| < 1 / 2) :
    |8 * Real.sin (Real.pi * x)| < 8 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have h3 : 0 < Real.cos (Real.pi * x) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h4 := (sq_lt_one_iff_abs_lt_one (Real.sin (Real.pi * x))).1
    (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)])
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- The disc about a point as a chart of the plane. -/
private def sineChart (a : ℂ) : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toFun w := a + sineDisc w
  invFun z := ⟨8 * Real.sin (Real.pi * (z - a).re), 8 * Real.sin (Real.pi * (z - a).im)⟩
  source := {w | |w.re| < 8 ∧ |w.im| < 8}
  target := {z | |(z - a).re| < 1 / 2 ∧ |(z - a).im| < 1 / 2}
  map_source' w hw := by
    rw [mem_ofPred_eq, add_sub_cancel_left]
    exact ⟨abs_arcsin_div_lt_half hw.1, abs_arcsin_div_lt_half hw.2⟩
  map_target' _ hz := ⟨abs_sin_pi_mul_lt hz.1, abs_sin_pi_mul_lt hz.2⟩
  left_inv' w hw := by
    rw [add_sub_cancel_left]
    exact Complex.ext (sin_pi_mul_arcsin hw.1) (sin_pi_mul_arcsin hw.2)
  right_inv' z hz := add_eq_of_eq_sub'
    (Complex.ext (arcsin_sin_pi_mul hz.1) (arcsin_sin_pi_mul hz.2))
  open_source := (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)
  open_target := (isOpen_lt (continuous_re.comp (continuous_sub_right a)).abs
    continuous_const).inter (isOpen_lt (continuous_im.comp (continuous_sub_right a)).abs
      continuous_const)
  contMDiffOn_toFun w hw := (contDiffAt_const.add (equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    (((contDiffAt_arcsin_div hw.1).comp w reCLM.contDiff.contDiffAt).prodMk
      ((contDiffAt_arcsin_div hw.2).comp w
        imCLM.contDiff.contDiffAt)))).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := ContDiff.contMDiff (ContDiff.comp (equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul imCLM.contDiff)))))
        (contDiff_id.sub contDiff_const)) |>.contMDiffOn

private theorem ball_subset_source (a : ℂ) : ball 0 2 ⊆ (sineChart a).source := fun w hw => by
  have h := mem_ball_zero_iff.1 hw
  exact ⟨by linarith [Complex.abs_re_le_norm w], by linarith [Complex.abs_im_le_norm w]⟩

/-- The two marked points. -/
private def mark (i : Bool) : ℂ := bif i then I / 2 else 1 / 2

private theorem lt_abs_half_add {x : ℝ} (hx : |x| < 1 / 8) (m : ℤ) : 1 / 4 < |1 / 2 + x - m| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [lt_abs]
  rcases le_or_gt m 0 with h | h
  · have h3 : (m : ℝ) ≤ 0 := by exact_mod_cast h
    exact Or.inl (by linarith)
  · have h3 : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact Or.inr (by linarith)

private theorem mark_add_mem (i : Bool) {w : ℂ} (hw : w ∈ ball 0 2) :
    mark i + sineDisc w ∈ holedPlane := fun m n => by
  obtain ⟨h1, h2⟩ := abs_sineDisc_lt hw
  cases i
  · have h3 := lt_abs_half_add h1 m
    exact Or.inl (by simpa [mark] using (by linarith : 1 / 8 < |1 / 2 + (sineDisc w).re - m|))
  · have h3 := lt_abs_half_add h2 n
    exact Or.inr (by simpa [mark] using (by linarith : 1 / 8 < |1 / 2 + (sineDisc w).im - n|))

private theorem eq_of_mark_add {i j : Bool} {w w' : ℂ} (hw : w ∈ ball 0 2) (hw' : w' ∈ ball 0 2)
    {m n : ℤ} (h : mark j + sineDisc w' = mark i + sineDisc w + ⟨m, n⟩) : i = j ∧ w = w' := by
  obtain ⟨h1, h2⟩ := abs_sineDisc_lt hw
  obtain ⟨h1', h2'⟩ := abs_sineDisc_lt hw'
  have h3 := congrArg re h
  have h4 := congrArg im h
  have h5 : ∀ {x x' : ℝ}, |x| < 1 / 8 → |x'| < 1 / 8 → ∀ m : ℤ, x' = x + m → x = x' := by
    intro x x' hx hx' m h
    have h6 : |(m : ℝ)| < 1 := by
      rw [← sub_eq_iff_eq_add'.2 h]
      exact (abs_sub _ _).trans_lt (by linarith)
    have h7 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h, h7, Int.cast_zero, add_zero]
  have h6 : ∀ {x x' : ℝ}, |x| < 1 / 8 → |x'| < 1 / 8 → ∀ m : ℤ, 1 / 2 + x - m ≠ x' := by
    rintro x _ hx hx' m rfl
    linarith [lt_abs_half_add hx m]
  have h7 := fun (h : (sineDisc w').re = (sineDisc w).re + m)
    (h' : (sineDisc w').im = (sineDisc w).im + n) =>
      (sineChart 0).injOn (ball_subset_source 0 hw) (ball_subset_source 0 hw')
        (congrArg (0 + ·) (Complex.ext (h5 h1 h1' m h) (h5 h2 h2' n h')))
  cases i <;> cases j <;> simp [mark] at h3 h4
  · exact ⟨rfl, h7 (by linarith) h4⟩
  · exact (h6 h1 h1' (-m) (by push_cast; linarith)).elim
  · exact (h6 h1' h1 m (by linarith)).elim
  · exact ⟨rfl, h7 h3 (by linarith)⟩

/-! ### The marked torus -/

private theorem abs_arg_neg_exp_lt {x : ℝ} (hx : 2 ≤ x) :
    |arg (-exp ((2 * Real.arctan x : ℝ) * I))| < 1 ∧
      |arg (-exp (-(2 * Real.arctan x : ℝ) * I))| < 1 := by
  have h1 : 0 < Real.arctan x⁻¹ := Real.arctan_pos.2 (by positivity)
  have h2 := Real.lt_tan h1 (Real.arctan_lt_pi_div_two _)
  rw [Real.tan_arctan] at h2
  have h3 : x⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hx
  have h4 := Real.arctan_inv_of_pos (by linarith : 0 < x)
  have h5 : ∀ y : ℝ, |y| < 1 → arg (exp (y * I)) = y := fun y hy => by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [abs_lt.1 hy, Real.pi_gt_three]
  have h6 : |2 * Real.arctan x⁻¹| < 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have h7 : ((2 * Real.arctan x : ℝ) : ℂ) = Real.pi - (2 * Real.arctan x⁻¹ : ℝ) := by
    rw [h4, ← ofReal_sub]
    congr 1
    ring
  rw [h7]
  constructor
  · rw [sub_mul, exp_sub, exp_pi_mul_I, ← neg_div, neg_neg, one_div, ← exp_neg, ← neg_mul,
      ← ofReal_neg, h5 _ (by rwa [abs_neg]), abs_neg]
    exact h6
  · rw [neg_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one, neg_neg, h5 _ h6]
    exact h6

/-- Isometries of the plane are squares times the coordinate. -/
private theorem isSquareTimes_isometry (ρ : ℂ ≃ₗᵢ[ℝ] ℂ) :
    IsSquareTimes {0}ᶜ (fun w => w) fun w => ρ w := by
  obtain ⟨a, ha⟩ := linear_isometry_complex ρ
  rcases ha with rfl | rfl
  · exact IsSquareTimes.const_mul _ _ a.coe_ne_zero
  · have h : IsSquareTimes {0}ᶜ (fun w => w) fun w : ℂ => conj w := by
      have h0 : ∀ w : ℂ, w ∈ ({0}ᶜ : Set ℂ) → (‖w‖ : ℂ) ≠ 0 := fun w hw => by simpa using hw
      refine ⟨fun w => conj w / ‖w‖, continuous_conj.continuousOn.div
        (continuous_ofReal.comp continuous_norm).continuousOn h0, fun w hw =>
          ⟨div_ne_zero ((map_ne_zero _).2 hw) (h0 w hw), ?_⟩⟩
      rw [div_pow, ← conj_mul', div_mul_eq_mul_div, eq_div_iff]
      · ring
      · exact mul_ne_zero ((map_ne_zero _).2 hw) hw
    exact h.trans (IsSquareTimes.const_mul _ _ a.coe_ne_zero)

/-- **The marked torus of a crossing map** `g`.  The surface contains a torus with a hole and
without two points.  Next to these the map `g` is a function of the distance, and off their
neighbourhoods it is close to `1`. -/
theorem IsCrossing.exists_markedTorus {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g b : S → ℂ}
    (hg : IsCrossing g b) (hb : Continuous b) (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ (p : ℂ → S) (r : ℂ → ℂ),
      (∀ z ∈ markedPlane, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ p z ∧ g (p z) ≠ -1) ∧
      (∀ z ∈ markedPlane, ∀ z' ∈ markedPlane, p z = p z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩) ∧
      ContinuousOn r {w | w ≠ 0 ∧ ‖w‖ < 1} ∧
      (∀ w, w ≠ 0 → ‖w‖ < 1 →
        g (p (1 / 2 + sineDisc w)) = -Complex.exp ((2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I) ∧
        g (p (Complex.I / 2 + sineDisc w)) =
          -Complex.exp (-(2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I) ∧
        b (p (1 / 2 + sineDisc w)) = r w ^ 2 * w) ∧
      ∀ z ∈ markedPlane, (∃ w : ℂ, ∃ m n : ℤ, ‖w‖ < 1 ∧
        (z = 1 / 2 + sineDisc w + ⟨m, n⟩ ∨ z = Complex.I / 2 + sineDisc w + ⟨m, n⟩)) ∨
        |(g (p z)).arg| < 1 := by
  obtain ⟨X, k, d, φ, hX, hd, hdd, hφi, hφ, hgd, hbd⟩ := hg.exists_capped o hb hb1
  have := hX.connectedSpace
  obtain ⟨q, hq⟩ := exists_isHoledTorus X.orientation hX
  let A : Bool → ℂ → X.carrier := fun i w => q (mark i + sineDisc w)
  let B : Bool → ℂ → X.carrier := fun i w => d i (2 * w)
  have hAeq : ∀ {i j w w'}, w ∈ ball 0 2 → w' ∈ ball 0 2 → A i w = A j w' → i = j ∧ w = w' :=
    fun {i j w w'} hw hw' h => by
      obtain ⟨m, n, hmn⟩ := (hq.eq_iff _ _ (mark_add_mem i hw) (mark_add_mem j hw')).1 h
      exact eq_of_mark_add hw hw' hmn
  obtain ⟨ψ, ρ, hψ⟩ := exists_diffeomorph_discs X.orientation (A := A) (B := B)
    (fun i w hw => IsLocalDiffeomorphAt.comp (𝓡 2) X.carrier
      ⟨sineChart (mark i), ball_subset_source _ hw, fun _ _ => rfl⟩
        (hq.isLocalDiffeomorphAt _ (mark_add_mem i hw)))
    (fun i w hw w' hw' h => (hAeq hw hw' h).2)
    (disjoint_left.2 fun x ⟨w, hw, hx⟩ ⟨w', hw', hx'⟩ =>
      Bool.false_ne_true (hAeq hw hw' (hx.trans hx'.symm)).1)
    (fun i w hw => IsLocalDiffeomorphAt.comp (𝓡 2) X.carrier
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
        (Units.mk0 (2 : ℂ) two_ne_zero)).toDiffeomorph.isLocalDiffeomorph w) ((hd i).1 _))
    (fun i w hw w' hw' h => mul_left_cancel₀ two_ne_zero ((hd i).2 h))
    (disjoint_left.2 fun x ⟨w, hw, hx⟩ ⟨w', hw', hx'⟩ =>
      disjoint_left.1 hdd ⟨_, hx⟩ ⟨_, hx'⟩)
  have h0 : sineDisc 0 = 0 := by simp [sineDisc, Complex.ext_iff]
  have hnc : ∀ z ∈ markedPlane, ∀ i, ψ (q z) ≠ d i 0 := fun z hz i h => by
    have h1 : ψ (A i 0) = d i 0 := by
      rw [hψ i 0 (by simp), map_zero]
      exact congrArg (d i) (mul_zero 2)
    obtain ⟨m, n, hmn⟩ := (hq.eq_iff _ _ hz.1 (mark_add_mem i (mem_ball_self two_pos))).1
      (ψ.injective (h.trans h1.symm))
    rw [h0, add_zero, ← sub_eq_iff_eq_add] at hmn
    obtain ⟨h2, h3⟩ := hz.2 (-m) (-n)
    cases i
    · exact h2 (hmn.symm.trans (by apply Complex.ext <;> simp [mark]; ring))
    · exact h3 (hmn.symm.trans (by apply Complex.ext <;> simp [mark]; ring))
  have hval : ∀ i w, ‖w‖ < 1 → φ (ψ (q (mark i + sineDisc w))) = φ (d i (2 * ρ i w)) :=
    fun i w hw => congrArg φ (hψ i w hw.le)
  have hnorm : ∀ i w, ‖2 * ρ i w‖ = 2 * ‖w‖ := fun i w => by
    rw [norm_mul, LinearIsometryEquiv.norm_map]
    norm_num
  have hne : ∀ i w, w ≠ 0 → 2 * ρ i w ≠ 0 := fun i w hw =>
    mul_ne_zero two_ne_zero ((map_ne_zero_iff _ (ρ i).injective).2 hw)
  have hsq : IsSquareTimes {0}ᶜ (fun w => w) fun w => b (φ (d false (2 * ρ false w))) := by
    obtain ⟨s, hs, hsb⟩ := hbd
    exact ((isSquareTimes_isometry (ρ false)).trans (.const_mul _ _ two_ne_zero)).trans
      ⟨fun w => s (2 * ρ false w), hs.comp (by fun_prop) (hne false),
        fun w hw => hsb _ (hne false w hw)⟩
  obtain ⟨r, hr, hrb⟩ := hsq
  refine ⟨fun z => φ (ψ (q z)), r, fun z hz => ⟨?_, (hφ _ (hnc z hz)).2.1⟩, fun z hz z' hz' => ?_,
    hr.mono fun w hw => hw.1, fun w hw hw1 => ⟨?_, ?_, ?_⟩, fun z hz => ?_⟩
  · exact ((hq.isLocalDiffeomorphAt z hz.1).comp (𝓡 2) X.carrier (ψ.isLocalDiffeomorph _)).comp
      (𝓡 2) S (hφ _ (hnc z hz)).1
  · exact (hφi.eq_iff (hnc z hz) (hnc z' hz')).trans (ψ.injective.eq_iff.trans
      (hq.eq_iff z z' hz.1 hz'.1))
  · have h1 := (hgd _ (hne false w hw)).1
    rw [hnorm, ← hval false w hw1] at h1
    exact h1
  · have h1 := (hgd _ (hne true w hw)).2
    rw [hnorm, ← hval true w hw1] at h1
    exact h1
  · exact (congrArg b (hval false w hw1)).trans (hrb w hw).2
  · obtain ⟨-, -, h | ⟨i, v, hv⟩⟩ := hφ _ (hnc z hz)
    · right
      rw [h, arg_one, abs_zero]
      exact one_pos
    by_cases hv2 : ‖v‖ < 2
    · left
      have h1 : ‖(ρ i).symm (v / 2)‖ < 1 := by
        rw [LinearIsometryEquiv.norm_map, norm_div, div_lt_one (by norm_num)]
        simpa using hv2
      have h2 : ψ (A i ((ρ i).symm (v / 2))) = ψ (q z) := by
        rw [hψ i _ h1.le, LinearIsometryEquiv.apply_symm_apply, ← hv]
        exact congrArg (d i) (mul_div_cancel₀ v two_ne_zero)
      obtain ⟨m, n, hmn⟩ := (hq.eq_iff _ _ (mark_add_mem i
        (mem_ball_zero_iff.2 (h1.trans one_lt_two))) hz.1).1 (ψ.injective h2)
      refine ⟨_, m, n, h1, ?_⟩
      cases i
      exacts [Or.inl hmn, Or.inr hmn]
    · right
      have hv0 : v ≠ 0 := fun h => hnc z hz i (by rw [← hv, h])
      change |(g (φ (ψ (q z)))).arg| < 1
      rw [← hv]
      cases i
      · rw [(hgd v hv0).1]
        exact (abs_arg_neg_exp_lt (not_lt.1 hv2)).1
      · rw [(hgd v hv0).2]
        exact (abs_arg_neg_exp_lt (not_lt.1 hv2)).2

end FurtherProofs.PropertyP
