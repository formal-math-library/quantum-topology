/-
The signs on the two copies of the surface of a closure that is cut open.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Shell
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Annuli on the surface of a closure

Next to the surface of a closure its copies meet the annuli round `M` in annuli.  So on either copy
a sign that depends on the function of the depth changes along circles, and the part where it is not
positive consists of annuli.

## Main results

* `MonopoleKnot.Sides.exists_wind_eq_iff`: the angle at which a map to the circle has a given value.
* `MonopoleKnot.Sides.IsShell.exists_annuli`: the annuli on a fibre of that map.
* `MonopoleKnot.Sides.IsShell.isFlip`: the signs on the copies of the surface.
-/

open Set Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (rateAlong turnRate)
open Complex (exp I arg)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The map that turns outside a side takes each value but `1` at one angle. -/
theorem exists_wind_eq_iff {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∃ θ ∈ Ioo 0 π, ∀ θ' ∈ Ioo 0 π, wind c θ' = z ↔ θ' = θ := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have hre : z.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith) fun h => h1 (Complex.ext h ?_)
    rw [h] at hn
    rw [Complex.one_im]
    nlinarith
  obtain ⟨w, hwr, hwi⟩ : ∃ w : ℂ, w.re = -z.im ∧ w.im = c * (1 - z.re) :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  have hwi0 : 0 < w.im := hwi ▸ mul_pos hc (sub_pos.2 hre)
  have hw : w ≠ 0 := fun h => by simp [h] at hwi0
  have hN : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs := Complex.sin_arg w
  have hco := Complex.cos_arg hw
  have hs0 : 0 < Real.sin (arg w) := hs ▸ div_pos hwi0 hN
  have hθ : arg w ∈ Ioo 0 π := by
    refine ⟨not_le.1 fun h => ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
    · exact hs0.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg w).le)
    · rw [h, Real.sin_pi] at hs0
      exact hs0.false
  refine ⟨arg w, hθ, fun θ hθ' => ⟨fun h => ?_, ?_⟩⟩
  · have hD : 0 < c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
      add_pos_of_nonneg_of_pos (by positivity) (pow_pos (Real.sin_pos_of_mem_Ioo hθ') 2)
    have h2 := re_wind c θ
    have h3 := im_wind c θ
    rw [h, eq_div_iff hD.ne'] at h2 h3
    have h4 : Real.sin (θ - arg w) = 0 := by
      rw [Real.sin_sub, hs, hco, hwr, hwi, mul_div_assoc', mul_div_assoc', ← sub_div,
        div_eq_zero_iff]
      refine .inl (mul_right_cancel₀ hD.ne' ?_)
      linear_combination (c * Real.cos θ) * h2 - Real.sin θ * h3
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.2, hθ'.1])
        (sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg hθ'.2 hθ.1.le))]
      at h4
    exact sub_eq_zero.1 h4
  · rintro rfl
    have hD : c ^ 2 * (-z.im / ‖w‖) ^ 2 + (c * (1 - z.re) / ‖w‖) ^ 2 ≠ 0 := by
      have := sub_pos.2 hre
      positivity
    refine Complex.ext ?_ ?_
    · rw [re_wind, hs, hco, hwr, hwi, div_eq_iff hD]
      field_simp
      linear_combination (1 - z.re) * hn
    · rw [im_wind, hs, hco, hwr, hwi, div_eq_iff hD]
      field_simp
      linear_combination (-z.im) * hn

/-- Where the sign of a copy of the surface is not positive. -/
theorem exists_sin_add_nonpos_iff {r a : ℝ} (hr : r ∈ Ioo 0 (π / 2)) (ha : a = 1 ∨ a = -1) :
    ∃ u v, -1 < u ∧ u ≤ v ∧ v < 1 ∧ Real.sin r + a * Real.sin (π * u) = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Real.sin r + a * Real.sin (π * t) ≤ 0 ↔ t ∈ Icc u v := by
  have hpi := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ m, r = π * m := ⟨r / π, (mul_div_cancel₀ _ hpi.ne').symm⟩
  have h0 : 0 < m := pos_of_mul_pos_right hr.1 hpi.le
  have h1 : m < 1 / 2 := by nlinarith [hr.2]
  have hs : ∀ t ∈ Icc (-1 : ℝ) 1, Real.sin (π * m) ≤ Real.sin (π * t) ↔ t ∈ Icc m (1 - m) := by
    intro t ht
    have h2 : π * m ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨neg_le_iff_add_nonneg.2 (add_nonneg hr.1.le (div_nonneg hpi.le zero_le_two)), hr.2.le⟩
    rcases le_total t (1 / 2) with h | h
    · rcases le_total (-(1 / 2)) t with h' | h'
      · rw [Real.strictMonoOn_sin.le_iff_le h2 ⟨by nlinarith, by nlinarith⟩,
          mul_le_mul_iff_right₀ hpi]
        exact ⟨fun h3 => ⟨h3, h.trans (le_sub_comm.1 (h1.le.trans (by norm_num)))⟩, And.left⟩
      · refine iff_of_false (not_le.2 ?_) fun h3 => h3.1.not_gt
          ((h'.trans (by norm_num)).trans_lt h0)
        exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [ht.1])).trans_lt
          (Real.sin_pos_of_pos_of_lt_pi hr.1 (hr.2.trans_le (half_le_self hpi.le)))
    · rw [← Real.sin_pi_sub (π * t), ← mul_one_sub, Real.strictMonoOn_sin.le_iff_le h2
        ⟨by nlinarith [ht.2], by nlinarith⟩, mul_le_mul_iff_right₀ hpi]
      exact ⟨fun h3 => ⟨h1.le.trans h, le_sub_comm.1 h3⟩, fun h3 => le_sub_comm.1 h3.2⟩
  rcases ha with rfl | rfl
  · refine ⟨m - 1, -m, by linarith, by linarith, neg_lt.2 (lt_of_le_of_lt (by norm_num) h0), ?_,
      fun t ht => ?_⟩
    · rw [mul_sub_one, Real.sin_sub_pi]
      ring
    · have h3 := hs (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      rw [mul_neg, Real.sin_neg] at h3
      rw [one_mul, ← le_neg_iff_add_nonpos_right, h3]
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  · refine ⟨m, 1 - m, lt_of_le_of_lt (by norm_num) h0, h1.le.trans
      (le_sub_comm.1 (h1.le.trans (by norm_num))),
      sub_lt_self _ h0, by ring, fun t ht => ?_⟩
    rw [neg_one_mul, ← sub_eq_add_neg, sub_nonpos, hs t ht]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η : ℝ}

/-- The copies of the surface where the function of the depth is not constant. -/
theorem IsShell.exists_annuli (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅)
    (hn : 0 < γ.numAnnuli) {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re ≤ Real.cos r) {u v : ℝ} (hu : -1 < u)
    (huv : u ≤ v) (hv : v < 1) : ∃ T : Set ℝ, CompactSpace T ∧ ContractibleSpace T ∧
      ∃ e : Fin γ.numAnnuli × Circle × T → S.Y, Continuous e ∧ Injective e ∧
        range e = {y | F y = z ∧ κ y ∈ Icc u v} ∧ ∃ y, F y = z ∧ κ y = u := by
  obtain ⟨c, hc, hF⟩ := H.exists_map_eq
  have hz1 : z ≠ 1 := by
    rintro rfl
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl A.mem_Ioo.2.le A.mem_Ioo.1
    rw [Real.cos_zero] at this
    exact this.not_ge hr
  obtain ⟨θ, hθ, hθz⟩ := exists_wind_eq_iff hc hz hz1
  have hθ' := (hθz θ hθ).2 rfl
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hη := A.pos
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => sideLevel (Real.sinh x * Real.sin θ / η) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact contDiff_sideLevel.continuous.comp
      ((Real.continuous_sinh.mul continuous_const).div_const η)
  have hfm : Monotone f := by
    rw [hf]
    refine monotone_sideLevel.comp fun x y hxy => ?_
    have := Real.sinh_le_sinh.2 hxy
    gcongr
  have hf0 : f 0 = -1 := by
    rw [hf]
    exact sideLevel_of_le (by simp)
  have hf1 : f (1 / 2) = 1 := by
    have h0 := d.band_zero_mem_body ⟨0, hn⟩ 1
    have h1 := A.lt_sinh_mul_sin H h0 ⟨0, hn⟩ hθ (by
      rwa [hF _ (d.body_subset_punctured h0) θ hθ
        (A.neg_of_lt_one H (by rw [A.apply_body h0 hθ]; norm_num)), hθ'])
    rw [hf]
    refine sideLevel_of_ge ?_
    rw [le_div_iff₀ hη]
    exact (mul_le_mul_of_nonneg_right (by norm_num) hη.le).trans h1.le
  let T : Set ℝ := Icc 0 (1 / 2) ∩ f ⁻¹' Icc u v
  have hTI : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) (1 / 2) := fun x hx => by
    refine ⟨hx.1.1.lt_of_ne fun e => ?_, hx.1.2.lt_of_ne fun e => ?_⟩
    · have := hx.2.1
      rw [← e, hf0] at this
      linarith
    · have := hx.2.2
      rw [e, hf1] at this
      exact hv.not_ge this
  obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hfc.continuousOn
    (show u ∈ Icc (f 0) (f (1 / 2)) by rw [hf0, hf1]; exact ⟨hu.le, huv.trans hv.le⟩)
  have hx₀T : x₀ ∈ T := ⟨hx₀, by rw [mem_preimage, hfx₀]; exact ⟨le_rfl, huv⟩⟩
  let e : Fin γ.numAnnuli × Circle × T → S.Y :=
    fun p => S.jW (B.jB (d.band p.1 (p.2.1, p.2.2), θ))
  have hslab : ∀ i w, ∀ x ∈ T, (d.band i (w, x), θ) ∈ d.slab := fun i w x hx =>
    ⟨d.band_mem_punctured i (hTI x hx).2, hθ⟩
  have hκ : ∀ i w, ∀ x ∈ Ioo (0 : ℝ) (1 / 2), κ (S.jW (B.jB (d.band i (w, x), θ))) = f x :=
    fun i w x hx => by rw [A.apply_band i w hx hθ, hf]
  have he : ∀ i w, ∀ x ∈ T, F (S.jW (B.jB (d.band i (w, x), θ))) = z := fun i w x hx =>
    (hF _ (hslab i w x hx).1 θ hθ (A.neg_of_lt_one H
      (by rw [hκ i w x (hTI x hx)]; exact hx.2.2.trans_lt hv))).trans hθ'
  refine ⟨T, isCompact_iff_compactSpace.1 (isCompact_Icc.inter_right (isClosed_Icc.preimage hfc)),
    (ordConnected_Icc.inter (ordConnected_Icc.preimage_mono hfm)).convex.contractibleSpace
      ⟨x₀, hx₀T⟩, e, ?_, ?_, ?_, _, he ⟨0, hn⟩ 1 x₀ hx₀T, (hκ _ _ _ (hTI x₀ hx₀T)).trans hfx₀⟩
  · refine continuous_prod_of_discrete_left.2 fun i => continuous_iff_continuousAt.2 fun p => ?_
    refine S.isOpenEmbedding_jW.continuous.continuousAt.comp (ContinuousAt.comp
      (f := fun p : Circle × T => (d.band i (p.1, p.2), θ))
      (B.isLocalDiffeomorphAt_jB _ (hslab i p.1 p.2 p.2.2)).contMDiffAt.continuousAt ?_)
    exact (((d.continuous_band i).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const).continuousAt
  · rintro ⟨i, w, x⟩ ⟨i', w', x'⟩ h1
    have h2 := B.injOn_jB (hslab i w x x.2) (hslab i' w' x' x'.2)
      (S.isOpenEmbedding_jW.injective h1)
    obtain ⟨rfl, h3⟩ := d.band_eq (hTI x x.2).2 (hTI x' x'.2).2 (Prod.mk.inj h2).1
    obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
    rw [Subtype.ext h4]
  · ext y
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro ⟨⟨i, w, x⟩, rfl⟩
      exact ⟨he i w x x.2, by rw [hκ i w x (hTI x x.2)]; exact x.2.2⟩
    · obtain ⟨i, w, x, hx, θ', hθ'', rfl⟩ := A.exists_band H hT
        ⟨hu.trans_le h2.1, h2.2.trans_lt hv⟩ (h1 ▸ hr)
      rw [hF _ (d.band_mem_punctured i hx.2) θ' hθ'' (A.neg_of_lt_one H (h2.2.trans_lt hv)),
        hθz θ' hθ''] at h1
      subst h1
      rw [hκ i w x hx] at h2
      exact ⟨(i, w, ⟨x, Ioo_subset_Icc_self hx, h2⟩), rfl⟩

/-- A direction in which the map to the circle does not turn is one of a copy of the surface. -/
theorem _root_.FurtherProofs.PropertyP.IsCollar.exists_mfderiv_eq_rateAlong {N R : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {F : N → ℂ} {κ : N → ℝ} {J : R × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar F J ρ) (hρ : ρ ≤ π) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (hF1 : ∀ y, ‖F y‖ = 1)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) (s : R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : turnRate (fun _ => v) F (J (s, t)) = 0) :
    ∃ w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun s => κ (J (s, t))) s w =
      rateAlong (fun _ => v) κ (J (s, t)) := by
  obtain ⟨⟨w, τ⟩, hw⟩ := ((hJ.isLocalDiffeomorphAt s t ht).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  have hJd := (hJ.contMDiff.mdifferentiableAt (x := (s, t)) (by simp)).hasMFDerivAt
  have hFs : F (J (s, t)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨by rw [hJ.arg_apply hρ s ht]; exact (ht.2.trans_le hρ).ne,
      norm_ne_zero_iff.1 (by rw [hF1]; exact one_ne_zero)⟩
  have harg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arg (F y)) (J (s, t)) :=
    ((Manifold.contDiffAt_arg hFs).contMDiffAt.comp _ hF.contMDiffAt).mdifferentiableAt (by simp)
  have h1 : (fun y => exp (arg (F y) * I)) = F := funext fun y => by
    simpa [hF1] using Complex.norm_mul_exp_arg_mul_I (F y)
  rw [← h1, turnRate_exp harg] at hv
  have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p => arg (F (J p))) (s, t)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
    refine (hasMFDerivAt_snd (s, t)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show (s, t) ∈ Prod.snd ⁻¹' Ioo (-ρ) ρ from ht)] with p hp
    exact hJ.arg_apply hρ p.1 hp
  obtain rfl : τ = 0 := by
    have h3 := hasMFDerivAt_unique h2 (harg.hasMFDerivAt.comp _ hJd)
    exact (DFunLike.congr_fun h3 (w, τ)).trans ((congrArg _ hw).trans hv)
  have h3 := (hκ.mdifferentiableAt (x := J (s, t)) (by simp)).hasMFDerivAt.comp s (hJd.comp s
    ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const t s)))
  exact ⟨w, (DFunLike.congr_fun h3.mfderiv w).trans (congrArg _ hw)⟩

/-- **The signs on the copies of the surface** along which the closure is cut open. -/
theorem IsShell.isFlip (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅)
    (hn : 0 < γ.numAnnuli) {R : Type} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {J : R × ℝ → S.Y} {ρ : ℝ} (hJ : IsCollar F J ρ)
    (hr : r < ρ) (hr' : r < π / 2) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    IsFlip fun s => Real.sin r + a * Real.sin (π * κ (J (s, -a * r))) := by
  have hr0 := A.mem_Ioo.1
  wlog hρ : ρ ≤ π generalizing ρ
  · exact this (hJ.mono Real.pi_pos (not_le.1 hρ).le) A.mem_Ioo.2 le_rfl
  obtain ⟨t, ht⟩ : ∃ t, t = -a * r := ⟨_, rfl⟩
  rw [← ht]
  have htρ : t ∈ Ioo (-ρ) ρ := by
    rcases ha with rfl | rfl <;> constructor <;> linarith
  have hcos : (exp (t * I)).re = Real.cos r := by
    rw [Complex.exp_ofReal_mul_I_re, ht]
    rcases ha with rfl | rfl <;> simp
  obtain ⟨u, v, hu, huv, hv, hu0, hq⟩ := exists_sin_add_nonpos_iff ⟨hr0, hr'⟩ ha
  have hFJ := fun s => hJ.apply_eq s t htρ
  obtain ⟨T, hTc, hTt, e, he, hei, her, y₀, hy₀, hy₀u⟩ := A.exists_annuli H hT hn
    (Complex.norm_exp_ofReal_mul_I t) hcos.le hu huv hv
  have harg : arg (exp (t * I)) = t := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [htρ.1], by linarith [htρ.2]⟩
  have harg' : |arg (exp (t * I))| < ρ := by
    rw [harg]
    exact abs_lt.2 htρ
  obtain ⟨s₀, hs₀⟩ := hJ.exists_eq y₀ (hy₀ ▸ harg')
  rw [hy₀, harg] at hs₀
  have : Nonempty R := ⟨s₀⟩
  obtain ⟨P, hP, hP'⟩ := hJ.exists_projection hρ
  have hκ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun s => κ (J (s, t)) :=
    A.contMDiff.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  refine ⟨?_, fun s hs => ?_, ⟨s₀, by rw [hs₀, hy₀u, hu0]⟩, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).contMDiff.comp hκ
  · obtain ⟨x, hx⟩ : ∃ x, x = κ (J (s, t)) := ⟨_, rfl⟩
    have h1 := (hq _ (A.mem_Icc (J (s, t)))).1 hs.le
    obtain ⟨w, hw, hw'⟩ := A.exists_rates H hT ⟨hu.trans_le h1.1, h1.2.trans_lt hv⟩
      ((congrArg Complex.re (hFJ s)).trans hcos).le 0 1
    obtain ⟨b, hb⟩ :=
      hJ.exists_mfderiv_eq_rateAlong hρ H.contMDiff H.norm_eq_one A.contMDiff htρ s hw
    have h2 : HasDerivAt (fun x => Real.sin r + a * Real.sin (π * x)) (a * (Real.cos (π * x) * π))
        x := by
      simpa using ((((hasDerivAt_id x).const_mul π).sin).const_mul a).const_add (Real.sin r)
    rw [hx] at h2
    have h3 := h2.hasFDerivAt.hasMFDerivAt.comp s (hκ.mdifferentiableAt (by simp)).hasMFDerivAt
    intro h4
    have h5 : rateAlong (fun _ => w) κ (J (s, t)) * (a * (Real.cos (π * κ (J (s, t))) * π)) = 0 :=
      hb ▸ (DFunLike.congr_fun h3.mfderiv b).symm.trans (DFunLike.congr_fun h4 b)
    have h6 : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo
        ⟨neg_lt.2 ((neg_le_self hr0.le).trans_lt hr'), hr'⟩
    have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha2
    rw [hw', one_mul, mul_eq_zero, or_iff_right ha0, mul_eq_zero, or_iff_left Real.pi_ne_zero] at h5
    have h7 := Real.sin_sq_add_cos_sq (π * κ (J (s, t)))
    rw [h5] at h7
    refine (pow_pos h6 2).ne' ?_
    linear_combination Real.sin_sq_add_cos_sq r - h7 - Real.sin (π * κ (J (s, t))) ^ 2 * ha2 -
      (Real.sin r - a * Real.sin (π * κ (J (s, t)))) * hs
  · have h1 : ∀ y, F y = exp (t * I) → J (P y, t) = y ∧ ContinuousAt P y := fun y hy => by
      have h2 := hP' y (hy ▸ harg')
      rw [hy, harg] at h2
      exact ⟨h2.1, h2.2.continuousAt⟩
    have h2 : ∀ p, F (e p) = exp (t * I) ∧ κ (e p) ∈ Icc u v := fun p =>
      her.subset (mem_range_self p)
    let f : Fin γ.numAnnuli × Circle × T → {s | Real.sin r + a * Real.sin (π * κ (J (s, t))) ≤ 0} :=
      fun p => ⟨P (e p), (hq _ (A.mem_Icc _)).2 (by rw [(h1 _ (h2 p).1).1]; exact (h2 p).2)⟩
    have : T2Space R := .of_injective_continuous (f := fun s => J (s, t))
      (fun s s' h => congrArg Prod.fst (hJ.injOn ⟨mem_univ _, htρ⟩ ⟨mem_univ _, htρ⟩ h))
      (hJ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    have hf : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.2
      ⟨continuous_iff_continuousAt.2 fun p => ?_, fun p p' h => ?_, fun s => ?_⟩
    · rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph hf.homeomorph]
      have h3 := (Manifold.eulerCharacteristic_circle_prod_eq_zero
        (AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := T)))
      rw [(h3.1.fin_prod _).2, h3.2, mul_zero]
    · exact IsInducing.subtypeVal.continuousAt_iff.2 ((h1 _ (h2 p).1).2.comp he.continuousAt)
    · have h3 : P (e p) = P (e p') := congrArg Subtype.val h
      exact hei (by rw [← (h1 _ (h2 p).1).1, h3, (h1 _ (h2 p').1).1])
    · obtain ⟨p, hp⟩ : J (s, t) ∈ range e := by
        rw [her]
        exact ⟨hFJ s, (hq _ (A.mem_Icc _)).1 s.2⟩
      exact ⟨p, Subtype.ext ((congrArg P hp).trans (hP s t htρ))⟩

end FurtherProofs.MonopoleKnot.Sides
