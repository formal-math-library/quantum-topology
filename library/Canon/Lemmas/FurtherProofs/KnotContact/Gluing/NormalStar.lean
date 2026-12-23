/-
Curves near the glued maps of a building are normalised.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarUniqueness

/-!
# Normalised curves near buildings

On the curves near the glued maps of a building the added equations are zero.  These are the
equations of the discs of the building, and they read values where the motions are the identity.

## Main results

* `KnotContact.Compactness.TendstoStar.eventually_norm_sub_lt`: discs that converge to a building
  are near its discs.
* `KnotContact.Gluing.StarMap.exists_form_eq_zero`: the equations of the discs are zero.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

namespace Compactness

variable {κ κ₁ : Type*} {u : ℕ → ℂ → Phase} {w : ℂ → Phase}

/-- Discs that converge at all points are near their limit, with their covectors, on parts of the
open half plane. -/
theorem TendstoDisc.eventually_norm_sub_lt {S : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {b : κ → ℝ}
    (h : TendstoDisc S a u b w) (hw : ContinuousOn w {z | 0 < z.im})
    (hw0 : ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → z ∈ S m) :
    ∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u m z - w z‖ < ε := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hw.mono fun z hz => hε.trans_le hz.2)
  have hη : 0 < ε / (2 * (1 + |B|)) := by positivity
  filter_upwards [h.near ε hε _ hη, hS] with m h1 h2 z hz hz'
  have h3 := h1 z (h2 z hz hz') fun i => hz'.trans (by
    simpa using Complex.im_le_norm (z - b i))
  have h4 : relDist (u m z) (w z) * (1 + |B|) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by field_simp)
  have h5 := norm_snd_sub_le (hw0 z (hε.trans_le hz')) (u m z)
  have h6 : ‖(w z).2‖ ≤ |B| := (_root_.norm_snd_le _).trans ((hB z ⟨by simpa using hz, hz'⟩).trans
    (le_abs_self B))
  have h7 : ‖(u m z).1 - (w z).1‖ ≤ relDist (u m z) (w z) :=
    le_add_of_nonneg_right (by positivity)
  have h8 := (norm_nonneg _).trans h7
  refine (max_le (h7.trans ?_) (h5.trans ?_) : ‖u m z - w z‖ ≤ ε / 2).trans_lt (half_lt_self hε)
  · nlinarith [abs_nonneg B]
  · nlinarith [mul_le_mul_of_nonneg_left h6 h8]

/-- Discs that converge to a building are near its discs, with their covectors, on parts of the open
half plane. -/
theorem TendstoStar.eventually_norm_sub_lt [Finite κ₁] {f : κ → κ₁} {A : Set κ₁} {a : ℕ → κ → ℝ}
    {b : κ₁ → ℝ} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase} {q t s r : ℕ → κ₁ → ℝ}
    (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : ContinuousOn w {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0)
    (hw' : ∀ i ∈ A, ContinuousOn (w' i) {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → (w' i z).2 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
      (∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u m z - w z‖ < ε) ∧ ∀ i ∈ A, ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ →
        ε ≤ z.im → ‖scaleFibre (s m i) (u m (q m i + t m i * z)) - w' i z‖ < ε := by
  have hne {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z ≠ x := fun h => by simp [h] at hz
  refine .and ?_ (eventually_all.2 fun i => ?_)
  · have h1 : ∀ᶠ m in atTop, ∀ i, r m i ≤ ε := eventually_all.2 fun i => by
      by_cases hi : i ∈ A
      · exact (h.tendsto_radius i hi).1.eventually_le_const hε
      · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
        exact .of_forall fun m => (h.free j hi m).2.trans_le hε.le
    refine h.top.eventually_norm_sub_lt hw.1 hw.2 hε (h1.mono fun m h1 z _ hz => ?_)
    refine ⟨hε.le.trans hz, fun i => ⟨hne (hε.trans_le hz) _, (h1 i).trans (hz.trans ?_)⟩⟩
    simpa using Complex.im_le_norm (z - q m i)
  · by_cases hi : i ∈ A
    · refine ((h.lower i hi).eventually_norm_sub_lt (hw' i hi).1 (hw' i hi).2 hε ?_).mono
        fun m h1 _ => h1
      filter_upwards [(h.tendsto_radius i hi).2.eventually_ge_atTop ε⁻¹] with m hm z hz hz'
      obtain ⟨h1, -, -⟩ := h.pos m i hi
      rw [le_div_iff₀ h1] at hm
      refine ⟨hε.le.trans hz', by nlinarith, fun j _ => hne ?_ _⟩
      simpa using mul_pos h1 (hε.trans_le hz')
    · exact .of_forall fun m h1 => (hi h1).elim

end Compactness

namespace Gluing

open Compactness (Target Cylinders IsSetting relDist)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι] [DecidableEq ι]
  {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **The equations of the discs of a building are zero** on the curves near the glued maps, in the
charts along these discs. -/
theorem StarMap.exists_form_eq_zero (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N) :
    ∃ r₀ > 0, ∀ᶠ s in atTop, ∀ ε ≤ r₀, ∀ v q g,
      (starPiece D E p δ (M.scale s) (T s) (M.map s)).IsNearCurve L N ε v q g →
        (∃ w : ℂ → Vec, (∀ j, ∀ z ∈ (D.form j).support,
          ‖w z‖ ≤ ε ∧ nearby N D.target.acs (D.map z) (w z) = g z) ∧
            ∀ j, ((D.form j).sum fun z ℓ => ℓ (w z)) = 0) ∧
        ∀ i, ∃ w : ℂ → Vec, (∀ j, ∀ z ∈ ((E i).form j).support,
          ‖w z‖ ≤ ε ∧ nearby N (E i).target.acs ((E i).map z) (w z) = scaleFibre (Real.exp s)
            (g (starPlace D q (p i) + starUnit p (M.scale s) q (p i) * z))) ∧
              ∀ j, (((E i).form j).sum fun z ℓ => ℓ (w z)) = 0 := by
  obtain ⟨n₁, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨r₀, hr₀, K, hK, hchart⟩ := hN.exists_chart hV.isFamily hV.isLagrangianCone C
  have e1 : ∀ᶠ s in atTop, ∀ i, √(M.scale s i) * (M.size + 1) < min 1 M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_lt_const (lt_min one_pos M.radius_pos.1)
      (by simpa using ((M.tendsto_scale i).sqrt).mul_const (M.size + 1))
  have e2 : ∀ᶠ s in atTop, ∀ i, 2 * (M.size * M.scale s i) ≤ M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_le_const M.radius_pos.1
      (by simpa using ((M.tendsto_scale i).const_mul M.size).const_mul 2)
  refine ⟨min r₀ (1 / 4), by positivity, ?_⟩
  filter_upwards [hF, M.isGluedMap 1 one_pos, e1, e2] with s hF hM e1 e2 ε hε v q g hg
  have hr := M.radius_pos
  have hl (i : ι) := And.intro (M.scale_pos s i) (e2 i)
  have hsmall (z : ℂ) := (hg.norm_part_le z).trans (hε.trans (min_le_right _ _))
  have hself (x : Phase) : relDist x x ≤ 1 / 2 := by norm_num [relDist]
  have hpos {z : ℂ} (hz : 0 < z.im) :
      z ∈ upperHalf \ (starPiece D E p δ (M.scale s) (T s) (M.map s)).marks :=
    ⟨hz.le, fun h1 => (hF.isAdmissible.isMarking.2 z h1).not_gt hz⟩
  have hpos' {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ D.marks :=
    ⟨hz.le, fun h1 => (MarkedDisc.isMarking.2 z h1).not_gt hz⟩
  have hΛ : 0 < M.margin := one_pos.trans M.one_lt_margin
  refine ⟨⟨v, fun j z hz => ?_, fun j => hg.form_eq_zero (.inl j)⟩, fun i =>
    ⟨fun z => v (M.scale s i * z + D.point (p i)), fun j z hz => ?_, fun j => ?_⟩⟩
  · obtain ⟨hz0, hzD, hzp⟩ := h.isSpread.1.form_mem j z hz
    have hfar (i : ι) := M.isNest.le_form i j z hz
    have h1 : M.map s z = D.map z := hM.eq_outer z hfar
    have h2 := hM.agree_outer z ⟨hpos' hz0, fun i => ?_⟩ (D.map z) (hself _)
    · have h3 := hg.map_eq z (hpos hz0)
      have h4 : (starPiece D E p δ (M.scale s) (T s) (M.map s)).motion.map q z = z :=
        (M.isNest.map_glue_of_le (fun i => (hl i).1) (M.isNest.norm_part_le hr.1 hl (by norm_num)
          hsmall).2 fun i => by linarith [hfar i, e2 i, hr.1]).trans
            (MarkedDisc.closedPiece_map_of_mem h.isSpread.1 _ hzD.le fun i => (hzp i).le)
      rw [h4] at h3
      refine ⟨hg.norm_le z (hpos hz0), (nearby_congr h2 _).trans (Eq.trans ?_ h3.symm)⟩
      exact congrArg (nearby N (T s).acs · (v z)) h1.symm
    · refine lt_of_lt_of_le ?_ (hfar i)
      have h3 := (e1 i).trans_le (min_le_right _ _)
      have h4 : √(M.scale s i) ≤ √(M.scale s i) * (M.size + 1) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _)
          (by linarith [(abs_nonneg _).trans (M.isNest.abs_le i)])
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hΛ.le))).trans_lt (h4.trans_lt h3)
  · obtain ⟨hz0, -, hzp⟩ := (h.isSpread_lower i).1.form_mem j z hz
    obtain ⟨hli, hli'⟩ := hl i
    have hz1 : 0 < (M.scale s i * z + D.point (p i) : ℂ).im := by simpa using mul_pos hli hz0
    have hzC := M.isNest.form_le i j z hz
    have hc := Real.exp_pos (-s)
    obtain ⟨_, _, _, hE⟩ := h.isFramed_lower i
    have hx : ((E i).map z).2 ≠ 0 := hE.isBoundedMap.fibre_ne_zero z (hpos' hz0)
    have h1 : M.map s (M.scale s i * z + D.point (p i)) =
        scaleFibre (Real.exp (-s)) ((E i).map z) := by
      rw [add_comm]
      exact hM.eq_inner i z hzC
    have hn : ‖(M.map s (M.scale s i * z + D.point (p i))).1‖ ≤ C :=
      hF.isBoundedMap.norm_le _ (hpos hz1)
    rw [h1] at hn
    have hv := hg.norm_le _ (hpos hz1)
    have h2 := hM.agree_inner i z ⟨hpos' hz0, ?_⟩ ((E i).map z) (hself _)
    · have h3 := hg.map_eq _ (hpos hz1)
      have h4 := starPiece_map_of_mul_le M.isNest h.injective hr.1 (by linarith) h.isSpread.1
        (fun i => (h.isSpread_lower i).1) hl hsmall hz0.le (i := i) (by nlinarith)
      rw [MarkedDisc.openPiece_map_of_le (h.isSpread_lower i).1 _ fun l => (hzp l).le] at h4
      rw [add_comm (M.scale s i * z : ℂ), h4] at h3
      refine ⟨hv, (nearby_congr h2 _).trans ?_⟩
      have h5 := nearby_scaleFibre (T := T s) hN hc hx ((hchart _ (hV.isFamily.scale_mem _ (h.mem s)
        _ hc) _ hx hn).1 _ (hv.trans (hε.trans (min_le_left _ _)))).1
      rw [h3, add_comm (D.point (p i) : ℂ)]
      change _ = scaleFibre (Real.exp s) (nearby N (T s).acs (M.map s _) _)
      rw [h1, h5, Real.exp_neg]
      exact (scaleFibre_scaleFibre_inv (Real.exp_pos _).ne' _).symm
    · refine lt_of_le_of_lt ?_ (Real.one_lt_exp_iff.2 hΛ)
      refine le_trans ?_ ((e1 i).le.trans (min_le_left _ _))
      exact mul_le_mul_of_nonneg_left (hzC.trans (le_add_of_nonneg_right zero_le_one))
        (Real.sqrt_nonneg _)
  · have hl' : (M.scale s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl i).1.ne'
    have h1 := hg.form_eq_zero (.inr ⟨i, j⟩)
    replace h1 := (Finsupp.sum_smul_index' (by simp)).symm.trans h1
    rw [Finsupp.sum_mapDomain_index_inj fun a b hab => by simpa [hl'] using hab] at h1
    have h2 : (M.scale s i ^ δ)⁻¹ * (((E i).form j).sum fun z ℓ =>
        ℓ (v (M.scale s i * z + D.point (p i)))) = 0 := (Finset.mul_sum _ _ _).trans h1
    exact (mul_eq_zero.1 h2).resolve_left (inv_pos.2 (Real.rpow_pos_of_pos (hl i).1 δ)).ne'

end Gluing

end KnotContact

end
