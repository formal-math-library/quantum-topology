/-
The first vector of a framing near a disc of its fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slab.SlabField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPath

/-!
# A framing near a disc of its fan

On both sides of a disc of a fan a framing can be turned so that its first vector points outwards
and towards the disc: it goes round the direction of the fan, first to the opposite direction.

## Main definitions

* `FurtherProofs.KuperbergFramed.viaPath`: the way from one vector round a second one to a third.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.exists_slab`: the homotopy of the framing.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT Canon.Chartwise
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

/-- The path from a vector over the opposite of a second one to a third one. -/
def viaPath (t : ℝ) (x v y : VecThree) : VecThree :=
  max 0 (1 - 2 * t) • x - (1 - |2 * t - 1|) • v + max 0 (2 * t - 1) • y

/-- The path does not meet the ray of the second vector, if this is none of the other two
directions. -/
theorem viaPath_ne {x v y : VecThree} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hvx : v ≠ x) (hy : y ≠ 0)
    (hvy : ∀ r : ℝ, 0 < r → v ≠ r • y) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    viaPath t x v y ≠ r • v := fun h => by
  have h1 : max 0 (1 - 2 * t) • x + max 0 (2 * t - 1) • y = (1 - |2 * t - 1| + r) • v := by
    rw [add_smul, ← h, viaPath]
    module
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  rcases le_total (2 * t) 1 with h2 | h2
  · rw [max_eq_left (by linarith : 2 * t - 1 ≤ 0), zero_smul, add_zero,
      max_eq_right (by linarith), abs_of_nonpos (by linarith)] at h1
    have h3 : 1 - 2 * t = 1 - -(2 * t - 1) + r := by
      have h4 := congrArg norm h1
      rw [norm_smul, norm_smul, hx, hv, mul_one, mul_one, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith [ht.1])] at h4
      exact h4
    rw [h3] at h1
    have h4 : 1 - -(2 * t - 1) + r ≠ 0 := fun h0 => by linarith [ht.1]
    exact hvx (smul_right_injective _ h4 h1.symm)
  · rw [max_eq_left (by linarith : 1 - 2 * t ≤ 0), zero_smul, zero_add,
      max_eq_right (by linarith), abs_of_nonneg (by linarith)] at h1
    have h5 : 0 ≤ 1 - (2 * t - 1) + r := by linarith [ht.2]
    rcases h5.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, smul_eq_zero] at h1
      exact hy (h1.resolve_left fun h6 => by linarith)
    · refine hvy ((1 - (2 * t - 1) + r)⁻¹ * (2 * t - 1)) (mul_pos (inv_pos.2 h0) ?_) ?_
      · refine (by linarith : 0 ≤ 2 * t - 1).lt_of_ne fun h6 => ?_
        rw [← h6] at h0 h1
        rw [zero_smul] at h1
        exact smul_ne_zero h0.ne' hv0 h1.symm
      · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-- The path starts at the first vector. -/
theorem viaPath_zero (x v y : VecThree) : viaPath 0 x v y = x := by simp [viaPath]

/-- It ends at the last one. -/
theorem viaPath_one (x v y : VecThree) : viaPath 1 x v y = y := by norm_num [viaPath]

/-- It is continuous in all its data. -/
theorem continuous_viaPath :
    Continuous fun x : ℝ × VecThree × VecThree × VecThree => viaPath x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold viaPath
  fun_prop

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **The first vector of a framing runs towards a disc of its fan** after a homotopy. -/
theorem eventually_exists_slab (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (he : IsMeridianChart (fun p => σ * h p) e)
    (hD : ∀ᶠ q in 𝓝ˢ (meridianDisc e),
      q ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < σ * h q ∧ q ∉ meridianDisc e)
    (hχD : Disjoint (χ '' startBall σ) (meridianDisc e)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ G, IsSideHomotopic o h σ γ χ F G ∧
      ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → ε / 2 ≤ |s| → |s| ≤ ε →
        ∃ c : ℝ, 0 < c ∧ G (e (w, s)) (EuclideanSpace.single 0 1) =
          c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (w, s) ((w, -SignType.sign s) : ℂ × ℝ) := by
  obtain ⟨τ, hτ, hτe, hτz, W, hWc, hW⟩ := exists_slabField hσ hF hp hh hreg hχ hΘ he hD hχD
  filter_upwards [Ioo_mem_nhdsGT (show 0 < τ / 4 by positivity)] with ε hε
  obtain ⟨r, hr, hr1⟩ := exists_discRetraction
  let x₁ : VecThree := EuclideanSpace.single 0 1
  -- the neighbourhood of the two sides of the disc, and the part of it in which the framing moves
  let S : Set (ℂ × ℝ) := ball 0 (1 + τ) ×ˢ {s | s ≠ 0 ∧ |s| < τ}
  let K : Set (ℂ × ℝ) := closedBall 0 (1 + τ / 2) ×ˢ {s | ε / 4 ≤ |s| ∧ |s| ≤ 2 * ε}
  let O : Set (ℂ × ℝ) := ball 0 (1 + τ / 2) ×ˢ {s | ε / 4 < |s| ∧ |s| < 2 * ε}
  let B : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {s | ε / 2 ≤ |s| ∧ |s| ≤ ε}
  have hSτ : S ⊆ slab τ := fun z hz => ⟨ball_subset_closedBall hz.1, abs_le.1 hz.2.2.le⟩
  have hKS : K ⊆ S := fun z hz => ⟨closedBall_subset_ball (by linarith) hz.1, fun h0 => by
    have h1 := hz.2.1
    rw [h0, abs_zero] at h1
    linarith [hε.1], by linarith [hz.2.2, hε.2]⟩
  have hOK : O ⊆ K := fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.1.le, hz.2.2.le⟩
  have hBO : B ⊆ O := fun z hz => ⟨closedBall_subset_ball (by linarith) hz.1,
    by linarith [hz.2.1, hε.1], by linarith [hz.2.2, hε.1]⟩
  have habs : ∀ a b : ℝ, IsCompact {s : ℝ | a ≤ |s| ∧ |s| ≤ b} := fun a b =>
    (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) fun s hs => abs_le.1 hs.2
  have hSe : S ⊆ e.source := hSτ.trans hτe
  have hSo : IsOpen (e '' S) := e.isOpen_image_of_subset_source (isOpen_ball.prod
    (isOpen_ne.inter (isOpen_lt continuous_abs continuous_const))) hSe
  have hKc : IsClosed (e '' K) := (((isCompact_closedBall _ _).prod
    (habs _ _)).image_of_continuousOn (e.continuousOn.mono (hKS.trans hSe))).isClosed
  have hOo : IsOpen (e '' O) := e.isOpen_image_of_subset_source (isOpen_ball.prod
    ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)))
    ((hOK.trans hKS).trans hSe)
  have hBc : IsClosed (e '' B) := (((isCompact_closedBall _ _).prod
    (habs _ _)).image_of_continuousOn
      (e.continuousOn.mono (((hBO.trans hOK).trans hKS).trans hSe))).isClosed
  obtain ⟨a, ha0, ha1, ha⟩ := exists_continuous_zero_one_of_isClosed hOo.isClosed_compl hBc
    (disjoint_left.2 fun p hp hpB => hp (image_mono hBO hpB))
  -- the points are read in the closed solid cylinder
  let ρ : M → ℂ × ℝ := fun p => (r (e.symm p).1, (e.symm p).2)
  have hρ : ContinuousOn ρ (e '' S) := by
    have h1 : ContinuousOn e.symm (e '' S) := e.continuousOn_symm.mono
      (image_subset_iff.2 fun z hz => e.map_source (hSe hz))
    exact (((continuous_subtype_val.comp hr).comp continuous_fst).comp_continuousOn h1).prodMk
      (continuous_snd.comp_continuousOn h1)
  have hρS : ∀ p ∈ e '' S, ρ p ∈ slab τ ∧ ‖(ρ p).1‖ ≤ 1 ∧ (ρ p).2 ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ρ (e z) = (↑(r z.1), z.2) := by simp only [ρ, e.left_inv (hSe hz)]
    have h2 : ‖(r z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (r z.1).2
    rw [h1]
    exact ⟨⟨mem_closedBall_zero_iff.2 (by linarith), (hSτ hz).2⟩, h2, hz.2.1⟩
  have hρe : ∀ z ∈ S, ‖z.1‖ ≤ 1 → ρ (e z) = z := fun z hz hz1 => by
    simp only [ρ, e.left_inv (hSe hz)]
    rw [hr1 ⟨z.1, mem_closedBall_zero_iff.2 hz1⟩]
  classical
  let u : unitInterval × M → VecThree := fun x => if x.2 ∈ e '' S then
    viaPath (x.1 * a x.2) x₁ (W (ρ x.2)) (towardsDisc F e (ρ x.2)) else x₁
  have hu1 : ∀ t, ∀ p ∈ e '' S, u (t, p) =
      viaPath (t * a p) x₁ (W (ρ p)) (towardsDisc F e (ρ p)) := fun t p hp => if_pos hp
  have hu0 : ∀ t, ∀ p ∉ e '' K, u (t, p) = x₁ := fun t p hp => by
    by_cases h1 : p ∈ e '' S
    · rw [hu1 t p h1, ha0 fun h2 => hp (image_mono hOK h2)]
      simp [viaPath_zero]
    · exact if_neg h1
  have huz : ∀ p, u (0, p) = x₁ := fun p => by
    by_cases h1 : p ∈ e '' S
    · rw [hu1 0 p h1]
      simp [viaPath_zero]
    · exact if_neg h1
  have hu : Continuous u := by
    refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_
    by_cases hp : p ∈ e '' S
    · have h1 : ContinuousAt ρ p := hρ.continuousAt (hSo.mem_nhds hp)
      have h2 : ContinuousAt (fun p => W (ρ p)) p := (hWc.comp hρ fun q hq => ⟨(hρS q hq).1,
        (hρS q hq).2⟩).continuousAt (hSo.mem_nhds hp)
      have h3 : ContinuousAt (fun p => towardsDisc F e (ρ p)) p :=
        (continuousAt_towardsDisc hF he (hτe (hρS p hp).1) (hρS p hp).2.2).comp h1
      have h4 : ContinuousAt (fun x : unitInterval × M => ((x.1 : ℝ) * a x.2, x₁, W (ρ x.2),
          towardsDisc F e (ρ x.2))) (t, p) :=
        ((continuous_subtype_val.comp continuous_fst).mul
          (a.continuous.comp continuous_snd)).continuousAt.prodMk (continuousAt_const.prodMk
            ((ContinuousAt.comp (g := fun p => W (ρ p)) (f := fun x : unitInterval × M => x.2)
              (x := (t, p)) h2 continuousAt_snd).prodMk
              (ContinuousAt.comp (g := fun p => towardsDisc F e (ρ p))
                (f := fun x : unitInterval × M => x.2) (x := (t, p)) h3 continuousAt_snd)))
      refine (continuous_viaPath.continuousAt.comp h4).congr ?_
      filter_upwards [continuousAt_snd.eventually (hSo.mem_nhds hp)] with x hx
      exact (hu1 x.1 x.2 hx).symm
    · refine (continuousAt_const (y := x₁)).congr ?_
      filter_upwards [continuousAt_snd.eventually (hKc.isOpen_compl.mem_nhds
        fun h1 => hp (image_mono hKS h1))] with x hx
      exact (hu0 x.1 x.2 hx).symm
  have hta : ∀ (t : unitInterval) p, (t : ℝ) * a p ∈ Icc (0 : ℝ) 1 := fun t p =>
    ⟨mul_nonneg t.2.1 (ha p).1, mul_le_one₀ t.2.2 (ha p).1 (ha p).2⟩
  have hne : ∀ t, ∀ p ∈ e '' S, ∀ b : ℝ, 0 ≤ b → u (t, p) ≠ b • W (ρ p) := fun t p hp b hb => by
    obtain ⟨h1, h2, h3⟩ := hρS p hp
    obtain ⟨h4, h5, h6, -⟩ := hW _ h1 h2 h3
    rw [hu1 t p hp]
    exact viaPath_ne (by simp) h4 h5 (towardsDisc_ne_zero he (hτe h1) h3) h6 (hta t p) hb
  have hu2 : ∀ x, u x ≠ 0 := fun x => by
    by_cases hp : x.2 ∈ e '' S
    · simpa using hne x.1 x.2 hp 0 le_rfl
    · rw [show u x = x₁ from if_neg hp]
      simp [x₁]
  obtain ⟨Q, hQ, hQ1, hQ0, hQu, hQc⟩ := exists_quaternion_path hu hu2
  have hQK : ∀ t, ∀ p ∉ e '' K, Q (t, p) = 1 := fun t p hp =>
    hQc p (fun t => by rw [hu0 t p hp, huz]) t
  have hside := isSideHomotopic_rotor hF hδ hp hσ hγ hQ hQ1 hKc hQK (fun p hp hpK => by
    obtain ⟨z, hz, rfl⟩ := hpK
    exact hτz z (hSτ (hKS hz)) (hKS hz).2.1 hp) fun t p hpK hp0 heq => by
      obtain ⟨b, hb, h1⟩ := hQu t p
      obtain ⟨z, hz, rfl⟩ := hpK
      have hzS := hKS hz
      have hz1 : ‖z.1‖ = 1 := (he.eq_zero_iff z (hSe hzS)).1 (by rw [hp0, mul_zero])
      rw [huz, heq, ← (hW z (hSτ hzS) hz1.le hzS.2.1).2.2.2 hp0] at h1
      refine hne t (e z) (mem_image_of_mem e hzS) b⁻¹ (inv_nonneg.2 hb.le) ?_
      rw [hρe z hzS hz1.le, h1, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have h0 : frameMul F (fun p => rotor (Q (0, p))) = F := funext fun p =>
    frameMul_eq_self (by rw [hQ0, rotor_one])
  rw [h0] at hside
  refine ⟨_, hside, fun w s hw hs1 hs2 => ?_⟩
  have hz : (w, s) ∈ B := ⟨mem_closedBall_zero_iff.2 hw, hs1, hs2⟩
  have hzS : (w, s) ∈ S := hKS (hOK (hBO hz))
  obtain ⟨b, hb, h1⟩ := hQu 1 (e (w, s))
  refine ⟨b, hb, ?_⟩
  have h2 : a (e (w, s)) = 1 := ha1 (mem_image_of_mem e hz)
  have h3 : u (1, e (w, s)) = towardsDisc F e (w, s) := by
    rw [hu1 1 _ (mem_image_of_mem e hzS), h2, hρe _ hzS hw, mul_one]
    exact viaPath_one _ _ _
  rw [huz, h3] at h1
  rw [frameMul_apply F _ (bijective_of_det_pos (by
    rw [det_rotor, hQ1, one_pow]
    exact one_pos)), h1, map_smul]
  exact congrArg _ ((F (e (w, s))).apply_symm_apply _)

/-- **The first vector runs towards a disc of a fan** on both sides of it, after a homotopy. -/
theorem HasLooseFan.exists_slab (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (m : Fin g) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) M, IsMeridianChart (fun p => σ * h p) e ∧
      e '' (sphere 0 1 ×ˢ {0}) = range (γ m) ∧
      (∀ j ≠ m, Disjoint (range (γ j)) (meridianDisc e)) ∧
      Disjoint (χ '' startBall σ) (meridianDisc e) ∧
      ∀ e' : OpenPartialHomeomorph (ℂ × ℝ) M, IsMeridianChart (fun p => σ * h p) e' →
        meridianDisc e' = meridianDisc e → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∃ G, IsSideHomotopic o h σ γ χ F G ∧ ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → ε / 2 ≤ |s| → |s| ≤ ε →
            ∃ c : ℝ, 0 < c ∧ G (e' (w, s)) (EuclideanSpace.single 0 1) =
              c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e' (w, s) ((w, -SignType.sign s) : ℂ × ℝ) := by
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  obtain ⟨δ, hδ, L, -, -, rfl, hp⟩ := id hFG
  obtain ⟨e, he, heγ, hdis, hχD, hΘe⟩ := exists_fanCharts hσ (hp 1).1 hh hreg hχ hoff hΘ
  have hγ : ∀ j, Continuous (γ j) := fun j => by
    obtain ⟨d, hd, -⟩ := hΘ.2.2.2.2.1
    have h1 : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
      mem_closedBall_zero_iff.2 u.norm_coe.le
    exact ((hd j).1.continuous.comp (continuous_subtype_val.subtype_mk h1)).congr fun u =>
      (hd j).2.2.2.1 ⟨u, h1 u⟩ u rfl
  refine ⟨e m, he m, heγ m, fun j hj => (hdis hj).mono_left ?_, hχD m, fun e' he' heq => ?_⟩
  · exact heγ j ▸ image_mono (prod_mono_left sphere_subset_closedBall)
  have hC : IsClosed (⋃ j : {j // j ≠ m}, meridianDisc (e j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_meridianDisc (he j)).isClosed
  have hD : ∀ᶠ q in 𝓝ˢ (meridianDisc e'),
      q ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < σ * h q ∧ q ∉ meridianDisc e' := by
    rw [heq]
    filter_upwards [hC.isOpen_compl.mem_nhdsSet.2 (subset_compl_iff_disjoint_right.2
      (disjoint_iUnion_right.2 fun j => hdis j.2.symm))] with q hq
    rw [hΘe]
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_le, mem_iUnion, not_exists]
    refine ⟨fun h1 => ⟨h1.1.2, h1.2 m⟩, fun h1 => ⟨⟨h1.1.le, h1.1⟩, fun j hj => ?_⟩⟩
    by_cases hjm : j = m
    · exact h1.2 (hjm ▸ hj)
    · exact hq (mem_iUnion.2 ⟨⟨j, hjm⟩, hj⟩)
  filter_upwards [eventually_exists_slab hσ (hp 1).1 hδ (hp 1).2 hγ hh hreg hχ.1.continuous hΘ he'
    hD (heq ▸ hχD m)] with ε hε
  obtain ⟨G, hG, hG1⟩ := hε
  exact ⟨G, hFG.trans hG, hG1⟩

end FurtherProofs.KuperbergFramed
