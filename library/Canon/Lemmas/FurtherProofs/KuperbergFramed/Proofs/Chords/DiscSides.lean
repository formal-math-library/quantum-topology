/-
The directions of a fan on the two sides of a disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanLines
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The directions of a fan on the sides of a disc

A fan arrives at each side of an inner point of a disc at one point of the boundary plane only.  So
its direction has a limit there from each side, and the first vector of the frame does not point
against the fan.

## Main results

* `exists_fan_le_nhds`: a fan arrives at a side at one point.
* `exists_tendsto_fan_disc`: the limits of the direction.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity planeVelocity)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M}
  {χ Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A fan arrives at a side of a disc at one point** of the boundary plane, if the preimages of a
point of the disc in the plane are isolated and the side has small connected pieces there. -/
theorem exists_fan_le_nhds {B S : Set M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hσ : σ ≠ 0) {c : VecThree}
    (hχ : ContinuousAt χ c) (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {p : M}
    (hp : p ∉ Θ '' {v | 0 < σ * v 2}) (hpc : p ≠ χ c)
    (hiso : ∀ x : VecThree, x 2 = 0 → Θ x = p → ∀ᶠ v in 𝓝 x, v 2 = 0 → Θ v = p → v = x)
    {A : Set M} (hA : (𝓝[A] p).NeBot) (hconn : ∀ O ∈ 𝓝 p, ∃ T ∈ 𝓝[A] p,
      T ⊆ O ∩ Θ '' {v | 0 < σ * v 2} ∧ IsPreconnected T) :
    ∃ x : VecThree, x 2 = 0 ∧ Θ x = p ∧
      comap Θ (𝓝[A] p) ⊓ 𝓟 {v | 0 < σ * v 2} ≤ 𝓝[{v | 0 < σ * v 2}] x := by
  obtain ⟨w, -, hws, hwt, hw⟩ := exists_fanChart hΘ
  obtain ⟨T, hT, hTU, -⟩ := hconn univ univ_mem
  have hL := comap_inf_principal_neBot_of_image_mem hA
    (mem_of_superset hT (hTU.trans inter_subset_right))
  let u := Ultrafilter.of (comap Θ (𝓝[A] p) ⊓ 𝓟 {v | 0 < σ * v 2})
  have hu : (u : Filter VecThree) ≤ comap Θ (𝓝[A] p) ⊓ 𝓟 {v | 0 < σ * v 2} := Ultrafilter.of_le _
  obtain ⟨x, hx, hxp, hux⟩ := exists_le_nhdsWithin_of_fan hσ hχ hΘ hp hpc
    (hu.trans (inf_le_inf_right _ (comap_mono nhdsWithin_le_nhds)))
  refine ⟨x, hx, hxp, le_inf ?_ inf_le_right⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hiso x hx hxp)
  refine Metric.nhds_basis_ball.ge_iff.2 fun r' hr' => ?_
  obtain ⟨r, hr, hrr⟩ := exists_between (lt_min hr₀ hr')
  have hr1 : r < r₀ := hrr.trans_le (min_le_left _ _)
  -- the image of the half sphere stays away from the point
  have hK : IsClosed (Θ '' (sphere x r ∩ {v | 0 ≤ σ * v 2})) :=
    (((isCompact_sphere x r).inter_right (isClosed_le continuous_const (continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).image_of_continuousOn
        (hΘ.1.mono inter_subset_right)).isClosed
  have hpK : p ∉ Θ '' (sphere x r ∩ {v | 0 ≤ σ * v 2}) := by
    rintro ⟨v, ⟨hvr, hv⟩, hvp⟩
    rcases (show 0 ≤ σ * v 2 from hv).eq_or_lt with h0 | h0
    · have h1 := hball v (mem_ball.2 ((mem_sphere.1 hvr).trans_lt hr1))
        ((mul_eq_zero.1 h0.symm).resolve_left hσ) hvp
      exact hr.ne (by rw [← mem_sphere.1 hvr, h1, dist_self])
    · exact hp ⟨v, h0, hvp⟩
  obtain ⟨T, hT, hTU, hTc⟩ := hconn _ (hK.isOpen_compl.mem_nhds hpK)
  have himage (V : Set VecThree) (hV : IsOpen V) (hVH : V ⊆ {v | 0 < σ * v 2}) :
      IsOpen (Θ '' V) := by
    have h1 := w.symm.isOpen_image_of_subset_source hV (hVH.trans hwt.superset)
    rwa [image_congr fun v _ => hw v] at h1
  have hH := isOpen_half σ
  have hdisj : Disjoint (Θ '' (ball x r ∩ {v | 0 < σ * v 2}))
      (Θ '' ((closedBall x r)ᶜ ∩ {v | 0 < σ * v 2})) := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
    exact hv'.1 (hΘ.2.2.1 hv'.2 hv.2 h ▸ ball_subset_closedBall hv.1)
  have hTV : T ⊆ Θ '' (ball x r ∩ {v | 0 < σ * v 2}) := by
    refine hTc.subset_left_of_subset_union (himage _ (isOpen_ball.inter hH) inter_subset_right)
      (himage _ (isClosed_closedBall.isOpen_compl.inter hH) inter_subset_right) hdisj
      (fun q hq => ?_) ?_
    · obtain ⟨hqK, v, hv, rfl⟩ := hTU hq
      rcases lt_trichotomy (dist v x) r with h | h | h
      · exact .inl ⟨v, ⟨mem_ball.2 h, hv⟩, rfl⟩
      · exact (hqK ⟨v, ⟨mem_sphere.2 h, (show 0 < σ * v 2 from hv).le⟩, rfl⟩).elim
      · exact .inr ⟨v, ⟨fun h' => (mem_closedBall.1 h').not_gt h, hv⟩, rfl⟩
    · obtain ⟨v, hv, hvT⟩ := u.neBot.nonempty_of_mem (inter_mem
        (hux (inter_mem_nhdsWithin _ (ball_mem_nhds x hr)))
        (hu (mem_inf_of_left (preimage_mem_comap hT))))
      exact ⟨Θ v, hvT, v, ⟨hv.2, hv.1⟩, rfl⟩
  filter_upwards [mem_inf_of_left (preimage_mem_comap hT), mem_inf_of_right (mem_principal_self _)]
    with v hv hvH
  obtain ⟨v', hv', h⟩ := hTV hv
  rw [← hΘ.2.2.1 hv'.2 hvH h]
  exact ball_subset_ball (hrr.le.trans (min_le_right _ _)) hv'.1

variable {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {E G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A fan has a direction on each side of an inner point of a disc**, and the first vector does
not point against it. -/
theorem exists_tendsto_fan_disc (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E) (hG : IsFraming o G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    {W : M → VecThree}
    (hW : ∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ W (Θ v) = (c * σ) • fanVelocity E Θ v)
    (j : Fin g) {z : ℂ} (hz : ‖z‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ v, Tendsto (fun q => ‖W q‖⁻¹ • W q)
        (𝓝[{q | q ∈ Θ '' {v | 0 < σ * v 2} ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0))) (𝓝 v) ∧
      ∀ c : ℝ, 0 ≤ c →
        (E (e j (z, 0))).symm (G (e j (z, 0)) (EuclideanSpace.single 0 1)) ≠ c • v := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hc, -, -, hbij, ⟨d, hdisc, -, -, -⟩, -, -, harr, -⟩ := id hΘ
  have hz0 : (z, (0 : ℝ)) ∈ (e j).source :=
    (he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hp0 : 0 < σ * h (e j (z, 0)) := ((he j).pos_iff _ hz0).2 hz
  have hpD : e j (z, 0) ∈ meridianDisc (e j) :=
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hpU : e j (z, 0) ∉ Θ '' {v | 0 < σ * v 2} := fun hp =>
    (hUe.subset hp).2 (mem_iUnion_of_mem j hpD)
  have hpc : e j (z, 0) ≠ χ !₂[0, σ / 2, 0] := fun hp => by
    have h1 : h (χ !₂[0, σ / 2, 0]) = 0 := apply_eq_zero_of_mem hχ (by simp)
    rw [hp, h1, mul_zero] at hp0
    exact lt_irrefl _ hp0
  have hpγ : ∀ i, e j (z, 0) ≠ γ i 1 := fun i hp => by
    obtain ⟨-, -, hS, hb, -⟩ := hdisc i
    let u : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    have h1 : σ * h (d i u) ≤ 0 := (hS u).2 (by simp [u])
    rw [hb u 1 (by simp [u]), ← hp] at h1
    exact h1.not_gt hp0
  -- the points of the plane over the point are isolated
  have hiso : ∀ x : VecThree, x 2 = 0 → Θ x = e j (z, 0) →
      ∀ᶠ v in 𝓝 x, v 2 = 0 → Θ v = e j (z, 0) → v = x := fun x hx hxp => by
    obtain ⟨ν, -, -, -, hS⟩ := harr x hx (hxp ▸ hpγ)
    obtain ⟨hP, hinj⟩ := hS (by rw [hxp]; exact hp0.not_ge)
    have h1 := eventually_ne_of_injective_mfderiv (hP.mdifferentiableAt (by simp))
      ((injective_iff_map_eq_zero _).2 fun w hw => hinj w 0
        (((congrArg (G (Θ x)).symm hw).trans (map_zero _)).trans (zero_smul ℝ ν).symm))
    have h2 : ContinuousAt (fun v : VecThree => (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2))) x := by
      fun_prop
    filter_upwards [h2.eventually (eventually_nhdsWithin_iff.1 h1)] with v hv hv0 hvp
    have h3 (v : VecThree) (hv : v 2 = 0) : (!₂[v 0, v 1, 0] : VecThree) = v := by
      ext i
      fin_cases i <;> simp [hv]
    by_contra hne
    refine hv (fun h4 => hne ?_) ?_
    · have h5 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => (!₂[y 0, y 1, 0] : VecThree)) h4
      exact (h3 v hv0).symm.trans (h5.trans (h3 x hx))
    · exact (congrArg Θ (h3 v hv0)).trans (hvp.trans (hxp.symm.trans (congrArg Θ (h3 x hx).symm)))
  let A : Set M := {q | q ∈ Θ '' {v | 0 < σ * v 2} ∧ 0 < ε * ((e j).symm q).2}
  have hε1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hconn : ∀ O ∈ 𝓝 (e j (z, 0)), ∃ T ∈ 𝓝[A] (e j (z, 0)),
      T ⊆ O ∩ Θ '' {v | 0 < σ * v 2} ∧ IsPreconnected T ∧ (T ∩ A).Nonempty := fun O hO => by
    have h1 : ∀ᶠ q in 𝓝 (e j (z, 0)), 0 < σ * h q ∧ ∀ i, i ≠ j → q ∉ meridianDisc (e i) := by
      refine ((continuous_const.mul hh.continuous).continuousAt.eventually (lt_mem_nhds hp0)).and
        (eventually_all.2 fun i => ?_)
      by_cases hij : i = j
      · exact .of_forall fun q h => (h hij).elim
      · have hcl : IsClosed (meridianDisc (e i)) :=
          (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
            ((e i).continuousOn.mono (he i).disc_subset)).isClosed
        filter_upwards [hcl.isOpen_compl.mem_nhds (disjoint_right.1 (hd hij) hpD)] with q hq _
        exact hq
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ((e j).open_source.mem_nhds hz0)
      (((e j).continuousAt hz0).eventually (h1.and hO)))
    have hdisc : ∀ y ∈ ball (z, (0 : ℝ)) δ, 0 < ε * y.2 → e j y ∈ Θ '' {v | 0 < σ * v 2} := by
      intro y hy hy2
      obtain ⟨hys, ⟨hy0, hyi⟩, -⟩ := hball hy
      refine hUe.superset ⟨⟨hy0.le, hy0.not_ge⟩, fun hD => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      by_cases hij : i = j
      · subst hij
        obtain ⟨y', hy', h⟩ := hi
        have h3 := (e i).injOn ((he i).disc_subset hy') hys h
        rw [← h3, show y'.2 = 0 from hy'.2, mul_zero] at hy2
        exact lt_irrefl _ hy2
      · exact hyi i hij hi
    have hsub : ball (z, (0 : ℝ)) δ ∩ {y | 0 < ε * y.2} ⊆ (e j).source := fun y hy =>
      (hball hy.1).1
    refine ⟨e j '' (ball (z, (0 : ℝ)) δ ∩ {y | 0 < ε * y.2}), ?_, ?_, ?_, ?_⟩
    · refine mem_nhdsWithin.2 ⟨e j '' ball (z, (0 : ℝ)) δ, (e j).isOpen_image_of_subset_source
        isOpen_ball fun y hy => (hball hy).1, mem_image_of_mem _ (mem_ball_self hδ), ?_⟩
      rintro _ ⟨⟨y, hy, rfl⟩, -, hy2⟩
      rw [(e j).left_inv (hball hy).1] at hy2
      exact ⟨y, ⟨hy, hy2⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hball hy.1).2.2, hdisc y hy.1 hy.2⟩
    · refine IsPreconnected.image (Convex.isPreconnected ?_) _ ((e j).continuousOn.mono hsub)
      refine (convex_ball _ _).inter (convex_halfSpace_gt ?_ 0)
      exact ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
    · have h3 : (z, ε * (δ / 2)) ∈ ball (z, (0 : ℝ)) δ ∩ {y | 0 < ε * y.2} := by
        refine ⟨?_, ?_⟩
        · have h4 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
          rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_mul, h4, one_mul,
            abs_of_pos (half_pos hδ)]
          exact max_lt hδ (half_lt_self hδ)
        · show 0 < ε * (ε * (δ / 2))
          rw [← mul_assoc, hε1, one_mul]
          positivity
      refine ⟨_, mem_image_of_mem _ h3, hdisc _ h3.1 h3.2, ?_⟩
      rw [(e j).left_inv (hsub h3)]
      exact h3.2
  have hA : (𝓝[A] (e j (z, 0))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun O hO => by
      obtain ⟨T, -, hT, -, q, hq⟩ := hconn O hO
      exact ⟨q, (hT hq.1).1, hq.2⟩)
  obtain ⟨x, hx, hxp, hle⟩ := exists_fan_le_nhds hσ0 hχ.1.continuous.continuousAt hΘ hpU hpc hiso hA
    fun O hO => let ⟨T, h1, h2, h3, _⟩ := hconn O hO; ⟨T, h1, h2, h3⟩
  obtain ⟨ν, hν, hν0, -, -⟩ := harr x hx (hxp ▸ hpγ)
  have hx0 : 0 ≤ σ * x 2 := by rw [hx, mul_zero]
  have hν1 : ‖ν‖ = 1 := by
    have := neBot_nhdsWithin_half hσ0 hx0
    refine tendsto_nhds_unique hν.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (fanVelocity_ne_zero (hbij v hv).1))]
  let T : M × VecThree → VecThree := fun q => (E q.1).symm (G q.1 q.2)
  have hT : Continuous T := hE.continuous_symm.comp hG.1
  have hν' : T (e j (z, 0), σ • ν) ≠ 0 := by
    simp only [T, ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact smul_ne_zero hσ0 (norm_ne_zero_iff.1 (by rw [hν1]; exact one_ne_zero))
  refine ⟨NormedSpace.normalize (T (e j (z, 0), σ • ν)), fun s hs => ?_, fun c hc0 hc => ?_⟩
  · have h1 : Tendsto (fun v => T (Θ v, σ • ‖fanVelocity G Θ v‖⁻¹ • fanVelocity G Θ v))
        (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (T (e j (z, 0), σ • ν))) := by
      have h2 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (e j (z, 0))) := hxp ▸
        (hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
      exact (hT.tendsto _).comp (h2.prodMk_nhds (hν.const_smul σ))
    have h3 := ((h1.norm.inv₀ (norm_ne_zero_iff.2 hν')).smul h1).mono_left hle
    have h4 : ∀ᶠ v in comap Θ (𝓝[A] (e j (z, 0))) ⊓ 𝓟 {v | 0 < σ * v 2},
        ‖W (Θ v)‖⁻¹ • W (Θ v) ∈ s := by
      filter_upwards [h3 hs, mem_inf_of_right (mem_principal_self _)] with v hv hvH
      obtain ⟨c, hc, hWv⟩ := hW v hvH
      have h5 : T (Θ v, σ • ‖fanVelocity G Θ v‖⁻¹ • fanVelocity G Θ v) =
          ‖fanVelocity G Θ v‖⁻¹ • σ • fanVelocity E Θ v := by
        rw [smul_comm σ]
        simp only [T, map_smul]
        congr 2
        exact congrArg (E (Θ v)).symm ((G (Θ v)).apply_symm_apply _)
      have h6 := inv_pos.2 (norm_pos_iff.2 (fanVelocity_ne_zero (F := G) (hbij v hvH).1))
      change NormedSpace.normalize (W (Θ v)) ∈ s
      change NormedSpace.normalize (T (Θ v, _)) ∈ s at hv
      rwa [h5, NormedSpace.normalize_smul_of_pos h6, ← NormedSpace.normalize_smul_of_pos hc,
        smul_smul, ← hWv] at hv
    refine mem_map.2 ?_
    filter_upwards [eventually_comap.1 (eventually_inf_principal.1 h4), self_mem_nhdsWithin]
      with q hq hqA
    obtain ⟨v, hv, rfl⟩ := hqA.1
    exact hq v rfl hv
  · let a := c * ‖T (e j (z, 0), σ • ν)‖⁻¹
    have ha : 0 ≤ a := by positivity
    have h1 : (EuclideanSpace.single 0 1 : VecThree) = a • σ • ν := by
      refine (G (e j (z, 0))).injective ((E (e j (z, 0))).symm.injective (hc.trans ?_))
      rw [map_smul, map_smul]
      exact smul_smul _ _ _
    have h2 : a = 1 := by
      have h3 := congrArg norm h1
      have h4 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [PiLp.norm_single, norm_one, norm_smul, norm_smul, hν1, Real.norm_eq_abs, Real.norm_eq_abs,
        h4, abs_of_nonneg ha, mul_one, mul_one] at h3
      exact h3.symm
    have h3 := congrArg (fun v : VecThree => v 0) h1
    simp only [h2, one_smul, PiLp.single_apply, PiLp.smul_apply, if_true, smul_eq_mul] at h3
    exact hν0.ne h3.symm

end FurtherProofs.KuperbergFramed
