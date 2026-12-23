/-
Sheets made flat at the coordinates of the strands.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedFamilyUnion
import Canon.Lemmas.Manifold.SupportedMovePoints

/-!
# Straightening sheets

A filling with sheets is transversely isotopic to one whose sheets near the cocores are the flat
discs through the coordinates of the strands with the constant field of the second coordinate:
first the crossings are moved to these coordinates, then the graphs and fields are straightened.

## Main results

* `Lasagna.HandleChart.IsSheets.exists_flat`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ}

/-- Sheets only depend on the functions over the discs. -/
theorem IsSheets.congr {S : Surface (𝓡∂ 4) W} {z z' : Strand k → ℂ → ℂ}
    {ν ν' : Strand k → ℂ → ℂ × ℂ} (h : H.IsSheets ε S z ν)
    (hz : ∀ a, EqOn (z' a) (z a) (ball 0 ε)) (hν : ∀ a, EqOn (ν' a) (ν a) (ball 0 ε)) :
    H.IsSheets ε S z' ν' := by
  have hd : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, fderiv ℝ (z' a) w = fderiv ℝ (z a) w := fun a w hw =>
    ((hz a).eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).fderiv_eq
  refine ⟨h.pos, h.le_one, fun a => (h.contDiffOn a).congr (hz a),
    fun a => (h.contDiffOn_field a).congr (hν a), fun a w hw => by rw [hz a hw]; exact h.norm_lt a w hw,
    fun a b w hw hab e => h.injective a b w hw hab (by rwa [hz a hw, hz b hw] at e),
    fun a w hw => ?_, fun i w hw x hx => ?_, fun a w hw q hq => ?_, fun a w hw y hy => ?_⟩
  · rw [Manifold.graphNormalPart, hd a w hw, hν a hw]
    exact h.field_ne a w hw
  · rw [h.carrier_iff i w hw x hx]
    exact exists_congr fun a => by rw [hz a hw]
  · rw [hz a hw] at hq ⊢
    rw [hd a w hw]
    exact h.frames_iff a w hw q hq
  · rw [hz a hw] at hy ⊢
    rw [hν a hw]
    exact h.normal_iff a w hw y hy

variable {z : Strand k → ℂ → ℂ} {ν : Strand k → ℂ → ℂ × ℂ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **Moving the crossings.**  The sheets can be made to cross the cocores at the coordinates of
their strands. -/
theorem IsSheets.exists_centred (h : H.IsSheets ε F.surface z ν)
    (hB : ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image) :
    ∃ (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (z' : Strand k → ℂ → ℂ)
      (ν' : Strand k → ℂ → ℂ × ℂ), H.SupportedIsotopic F F' ∧
        H.IsSheets ε F'.surface z' ν' ∧ (∀ a, z' a 0 = a.point) ∧
        ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F'.ball j).image := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self h.pos
  have hmove : ∀ i, ∃ Φ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) Φ ∧
      ∀ a : {a : Strand k // a.1 = i}, Φ 1 (z a.1 0) = a.1.point := fun i =>
    Manifold.exists_isSupportedFamily_forall_apply_eq
      (by rw [Complex.finrank_real_complex]; norm_num) isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun a b e => Subtype.ext (h.injective a.1 b.1 0 h0 (a.2.trans b.2.symm) e))
      (fun a b e => Subtype.ext (Strand.point_injective (a.2.trans b.2.symm) e))
      (fun a => mem_ball_zero_iff.2 (h.norm_lt a.1 0 h0))
      fun a => mem_ball_zero_iff.2 a.1.norm_point_lt
  choose Φ hΦ hΦ₁ using hmove
  obtain ⟨β, hβ, -, hβ1, C, hC, hCV, hβ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : ℂ))) isOpen_ball (singleton_subset_iff.2 h0)
  obtain ⟨F', hF', hs, hB'⟩ := h.exists_moved hB
    (Θ := fun i t p => (p.1, Φ i (t * β p.1) p.2))
    (fun i => (hΦ i).fibre_snd hβ hC hCV hβ0)
    (Z := fun u a w => Φ a.1 (u * β w) (z a w)) fun u a w _ => rfl
  refine ⟨F', _, _, hF', hs, fun a => ?_, hB'⟩
  show Φ a.1 (1 * β 0) (z a 0) = a.point
  rw [one_mul, show β 0 = 1 from hβ1.self_of_nhdsSet 0 rfl]
  exact hΦ₁ a.1 ⟨a, rfl⟩

/-- **Straightening.**  A filling with sheets is transversely isotopic to one with the flat
sheets of the strands and their constant field, balls off the tubes. -/
theorem IsSheets.exists_flat (h : H.IsSheets ε F.surface z ν)
    (hB : ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image) :
    ∃ (ε' : ℝ) (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      H.SupportedIsotopic F F' ∧
        H.IsSheets ε' F'.surface (fun (a : Strand k) _ => a.point)
          (fun _ _ => ((0 : ℂ), Complex.I)) ∧
        ∀ j i, ∀ q ∈ handleTube ε', H i q ∉ (F'.ball j).image := by
  classical
  obtain ⟨F₁, z₁, ν₁, hF₁, hs, hz0, hB₁⟩ := h.exists_centred hB
  -- separated discs about the coordinates of the strands
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, (∀ a : Strand k, ball a.point δ ⊆ ball (0 : ℂ) 1) ∧
      ∀ a b : Strand k, a.1 = b.1 → a ≠ b → Disjoint (ball a.point δ) (ball b.point δ) := by
    have key : ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ a : Strand k, δ < 1 - ‖a.point‖) ∧
        ∀ a b : Strand k, a.1 = b.1 → a ≠ b → δ + δ < dist a.point b.point := by
      refine (eventually_all.2 fun a => eventually_lt_nhds (sub_pos.2 a.norm_point_lt)).and
        (eventually_all.2 fun a => eventually_all.2 fun b => ?_)
      by_cases hab : a.1 = b.1 ∧ a ≠ b
      · have h0 : (0 : ℝ) + 0 < dist a.point b.point := by
          rw [add_zero]
          exact dist_pos.2 fun e => hab.2 (Strand.point_injective hab.1 e)
        filter_upwards [(continuous_id.add continuous_id).continuousAt.eventually_lt
          continuousAt_const h0] with δ hδ _ _ using hδ
      · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ hab
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 key
    have hd : dist (ρ / 2) 0 < ρ := by
      rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ⟨ρ / 2, half_pos hρ, fun a => ball_subset_ball' (by
      rw [dist_zero_right]; linarith [(hρ' hd).1 a]),
      fun a b h1 h2 => ball_disjoint_ball ((hρ' hd).2 a b h1 h2).le⟩
  have hb0 : ∀ a, Manifold.graphNormalPart (z₁ a) 0 (ν₁ a 0) ≠ 0 := fun a =>
    hs.field_ne a 0 (mem_ball_self hs.pos)
  set b : Strand k → ℂ → ℂ := fun a w => Manifold.graphNormalPart (z₁ a) w (ν₁ a w) with hb
  have hbs : ∀ a, ContDiffOn ℝ ∞ (b a) (ball 0 ε) := fun a =>
    (hs.contDiffOn_field a).snd.sub
      (((hs.contDiffOn a).fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        (hs.contDiffOn_field a).fst)
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ w ∈ ball (0 : ℂ) ρ, w ∈ ball (0 : ℂ) ε ∧
      ∀ a, z₁ a w ∈ ball a.point δ ∧ b a 0 / b a w ∈ Complex.slitPlane := by
    have key : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) ε ∧
        ∀ a, z₁ a w ∈ ball a.point δ ∧ b a 0 / b a w ∈ Complex.slitPlane := by
      refine Eventually.and (ball_mem_nhds (0 : ℂ) hs.pos)
        (eventually_all.2 fun a => Eventually.and ?_ ?_)
      · refine ((hs.contDiffOn a).continuousOn.continuousAt (ball_mem_nhds _ hs.pos)
          ).preimage_mem_nhds ?_
        rw [hz0 a]
        exact ball_mem_nhds _ hδ
      · refine (continuousAt_const.div ((hbs a).continuousOn.continuousAt
          (ball_mem_nhds _ hs.pos)) (hb0 a)).preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds ?_)
        show b a 0 / b a 0 ∈ Complex.slitPlane
        rw [div_self (show b a 0 ≠ 0 from hb0 a)]
        exact Complex.one_mem_slitPlane
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 key
    exact ⟨ρ, hρ, fun w hw => hρ' hw⟩
  have hρε : ball (0 : ℂ) ρ ⊆ ball 0 ε := fun w hw => (hρ' w hw).1
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : ℂ))) isOpen_ball (singleton_subset_iff.2 (mem_ball_self hρ))
  -- the flat sheets and fields
  let z' : Strand k → ℂ → ℂ := fun a w => z₁ a w + χ w • (a.point - z₁ a w)
  let ℓ : Strand k → ℂ → ℂ := fun a w =>
    χ w • (Complex.log (b a 0 / b a w) + Complex.log (Complex.I / b a 0))
  let ν' : Strand k → ℂ → ℂ × ℂ := fun a w => ((1 - χ w) • (ν₁ a w).1,
    Complex.exp (ℓ a w) * b a w + fderiv ℝ (z' a) w ((1 - χ w) • (ν₁ a w).1))
  have hz's : ∀ a, ContDiffOn ℝ ∞ (z' a) (ball 0 ρ) := fun a =>
    ((hs.contDiffOn a).mono hρε).add (hχ.contDiffOn.smul
      (contDiffOn_const.sub ((hs.contDiffOn a).mono hρε)))
  have hℓs : ∀ a, ContDiffOn ℝ ∞ (ℓ a) (ball 0 ρ) := fun a w hw => by
    have hne : b a w ≠ 0 := hs.field_ne a w (hρε hw)
    have hq : ContDiffAt ℝ ∞ (fun y => b a 0 / b a y) w := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul (((hbs a).contDiffAt (isOpen_ball.mem_nhds (hρε hw))).inv hne)
    have hlog : ContDiffAt ℝ ∞ Complex.log (b a 0 / b a w) :=
      ((Complex.contDiffAt_log ((hρ' w hw).2 a).2).restrict_scalars ℝ :)
    exact (hχ.contDiffAt.smul ((hlog.comp w hq).add contDiffAt_const)).contDiffWithinAt
  have hν's : ∀ a, ContDiffOn ℝ ∞ (ν' a) (ball 0 ρ) := fun a => by
    have h1 : ContDiffOn ℝ ∞ (fun w => (1 - χ w) • (ν₁ a w).1) (ball 0 ρ) :=
      (contDiff_const.sub hχ).contDiffOn.smul ((hs.contDiffOn_field a).fst.mono hρε)
    exact h1.prodMk (((Complex.contDiff_exp.comp_contDiffOn (hℓs a)).mul ((hbs a).mono hρε)).add
      (((hz's a).fderiv_of_isOpen isOpen_ball le_rfl).clm_apply h1))
  have hseg : ∀ a, ∀ w ∈ C, ∀ s ∈ Icc (0 : ℝ) 1,
      (w, z₁ a w + s • (z' a w - z₁ a w)) ∈ ball (0 : ℂ) ρ ×ˢ ball a.point δ := fun a w hw s hs' => by
    refine ⟨hCV hw, ?_⟩
    have e : z₁ a w + s • (z' a w - z₁ a w) = z₁ a w + (s * χ w) • (a.point - z₁ a w) := by
      simp only [z', add_sub_cancel_left, smul_smul]
    rw [e]
    exact (convex_ball a.point δ).add_smul_sub_mem ((hρ' w (hCV hw)).2 a).1 (mem_ball_self hδ)
      ⟨mul_nonneg hs'.1 (hχI w).1, mul_le_one₀ hs'.2 (hχI w).1 (hχI w).2⟩
  have hshear : ∀ a : Strand k, ∃ (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) (τ : ℝ → ℝ),
      Manifold.IsSupportedFamily (ball (0 : ℂ) ρ ×ˢ ball a.point δ) Θ ∧ τ 1 = 1 ∧
      ∀ w ∈ ball (0 : ℂ) ρ, (∀ t, Θ t (w, z₁ a w) = (w, z₁ a w + τ t • (z' a w - z₁ a w))) ∧
        fderiv ℝ (Θ 1) (w, z₁ a w) (ν₁ a w) = ν' a w := fun a => by
    obtain ⟨Θ, τ, C', -, -, hΘ, -, -, hτ, hΘ'⟩ := Manifold.exists_supportedFamily_graphShear_path
      isOpen_ball ((hs.contDiffOn a).mono hρε) (hz's a) ((hs.contDiffOn_field a).mono hρε)
      (hν's a) (hℓs a) (fun w hw => hs.field_ne a w (hρε hw))
      (fun w _ => by simp [Manifold.graphNormalPart, ν', hb]) hC hCV
      (fun w hw => by
        have he : z' a =ᶠ[𝓝 w] z₁ a := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hw.2] with y hy
          simp [z', hχ0 y hy]
        refine ⟨he.eq_of_nhds, ?_, by simp [ℓ, hχ0 w hw.2]⟩
        simp [ν', ℓ, hb, hχ0 w hw.2, he.fderiv_eq, Manifold.graphNormalPart])
      (isOpen_ball.prod isOpen_ball) (hseg a)
    exact ⟨Θ, τ, hΘ.mono inter_subset_left, hτ, hΘ'⟩
  choose Θ τ hΘ hτ hΘ' using hshear
  have hcomb : ∀ i, ∃ Ξ : ℝ → ℂ × ℂ → ℂ × ℂ,
      Manifold.IsSupportedFamily (⋃ a : {a : Strand k // a.1 = i},
        ball (0 : ℂ) ρ ×ˢ ball a.1.point δ) Ξ ∧
      ∀ (a : {a : Strand k // a.1 = i}) t,
        EqOn (Ξ t) (Θ a.1 t) (ball (0 : ℂ) ρ ×ˢ ball a.1.point δ) := fun i =>
    Manifold.exists_supportedFamily_iUnion (fun a b hab => disjoint_left.2 fun q hqa hqb =>
      disjoint_left.1 (hδ2 a.1 b.1 (a.2.trans b.2.symm) fun e => hab (Subtype.ext e)) hqa.2 hqb.2)
      fun a => hΘ a.1
  choose Ξ hΞ hΞ' using hcomb
  have hsub : ∀ i, (⋃ a : {a : Strand k // a.1 = i}, ball (0 : ℂ) ρ ×ˢ ball a.1.point δ) ⊆
      handleTube ε := fun i => iUnion_subset fun a => prod_mono hρε (hδ1 a.1)
  obtain ⟨F', hF', hs', hB'⟩ := hs.exists_moved hB₁ (fun i => (hΞ i).mono (hsub i))
    (Z := fun u a w => z₁ a w + τ a u • (z' a w - z₁ a w)) fun u a w hw => by
    by_cases hwρ : w ∈ ball (0 : ℂ) ρ
    · rw [hΞ' a.1 ⟨a, rfl⟩ u ⟨hwρ, ((hρ' w hwρ).2 a).1⟩, (hΘ' a w hwρ).1 u]
    · have hwC : w ∉ C := fun hc => hwρ (hCV hc)
      rw [(hΞ a.1).eq_of_notMem u fun hm => hwρ (by
        obtain ⟨c, hc⟩ := mem_iUnion.1 hm
        exact hc.1)]
      simp [z', hχ0 w hwC]
  obtain ⟨ε', hε', hone⟩ : ∃ ε' > 0, ∀ w ∈ ball (0 : ℂ) ε', w ∈ ball (0 : ℂ) ρ ∧
      χ =ᶠ[𝓝 w] fun _ => 1 := by
    have key : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) ρ ∧ χ =ᶠ[𝓝 w] fun _ => 1 :=
      Eventually.and (ball_mem_nhds (0 : ℂ) hρ)
        (eventually_eventually_nhds.2 (eventually_nhdsSet_iff_forall.1 hχ1 0 rfl))
    obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 key
    exact ⟨e, he, fun w hw => he' hw⟩
  refine ⟨min ε' ε, F', hF₁.trans hF', ?_, fun j i q hq =>
    hB' j i q ⟨ball_subset_ball (min_le_right _ _) hq.1, hq.2⟩⟩
  refine (hs'.mono (lt_min hε' hs.pos) (min_le_right _ _)).congr (fun a w hw => ?_) fun a w hw => ?_
  · have hw' := hone w (ball_subset_ball (min_le_left _ _) hw)
    show a.point = z₁ a w + τ a 1 • (z' a w - z₁ a w)
    simp [hτ a, z', hw'.2.eq_of_nhds]
  · obtain ⟨hwρ, hw1⟩ := hone w (ball_subset_ball (min_le_left _ _) hw)
    show _ = fderiv ℝ (Ξ a.1 1) (w, z₁ a w) (ν₁ a w)
    have he : Ξ a.1 1 =ᶠ[𝓝 (w, z₁ a w)] Θ a 1 :=
      (hΞ' a.1 ⟨a, rfl⟩ 1).eventuallyEq_of_mem
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hwρ, ((hρ' w hwρ).2 a).1⟩)
    have hzc : z' a =ᶠ[𝓝 w] fun _ => a.point := by
      filter_upwards [hw1] with y hy
      simp [z', hy]
    have hne : b a w ≠ 0 := hs.field_ne a w (hρε hwρ)
    rw [he.fderiv_eq, (hΘ' a w hwρ).2]
    simp only [ν', ℓ, hw1.eq_of_nhds, hzc.fderiv_eq, sub_self, zero_smul, map_zero, add_zero,
      one_smul, Complex.exp_add]
    rw [Complex.exp_log (div_ne_zero (hb0 a) hne),
      Complex.exp_log (div_ne_zero Complex.I_ne_zero (hb0 a))]
    have h1 : b a 0 ≠ 0 := hb0 a
    refine Prod.ext rfl ?_
    show Complex.I = b a 0 / b a w * (Complex.I / b a 0) * b a w
    field_simp

end HandleChart

end Lasagna

end
