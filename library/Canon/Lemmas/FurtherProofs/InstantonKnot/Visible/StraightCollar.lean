/-
Collars in which a transverse curve is straight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Straightening
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Collars in which a transverse curve is straight

A closed curve that is transverse to a level of a collar crosses it in finitely many points.  The
collar is changed by diffeomorphisms of its levels until the curve consists of straight lines next
to that level.

## Main results

* `FurtherProofs.InstantonKnot.exists_straight_collar`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {w : Set N} {E : N → ℂ} {J : S × ℝ → N} {ρ α : ℝ}

/-- **The curve next to a crossing** with a level of a collar is a smooth curve of points of the
surface. -/
theorem exists_crossing_graph [Nonempty S] (hJ : IsCollar E J ρ) (hE : IsCircleMap E)
    (hρ : ρ < Real.pi) (hα : α ∈ Ioo (-ρ) ρ)
    (hw : IsTransverseCurve (𝓡 3) (fun y => exp (-α * I) * E y) w) {s : S} (hs : J (s, α) ∈ w) :
    ∃ V ∈ 𝓝 α, ∃ σ : ℝ → S, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ V ∧ σ α = s ∧
      ∀ᶠ p : ℝ × S in 𝓝 (α, s), J (p.2, p.1) ∈ w ↔ p.2 = σ p.1 := by
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => exp (-α * I) * E y :=
    (contDiff_const.mul contDiff_id).comp_contMDiff hE.contMDiff
  have hθi : ∀ y, (exp (-α * I) * E y).im = Real.sin (arg (E y) - α) := fun y => by
    have h1 := norm_mul_exp_arg_mul_I (E y)
    rw [hE.norm_eq_one, ofReal_one, one_mul] at h1
    conv_lhs => rw [← h1, ← Complex.exp_add]
    rw [← exp_ofReal_mul_I_im]
    congr 2
    push_cast
    ring
  have hJα : arg (E (J (s, α))) = α := hJ.arg_apply hρ.le s hα
  obtain ⟨V, γ, hV, hV0, hγ, hγ0, hγw, hγy⟩ := exists_crossing_curve hθ hw
    (show exp (-α * I) * E (J (s, α)) = 1 by
      rw [hJ.apply_eq s α hα, ← Complex.exp_add]
      simp) hs
  -- the point of the curve at the angle `t`
  let c : ℝ → N := fun t => γ (Real.sin (t - α))
  have hsin : ContDiff ℝ ∞ fun t => Real.sin (t - α) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  have hcα : c α = J (s, α) := by simp [c, hγ0]
  have hsV : ∀ᶠ t in 𝓝 α, Real.sin (t - α) ∈ V :=
    hsin.continuous.continuousAt.eventually_mem (hV.mem_nhds (by simpa using hV0))
  have hcs : ∀ t, Real.sin (t - α) ∈ V → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t := fun t ht =>
    (hγ.contMDiffAt (hV.mem_nhds ht)).comp t hsin.contMDiff.contMDiffAt
  have harg : ContinuousAt (fun y => arg (E y)) (J (s, α)) := by
    refine (continuousAt_arg (mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩)).comp
      hE.contMDiff.continuous.continuousAt
    · rw [hJα]
      exact (hα.2.trans hρ).ne
    · exact norm_ne_zero_iff.1 (by rw [hE.norm_eq_one]; exact one_ne_zero)
  have hac : Tendsto (fun t => arg (E (c t))) (𝓝 α) (𝓝 α) := by
    have h1 : ContinuousAt c α := (hcs α hsV.self_of_nhds).continuousAt
    have h2 := harg.tendsto.comp (hcα ▸ h1.tendsto)
    rwa [hJα] at h2
  have hπ : ∀ {f : ℝ → ℝ}, Tendsto f (𝓝 α) (𝓝 α) →
      ∀ᶠ t in 𝓝 α, f t - α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun {f} hf =>
    (hf.sub_const α).eventually_mem (Icc_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  have hcρ : ∀ᶠ t in 𝓝 α, |arg (E (c t))| < ρ :=
    hac.abs.eventually_lt tendsto_const_nhds (abs_lt.2 hα)
  refine ⟨_, hsV.and hcρ, fun t => r (c t), fun t ht => ((hr _ ht.2).2.comp t
    (hcs t ht.1)).contMDiffWithinAt, (congrArg r hcα).trans (hrJ s α hα), ?_⟩
  have hJt : Tendsto (fun p : ℝ × S => J (p.2, p.1)) (𝓝 (α, s)) (𝓝 (J (s, α))) :=
    (hJ.contMDiff.continuous.comp continuous_swap).tendsto (α, s)
  have h1 : ∀ᶠ t in 𝓝 α, t ∈ Ioo (-ρ) ρ := isOpen_Ioo.mem_nhds hα
  filter_upwards [hJt.eventually hγy, (continuous_fst.tendsto (α, s)).eventually
    (h1.and (hsV.and (hcρ.and ((hπ tendsto_id).and (hπ hac)))))] with ⟨t, y⟩ hy ht
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := hy.2 h
    rw [hθi, hJ.arg_apply hρ.le y ht1] at h2
    exact (hrJ y t ht1).symm.trans (congrArg r h2)
  · have h2 := (hγw _ ht2).2
    rw [hθi] at h2
    have h3 : arg (E (c t)) = t := sub_left_injective (Real.injOn_sin ht5 ht4 h2)
    have h4 := (hr _ ht3).1
    rw [h3] at h4
    show J (y, t) ∈ w
    rw [show y = r (c t) from h, h4]
    exact (hγw _ ht2).1

/-- **A transverse curve is straight in some collar.** -/
theorem exists_straight_collar [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [Nonempty S]
    (hJ : IsCollar E J ρ) (hE : IsCircleMap E) (hρ : ρ < Real.pi) (hα : α ∈ Ioo (-ρ) ρ)
    (hw : IsTransverseCurve (𝓡 3) (fun y => exp (-α * I) * E y) w) :
    ∃ (J' : S × ℝ → N) (F : Set S), IsCollar E J' ρ ∧ F.Finite ∧
      ∀ᶠ t in 𝓝 α, ∀ s, J' (s, t) ∈ w ↔ s ∈ F := by
  have hwc : IsClosed w := by
    obtain ⟨n, c, -, -, hweq, -⟩ := hw
    rw [hweq]
    exact isClosed_iUnion_of_finite fun k => (isCompact_range (c k).2.continuous).isClosed
  have hJc : Continuous fun p : ℝ × S => J (p.2, p.1) :=
    hJ.contMDiff.continuous.comp continuous_swap
  have hF : {s | J (s, α) ∈ w}.Finite := by
    refine (hwc.preimage (hJc.comp (continuous_const.prodMk continuous_id))).isCompact.finite
      (isDiscrete_iff_nhdsNE.2 fun s hs => inf_principal_eq_bot.2 ?_)
    obtain ⟨V, -, σ, -, hσα, hσ⟩ := exists_crossing_graph hJ hE hρ hα hw hs
    filter_upwards [nhdsWithin_le_nhds (((continuous_const.prodMk continuous_id).tendsto
      s).eventually hσ), self_mem_nhdsWithin] with s' h1 h2 h3
    exact h2 ((h1.1 h3).trans hσα)
  obtain ⟨Φ, Ψ, h1, h2, h3, h4, -, h6⟩ := exists_straightening (I := 𝓡 2) hF
    (W := {p | J (p.2, p.1) ∈ w}) (a := α) (fun s hs => exists_crossing_graph hJ hE hρ hα hw hs)
    fun s hs => hJc.continuousAt.eventually_mem
      (hwc.isOpen_compl.mem_nhds (show J (s, α) ∈ wᶜ from hs))
  have hsw : ∀ {F : ℝ × S → S}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F →
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun p : S × ℝ => (F (p.2, p.1), p.2) := fun hF =>
    (hF.comp (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd
  let D : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    ⟨⟨fun p => (Φ (p.2, p.1), p.2), fun p => (Ψ (p.2, p.1), p.2), fun p => Prod.ext (h3 _ _) rfl,
      fun p => Prod.ext (h4 _ _) rfl⟩, hsw h1, hsw h2⟩
  refine ⟨fun p => J (D p), _, ⟨hJ.pos, hJ.contMDiff.comp D.contMDiff, fun p hp p' hp' h => ?_,
    fun s t ht => ?_, fun s t ht => hJ.apply_eq _ t ht, fun x hx => ?_⟩, hF, h6⟩
  · exact D.injective (hJ.injOn (show D p ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, hp.2⟩)
      (show D p' ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, hp'.2⟩) h)
  · exact (D.isLocalDiffeomorph (s, t)).comp _ _ (hJ.isLocalDiffeomorphAt _ t ht)
  · obtain ⟨s, hs⟩ := hJ.exists_eq x hx
    exact ⟨Ψ (arg (E x), s), (congrArg (fun y => J (y, arg (E x))) (h4 _ s)).trans hs⟩

end FurtherProofs.InstantonKnot

end
