/-
Diffeomorphisms that move the levels of a collar.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Stretching a collar

The levels of a collar of a fibre can be moved by an increasing function of the line that is the
identity near the ends of the collar.  The resulting diffeomorphism of the three-manifold preserves
the orientation and is homotopic to the identity, so it keeps the classes of all maps to the circle.

## Main results

* `FurtherProofs.InstantonKnot.exists_slide`: the levels of a collar are moved.
* `FurtherProofs.InstantonKnot.exists_stretch_collar`: the diffeomorphism.
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ δ : ℝ}

/-- **The levels of a collar are moved** by the functions `k (u, ·)`, smoothly in the parameter
`u`. -/
theorem exists_slide [T2Space N] [CompactSpace S] [Nonempty S] (hJ : IsCollar E J ρ)
    (hE : IsCircleMap E) (hρ : ρ < Real.pi) {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hδ : δ < ρ)
    (h1 : ∀ u t, δ ≤ |t| → k (u, t) = t) :
    ∃ F : ℝ × N → N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F ∧
      (∀ u s, ∀ t ∈ Ioo (-ρ) ρ, F (u, J (s, t)) = J (s, k (u, t))) ∧
      ∀ x ∉ J '' univ ×ˢ Icc (-δ) δ, ∀ u, F (u, x) = x := by
  classical
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
  let F : ℝ × N → N := fun p =>
    if |arg (E p.2)| < ρ then J (r p.2, k (p.1, arg (E p.2))) else p.2
  have hfar : ∀ x ∉ J '' univ ×ˢ Icc (-δ) δ, ∀ u, F (u, x) = x := fun x hx u => by
    by_cases h : |arg (E x)| < ρ
    · have h2 : δ ≤ |arg (E x)| := not_lt.1 fun h2 =>
        hx ⟨(r x, arg (E x)), ⟨mem_univ _, abs_le.1 h2.le⟩, (hr x h).1⟩
      simp only [F, if_pos h, h1 u _ h2, (hr x h).1]
    · simp only [F, if_neg h]
  refine ⟨F, fun ⟨u, x⟩ => ?_, fun u s t ht => ?_, hfar⟩
  · by_cases h : |arg (E x)| < ρ
    · have hx0 : E x ∈ slitPlane := mem_slitPlane_iff_arg.2
        ⟨((le_abs_self _).trans_lt (h.trans hρ)).ne,
          norm_ne_zero_iff.1 (by rw [hE.norm_eq_one]; exact one_ne_zero)⟩
      have ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => arg (E y)) x :=
        (Manifold.contDiffAt_arg hx0).contMDiffAt.comp x (hE.contMDiff x)
      have ho : ∀ᶠ p : ℝ × N in 𝓝 (u, x), |arg (E p.2)| < ρ :=
        (continuous_snd.tendsto (u, x)).eventually
          (ha.continuousAt.abs.eventually (Iio_mem_nhds h))
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun p : ℝ × N => (p.1, arg (E p.2))) (u, x) :=
        contMDiffAt_fst.prodMk_space (ha.comp (u, x) contMDiffAt_snd)
      refine ((hJ.contMDiff _).comp (u, x) (((hr x h).2.comp (u, x) contMDiffAt_snd).prodMk
        (hk.contMDiff.contMDiffAt.comp (u, x) h2))).congr_of_eventuallyEq ?_
      filter_upwards [ho] with p hp
      exact if_pos hp
    · have hC : IsClosed (J '' univ ×ˢ Icc (-δ) δ) :=
        ((isCompact_univ.prod isCompact_Icc).image hJ.contMDiff.continuous).isClosed
      have hxC : x ∉ J '' univ ×ˢ Icc (-δ) δ := by
        rintro ⟨⟨s, t⟩, ⟨-, ht : t ∈ Icc (-δ) δ⟩, rfl⟩
        have h2 : |t| < ρ := (abs_le.2 ht).trans_lt hδ
        exact h (by rwa [hJ.arg_apply hρ.le s (abs_lt.1 h2)])
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hC.isOpen_compl.mem_nhds hxC)] with p hp
      exact hfar p.2 hp p.1
  · have h2 := hJ.arg_apply hρ.le s ht
    simp only [F, h2, if_pos (abs_lt.2 ht), hrJ s t ht]

/-- A map that is homotopic to the identity keeps the classes of maps to the circle. -/
theorem exists_eq_mul_exp_of_homotopy {F : ℝ × N → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F) (h0 : ∀ x, F (0, x) = x) {θ : N → ℂ}
    (hθ : IsCircleMap θ) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x, θ (F (1, x)) = θ x * exp (g x * I) := by
  have hc : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => F (u, x) := fun u =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hθc : ∀ u, IsCircleMap fun x => θ (F (u, x)) * conj (θ x) := fun u =>
    IsCircleMap.mul ⟨hθ.contMDiff.comp (hc u), fun x => hθ.norm_eq_one _⟩ hθ.star
  let H : C(unitInterval × N, Circle) :=
    ⟨fun p => ⟨θ (F (p.1, p.2)) * conj (θ p.2), mem_sphere_zero_iff_norm.2
      ((hθc p.1).norm_eq_one p.2)⟩, Continuous.subtype_mk ((hθ.contMDiff.continuous.comp
        (hF.continuous.comp (by fun_prop))).mul
          (continuous_conj.comp (hθ.contMDiff.continuous.comp continuous_snd))) _⟩
  have hmul : ∀ x, θ x * conj (θ x) = 1 := fun x => by
    rw [mul_conj, normSq_eq_norm_sq, hθ.norm_eq_one]
    simp
  obtain ⟨G, hG⟩ := Bruschlinsky.IsNull.of_homotopy H (u := 1)
    (v := H.comp ⟨fun x => (1, x), by fun_prop⟩) (fun x => Circle.ext (by
      show θ (F (0, x)) * conj (θ x) = 1
      rw [h0, hmul])) (fun x => rfl) Bruschlinsky.isNull_one
  have hG' : ∀ x, θ (F (1, x)) * conj (θ x) = exp (G x * I) := fun x =>
    congrArg (fun z : Circle => (z : ℂ)) (hG x)
  refine ⟨G, ?_, fun x => ?_⟩
  · have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => G x / (2 * Real.pi) := by
      refine Manifold.contMDiff_of_contMDiff_exp (𝓡 3) (G.continuous.div_const _) ?_
      refine (hθc 1).contMDiff.congr fun x => ?_
      rw [hG']
      congr 2
      push_cast
      field_simp
    refine ((contDiff_const (c := 2 * Real.pi)).mul contDiff_id).comp_contMDiff h1 |>.congr
      fun x => ?_
    simp only [comp_apply, id]
    field_simp
  · rw [← hG', mul_left_comm, hmul, mul_one]

/-- **A collar is stretched.**  The levels of a collar are moved by an increasing function that is
the identity near its ends.  The diffeomorphism is homotopic to the identity and keeps the classes
of all maps to the circle. -/
theorem exists_stretch_collar [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace S] [ConnectedSpace S]
    (hJ : IsCollar E J ρ) (hE : IsCircleMap E) (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N)
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl' : ∀ t, 0 < deriv l t) (hδ : δ < ρ)
    (h1 : ∀ t, δ ≤ |t| → l t = t) :
    ∃ f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o f ∧ (∀ s, ∀ t ∈ Ioo (-ρ) ρ, f (J (s, t)) = J (s, l t)) ∧
      (∀ x, δ ≤ |arg (E x)| → f x = x) ∧ (f.toHomeomorph : C(N, N)).Homotopic (.id N) ∧
      ∀ θ, IsCircleMap θ →
        ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x, θ (f x) = θ x * exp (g x * I) := by
  have hρ0 := hJ.pos
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  have hlρ : l ρ = ρ := h1 ρ (hδ.le.trans (le_abs_self ρ))
  have hlρ' : l (-ρ) = -ρ := h1 (-ρ) (by rw [abs_neg]; exact hδ.le.trans (le_abs_self ρ))
  have hsurj : Surjective l := fun t => by
    by_cases ht : δ ≤ |t|
    · exact ⟨t, h1 t ht⟩
    · have ht' := abs_lt.1 ((not_le.1 ht).trans hδ)
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (neg_lt_self hρ0).le hl.continuous.continuousOn
        (show t ∈ Icc (l (-ρ)) (l ρ) by rw [hlρ, hlρ']; exact ⟨ht'.1.le, ht'.2.le⟩)
      exact ⟨x, hx⟩
  let e := MonotoneInterpolation.homeomorph l hl' hsurj
  have he : ∀ t, e.symm (l t) = t := e.symm_apply_apply
  have he' : ∀ t, l (e.symm t) = t := e.apply_symm_apply
  have hIoo : ∀ {t}, t ∈ Ioo (-ρ) ρ → l t ∈ Ioo (-ρ) ρ := fun {t} ht =>
    ⟨hlρ'.ge.trans_lt (hmono ht.1), (hmono ht.2).trans_eq hlρ⟩
  have hIoo' : ∀ {t}, t ∈ Ioo (-ρ) ρ → e.symm t ∈ Ioo (-ρ) ρ := fun {t} ht =>
    ⟨hmono.lt_iff_lt.1 (by rw [he', hlρ']; exact ht.1),
      hmono.lt_iff_lt.1 (by rw [he', hlρ]; exact ht.2)⟩
  obtain ⟨F, hF, hFJ, hFo⟩ := exists_slide hJ hE hρ
    (k := fun p => p.2 + p.1 * (l p.2 - p.2)) (contDiff_snd.add (contDiff_fst.mul
      ((hl.comp contDiff_snd).sub contDiff_snd))) hδ (fun u t ht => by simp [h1 t ht])
  obtain ⟨F', hF', hFJ', hFo'⟩ := exists_slide hJ hE hρ (k := fun p => e.symm p.2)
    ((MonotoneInterpolation.contDiff_homeomorph_symm hl hl' hsurj).comp contDiff_snd) hδ
    (fun u t ht => e.symm_apply_eq.2 (h1 t ht).symm)
  have hc : ∀ {F : ℝ × N → N}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F →
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => F (1, x) := fun hF =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hFJ1 : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, F (1, J (s, t)) = J (s, l t) := fun s t ht => by
    rw [hFJ 1 s t ht]
    simp
  have hout : ∀ x, ¬ |arg (E x)| < ρ → x ∉ J '' univ ×ˢ Icc (-δ) δ := by
    rintro _ hx ⟨⟨s, t⟩, ⟨-, ht : t ∈ Icc (-δ) δ⟩, rfl⟩
    have h2 : |t| < ρ := (abs_le.2 ht).trans_lt hδ
    exact hx (by rwa [hJ.arg_apply hρ.le s (abs_lt.1 h2)])
  have hleft : ∀ x, F' (1, F (1, x)) = x := fun x => by
    by_cases h : |arg (E x)| < ρ
    · obtain ⟨s, hs⟩ := hJ.exists_eq x h
      conv_lhs => rw [← hs, hFJ1 s _ (abs_lt.1 h), hFJ' 1 s _ (hIoo (abs_lt.1 h)), he]
      exact hs
    · rw [hFo x (hout x h), hFo' x (hout x h)]
  have hright : ∀ x, F (1, F' (1, x)) = x := fun x => by
    by_cases h : |arg (E x)| < ρ
    · obtain ⟨s, hs⟩ := hJ.exists_eq x h
      conv_lhs => rw [← hs, hFJ' 1 s _ (abs_lt.1 h), hFJ1 s _ (hIoo' (abs_lt.1 h)), he']
      exact hs
    · rw [hFo' x (hout x h), hFo x (hout x h)]
  let f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    ⟨⟨fun x => F (1, x), fun x => F' (1, x), hleft, hright⟩, hc hF, hc hF'⟩
  have hF0 (x) : F (0, x) = x := by
    by_cases h : |arg (E x)| < ρ
    · obtain ⟨s, hs⟩ := hJ.exists_eq x h
      rw [← hs, hFJ 0 s _ (abs_lt.1 h)]
      simp
    · exact hFo x (hout x h) 0
  refine ⟨f, fun x => ?_, hFJ1, fun x hx => ?_, .symm ⟨⟨fun p => F (p.1, p.2), ?_⟩, hF0,
    fun _ => rfl⟩, fun θ hθ => exists_eq_mul_exp_of_homotopy hF hF0 hθ⟩
  · have hC : IsClosed (J '' univ ×ˢ Icc (-δ) δ) :=
      ((isCompact_univ.prod isCompact_Icc).image hJ.contMDiff.continuous).isClosed
    have hid : ∀ x ∉ J '' univ ×ˢ Icc (-δ) δ, o.PreservesAt o f x := fun x hx =>
      (o.preservesAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
        exact (hFo y hy 1).symm)
    by_cases h : |arg (E x)| < ρ
    · obtain ⟨s, hs⟩ := hJ.exists_eq x h
      have hm : max δ 0 < ρ := max_lt hδ hρ0
      obtain ⟨t, ht, ht'⟩ := exists_between hm
      have ht0 : t ∈ Ioo (-ρ) ρ := ⟨by linarith [le_max_right δ 0], ht'⟩
      have hU : IsPreconnected (J '' univ ×ˢ Ioo (-ρ) ρ) :=
        (isPreconnected_univ.prod isPreconnected_Ioo).image J hJ.contMDiff.continuous.continuousOn
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) hU (fun y _ => f.isLocalDiffeomorph y) (x₀ := J (s, t))
        (mem_image_of_mem J ⟨mem_univ _, ht0⟩) (hid _ ?_)
        ⟨(s, arg (E x)), ⟨mem_univ _, abs_lt.1 h⟩, hs⟩
      rintro ⟨⟨s', t'⟩, ⟨-, h2 : t' ∈ Icc (-δ) δ⟩, h3⟩
      have h4 := hJ.arg_apply hρ.le s' (t := t') ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rw [h3, hJ.arg_apply hρ.le s ht0] at h4
      linarith [h2.2, le_max_left δ 0]
    · exact hid x (hout x h)
  · by_cases h : |arg (E x)| < ρ
    · obtain ⟨s, hs⟩ := hJ.exists_eq x h
      rw [← hs]
      exact (hFJ1 s _ (abs_lt.1 h)).trans (by rw [h1 _ hx])
    · exact hFo x (hout x h) 1
  · exact hF.continuous.comp (by fun_prop)

end FurtherProofs.InstantonKnot

end
