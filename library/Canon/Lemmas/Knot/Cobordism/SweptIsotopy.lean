/-
Isotopies of link cobordisms that are swept out by immersed planes reaching the ends.
-/
import Canon.Lemmas.Knot.Cobordism.TrackOrientation

/-!
# Isotopies of surfaces whose pieces reach the ends

The orientation of a link cobordism has a constant sign along an immersed plane in it.  So when
every point lies on an immersed plane that reaches below time `0` or above time `1`, an ambient
motion that is still at these times and carries the surface onto that of a second cobordism with
the same ends respects the orientations: it is an isotopy of link cobordisms.

## Main results

* `Knot.LinkCobordism.isLocallyConstant_sign`: the sign along an immersed plane.
* `Knot.LinkCobordism.isPositiveChart_comp_of_image_eq`, `Knot.LinkCobordism.isotopicB_of_image_eq`:
  the criterion for isotopy.
-/

open scoped Manifold ContDiff Topology

open Filter

noncomputable section

namespace Knot.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- An immersed plane in a link cobordism has a nonzero value of the orientation at each point,
positive or negative. -/
theorem wedge_coframe_ne_zero (S : LinkCobordism L₀ L₁)
    {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ x, g x ∈ S.carrier) {q : ℝ × ℝ} (hi : Function.Injective (fderiv ℝ g q)) :
    wedge (S.coframe (g q)) (fderiv ℝ g q (1, 0)) (fderiv ℝ g q (0, 1)) ≠ 0 := by
  obtain ⟨W, ξ, hξ, r, hr, hqr⟩ := S.exists_chart' (g q) (hmem q)
  have hd : DifferentiableAt ℝ g q := hg.differentiable (by simp) q
  obtain ⟨⟨a, c⟩, h1⟩ :=
    hξ.fderiv_mem_range_of_eventually_mem hd (.of_forall hmem) hr hqr.symm (1, 0)
  obtain ⟨⟨b, d⟩, h2⟩ :=
    hξ.fderiv_mem_range_of_eventually_mem hd (.of_forall hmem) hr hqr.symm (0, 1)
  have h1' : fderiv ℝ g q (1, 0) = fderiv ℝ ξ r (a, c) := h1.symm
  have h2' : fderiv ℝ g q (0, 1) = fderiv ℝ ξ r (b, d) := h2.symm
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have h3 : fderiv ℝ g q (d, -c) = 0 := by
      rw [continuousLinearMap_apply_prodMk, h1', h2', ← map_smul, ← map_smul, ← map_add]
      refine (congrArg (fderiv ℝ ξ r) ?_).trans (map_zero _)
      ext <;> simp <;> linarith
    have h4 : fderiv ℝ g q (-b, a) = 0 := by
      rw [continuousLinearMap_apply_prodMk, h1', h2', ← map_smul, ← map_smul, ← map_add]
      refine (congrArg (fderiv ℝ ξ r) ?_).trans (map_zero _)
      ext <;> simp <;> linarith
    have h5 := hi (h3.trans (map_zero _).symm)
    have h6 := hi (h4.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h5 h6
    have h7 : fderiv ℝ g q (1, 0) = 0 := by
      rw [h1', h5.2, h6.2]; exact map_zero _
    simpa using hi (h7.trans (map_zero _).symm)
  have hpos := hξ.2.2.2.2 r hr
  rw [← hqr, h1', h2', continuousLinearMap_apply_prodMk _ a, continuousLinearMap_apply_prodMk _ b]
  simp only [wedge, map_add, map_smul, smul_eq_mul] at hpos ⊢
  intro h0
  exact mul_ne_zero hdet hpos.ne' (by linear_combination h0)

/-- The sign of the orientation of a link cobordism is locally constant along an immersed plane
in it. -/
theorem isLocallyConstant_sign (S : LinkCobordism L₀ L₁)
    {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ x, g x ∈ S.carrier) (hi : ∀ x, Function.Injective (fderiv ℝ g x)) :
    IsLocallyConstant fun x =>
      decide (0 < wedge (S.coframe (g x)) (fderiv ℝ g x (1, 0)) (fderiv ℝ g x (0, 1))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ => ?_
  obtain ⟨W, ξ, hξ, r, hr, hqr⟩ := S.exists_chart' (g q₀) (hmem q₀)
  obtain ⟨w, hwt, hw⟩ := exists_param_tendsto hξ hg.continuous.continuousAt hmem hr hqr.symm
  set c₀ := S.coframe (g q₀) with hc₀
  set A : ℝ × ℝ → ℝ := fun x => wedge c₀ (fderiv ℝ g x (1, 0)) (fderiv ℝ g x (0, 1))
  set B : ℝ × ℝ → ℝ := fun x => wedge c₀ (fderiv ℝ ξ x (1, 0)) (fderiv ℝ ξ x (0, 1))
  have hA0 : A q₀ ≠ 0 := S.wedge_coframe_ne_zero hg hmem (hi q₀)
  have hB0 : 0 < B r := by
    simpa only [B, hc₀, hqr] using hξ.2.2.2.2 r hr
  have hdg : ∀ v, Continuous fun x => fderiv ℝ g x v := fun v =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAc : Continuous A := by
    simp only [A, wedge]
    exact (((c₀.1.continuous.comp (hdg _)).mul (c₀.2.continuous.comp (hdg _))).sub
      ((c₀.1.continuous.comp (hdg _)).mul (c₀.2.continuous.comp (hdg _))))
  have hdξ : ∀ v, ContinuousAt (fun x => fderiv ℝ ξ x v) r := fun v =>
    ((hξ.2.1.continuousOn_fderiv_of_isOpen hξ.1 (by simp)).continuousAt
      (hξ.1.mem_nhds hr)).clm_apply continuousAt_const
  have hBc : ContinuousAt B r := by
    simp only [B, wedge]
    exact ((c₀.1.continuous.continuousAt.comp (hdξ _)).mul
      (c₀.2.continuous.continuousAt.comp (hdξ _))).sub
        ((c₀.1.continuous.continuousAt.comp (hdξ _)).mul
          (c₀.2.continuous.continuousAt.comp (hdξ _)))
  have hsame : ∀ᶠ x in 𝓝 q₀, 0 < A x * A q₀ ∧ 0 < B (w x) :=
    ((hAc.continuousAt.mul_const (A q₀)).eventually_const_lt (mul_self_pos.2 hA0)).and
      ((hBc.tendsto.comp hwt).eventually_const_lt hB0)
  filter_upwards [hw, hsame] with x hx hx'
  obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hg.differentiable (by simp) x)
    (Eventually.of_forall hmem) hx.1 hx.2.symm
  refine decide_eq_decide.2 ?_
  have hP := hξ.2.2.2.2 _ hx.1
  rw [hx.2] at hP
  rw [hm (S.coframe (g x)), mul_pos_iff_of_pos_right hP]
  have hAm : A x = m * B (w x) := hm c₀
  constructor <;> intro h
  · have : 0 < A x := hAm ▸ mul_pos h hx'.2
    exact (mul_pos_iff_of_pos_left this).1 hx'.1
  · have : 0 < A x := (mul_pos_iff_of_pos_right h).1 hx'.1
    exact (mul_pos_iff_of_pos_right hx'.2).1 (hAm ▸ this)

/-- A component of a smooth family of links sweeps out an immersed plane, which reaches all times.
-/
theorem exists_plane_of_family (S : LinkCobordism L₀ L₁) {n : ℕ}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (hS : ∀ t s, (Φ t i s, t) ∈ S.carrier)
    (t s : ℝ) : ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ S.carrier) ∧ (∀ x, Function.Injective (fderiv ℝ g x)) ∧
        (∃ q, g q = (Φ t i s, t)) ∧ ∃ q, (g q).2 < 0 ∨ 1 < (g q).2 := by
  refine ⟨fun q => (Φ q.2 i q.1, q.2), (hΦ.comp (contDiff_snd.prodMk contDiff_fst)).prodMk
    contDiff_snd, fun q => hS _ _, fun q => ?_, ⟨(s, t), rfl⟩, (s, -1), .inl (by norm_num)⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  rw [e, map_add, map_smul, map_smul, Link.fderiv_traceMap_fst Φ hΦ,
    Link.fderiv_traceMap_snd Φ hΦ] at hv
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (by simpa [Prod.ext_iff] using hv :
    (v.1 • deriv (Φ q.2 i) q.1 + v.2 • _, v.2) = (0 : EuclideanSpace ℝ (Fin 3) × ℝ))
  rw [h2, zero_smul, add_zero] at h1
  exact Prod.ext ((smul_eq_zero.1 h1).resolve_right ((Φ q.2).deriv_ne_zero i q.1)) h2

/-- At the times before `0` and after `1` two link cobordisms with the same ends have the same
points and the same forms. -/
theorem coframe_eq_of_outside (S S' : LinkCobordism L₀ L₁)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ S.carrier) (h : p.2 ≤ 0 ∨ 1 ≤ p.2) :
    S'.coframe p = S.coframe p := by
  obtain ⟨x, t⟩ := p
  rcases h with h | h
  · obtain ⟨ε, hε, hb⟩ := S.bottom'
    obtain ⟨ε', hε', hb'⟩ := S'.bottom'
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hb t (by simp at h; linarith)).1 x).1 hp)
    rw [(hb t (by simp at h; linarith)).2, (hb' t (by simp at h; linarith)).2]
  · obtain ⟨ε, hε, hb⟩ := S.top'
    obtain ⟨ε', hε', hb'⟩ := S'.top'
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hb t (by simp at h; linarith)).1 x).1 hp)
    rw [(hb t (by simp at h; linarith)).2, (hb' t (by simp at h; linarith)).2]

/-- A diffeomorphism of space-time that is still at the times outside `(0, 1)` and carries the
surface of `S` onto that of `S'` respects the orientations, if through every point of `S` there is
an immersed plane in it that reaches a time before `0` or after `1`. -/
theorem isPositiveChart_comp_of_image_eq (S S' : LinkCobordism L₀ L₁)
    (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hfix : ∀ p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ p = p) (himg : ψ '' S.carrier = S'.carrier)
    (hplane : ∀ p ∈ S.carrier, ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ S.carrier) ∧ (∀ x, Function.Injective (fderiv ℝ g x)) ∧
        (∃ q, g q = p) ∧ ∃ q, (g q).2 < 0 ∨ 1 < (g q).2) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ) :
    IsPositiveChart S'.carrier S'.coframe V (ψ ∘ φ) := by
  have hΨ : ContDiff ℝ ∞ ψ := ψ.contMDiff.contDiff
  have hΨd : ∀ z, Function.Injective (fderiv ℝ ψ z) := by
    intro z
    have hs : DifferentiableAt ℝ ψ.symm (ψ z) :=
      ψ.symm.contMDiff.contDiff.differentiable (by simp) _
    have h := (fderiv_comp z hs (hΨ.differentiable (by simp) z)).symm
    rw [show (ψ.symm ∘ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → _) = id from
      funext ψ.symm_apply_apply, fderiv_id] at h
    exact Function.LeftInverse.injective (g := fderiv ℝ ψ.symm (ψ z))
      fun v => DFunLike.congr_fun h v
  refine himg ▸ hφ.comp_homeomorph ψ.toHomeomorph hΨ fun v hv => ?_
  obtain ⟨g, hg, hmem, hi, ⟨q, hq⟩, q₁, hq₁⟩ := hplane (φ v) (hφ.mapsTo hv)
  -- the moved plane
  set g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := ψ ∘ g with hg'def
  have hg' : ContDiff ℝ ∞ g' := hΨ.comp hg
  have hmem' : ∀ x, g' x ∈ S'.carrier := fun x => himg ▸ Set.mem_image_of_mem _ (hmem x)
  have hdg' : ∀ x, fderiv ℝ g' x = (fderiv ℝ ψ (g x)).comp (fderiv ℝ g x) := fun x =>
    fderiv_comp x (hΨ.differentiable (by simp) _) (hg.differentiable (by simp) x)
  have hi' : ∀ x, Function.Injective (fderiv ℝ g' x) := fun x => by
    rw [hdg']
    exact (hΨd _).comp (hi x)
  -- at the far point the two signs agree
  have hfar : ∀ᶠ x in 𝓝 q₁, (g x).2 ≤ 0 ∨ 1 ≤ (g x).2 := by
    rcases hq₁ with h | h
    · filter_upwards [(hg.continuous.snd.continuousAt).eventually_lt_const h] with x hx
      exact Or.inl hx.le
    · filter_upwards [(hg.continuous.snd.continuousAt).eventually_const_lt h] with x hx
      exact Or.inr hx.le
  have hev : g' =ᶠ[𝓝 q₁] g := by
    filter_upwards [hfar] with x hx using hfix _ hx
  have hcof : S'.coframe (g' q₁) = S.coframe (g q₁) := by
    rw [hev.self_of_nhds]
    exact S.coframe_eq_of_outside S' (hmem q₁) hfar.self_of_nhds
  have h1 := decide_eq_decide.1
    ((S.isLocallyConstant_sign hg hmem hi).apply_eq_of_preconnectedSpace q q₁)
  have h2 := decide_eq_decide.1
    ((S'.isLocallyConstant_sign hg' hmem' hi').apply_eq_of_preconnectedSpace q q₁)
  rw [hcof, hev.fderiv_eq] at h2
  have hsign := h1.trans h2.symm
  -- compare at the point
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (hg.differentiable (by simp) q)
    (Eventually.of_forall hmem) hv hq
  set ab' := S'.coframe (g' q) with hab'
  set pulled : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    (ab'.1.comp (fderiv ℝ ψ (g q)), ab'.2.comp (fderiv ℝ ψ (g q)))
  have hleft : wedge (S.coframe (g q)) (fderiv ℝ g q (1, 0)) (fderiv ℝ g q (0, 1)) =
      m * wedge (S.coframe (g q)) (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1)) := hm _
  have hright : wedge ab' (fderiv ℝ g' q (1, 0)) (fderiv ℝ g' q (0, 1)) =
      m * wedge pulled (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1)) := by
    rw [hdg' q]
    exact hm pulled
  have hne' := S'.wedge_coframe_ne_zero hg' hmem' (hi' q)
  rw [← hab', hright] at hne'
  rw [hleft, hright] at hsign
  have hP : 0 < wedge (S.coframe (g q)) (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1)) := by
    rw [hq]
    exact hφ.wedge_pos hv
  rw [mul_pos_iff_of_pos_right hP] at hsign
  show 0 < wedge (S'.coframe (ψ (φ v))) (fderiv ℝ ψ (φ v) (fderiv ℝ φ v (1, 0)))
    (fderiv ℝ ψ (φ v) (fderiv ℝ φ v (0, 1)))
  rw [← hq]
  show 0 < wedge pulled (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1))
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hne') with hm0 | hm0
  · have h3 : ¬ 0 < m * wedge pulled (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1)) := fun h =>
      (hsign.2 h).not_gt hm0
    exact (lt_or_gt_of_ne (right_ne_zero_of_mul hne')).resolve_left fun h =>
      h3 (mul_pos_of_neg_of_neg hm0 h)
  · exact (mul_pos_iff_of_pos_left hm0).1 (hsign.1 hm0)

/-- **Isotopy of swept surfaces.**  A motion of space-time that is still at the times outside
`(0, 1)` and carries the surface of `S` onto that of `S'` is an isotopy of link cobordisms, if
through every point of `S` there is an immersed plane in it that reaches a time before `0` or
after `1`. -/
theorem isotopicB_of_image_eq (S S' : LinkCobordism L₀ L₁)
    (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (h0 : ∀ p, ψ 0 p = p) (hfix : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p)
    (himg : ψ 1 '' S.carrier = S'.carrier)
    (hplane : ∀ p ∈ S.carrier, ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ S.carrier) ∧ (∀ x, Function.Injective (fderiv ℝ g x)) ∧
        (∃ q, g q = p) ∧ ∃ q, (g q).2 < 0 ∨ 1 < (g q).2) :
    S.IsotopicB S' :=
  ⟨ψ, hψ, h0, hfix, himg, fun _ _ hφ =>
    S.isPositiveChart_comp_of_image_eq S' (ψ 1) (hfix 1) himg hplane hφ⟩

end Knot.LinkCobordism

end
