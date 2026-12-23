/-
Moser's isotopies for a segment of two-forms, with bounds that do not depend on the form.
-/
import Canon.Lemmas.Geometry.Conifold.ChartIsotopy

/-!
# Moser's isotopies for a segment of forms

Let `Ω₀` and `β` be closed two-forms as in `MoserDecay.exists_isotopy`.  Moser's method gives for
every `u` in `[0, 1]` a map that carries `Ω₀ + u β` back to `Ω₀`.  Here these maps are the time-one
maps of a single flow, whose field lives on the product with a line of parameters, so they depend
smoothly on `u` and tend to the identity with all derivatives, those in `u` included.

## Main definitions and results

* `SkeinCount.exists_isotopyFamily`: the maps on a normed space.
* `SkeinCount.IsChartIsotopy`, `SkeinCount.exists_isChartIsotopy`: the maps in the chart at the ends
  of the conormal.
-/

open Set Filter LipschitzFlow
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 3

namespace SkeinCount

open MoserDecay

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ℓ : X →L[ℝ] ℝ} {ε : ℝ}

/-- A smooth function of compact support which is the identity on the interval `[0, 1]`. -/
theorem exists_hasCompactSupport_eq_id :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ t = t := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun t => f t * t, f.contDiff.mul contDiff_id, f.hasCompactSupport.mul_right,
    fun t ht => ?_⟩
  simp [f.one_of_mem_closedBall (show t ∈ Metric.closedBall (0 : ℝ) f.rIn by
    simpa [f, abs_le] using ⟨by linarith [ht.1], ht.2⟩)]

/-- The field `u Z_{u τ}`, with the time `τ` and the parameter `u` cut off by `ρ`, has the bounds of
the field `Z_t`. -/
theorem derivBoundOn_field {Z : X × ℝ → X} (hZ : ContDiff ℝ ∞ Z)
    (hb : ∀ N, DerivBoundOn N (FlowDecay.weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ))) Z univ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (N : ℕ) :
    DerivBoundOn N (FlowDecay.weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ X (ℝ × ℝ))))
      (fun q : X × ℝ × ℝ => ρ q.2.1 • Z (q.1, ρ q.2.1 * ρ q.2.2)) univ := by
  have h1 : ∀ q ∈ (univ : Set (X × ℝ × ℝ)), (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hL : ∀ (L : X × ℝ × ℝ →L[ℝ] ℝ) (M : ℕ),
      DerivBoundOn M (fun _ => 1) (fun q => ρ (L q)) univ := fun L M =>
    DerivBoundOn.comp (v := fun _ => (1 : ℝ)) isOpen_univ Subset.rfl isOpen_univ Subset.rfl
      hρ.contDiffOn L.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
      (DerivBoundOn.of_hasCompactSupport hρ hc univ) (DerivBoundOn.fderiv_clm L univ)
  set L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ X (ℝ × ℝ))
  set L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ X (ℝ × ℝ))
  have hs₁ : ContDiff ℝ ∞ fun q => ρ (L₁ q) := hρ.comp L₁.contDiff
  have hs : ContDiff ℝ ∞ fun q => ρ (L₁ q) * ρ (L₂ q) := hs₁.mul (hρ.comp L₂.contDiff)
  have hsb : ∀ M, DerivBoundOn M (fun _ => 1) (fun q => ρ (L₁ q) * ρ (L₂ q)) univ := fun M =>
    (DerivBoundOn.bilinear isOpen_univ Subset.rfl (ContinuousLinearMap.mul ℝ ℝ) hs₁.contDiffOn
      (hρ.comp L₂.contDiff).contDiffOn h1 h1 (hL L₁ M) (hL L₂ M)).mono_weight
      (fun _ _ => by norm_num) (K := 1) fun _ _ => by norm_num
  have hg : ContDiff ℝ ∞ fun q : X × ℝ × ℝ => (q.1, ρ (L₁ q) * ρ (L₂ q)) := contDiff_fst.prodMk hs
  have hd : fderiv ℝ (fun q : X × ℝ × ℝ => (q.1, ρ (L₁ q) * ρ (L₂ q))) =
      (fun _ => (ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ X (ℝ × ℝ))) +
        fun q => ContinuousLinearMap.compL ℝ (X × ℝ × ℝ) ℝ (X × ℝ) (ContinuousLinearMap.inr ℝ X ℝ)
          (fderiv ℝ (fun q => ρ (L₁ q) * ρ (L₂ q)) q) := by
    funext q
    rw [(hasFDerivAt_fst.prodMk (hs.differentiable (by simp) q).hasFDerivAt).fderiv]
    ext <;> simp
  have hgb : DerivBoundOn N (fun _ => 1)
      (fderiv ℝ fun q : X × ℝ × ℝ => (q.1, ρ (L₁ q) * ρ (L₂ q))) univ := by
    rw [hd]
    have hs' := (hs.fderiv_right (m := ∞) (by simp)).contDiffOn (s := univ)
    exact DerivBoundOn.add isOpen_univ Subset.rfl contDiffOn_const
      ((ContinuousLinearMap.contDiff _).comp_contDiffOn hs') (DerivBoundOn.const _ _)
      (DerivBoundOn.clm isOpen_univ Subset.rfl _ hs' (hsb (N + 1)).fderiv)
  set w := FlowDecay.weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)))
  have hZb : DerivBoundOn N w (fun q : X × ℝ × ℝ => Z (q.1, ρ (L₁ q) * ρ (L₂ q))) univ :=
    DerivBoundOn.comp isOpen_univ Subset.rfl isOpen_univ Subset.rfl hZ.contDiffOn hg.contDiffOn
      (mapsTo_univ _ _) (mapsTo_univ _ _) (fun p _ => FlowDecay.weight_nonneg _ _ p) (K := 1)
      (fun q _ => (one_mul (w q)).ge) (hb N) hgb
  exact (DerivBoundOn.bilinear isOpen_univ Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
    hs₁.contDiffOn (hZ.comp hg).contDiffOn h1 (fun q _ => FlowDecay.weight_nonneg _ _ q) (hL L₁ N)
    hZb).mono_weight (fun q _ => mul_nonneg zero_le_one (FlowDecay.weight_nonneg _ _ q)) (K := 1)
    fun _ _ => le_rfl

/-- Along a flow a linear map that is constant on the field grows at a constant speed. -/
theorem map_flow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E → E} {Θ : ℝ → E → E} (h0 : ∀ q, Θ 0 q = q)
    (hΘ : ∀ q, IsSol (fun _ => v) fun t => Θ t q) (L : E →L[ℝ] F) {a : F} (hL : ∀ q, L (v q) = a)
    (t : ℝ) (q : E) : L (Θ t q) = L q + t • a := by
  have hd : ∀ s, HasDerivAt (fun s => L (Θ s q) - s • a) 0 s := fun s => by
    simpa [hL, Pi.sub_def] using
      (L.hasFDerivAt.comp_hasDerivAt s (hΘ q s)).sub ((hasDerivAt_id s).smul_const a)
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [h0, sub_eq_iff_eq_add] using h

/-- **Moser's isotopies with decay, for a segment of forms.** -/
theorem exists_isotopyFamily [FiniteDimensional ℝ X] (Ω₀ β : X → X →L[ℝ] X →L[ℝ] ℝ)
    (α : X → X →L[ℝ] ℝ) (ℓ : X →L[ℝ] ℝ) (e : X) (χ : X → ℝ) (S V : Set X) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hΩ : ContDiff ℝ ∞ Ω₀) (hβ : ContDiff ℝ ∞ β) (hα : ContDiff ℝ ∞ α)
    (hχ : ContDiff ℝ ∞ χ) (hΩa : ∀ x a b, Ω₀ x b a = -Ω₀ x a b) (hβa : ∀ x a b, β x b a = -β x a b)
    (hΩc : ∀ x a b c,
      fderiv ℝ Ω₀ x a b c + fderiv ℝ Ω₀ x b c a + fderiv ℝ Ω₀ x c a b = 0)
    (hβc : ∀ x a b c, fderiv ℝ β x a b c + fderiv ℝ β x b c a + fderiv ℝ β x c a b = 0)
    (hdα : ∀ x a b, fderiv ℝ α x a b - fderiv ℝ α x b a = β x a b)
    (hΩe : ∀ x, Ω₀ (x + e) = Ω₀ x) (hβe : ∀ x, β (x + e) = β x) (hαe : ∀ x, α (x + e) = α x)
    (hχe : ∀ x, χ (x + e) = χ x) (he : ℓ e = 0)
    (hΩb : ∀ N, DerivBoundOn N (fun _ => 1) (fun x => Real.exp (-ℓ x) • Ω₀ x) S)
    (hnd : ∃ c > 0, ∀ x ∈ S, ∀ u, c * ‖u‖ ≤ ‖Real.exp (-ℓ x) • Ω₀ x u‖)
    (hβb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • β x) S)
    (hαb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • α x) S)
    (hχb : ∀ N, DerivBoundOn N (fun _ => 1) χ Set.univ)
    (hχS : ∀ x, 0 < ℓ x → x ∉ S → χ =ᶠ[𝓝 x] 0)
    (hχ1 : ∀ x ∈ V, ∀ y, ‖y - x‖ ≤ δ → χ y = 1) :
    ∃ (Φ : ℝ → X → X) (C T : ℝ), 0 ≤ C ∧ ContDiff ℝ ∞ (fun p : ℝ × X => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u x, Φ u (x + e) = Φ u x + e) ∧
      (∀ u, Function.Injective (Φ u)) ∧ (∀ u x, Function.Injective (fderiv ℝ (Φ u) x)) ∧
      (∀ u x, ‖Φ u x - x‖ ≤ C * FlowDecay.weight ε ℓ x) ∧
      (∀ N, DerivBoundOn N (fun p => FlowDecay.weight ε ℓ p.2)
        (fun p : ℝ × X => Φ p.1 p.2 - p.2) univ) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, T ≤ ℓ x → ∀ a b,
        (Ω₀ (Φ u x) + u • β (Φ u x)) (fderiv ℝ (Φ u) x a) (fderiv ℝ (Φ u) x b) = Ω₀ x a b := by
  obtain ⟨Z, s₀, hs₀, hZ, hZb, hZe, hZeq⟩ := exists_field (e := e) hε hΩ hβ hα hχ hΩe hβe hαe
    hχe he hΩb hnd hβb hαb hχb hχS
  obtain ⟨ρ, hρ, hρc, hρ1⟩ := exists_hasCompactSupport_eq_id
  -- the field on the product with the lines of the parameter and the time
  set ℓ' := ℓ.comp (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)) with hℓ'
  set W : X × ℝ × ℝ → X := fun q => ρ q.2.1 • Z (q.1, ρ q.2.1 * ρ q.2.2) with hWdef
  set v : X × ℝ × ℝ → X × ℝ × ℝ := fun q => (W q, 0, 1) with hvdef
  set c : X × ℝ × ℝ := (0, 0, 1) with hc
  have hρ₁ : ContDiff ℝ ∞ fun q : X × ℝ × ℝ => ρ q.2.1 := hρ.comp contDiff_snd.fst
  have hW : ContDiff ℝ ∞ W := hρ₁.smul
    (hZ.comp (contDiff_fst.prodMk (hρ₁.mul (hρ.comp contDiff_snd.snd))))
  have hv : ContDiff ℝ ∞ v := hW.prodMk contDiff_const
  have hvb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ') (fun q => v q - c) univ := fun N =>
    (DerivBoundOn.clm isOpen_univ Subset.rfl (ContinuousLinearMap.inl ℝ X (ℝ × ℝ))
      hW.contDiffOn (derivBoundOn_field hZ hZb hρ hρc N)).congr_eventuallyEq fun q _ =>
        Eventually.of_forall fun r => by simp [v, c]
  have hℓc : ℓ' c = 0 := by simp [hℓ', c]
  obtain ⟨Θ, hsm, h0, hΘ, hgrp⟩ := FlowDecay.exists_flow hv hε.le hvb
  obtain ⟨C, hC0, hC⟩ := FlowDecay.exists_norm_flow_sub_le hv hε.le hℓc hvb h0 hΘ
  obtain ⟨K, -, hK, -, -⟩ := FlowDecay.exists_lipschitz_bound hv hε.le hvb
  have hsnd : ∀ t q, (Θ t q).2 = (q.2.1, q.2.2 + t) := fun t q => by
    simpa [Prod.ext_iff] using
      map_flow h0 hΘ (ContinuousLinearMap.snd ℝ X (ℝ × ℝ)) (a := (0, 1)) (fun _ => rfl) t q
  set Φ : ℝ → X → X := fun u x => (Θ 1 (x, u, 0)).1 with hΦdef
  set G : ℝ → X → X := fun u y => (Θ (-1) (y, u, 1)).1 with hGdef
  have hGΦ : ∀ u x, G u (Φ u x) = x := fun u x => by
    have h : (Φ u x, u, (1 : ℝ)) = Θ 1 (x, u, 0) := Prod.ext rfl (by simp [hsnd])
    simp only [G, h, ← hgrp, neg_add_cancel, h0]
  have hΦs : ContDiff ℝ ∞ fun p : ℝ × X => Φ p.1 p.2 := (hsm.comp (contDiff_const.prodMk
    (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)))).fst
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u => hΦs.comp (contDiff_const.prodMk contDiff_id)
  have hGu : ∀ u, ContDiff ℝ ∞ (G u) := fun u =>
    (hsm.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).fst
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u x,
      ‖(Θ t (x, u, 0)).1 - x‖ ≤ C * FlowDecay.weight ε ℓ x := fun t ht u x => by
    refine le_trans ?_ (hC (x, u, 0) t ht)
    refine le_trans (le_of_eq ?_) (norm_fst_le _)
    simp [c]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, ∀ s, T₁ ≤ s → C * Real.exp (-ε * s) < δ := by
    have h : Tendsto (fun s : ℝ => C * Real.exp (-ε * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hε))).const_mul C
    exact eventually_atTop.1 (h.eventually_lt_const hδ)
  refine ⟨Φ, C, max T₁ (s₀ + ‖ℓ‖ * δ), hC0, hΦs, fun x => ?_, fun u x => ?_,
    fun u => (show Function.LeftInverse (G u) (Φ u) from hGΦ u).injective, fun u x => ?_,
    fun u x => hbd 1 (right_mem_Icc.2 zero_le_one) u x, fun N => ?_, fun u hu x hxV hxT a b => ?_⟩
  · -- the parameter zero
    have hs : IsSol (fun _ => v) fun t => (x, 0, t) := fun t => by
      simpa [v, W, hρ1 0 (left_mem_Icc.2 zero_le_one)] using
        (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    exact congrArg Prod.fst
      (congrFun ((hΘ (x, 0, 0)).eq_of_eq (fun _ => hK) hs (s := 0) (by simp [h0])) 1)
  · -- invariance under the translation
    have hs : IsSol (fun _ => v) fun t => Θ t (x, u, 0) + (e, 0) := fun t => by
      have h : v (Θ t (x, u, 0) + (e, 0)) = v (Θ t (x, u, 0)) := by
        simp [v, W, hsnd, hZe ((Θ t (x, u, 0)).1, _)]
      simpa [h] using (hΘ (x, u, 0) t).add_const ((e, 0) : X × ℝ × ℝ)
    have h := congrFun ((hΘ (x + e, u, 0)).eq_of_eq (fun _ => hK) hs (s := 0) (by simp [h0])) 1
    simpa [Φ] using congrArg Prod.fst h
  · have h : (fderiv ℝ (G u) (Φ u x)).comp (fderiv ℝ (Φ u) x) = ContinuousLinearMap.id ℝ X := by
      rw [← fderiv_comp x ((hGu u).differentiable (by simp) _) ((hΦu u).differentiable (by simp) _),
        show G u ∘ Φ u = id from funext (hGΦ u), fderiv_id]
    exact Function.LeftInverse.injective (g := fderiv ℝ (G u) (Φ u x)) fun a =>
      DFunLike.congr_fun h a
  · -- the bounds
    set ι : ℝ × X →L[ℝ] X × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ X).prod
      ((ContinuousLinearMap.fst ℝ ℝ X).prod 0)
    have hd : ContDiff ℝ ∞ fun q : X × ℝ × ℝ => Θ 1 q - q - c :=
      ((hsm.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_id).sub contDiff_const
    have h1 : DerivBoundOn N (fun p : ℝ × X => FlowDecay.weight ε ℓ p.2)
        (fun p => Θ 1 (ι p) - ι p - c) univ :=
      DerivBoundOn.comp isOpen_univ Subset.rfl isOpen_univ Subset.rfl hd.contDiffOn
        ι.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
        (fun y _ => FlowDecay.weight_nonneg ε ℓ' y) (K := 1)
        (fun p _ => (one_mul (FlowDecay.weight ε ℓ p.2)).ge)
        (FlowDecay.derivBoundOn_flow_one_sub N hv hε.le hℓc hvb hsm h0 hΘ)
        (DerivBoundOn.fderiv_clm ι univ)
    refine (DerivBoundOn.clm isOpen_univ Subset.rfl (ContinuousLinearMap.fst ℝ X (ℝ × ℝ))
      (hd.comp ι.contDiff).contDiffOn h1).congr_eventuallyEq
        fun x _ => Eventually.of_forall fun y => ?_
    simp [Φ, c, ι]
  · -- Moser's identity, for `u β`
    have hΘu : ∀ p : X × ℝ, IsSol (fun _ q => (ρ u • Z (q.1, ρ u * ρ q.2), (1 : ℝ)))
        fun t => ((Θ t (p.1, u, p.2)).1, p.2 + t) := fun p t => by
      have h := (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hΘ (p.1, u, p.2) t)
      simpa [v, W, hsnd] using h.prodMk ((hasDerivAt_id t).const_add p.2)
    refine pullback_flow_eq (β := fun y => u • β y) (α := fun y => u • α y)
      (Z := fun q => ρ u • Z (q.1, ρ u * ρ q.2)) (Θ := fun t p => ((Θ t (p.1, u, p.2)).1, p.2 + t))
      hΩ (hβ.const_smul u) (hα.const_smul u) hΩa (fun y a b => ?_) hΩc (fun y a b c => ?_)
      (fun y a b => ?_) ?_ ?_ (fun p => by simp [h0]) hΘu x (fun t ht => ?_) a b
    · simp [hβa y a b]
    · rw [fderiv_fun_const_smul (hβ.differentiable (by simp) y)]
      simpa [mul_add] using congrArg (u * ·) (hβc y a b c)
    · rw [fderiv_fun_const_smul (hα.differentiable (by simp) y)]
      simpa [mul_sub] using congrArg (u * ·) (hdα y a b)
    · exact contDiff_const.smul
        (hZ.comp (contDiff_fst.prodMk (contDiff_const.mul (hρ.comp contDiff_snd))))
    · exact ((hsm.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_const.prodMk contDiff_snd.snd)))).fst).prodMk (contDiff_snd.snd.add contDiff_fst)
    have hx0 : 0 ≤ ℓ x := by
      nlinarith [(le_max_right T₁ (s₀ + ‖ℓ‖ * δ)).trans hxT, norm_nonneg ℓ]
    have hnear : ‖(Θ t (x, u, 0)).1 - x‖ < δ := by
      refine (hbd t ht u x).trans_lt ?_
      simpa [FlowDecay.weight, max_eq_left hx0] using hT₁ (ℓ x) ((le_max_left _ _).trans hxT)
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
      hnear] with y hy
    have hy' : ‖y - x‖ ≤ δ := le_of_lt hy
    have hℓy : s₀ ≤ ℓ y := by
      have h := (abs_le.1 ((ℓ.le_opNorm (y - x)).trans
        (mul_le_mul_of_nonneg_left hy' (norm_nonneg ℓ)))).1
      rw [map_sub] at h
      linarith [(le_max_right T₁ (s₀ + ‖ℓ‖ * δ)).trans hxT]
    have hχy := hχ1 x hxV y hy'
    have hyS : y ∈ S := by
      by_contra hyS
      simpa [hχy] using (hχS y (by linarith) hyS).eq_of_nhds
    have h := hZeq y hyS hℓy hχy (u * t) ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
    simp only [hρ1 u hu, hρ1 t ht, map_smul, FunLike.coe_smul, Pi.smul_apply]
    rw [← smul_neg, ← h]
    module

open ConifoldTransition Real

/-- The maps `Φ u`, `0 ≤ u ≤ 1`, of the chart `(θ, y, s, z)` at the ends of the conormal of a knot
carry the canonical form of `T^*S³`, changed by `u` times the difference between it and the Kähler
form `η` of the resolved conifold, back to the canonical form along the core `y = 0`, `‖z‖ ≤ 1` for
`s ≥ s₀`.  They tend to the identity like `C e^{-ε s}` with all derivatives, uniformly in `u`.  The
chart is an injective immersion up to the period for `‖y‖ < r`. -/
structure IsChartIsotopy (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (r ε C s₀ : ℝ)
    (Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ) : Prop where
  radius_pos : 0 < r
  radius_le : r ≤ 1
  rate_pos : 0 < ε
  rate_le : ε ≤ 1 / 2
  bound_nonneg : 0 ≤ C
  injective_fderiv_chartMap : ∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r →
    Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x)
  eq_of_chartMap_eq : ∀ x x' : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → ‖x'.2.1‖ < r →
    chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ x' →
      x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * π)
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ × ℝ × ℂ => Φ p.1 p.2
  apply_zero : ∀ x, Φ 0 x = x
  apply_add : ∀ u x, Φ u (x + (2 * π, 0, 0, 0)) = Φ u x + (2 * π, 0, 0, 0)
  injective : ∀ u, Function.Injective (Φ u)
  injective_fderiv : ∀ u x, Function.Injective (fderiv ℝ (Φ u) x)
  norm_sub_le : ∀ u x, ‖Φ u x - x‖ ≤ C * FlowDecay.weight ε chartRadial x
  derivBoundOn : ∀ N, DerivBoundOn N (fun p => FlowDecay.weight ε chartRadial p.2)
    (fun p : ℝ × ℝ × ℂ × ℝ × ℂ => Φ p.1 p.2 - p.2) univ
  form_apply : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℂ × ℝ × ℂ, x.2.1 = 0 → ‖x.2.2.2‖ ≤ 1 →
    s₀ ≤ x.2.2.1 → ∀ a b, (canonicalForm + u • conifoldDiscrepancy η) (chartMap γ T e₁ e₂ (Φ u x))
      ![fderiv ℝ (chartMap γ T e₁ e₂) (Φ u x) (fderiv ℝ (Φ u) x a),
        fderiv ℝ (chartMap γ T e₁ e₂) (Φ u x) (fderiv ℝ (Φ u) x b)] =
      canonicalForm (chartMap γ T e₁ e₂ x)
        ![fderiv ℝ (chartMap γ T e₁ e₂) x a, fderiv ℝ (chartMap γ T e₁ e₂) x b]

/-- **The isotopies in the chart.**  The maps of `IsChartIsotopy` exist for every Kähler form of the
resolved conifold that is asymptotic to the form of the cone. -/
theorem exists_isChartIsotopy {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hinf : IsAsymptoticToConeForm η) {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hF : IsKnotFrame γ T e₁ e₂) : ∃ r ε C s₀ Φ, IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ := by
  obtain ⟨r, ε, Ω₀, β, hr, hr1, hε, hε', himm, hinj, ⟨hΩs, hΩa, hΩc, hΩe⟩,
    ⟨hβs, hβa, hβc, hβe⟩, hΩeq, hsum, hΩb, hnd, hβb⟩ := exists_chartForms hη hinf hF
  set S : Set (ℝ × ℂ × ℝ × ℂ) := {x | 0 ≤ x.2.2.1 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2}
  have hS0 : ∀ x ∈ S, 0 ≤ chartRadial x := fun x hx => hx.1
  -- the primitive of the discrepancy
  obtain ⟨α, hαs, hdα, hαe, hαb⟩ := exists_primitive_derivBoundOn β hβs hβa hβc chartAngle
    (fun x a b => by
      have h : ∀ a : ℝ × ℂ × ℝ × ℂ,
          chartAngle a = a.1 • ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) := fun a => by
        simp [chartAngle, Prod.ext_iff]
      rw [h a, h b]
      simp only [map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
      have h0 := hβa x ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ))
      rw [show β x ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) = 0
        by linarith]
      simp)
    chartRadial (fun x => by simp [chartRadial, chartAngle]) S
    (fun x hx t ht => by
      have hy : (chartAngle x + t • (x - chartAngle x)).2.1 = t • x.2.1 := by simp [chartAngle]
      have hs : (chartAngle x + t • (x - chartAngle x)).2.2.1 = t * x.2.2.1 := by simp [chartAngle]
      have hz : (chartAngle x + t • (x - chartAngle x)).2.2.2 = t • x.2.2.2 := by
        simp [chartAngle]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs]; exact mul_nonneg ht.1 hx.1
      · rw [hy, norm_smul, norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx.2.1
      · rw [hz, norm_smul, norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx.2.2)
    hS0 ⟨2, fun x hx => by
      have h : x - chartAngle x = (0, x.2) := by simp [chartAngle, Prod.ext_iff]
      obtain ⟨h1, h2, h3⟩ := hx
      have h1' : (0 : ℝ) ≤ chartRadial x := h1
      rw [h, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, max_le_iff]
      refine ⟨by positivity, by nlinarith, ?_, by nlinarith⟩
      rw [norm_of_nonneg h1]
      show x.2.2.1 ≤ 2 * (1 + x.2.2.1)
      linarith⟩
    (a := 1 - ε) (by linarith) hβb
  obtain ⟨χ, hχs, hχe, hχb, hχ0, hχ1⟩ := exists_chartCutoff hr
  obtain ⟨Φ, C, T₁, hC, hΦs, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb, hΦη⟩ :=
    exists_isotopyFamily Ω₀ β α chartRadial ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) χ S
      {x | x.2.1 = 0 ∧ ‖x.2.2.2‖ ≤ 1} hε (δ := r / 4) (by linarith) hΩs hβs hαs hχs hΩa hβa
      hΩc hβc hdα hΩe hβe (hαe _ (by simp [chartAngle, Prod.ext_iff]) hβe) (fun x => hχe x _)
      (by simp [chartRadial]) hΩb hnd
      (fun N => derivBoundOn_exp_neg_smul chartRadial hS0 hβs (hβb N))
      (fun N => derivBoundOn_exp_neg_smul chartRadial hS0 hαs (hαb N)) hχb
      (fun x hx hxS => hχ0 x (by
        have hx' : (0 : ℝ) < x.2.2.1 := hx
        by_contra h
        push Not at h
        exact hxS ⟨hx'.le, h.1, h.2⟩))
      (fun x hx y hy => by
        have h1 : ‖y.2.1 - x.2.1‖ ≤ r / 4 :=
          ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hy
        have h2 : ‖y.2.2.2 - x.2.2.2‖ ≤ r / 4 :=
          (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
            (norm_snd_le (y - x))).trans hy
        refine hχ1 y (by simpa [hx.1] using h1) ?_
        linarith [norm_le_norm_add_norm_sub' y.2.2.2 x.2.2.2, hx.2])
  -- in the chart `β` is the discrepancy
  have htan : ∀ x a, fderiv ℝ (chartMap γ T e₁ e₂) x a ∈
      cotangentSphereTangent (chartMap γ T e₁ e₂ x) := fun x =>
    fderiv_mem_cotangentSphereTangent (hF.contDiff_chartMap.differentiable (by simp) x)
      (Eventually.of_forall fun y => (hF.chartMap_mem y).1)
  have hβeq : ∀ x a b, β x a b = conifoldDiscrepancy η (chartMap γ T e₁ e₂ x)
      ![fderiv ℝ (chartMap γ T e₁ e₂) x a, fderiv ℝ (chartMap γ T e₁ e₂) x b] := fun x a b => by
    have hp := hF.chartMap_snd_ne_zero x
    have h := hsum x a b
    rw [fderiv_fun_comp x ((contDiffAt_conifoldMap (hF.chartMap_mem x).1 hp).differentiableAt
      (by simp)) (hF.contDiff_chartMap.differentiable (by simp) x)] at h
    rw [conifoldDiscrepancy_tangent η (hF.chartMap_mem x).1 hp (htan x a) (htan x b), ← hΩeq]
    exact eq_sub_of_add_eq' h
  refine ⟨r, ε, C, T₁, Φ, hr, hr1, hε, hε', hC, himm, hinj, hΦs, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb,
    fun u hu x hy hz hs a b => ?_⟩
  rw [← hΩeq x, ← hΦη u hu x ⟨hy, hz⟩ hs a b]
  simp [hΩeq, hβeq]

end SkeinCount
