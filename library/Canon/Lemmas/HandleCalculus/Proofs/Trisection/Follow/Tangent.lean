/-
Fields with unit time component tangent to moving walls, in coordinates.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart

/-!
# Fields tangent to three moving walls

On a product of the time with a vector space let three functions `a, b, c` have transverse zero
levels at each time, and let `c` vanish where `a` and `b` do.  Then `c = k b + g a` locally, with
`k, g` nowhere zero, and some field with time component one is tangent to all three levels: it
leaves `a` fixed and changes `b` by a multiple of itself chosen so that `c` stays zero on its level.

## Main results

* `HandleCalculus.Trisect.exists_contDiffOn_mul`: division by a regular function near a zero;
* `HandleCalculus.Trisect.exists_mul_add_mul`: `c = k b + g a`;
* `HandleCalculus.Trisect.exists_tangent_walls`: the field of three walls;
* `HandleCalculus.Trisect.exists_tangent_wall`: the field of one wall.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace HandleCalculus.Trisect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function which vanishes on the zero level of a regular one is near each of its points
the product of this one with a function smooth on an open set. -/
theorem exists_contDiffOn_mul {f g : E → ℝ} {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfp : f p = 0)
    (hdf : fderiv ℝ f p ≠ 0) (hz : ∀ x ∈ U, f x = 0 → g x = 0) :
    ∃ (V : Set E) (q : E → ℝ), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ q V ∧
      ∀ x ∈ V, g x = q x * f x := by
  obtain ⟨q, hq, heq⟩ := DefiningQuotient.exists_contDiffAt_mul hU hp hf hg hfp hdf hz
  obtain ⟨W₀, hW₀, hpW₀, hqc⟩ := hq.contDiffOn' (m := 0) bot_le (fun h => absurd h (by simp))
  obtain ⟨W₁, hW₁sub, hW₁, hpW₁⟩ := eventually_nhds_iff.1 heq
  let W : Set E := (U ∩ fderiv ℝ f ⁻¹' {0}ᶜ) ∩ (W₀ ∩ W₁)
  have hW : IsOpen W :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      isOpen_compl_singleton).inter (hW₀.inter hW₁)
  have hqcont : ∀ x ∈ W₀, ContinuousAt q x := fun x hx =>
    (((hqc.continuousOn).mono (by simp)).continuousAt (hW₀.mem_nhds hx))
  refine ⟨W, q, hW, ⟨⟨hp, hdf⟩, hpW₀, hpW₁⟩, fun x hx => hx.1.1, fun x hx => ?_,
    fun x hx => hW₁sub x hx.2.2⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx.1.1)
  by_cases hf0 : f x = 0
  swap
  · refine ((hg.contDiffAt (hU.mem_nhds hx.1.1)).div hfx hf0).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hx, hfx.continuousAt.eventually_ne hf0] with y hy hy0
    show q y = g y / f y
    rw [hW₁sub y hy.2.2, mul_div_cancel_right₀ _ hy0]
  obtain ⟨q', hq', heq'⟩ := DefiningQuotient.exists_contDiffAt_mul hU hx.1.1 hf hg hf0 hx.1.2 hz
  obtain ⟨O, hO, hxO, hq'c⟩ := hq'.contDiffOn' (m := 0) bot_le (fun h => absurd h (by simp))
  refine hq'.congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hx, hO.mem_nhds hxO, heq'.eventually_nhds] with y hy hyO hy'
  have hne : (𝓝[{z | f z ≠ 0}] y).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_frequently]
    intro h0
    exact hy.1.2 (by
      rw [(show f =ᶠ[𝓝 y] fun _ => (0 : ℝ) from h0.mono fun z hz => not_not.1 hz).fderiv_eq,
        fderiv_fun_const]
      rfl)
  refine tendsto_nhds_unique_of_eventuallyEq ((hqcont y hy.2.1).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z | f z ≠ 0})))
    ((((hq'c.continuousOn).mono (by simp)).continuousAt (hO.mem_nhds hyO)).tendsto.mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hy), mem_nhdsWithin_of_mem_nhds hy',
    self_mem_nhdsWithin] with z hzW hz' hz0
  exact mul_right_cancel₀ hz0 ((hW₁sub z hzW.2.2).symm.trans hz')

omit [FiniteDimensional ℝ E] in
/-- Two independent functionals have dual vectors. -/
theorem exists_dual_of_linearIndependent_pair {A B : E →L[ℝ] ℝ}
    (h : LinearIndependent ℝ ![A, B]) :
    ∃ w v, A w = 1 ∧ B w = 0 ∧ A v = 0 ∧ B v = 1 := by
  rw [LinearIndependent.pair_iff] at h
  obtain ⟨w, hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h0
    have := h 1 0 (by ext z; simp [h0 z])
    simp at this
  obtain ⟨v, hv, hBv⟩ : ∃ v, A v = 0 ∧ B v ≠ 0 := by
    by_contra! h0
    have := h (-B w / A w) 1 (by
      ext z
      have := h0 (z - (A z / A w) • w) (by simp [field])
      simp at this ⊢
      field_simp at this ⊢
      linarith)
    simp at this
  refine ⟨(A w)⁻¹ • w - (B w / (A w * B v)) • v, (B v)⁻¹ • v, ?_, ?_, ?_, ?_⟩ <;>
    simp [hv, hw, hBv]
  field_simp
  ring

/-- A function which vanishes where two transverse ones do is a combination of them. -/
theorem exists_mul_add_mul {a b c : E → ℝ} {T : Set E} (hT : IsOpen T) {z₀ : E} (hz₀ : z₀ ∈ T)
    (ha : ContDiffOn ℝ ∞ a T) (hb : ContDiffOn ℝ ∞ b T) (hc : ContDiffOn ℝ ∞ c T)
    (ha0 : a z₀ = 0) (hb0 : b z₀ = 0)
    (hab : LinearIndependent ℝ ![fderiv ℝ a z₀, fderiv ℝ b z₀])
    (hz : ∀ z ∈ T, a z = 0 → b z = 0 → c z = 0) :
    ∃ (V : Set E) (k g : E → ℝ), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ T ∧ ContDiffOn ℝ ∞ k V ∧
      ContDiffOn ℝ ∞ g V ∧ ∀ z ∈ V, c z = k z * b z + g z * a z := by
  obtain ⟨w, v, hw, -, hv, hBv⟩ := exists_dual_of_linearIndependent_pair hab
  set L := fderiv ℝ a z₀
  let Φ : E → E := fun z => z + (a z - L z) • w
  have hΦ : ContDiffOn ℝ ∞ Φ T :=
    contDiffOn_id.add ((ha.sub L.contDiff.contDiffOn).smul contDiffOn_const)
  have hLΦ : ∀ z, L (Φ z) = a z := fun z => by simp [Φ, hw]
  have hdΦ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) z₀ := by
    refine ((hasFDerivAt_id z₀).add ((((ha.contDiffAt (hT.mem_nhds hz₀)).differentiableAt
      (by simp)).hasFDerivAt.sub L.hasFDerivAt).smul_const w)).congr_fderiv ?_
    ext z
    simp [L]
  obtain ⟨ψ, hψ₀, hψT, hψe, hψs, hψi⟩ :=
    Canon.exists_smoothChart hT hΦ hz₀ (by rw [hdΦ.fderiv]; exact bijective_id)
  set ρ : E → E := fun z => ψ z - a z • w
  let T₁ : Set E := ψ.source ∩ ρ ⁻¹' ψ.target
  have hρ : ContDiffOn ℝ ∞ ρ ψ.source := hψs.sub ((ha.mono hψT).smul contDiffOn_const)
  have hT₁ : IsOpen T₁ := hρ.continuousOn.isOpen_inter_preimage ψ.open_source ψ.open_target
  have hρ₀ : ρ z₀ = ψ z₀ := by simp [ρ, ha0]
  have hz₁ : z₀ ∈ T₁ := ⟨hψ₀, by simp [hρ₀, ψ.map_source hψ₀]⟩
  let π : E → E := fun z => ψ.symm (ρ z)
  have hπT : ∀ z ∈ T₁, π z ∈ T := fun z hz => hψT (ψ.map_target hz.2)
  have hπs : ContDiffOn ℝ ∞ π T₁ := hψi.comp (hρ.mono inter_subset_left) fun z hz => hz.2
  have hπfix : ∀ z ∈ T₁, a z = 0 → π z = z := fun z hz h0 => by
    simp [π, ρ, h0, ψ.left_inv hz.1]
  have hπa : ∀ z ∈ T₁, a (π z) = 0 := fun z hz => by
    rw [← hLΦ, ← hψe (ψ.map_target hz.2), ψ.right_inv hz.2]
    simp [ρ, hψe hz.1, hLΦ, hw]
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) z₀ :=
    hdΦ.congr_of_eventuallyEq (eventually_of_mem (ψ.open_source.mem_nhds hψ₀) fun z hz => hψe hz)
  have hπd : HasFDerivAt π (ContinuousLinearMap.id ℝ E - L.smulRight w) z₀ := by
    have hρd : HasFDerivAt ρ (ContinuousLinearMap.id ℝ E - L.smulRight w) z₀ :=
      hψd.sub ((((ha.contDiffAt (hT.mem_nhds hz₀)).differentiableAt
        (by simp)).hasFDerivAt).smul_const w)
    have hi : HasFDerivAt ψ.symm (ContinuousLinearMap.id ℝ E) (ρ z₀) := by
      rw [hρ₀]
      refine ψ.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ E) (ψ.map_source hψ₀) ?_
      rwa [ψ.left_inv hψ₀]
    have := hi.comp z₀ hρd
    rwa [ContinuousLinearMap.id_comp] at this
  have hπz : π z₀ = z₀ := hπfix z₀ hz₁ ha0
  have hbπd : fderiv ℝ (b ∘ π) z₀ ≠ 0 := fun h => by
    have hb' : HasFDerivAt b (fderiv ℝ b z₀) (π z₀) := by
      rw [hπz]
      exact ((hb.contDiffAt (hT.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
    rw [(hb'.comp z₀ hπd).fderiv] at h
    have := DFunLike.congr_fun h v
    simp [hv, hBv] at this
  obtain ⟨V₁, k, hV₁, hzV₁, hV₁T, hk, hk'⟩ := exists_contDiffOn_mul hT₁ hz₁
    (hb.comp hπs hπT) (hc.comp hπs hπT) (by simp [hπz, hb0]) hbπd
    (fun z hz' h0 => hz _ (hπT z hz') (hπa z hz') h0)
  have hV₁T' : V₁ ⊆ T := fun z hz => hψT (hV₁T hz).1
  obtain ⟨V, g, hV, hzV, hVV, hg, hg'⟩ := exists_contDiffOn_mul hV₁ hzV₁ (ha.mono hV₁T')
    ((hc.mono hV₁T').sub (hk.mul (hb.mono hV₁T'))) ha0
    (fun h => by simp [L, h] at hw)
    (fun z hz' h0 => by
      have := hk' z hz'
      simp only [Function.comp_apply, hπfix z (hV₁T hz') h0] at this
      simp [this])
  refine ⟨V, k, g, hV, hzV, hVV.trans hV₁T', hk.mono hVV, hg, fun z hz' => ?_⟩
  have := hg' z hz'
  linarith

omit [FiniteDimensional ℝ E] in
/-- A moving regular level has a field with time component one tangent to it. -/
theorem exists_tangent_wall {f : ℝ × E → ℝ} {T : Set (ℝ × E)} (hT : IsOpen T) {z₀ : ℝ × E}
    (hz₀ : z₀ ∈ T) (hf : ContDiffOn ℝ ∞ f T)
    (hd : (fderiv ℝ f z₀).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ∃ (V : Set (ℝ × E)) (β : ℝ × E → E), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ T ∧ ContDiffOn ℝ ∞ β V ∧
      ∀ z ∈ V, fderiv ℝ f z (1, β z) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ f z₀ (0, w) ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext fun w => h w)
  have hd' : ContDiffOn ℝ ∞ (fderiv ℝ f) T := hf.fderiv_of_isOpen hT (by simp)
  let V : Set (ℝ × E) := T ∩ (fun z => fderiv ℝ f z (0, w)) ⁻¹' {0}ᶜ
  refine ⟨V, fun z => (-fderiv ℝ f z (1, 0) / fderiv ℝ f z (0, w)) • w,
    (hd'.continuousOn.clm_apply continuousOn_const).isOpen_inter_preimage hT
      isOpen_compl_singleton, ⟨hz₀, hw⟩, inter_subset_left,
    (((hd'.mono inter_subset_left).clm_apply contDiffOn_const).neg.div
      ((hd'.mono inter_subset_left).clm_apply contDiffOn_const) fun z hz => hz.2).smul
        contDiffOn_const, fun z hz => ?_⟩
  set r := -fderiv ℝ f z (1, 0) / fderiv ℝ f z (0, w) with hr
  rw [show ((1 : ℝ), r • w) = ((1 : ℝ), (0 : E)) + r • ((0 : ℝ), w) by simp]
  rw [map_add, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hz.2]
  ring

/-- Three moving walls, pairwise transverse, the third vanishing where the others do, have a field
with time component one tangent to all. -/
theorem exists_tangent_walls {a b c : ℝ × E → ℝ} {T : Set (ℝ × E)} (hT : IsOpen T) {z₀ : ℝ × E}
    (hz₀ : z₀ ∈ T) (ha : ContDiffOn ℝ ∞ a T) (hb : ContDiffOn ℝ ∞ b T) (hc : ContDiffOn ℝ ∞ c T)
    (ha0 : a z₀ = 0) (hb0 : b z₀ = 0)
    (hab : LinearIndependent ℝ ![(fderiv ℝ a z₀).comp (ContinuousLinearMap.inr ℝ ℝ E),
      (fderiv ℝ b z₀).comp (ContinuousLinearMap.inr ℝ ℝ E)])
    (hbc : LinearIndependent ℝ ![(fderiv ℝ b z₀).comp (ContinuousLinearMap.inr ℝ ℝ E),
      (fderiv ℝ c z₀).comp (ContinuousLinearMap.inr ℝ ℝ E)])
    (hac : LinearIndependent ℝ ![(fderiv ℝ a z₀).comp (ContinuousLinearMap.inr ℝ ℝ E),
      (fderiv ℝ c z₀).comp (ContinuousLinearMap.inr ℝ ℝ E)])
    (hz : ∀ z ∈ T, a z = 0 → b z = 0 → c z = 0) :
    ∃ (V : Set (ℝ × E)) (β : ℝ × E → E), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ T ∧ ContDiffOn ℝ ∞ β V ∧
      ∀ z ∈ V, fderiv ℝ a z (1, β z) = 0 ∧ (b z = 0 → fderiv ℝ b z (1, β z) = 0) ∧
        (c z = 0 → fderiv ℝ c z (1, β z) = 0) := by
  obtain ⟨w₁, w₂, h11, -, h12, h22⟩ := exists_dual_of_linearIndependent_pair hab
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.inr_apply] at h11 h12 h22
  have hab' : LinearIndependent ℝ ![fderiv ℝ a z₀, fderiv ℝ b z₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact LinearIndependent.pair_iff.1 hab s t (by rw [← ContinuousLinearMap.smul_comp,
      ← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.add_comp, h]; rfl)
  obtain ⟨V₀, k, g, hV₀, hzV₀, hV₀T, hk, hg, he⟩ :=
    exists_mul_add_mul hT hz₀ ha hb hc ha0 hb0 hab' hz
  have hder : ∀ z ∈ V₀, fderiv ℝ c z = k z • fderiv ℝ b z + b z • fderiv ℝ k z +
      (g z • fderiv ℝ a z + a z • fderiv ℝ g z) := fun z hz => by
    have hd : ∀ {f : ℝ × E → ℝ}, ContDiffOn ℝ ∞ f V₀ → HasFDerivAt f (fderiv ℝ f z) z :=
      fun hf => ((hf.contDiffAt (hV₀.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact ((((hd hk).mul (hd (hb.mono hV₀T))).add ((hd hg).mul (hd (ha.mono hV₀T))))
      |>.congr_of_eventuallyEq (eventually_of_mem (hV₀.mem_nhds hz) he)).fderiv
  have hC : (fderiv ℝ c z₀).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      k z₀ • (fderiv ℝ b z₀).comp (ContinuousLinearMap.inr ℝ ℝ E) +
        g z₀ • (fderiv ℝ a z₀).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    rw [hder z₀ hzV₀, ha0, hb0]
    ext x
    simp
  have hk0 : k z₀ ≠ 0 := fun h => by
    have := LinearIndependent.pair_iff.1 hac (g z₀) (-1) (by rw [hC, h]; simp)
    simp at this
  have hg0 : g z₀ ≠ 0 := fun h => by
    have := LinearIndependent.pair_iff.1 hbc (k z₀) (-1) (by rw [hC, h]; simp)
    simp at this
  let P : ℝ × E → (ℝ × E →L[ℝ] ℝ) := fun z => fderiv ℝ a z
  let Θ : ℝ × E → (ℝ × E →L[ℝ] ℝ) := fun z =>
    (g z * k z) • fderiv ℝ b z - b z • (k z • fderiv ℝ g z - g z • fderiv ℝ k z)
  have hP : ContDiffOn ℝ ∞ P V₀ := (ha.fderiv_of_isOpen hT (by simp)).mono hV₀T
  have hΘ : ContDiffOn ℝ ∞ Θ V₀ :=
    ((hg.mul hk).smul ((hb.fderiv_of_isOpen hT (by simp)).mono hV₀T)).sub ((hb.mono hV₀T).smul
      ((hk.smul (hg.fderiv_of_isOpen hV₀ (by simp))).sub
        (hg.smul (hk.fderiv_of_isOpen hV₀ (by simp)))))
  have hap : ∀ {Q : ℝ × E → (ℝ × E →L[ℝ] ℝ)}, ContDiffOn ℝ ∞ Q V₀ → ∀ u : ℝ × E,
      ContDiffOn ℝ ∞ (fun z => Q z u) V₀ := fun hQ u => hQ.clm_apply contDiffOn_const
  let e : ℝ × E := (1, 0)
  let u₁ : ℝ × E := (0, w₁)
  let u₂ : ℝ × E := (0, w₂)
  let D : ℝ × E → ℝ := fun z => P z u₁ * Θ z u₂ - P z u₂ * Θ z u₁
  have hD : ContDiffOn ℝ ∞ D V₀ :=
    ((hap hP u₁).mul (hap hΘ u₂)).sub ((hap hP u₂).mul (hap hΘ u₁))
  let x₁ : ℝ × E → ℝ := fun z => (P z u₂ * Θ z e - P z e * Θ z u₂) / D z
  let x₂ : ℝ × E → ℝ := fun z => (P z e * Θ z u₁ - P z u₁ * Θ z e) / D z
  let V : Set (ℝ × E) := V₀ ∩ (fun z => (D z, g z * k z)) ⁻¹' ({0}ᶜ ×ˢ {0}ᶜ)
  have hV : IsOpen V := (hD.continuousOn.prodMk (hg.mul hk).continuousOn).isOpen_inter_preimage hV₀
    (isOpen_compl_singleton.prod isOpen_compl_singleton)
  have hD0 : D z₀ ≠ 0 := by
    simp [D, P, Θ, u₁, u₂, hb0, h11, h12, h22, hg0, hk0]
  have hx₁ : ContDiffOn ℝ ∞ x₁ V := ((((hap hP u₂).mul (hap hΘ e)).sub
    ((hap hP e).mul (hap hΘ u₂))).mono inter_subset_left).div (hD.mono inter_subset_left)
      fun z hz => hz.2.1
  have hx₂ : ContDiffOn ℝ ∞ x₂ V := ((((hap hP e).mul (hap hΘ u₁)).sub
    ((hap hP u₁).mul (hap hΘ e))).mono inter_subset_left).div (hD.mono inter_subset_left)
      fun z hz => hz.2.1
  refine ⟨V, fun z => x₁ z • w₁ + x₂ z • w₂, hV, ⟨hzV₀, hD0, mul_ne_zero hg0 hk0⟩,
    inter_subset_left.trans hV₀T, (hx₁.smul contDiffOn_const).add (hx₂.smul contDiffOn_const),
    fun z hz' => ?_⟩
  set u : ℝ × E := (1, x₁ z • w₁ + x₂ z • w₂)
  have hu : u = e + x₁ z • u₁ + x₂ z • u₂ := by simp [u, e, u₁, u₂]
  have hDz : D z ≠ 0 := hz'.2.1
  have hgk : g z * k z ≠ 0 := hz'.2.2
  have h1 : P z u = 0 := by
    simp only [hu, map_add, map_smul, smul_eq_mul, x₁, x₂]
    field_simp
    simp only [D]
    ring
  have h2 : Θ z u = 0 := by
    simp only [hu, map_add, map_smul, smul_eq_mul, x₁, x₂]
    field_simp
    simp only [D]
    ring
  simp only [Θ, sub_apply, smul_apply, smul_eq_mul] at h2
  have h1' : fderiv ℝ a z u = 0 := h1
  refine ⟨h1', fun hbz => ?_, fun hcz => ?_⟩
  · rw [hbz, zero_mul, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hgk
  · rw [hder z hz'.1]
    simp only [add_apply, smul_apply, smul_eq_mul, h1']
    have hcz' := he z hz'.1
    rw [hcz] at hcz'
    refine (mul_eq_zero.1 (?_ : g z * k z * _ = 0)).resolve_left hgk
    linear_combination k z * h2 - (k z * fderiv ℝ g z u) * hcz'

end HandleCalculus.Trisect

end
