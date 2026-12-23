/-
The family of targets with the same two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus

/-!
# The family of targets with the same two ends

The scalings of targets that agree with invariant targets where the covectors are small and where
they are large are, together with these two ends, a family in the sense of compactness, if the
targets are a compact set: when the scale tends to zero or to infinity the scaled targets tend to
the ends.

## Main results

* `KnotContact.Compactness.tendstoSmoothlyOn_family`: smooth families of maps.
* `KnotContact.Compactness.TendstoTarget.scale_tendsto`: scalings of targets that converge.
* `KnotContact.Compactness.Target.isFamily_of_forall_isTwoEnded`: the family.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivatives of the members of a smooth family. -/
theorem iteratedFDeriv_family {P : ℝ → E → F} {U : Set ℝ} {D : Set E} (hU : IsOpen U)
    (hD : IsOpen D) (h : ContDiffOn ℝ ∞ (fun x : ℝ × E => P x.1 x.2) (U ×ˢ D)) {t : ℝ} (ht : t ∈ U)
    {y : E} (hy : y ∈ D) (k : ℕ) : iteratedFDeriv ℝ k (P t) y =
      (iteratedFDeriv ℝ k (fun x : ℝ × E => P x.1 x.2) (t, y)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
  set s := (fun x : ℝ × E => (t, (0 : E)) + x) ⁻¹' (U ×ˢ D)
  have hs : IsOpen s := (hU.prod hD).preimage (by fun_prop)
  have hy' : ContinuousLinearMap.inr ℝ ℝ E y ∈ s :=
    show (t, (0 : E)) + (0, y) ∈ U ×ˢ D by simpa using ⟨ht, hy⟩
  have hs' := hs.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
  have h1 := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right
    (f := fun x => (fun x : ℝ × E => P x.1 x.2) ((t, (0 : E)) + x)) (s := s)
    (h.comp (contDiff_const.add contDiff_id).contDiffOn fun x hx => hx) hs.uniqueDiffOn
    hs'.uniqueDiffOn (x := y) hy' (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hs' hy', iteratedFDerivWithin_of_isOpen k hs hy'] at h1
  have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x : ℝ × E => P x.1 x.2) k (t, (0 : E))
    (ContinuousLinearMap.inr ℝ ℝ E y)
  beta_reduce at h1 h2
  rw [h2] at h1
  simpa [Function.comp_def] using h1

/-- The members of a smooth family converge with all derivatives. -/
theorem tendstoSmoothlyOn_family {P : ℝ → E → F} {U : Set ℝ} {D : Set E} (hU : IsOpen U)
    (hD : IsOpen D) (h : ContDiffOn ℝ ∞ (fun x : ℝ × E => P x.1 x.2) (U ×ˢ D)) {t : ℕ → ℝ} {a : ℝ}
    (ha : a ∈ U) (ht : Tendsto t atTop (𝓝 a)) :
    TendstoSmoothlyOn univ D (fun n => P (t n)) (P a) := by
  intro k
  have h1 : ContinuousOn (fun x : ℝ × E => iteratedFDeriv ℝ k (P x.1) x.2) (U ×ˢ D) := by
    refine ContinuousOn.congr (f := fun x : ℝ × E =>
      (iteratedFDeriv ℝ k (fun x : ℝ × E => P x.1 x.2) x).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ E) ?_ fun x hx =>
          iteratedFDeriv_family hU hD h hx.1 hx.2 k
    refine (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := F)
      fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E).continuous.comp_continuousOn ?_
    exact ((h.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      (hU.prod hD).uniqueDiffOn).congr fun x hx =>
        (iteratedFDerivWithin_of_isOpen k (hU.prod hD) hx).symm)
  simp only [iteratedFDerivWithin_univ, inter_univ]
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hax : U ×ˢ D ∈ 𝓝 (a, x) := (hU.prod hD).mem_nhds ⟨ha, hx⟩
  have h2 := (h1.continuousAt hax).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  rw [nhds_prod_eq] at h2
  obtain ⟨A, hA, B, hB, h3⟩ := Filter.eventually_prod_iff.1 h2
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hB, (ht.eventually hA).mono fun n hn y hy => ?_⟩
  have h4 := dist_triangle_right (iteratedFDeriv ℝ k (P a) y) (iteratedFDeriv ℝ k (P (t n)) y)
    (iteratedFDeriv ℝ k (P a) x)
  have h5 : dist _ _ < ε / 2 := h3 hn hy
  have h6 : dist _ _ < ε / 2 := h3 hA.self_of_nhds hy
  linarith

/-- Maps that agree with `g` near each point in the end converge to it with all derivatives. -/
theorem tendstoSmoothlyOn_of_eventually {f : ℕ → E → F} {g : E → F} {D : Set E}
    (h : ∀ x ∈ D, ∃ O ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (f n) g O) : TendstoSmoothlyOn univ D f g := by
  intro k U hU x hx
  obtain ⟨O, hO, h⟩ := h x hx.1
  refine ⟨interior O, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hO),
    h.mono fun n hn y hy => ?_⟩
  have h1 : f n =ᶠ[𝓝 y] g := hn.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hy)
  beta_reduce
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, (h1.iteratedFDeriv ℝ k).eq_of_nhds]
  exact refl_mem_uniformity hU

/-- Convergence with all derivatives concerns only the values on the open set. -/
theorem TendstoSmoothlyOn.congr {f f' : ℕ → E → F} {g : E → F} {D : Set E}
    (h : TendstoSmoothlyOn univ D f g) (hD : IsOpen D) (hf : ∀ n, EqOn (f n) (f' n) D) :
    TendstoSmoothlyOn univ D f' g := fun k => (h k).congr fun n x hx => by
  have h1 : f n =ᶠ[𝓝 x] f' n := (hf n).eventuallyEq_of_mem (hD.mem_nhds hx.1)
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, (h1.iteratedFDeriv ℝ k).eq_of_nhds]

end General

namespace Target

variable {T T₀ T₁ : Target} {A₀ A₁ : Set Phase} {c : ℝ}

private theorem contDiff_fibreScaling : ContDiff ℝ ∞ fibreScaling := by
  have h : fibreScaling = fun c => fibreScaling 0 + c • (ContinuousLinearMap.inr ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ Space Space) := by
    exact funext fun c => ContinuousLinearMap.ext fun v =>
      Prod.ext (by simp [fibreScaling]) (by simp [fibreScaling])
  rw [h]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem contDiff_scaleFibre :
    ContDiff ℝ ∞ fun y : ℝ × Phase => scaleFibre y.1 y.2 :=
  contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)

/-- The scalings of a target depend smoothly on the scale. -/
theorem contDiffOn_scale (hT : ContDiffOn ℝ ∞ T.acs punctured)
    (hT' : ContDiffOn ℝ ∞ T.weight punctured) :
    ContDiffOn ℝ ∞ (fun y : ℝ × Phase => (T.scale y.1).acs y.2) (Ioi 0 ×ˢ punctured) ∧
      ContDiffOn ℝ ∞ (fun y : ℝ × Phase => (T.scale y.1).weight y.2) (Ioi 0 ×ˢ punctured) := by
  have hm : MapsTo (fun y : ℝ × Phase => scaleFibre y.1 y.2) (Ioi 0 ×ˢ punctured) punctured :=
    fun y hy => smul_ne_zero (ne_of_gt hy.1) hy.2
  refine ⟨?_, contDiff_fst.contDiffOn.mul (hT'.comp contDiff_scaleFibre.contDiffOn hm)⟩
  exact (contDiff_fibreScaling.comp_contDiffOn (contDiff_fst.contDiffOn.inv fun y hy =>
    ne_of_gt hy.1)).clm_comp ((hT.comp contDiff_scaleFibre.contDiffOn hm).clm_comp
      (contDiff_fibreScaling.comp contDiff_fst).contDiffOn)

theorem fibreScaling_inv_apply (hc : c ≠ 0) (v : Phase) :
    fibreScaling c (fibreScaling c⁻¹ v) = v := by
  rw [fibreScaling_apply, fibreScaling_apply, scaleFibre_scaleFibre, mul_inv_cancel₀ hc]
  simp [scaleFibre]

/-- Where `T` agrees with an invariant target, so do its scalings. -/
theorem scale_eq_of_mem {T' : Target} (hT' : (T'.scale c).IsSame T') {A : Set Phase}
    (hA : EqOn T.acs T'.acs A ∧ EqOn T.weight T'.weight A) {x : Phase} (hx : x ∈ punctured)
    (hxA : scaleFibre c x ∈ A) :
    (T.scale c).acs x = T'.acs x ∧ (T.scale c).weight x = T'.weight x := by
  rw [← hT'.1 hx, ← hT'.2 hx]
  simp only [Target.scale, hA.1 hxA, hA.2 hxA, and_self]

/-- The scalings of targets that agree with an end tend to this end if the scale does. -/
theorem tendstoTarget_of_mem {T' : Target} {A : Set Phase} {T S : ℕ → Target} {c : ℕ → ℝ}
    (hA : ∀ n, EqOn (T n).acs T'.acs A ∧ EqOn (T n).weight T'.weight A)
    (hS : ∀ n, (S n).IsSame ((T n).scale (c n))) (hT' : ∀ n, (T'.scale (c n)).IsSame T')
    (h : ∀ x ∈ punctured, ∃ O ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ O, scaleFibre (c n) y ∈ A) :
    TendstoTarget S T' := by
  refine ⟨tendstoSmoothlyOn_of_eventually fun x hx => ?_,
    tendstoSmoothlyOn_of_eventually fun x hx => ?_⟩ <;>
  · obtain ⟨O, hO, h⟩ := h x hx
    refine ⟨O ∩ punctured, inter_mem hO (isOpen_punctured.mem_nhds hx), h.mono fun n hn y hy => ?_⟩
    have h1 := scale_eq_of_mem (hT' n) (hA n) hy.2 (hn y hy.1)
    first
    | exact ((hS n).1 hy.2).trans h1.1
    | exact ((hS n).2 hy.2).trans h1.2

/-- Scalings of targets that converge. -/
theorem _root_.KnotContact.Compactness.TendstoTarget.scale_tendsto {T : ℕ → Target} {T' : Target}
    (h : TendstoTarget T T')
    (hT : ∀ n, ContDiffOn ℝ ∞ (T n).acs punctured ∧ ContDiffOn ℝ ∞ (T n).weight punctured)
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured ∧ ContDiffOn ℝ ∞ T'.weight punctured) {c : ℕ → ℝ} {a : ℝ}
    (hc : ∀ n, c n ≠ 0) (ha : a ≠ 0) (hca : Tendsto c atTop (𝓝 a)) :
    TendstoTarget (fun n => (T n).scale (c n)) (T'.scale a) := by
  have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℝ → Phase → F}
      (hP : ContDiff ℝ ∞ fun y : ℝ × Phase => P y.1 y.2) {t : ℕ → ℝ} {b : ℝ}
      (ht : Tendsto t atTop (𝓝 b)) : IsSmoothLimit punctured (fun n => P (t n)) (P b) :=
    ⟨isOpen_punctured, fun n => (hP.comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
      (hP.comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
      tendstoSmoothlyOn_family isOpen_univ isOpen_punctured hP.contDiffOn (mem_univ b) ht⟩
  have hs := key contDiff_scaleFibre hca
  have hm (c : ℝ) (hc : c ≠ 0) : MapsTo (scaleFibre c) punctured punctured :=
    fun x hx => smul_ne_zero hc hx
  have hB {t : ℕ → ℝ} {b : ℝ} (ht : Tendsto t atTop (𝓝 b)) :=
    key (P := fun t _ => fibreScaling t) (contDiff_fibreScaling.comp contDiff_fst) ht
  have h1 : IsSmoothLimit punctured (fun n => (T n).acs) T'.acs :=
    ⟨isOpen_punctured, fun n => (hT n).1, hT'.1, h.1⟩
  have h2 : IsSmoothLimit punctured (fun n => (T n).weight) T'.weight :=
    ⟨isOpen_punctured, fun n => (hT n).2, hT'.2, h.2⟩
  exact ⟨((hB (hca.inv₀ ha)).clm_comp ((h1.comp hs (fun n => hm _ (hc n)) (hm a ha)).clm_comp
      (hB hca))).tendsto,
    (((key (P := fun t _ => t) contDiff_fst hca).prodMk (h2.comp hs (fun n => hm _ (hc n))
      (hm a ha))).comp_left (g := fun y : ℝ × ℝ => y.1 * y.2) contDiff_mul).tendsto⟩

/-- The members of the family of the targets in `𝒮` with the ends `T₀` and `T₁`. -/
theorem mem_union_family {𝒮 : Set Target} {S : Target} :
    S ∈ {S | S.IsSame T₀ ∨ S.IsSame T₁} ∪ ⋃ T ∈ 𝒮, T.family T₀ T₁ ↔
      S.IsSame T₀ ∨ S.IsSame T₁ ∨ ∃ T ∈ 𝒮, ∃ c : ℝ, 0 < c ∧ S.IsSame (T.scale c) := by
  simp only [family, mem_union, mem_ofPred_eq, mem_iUnion₂, exists_prop]
  grind

/-- **The family of targets with the same two ends.** -/
theorem isFamily_of_forall_isTwoEnded {𝒮 : Set Target} (h₀ : IsFamily {S | S.IsSame T₀})
    (h₁ : IsFamily {S | S.IsSame T₁}) (hT : ∀ T ∈ 𝒮, T.IsTwoEnded T₀ T₁ A₀ A₁)
    (hlim : ∀ T : ℕ → Target, (∀ n, T n ∈ 𝒮) → ∃ T' ∈ 𝒮, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoTarget (fun n => T (φ n)) T') :
    IsFamily ({S | S.IsSame T₀ ∨ S.IsSame T₁} ∪ ⋃ T ∈ 𝒮, T.family T₀ T₁) where
  contDiffOn_acs S hS := by
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact h₀.contDiffOn_acs S h
    · exact h₁.contDiffOn_acs S h
    · exact ((contDiffOn_scale (hT T hT𝒮).contDiffOn_acs (hT T hT𝒮).contDiffOn_weight).1.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨hc, hx⟩).congr h.1
  contDiffOn_weight S hS := by
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact h₀.contDiffOn_weight S h
    · exact h₁.contDiffOn_weight S h
    · exact ((contDiffOn_scale (hT T hT𝒮).contDiffOn_acs (hT T hT𝒮).contDiffOn_weight).2.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨hc, hx⟩).congr h.2
  apply_apply S hS x hx v := by
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact h₀.apply_apply S h x hx v
    · exact h₁.apply_apply S h x hx v
    · rw [h.1 hx]
      show fibreScaling c⁻¹ (T.acs _ (fibreScaling c (fibreScaling c⁻¹ (T.acs _ _)))) = -v
      rw [fibreScaling_inv_apply hc.ne', (hT T hT𝒮).apply_apply _ (smul_ne_zero hc.ne' hx), map_neg]
      exact congrArg Neg.neg (scaleFibre_inv_scaleFibre hc.ne' v)
  liouvillePairing_pos S hS x hx v hv := by
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact h₀.liouvillePairing_pos S h x hx v hv
    · exact h₁.liouvillePairing_pos S h x hx v hv
    · rw [h.1 hx]
      have h1 := (hT T hT𝒮).liouvillePairing_pos (scaleFibre c x) (smul_ne_zero hc.ne' hx)
        (fibreScaling c v) fun h0 => hv (by
          rw [← scaleFibre_inv_scaleFibre hc.ne' v, ← fibreScaling_apply, ← fibreScaling_apply, h0,
            map_zero])
      set w := T.acs (scaleFibre c x) (fibreScaling c v)
      have h2 : liouvillePairing v (fibreScaling c⁻¹ w) =
          c⁻¹ * liouvillePairing (fibreScaling c v) w := by
        simp only [liouvillePairing, fibreScaling_apply, scaleFibre, real_inner_smul_left]
        field_simp
      exact h2 ▸ mul_pos (inv_pos.2 hc) h1
  area_nonneg S hS x hx v := by
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact h₀.area_nonneg S h x hx v
    · exact h₁.area_nonneg S h x hx v
    · have hx' : scaleFibre c x ∈ punctured := smul_ne_zero hc.ne' hx
      rw [h.1 hx, h.area_eq hx, area_scale (((hT T hT𝒮).contDiffOn_weight.differentiableOn
        (by simp)).differentiableAt (isOpen_punctured.mem_nhds hx'))]
      show 0 ≤ T.area _ _ (fibreScaling c (fibreScaling c⁻¹ (T.acs _ _)))
      rw [fibreScaling_inv_apply hc.ne']
      exact (hT T hT𝒮).area_nonneg _ hx' _
  scale_mem S hS d hd := by
    refine mem_union_family.2 ?_
    rcases mem_union_family.1 hS with h | h | ⟨T, hT𝒮, c, hc, h⟩
    · exact .inl (h₀.scale_mem S h d hd)
    · exact .inr (.inl (h₁.scale_mem S h d hd))
    · exact .inr (.inr ⟨T, hT𝒮, c * d, mul_pos hc hd, scale_scale T c d ▸ h.scale hd.ne'⟩)
  exists_limit := by
    intro S hS
    simp only [mem_union_family] at hS ⊢
    rcases frequently_or_distrib.1 (Frequently.of_forall hS (f := atTop)) with h | h
    · obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
      exact ⟨T₀, .inl (.refl T₀), φ, hφ, tendstoTarget_of_isSame h⟩
    rcases frequently_or_distrib.1 h with h | h
    · obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
      exact ⟨T₁, .inr (.inl (.refl T₁)), φ, hφ, tendstoTarget_of_isSame h⟩
    obtain ⟨φ, T, c, T', a, hφ, hT𝒮, hT', hTT', hc, ha, h⟩ : ∃ (φ : ℕ → ℕ) (T : ℕ → Target)
        (c : ℕ → ℝ) (T' : Target) (a : ENNReal), StrictMono φ ∧ (∀ n, T n ∈ 𝒮) ∧ T' ∈ 𝒮 ∧
          TendstoTarget T T' ∧ (∀ n, 0 < c n) ∧
            Tendsto (fun n => ENNReal.ofReal (c n)) atTop (𝓝 a) ∧
              ∀ n, (S (φ n)).IsSame ((T n).scale (c n)) := by
      obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
      choose T hT𝒮 c hc h using h
      obtain ⟨T', hT', χ, hχ, hTT'⟩ := hlim T hT𝒮
      obtain ⟨a, ψ, hψ, ha⟩ := CompactSpace.tendsto_subseq fun n => ENNReal.ofReal (c (χ n))
      exact ⟨_, _, _, T', a, hφ.comp (hχ.comp hψ), fun n => hT𝒮 _, hT',
        ⟨hTT'.1.comp hψ.tendsto_atTop, hTT'.2.comp hψ.tendsto_atTop⟩, fun n => hc _, ha,
          fun n => h _⟩
    obtain ⟨r, r', hr, hsize⟩ := (hT T' hT').exists_size
    have hinv₀ (n) : (T₀.scale (c n)).IsSame T₀ := h₀.scale_mem T₀ (.refl T₀) _ (hc n)
    have hinv₁ (n) : (T₁.scale (c n)).IsSame T₁ := h₁.scale_mem T₁ (.refl T₁) _ (hc n)
    have hnorm (n) (y : Phase) : ‖(scaleFibre (c n) y).2‖ = c n * ‖y.2‖ :=
      (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (hc n).le])
    rcases eq_or_ne a ⊤ with rfl | htop
    · refine ⟨T₁, .inr (.inl (.refl T₁)), φ, hφ,
        tendstoTarget_of_mem (fun n => (hT _ (hT𝒮 n)).upper) h hinv₁ fun x hx => ?_⟩
      have hx0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
      refine ⟨punctured ∩ {y | ‖x.2‖ / 2 < ‖y.2‖}, inter_mem (isOpen_punctured.mem_nhds hx)
        ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds (half_lt_self hx0)), ?_⟩
      filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.1 ha (Real.toNNReal (r' / (‖x.2‖ / 2)))]
        with n hn y hy
      refine (hsize _ (smul_ne_zero (hc n).ne' hy.1)).2 ?_
      have h2 : r' / (‖x.2‖ / 2) < c n := lt_of_not_ge fun h3 =>
        hn.not_ge (ENNReal.ofReal_le_ofReal h3)
      rw [hnorm]
      rw [div_lt_iff₀ (half_pos hx0)] at h2
      exact h2.le.trans (mul_le_mul_of_nonneg_left (le_of_lt hy.2) (hc n).le)
    have ha' : Tendsto c atTop (𝓝 a.toReal) :=
      ((ENNReal.tendsto_toReal htop).comp ha).congr fun n => ENNReal.toReal_ofReal (hc n).le
    rcases a.toReal_nonneg.eq_or_lt with h0 | h0
    · rw [← h0] at ha'
      refine ⟨T₀, .inl (.refl T₀), φ, hφ,
        tendstoTarget_of_mem (fun n => (hT _ (hT𝒮 n)).lower) h hinv₀ fun x hx => ?_⟩
      refine ⟨punctured ∩ {y | ‖y.2‖ < ‖x.2‖ + 1}, inter_mem (isOpen_punctured.mem_nhds hx)
        ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (lt_add_one ‖x.2‖)), ?_⟩
      have hx0 : 0 < ‖x.2‖ + 1 := by positivity
      filter_upwards [ha'.eventually_le_const (div_pos hr hx0)] with n hn y hy
      refine (hsize _ (smul_ne_zero (hc n).ne' hy.1)).1 ?_
      rw [hnorm]
      rw [le_div_iff₀ hx0] at hn
      exact (mul_le_mul_of_nonneg_left (le_of_lt hy.2) (hc n).le).trans hn
    · have hs {T : Target} (h : T ∈ 𝒮) :=
        And.intro (hT T h).contDiffOn_acs (hT T h).contDiffOn_weight
      have h1 := hTT'.scale_tendsto (fun n => hs (hT𝒮 n)) (hs hT') (fun n => (hc n).ne') h0.ne' ha'
      exact ⟨T'.scale a.toReal, .inr (.inr ⟨T', hT', _, h0, .refl _⟩), φ, hφ,
        h1.1.congr isOpen_punctured fun n => (h n).1.symm,
        h1.2.congr isOpen_punctured fun n => (h n).2.symm⟩

/-- The family of one target with two ends. -/
theorem IsTwoEnded.isFamily (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (h₀ : IsFamily {S | S.IsSame T₀})
    (h₁ : IsFamily {S | S.IsSame T₁}) : IsFamily (T.family T₀ T₁) := by
  convert isFamily_of_forall_isTwoEnded (𝒮 := {T}) h₀ h₁ (by simpa) fun S hS =>
    ⟨T, rfl, id, strictMono_id, tendstoTarget_of_isSame fun n => hS n ▸ .refl _⟩ using 1
  rw [biUnion_singleton]
  exact (union_eq_right.2 fun S hS => hS.imp_right .inl).symm

end Target

end KnotContact.Compactness
