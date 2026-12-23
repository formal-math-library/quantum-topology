/-
Local solutions of the linearised equation with given derivatives of functions at a point.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.LocalFields

/-!
# Solutions with given jets

Let the structures be complex near a point of a holomorphic strip, and let holomorphic functions
have independent differentials there.  Then there is a section with small support that solves the
linearised equation near the point and along which the functions have any given values and
derivatives there.

## Main results

* `SeidelSmith.IsComplexOn.exists_section_eq`: sections with holomorphic coordinates.
* `SeidelSmith.IsComplexOn.exists_section_jets`: **sections with given jets**.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (chartDeriv chartDeriv_self frameInChart_eq)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : Set (ℝ × X)}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The derivative of a function along a section at a point in whose chart the section is given. -/
theorem variation_eq_derivAt {f : X → ℂ} {ζ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} {v : Fin d → ℂ}
    (h : r.frameInChart (r.map q) q (ζ q) = v) : variation f r ζ q = derivAt f (r.map q) v := by
  rw [frameInChart_eq, chartDeriv_self] at h
  exact congrArg (derivAt f (r.map q)) h

/-- The derivative along a section whose coordinates vanish at the point `a`. -/
theorem deriv_variation {f : X → ℂ} {O : Set X} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f O) {a : ℂ}
    (ha : r.map (Complex.equivRealProdCLM a) ∈ O)
    (hc : ContinuousAt r.map (Complex.equivRealProdCLM a)) {ζ : ℝ × ℝ → Fin d → ℂ} {v : Fin d → ℂ}
    (hζ : (fun q => r.frameInChart (r.map (Complex.equivRealProdCLM a)) q (ζ q))
      =ᶠ[𝓝 (Complex.equivRealProdCLM a)] fun q => (Complex.equivRealProdCLM.symm q - a) • v)
    (hd : DifferentiableAt ℂ (planeForm id (variation f r ζ)) a) :
    deriv (planeForm id (variation f r ζ)) a =
      derivAt f (r.map (Complex.equivRealProdCLM a)) v := by
  set q := Complex.equivRealProdCLM a with hq
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) with he
  have hs : r.map q ∈ e.source := mem_extChartAt_source _
  -- the function along the real direction
  let c : ℝ → ℂ := fun t => a + t
  have hc0 : c 0 = a := by simp [c]
  have hcc : Tendsto (fun t => Complex.equivRealProdCLM (c t)) (𝓝 0) (𝓝 q) := by
    have : Continuous fun t => Complex.equivRealProdCLM (c t) := by fun_prop
    simpa only [hc0] using this.tendsto 0
  let h : ℝ → ℂ := fun t =>
    fderiv ℝ (f ∘ e.symm) (e (r.map (Complex.equivRealProdCLM (c t)))) v
  have h1 : ContinuousAt h 0 := by
    have h2 : ContinuousAt (fderiv ℝ (f ∘ e.symm)) (e (r.map q)) :=
      ((contDiffAt_comp_symm hO hf (e.map_source hs) (by rwa [e.left_inv hs])).fderiv_right
        (m := ∞) le_rfl).continuousAt
    have h3 : Tendsto (fun t => e (r.map (Complex.equivRealProdCLM (c t)))) (𝓝 0)
        (𝓝 (e (r.map q))) :=
      ((continuousAt_extChartAt (r.map q)).tendsto.comp hc.tendsto).comp hcc
    rw [ContinuousAt, show h 0 = fderiv ℝ (f ∘ e.symm) (e (r.map q)) v by simp only [h, hc0]; rfl]
    exact ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp (h2.tendsto.comp h3)
  have h5 : (fun t : ℝ => planeForm id (variation f r ζ) (c t)) =ᶠ[𝓝 0] fun t => t • h t := by
    filter_upwards [hcc.eventually hζ, hcc.eventually (hc.eventually_mem
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map q)).mem_nhds hs)),
      hcc.eventually (hc.eventually_mem (hO.mem_nhds ha))] with t h6 h7 h8
    refine (variation_eq_fderiv ((hf.contMDiffAt (hO.mem_nhds h8)).mdifferentiableAt (by simp))
      h7).trans ?_
    have h9 : r.frameInChart (r.map q) (Complex.equivRealProdCLM (c t))
        (ζ (Complex.equivRealProdCLM (c t))) = t • v := by
      refine h6.trans ?_
      rw [ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel_left]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) t v |>.symm
    rw [h9, map_smul]
  have h6 : HasDerivAt (fun t : ℝ => t • h t) (h 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_module, zero_smul, sub_zero, sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have h7 : HasDerivAt (fun t : ℝ => planeForm id (variation f r ζ) (c t))
      (deriv (planeForm id (variation f r ζ)) a) 0 := by
    have h8 : HasDerivAt c 1 0 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add a
    have h9 := HasDerivAt.scomp_of_eq (h := c) (0 : ℝ) hd.hasDerivAt h8 hc0.symm
    rwa [one_smul] at h9
  refine (h7.unique (h6.congr_of_eventuallyEq h5)).trans ?_
  rw [derivAt, ((hf.contMDiffAt (hO.mem_nhds ha)).mdifferentiableAt (by simp)).mfderiv]
  simp only [h, hc0, writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    extChartAt_model_space_eq_id]
  rfl

variable (hR : IsComplexOn J R) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hr : r.IsOver φ)
  (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension u (stripPoint q))
  (hlin : r.IsLinearization J) [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

include hR hJ hu hr hmap hlin

/-- **Sections with holomorphic coordinates** near a compact part of the strip. -/
theorem IsComplexOn.exists_section_eq {x₀ : X} {K O : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOs : O ⊆ openStrip)
    (hOR : ∀ q ∈ O, (q.1, r.map q) ∈ R ∧ r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source)
    {W : Submodule ℂ (Fin d → ℂ)} {v : ℂ → Fin d → ℂ} (hv : Differentiable ℂ v)
    (hvW : ∀ z, v z ∈ W) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      (∀ q, r.frameInChart x₀ q (ζ q) ∈ W) ∧ ∀ q ∈ K, r.operator J ζ =ᶠ[𝓝 q] 0 ∧
        (fun q => r.frameInChart x₀ q (ζ q)) =ᶠ[𝓝 q]
          fun q => v (Complex.equivRealProdCLM.symm q) := by
  obtain ⟨ζ, χ, hζ, hc, ht, h1, h2, h3⟩ := exists_frameInChart_eq hr hK hO hKO hOs
    (fun q hq => (hOR q hq).2) (v := fun q => v (Complex.equivRealProdCLM.symm q))
      ((hv.contDiff.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff).contDiffOn
  have h4 : ∀ q ∈ K, (fun q => r.frameInChart x₀ q (ζ q)) =ᶠ[𝓝 q] fun q =>
      v (Complex.equivRealProdCLM.symm q) := fun q hq => by
    filter_upwards [h3 q hq, hO.mem_nhds (hKO hq)] with q' hq' hq'O
    rw [h1 q' hq'O, hq', one_smul]
  refine ⟨ζ, hζ, hc, ht, fun q => ?_, fun q hq => ⟨?_, h4 q hq⟩⟩
  · by_cases hq : q ∈ O
    · rw [h1 q hq]
      exact W.smul_of_tower_mem _ (hvW _)
    · rw [h2 q hq, map_zero]
      exact W.zero_mem
  · filter_upwards [hO.mem_nhds (hKO hq), (h4 q hq).eventuallyEq_nhds] with q' hq' h5
    exact hR.operator_eq_zero hJ hu hr hmap hlin
      (mem_stripSections_of_tsupport hζ hc (ht.trans hOs)) (hOs hq') (hOR q' hq').1 (hOR q' hq').2
        (hv _) h5

/-- **Sections with given jets.**  If the differentials of the functions of each order are
independent at the point `a`, then some section solves the linearised equation near the compact part
`K` of the strip, and the functions have any given values and derivatives along it at `a`. -/
theorem IsComplexOn.exists_section_jets {κ : Type*} {f : κ → X → ℂ} {N : Set X}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i)) {o : κ → ℕ}
    (ho : ∀ i, o i ≤ 1) {a : ℂ} {K O : Set (ℝ × ℝ)} (hK : IsCompact K) (hO : IsOpen O)
    (haK : Complex.equivRealProdCLM a ∈ K) (hKO : K ⊆ O) (hOs : O ⊆ openStrip)
    (hOR : ∀ q ∈ O, (q.1, r.map q) ∈ R ∧
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (Complex.equivRealProdCLM a))).source)
    (haN : r.map (Complex.equivRealProdCLM a) ∈ N) {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ v ∈ W, ∀ i, o i = k →
      derivAt (E := Fin d → ℂ) (f i) (r.map (Complex.equivRealProdCLM a)) v = b i) (b : κ → ℂ) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      (∀ q, r.frameInChart (r.map (Complex.equivRealProdCLM a)) q (ζ q) ∈ W) ∧
      (∀ q ∈ K, r.operator J ζ =ᶠ[𝓝 q] 0) ∧
        ∀ i, deriv^[o i] (planeForm id (variation (f i) r ζ)) a = b i := by
  have has := hOs (hKO haK)
  have hc : ContinuousAt r.map (Complex.equivRealProdCLM a) :=
    ((Conjugation.contMDiffOn_map hr).continuousOn _ (TR.openStrip_subset_strip has)).continuousAt
      (mem_of_superset (isOpen_openStrip.mem_nhds has) TR.openStrip_subset_strip)
  have hd : ∀ {ζ : ℝ × ℝ → Fin d → ℂ}, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ O →
      r.operator J ζ (Complex.equivRealProdCLM a) = 0 →
        ∀ i, DifferentiableAt ℂ (planeForm id (variation (f i) r ζ)) a := fun h1 h2 h3 h4 i =>
    hR.differentiableAt_variation hJ hu hr hmap hlin
      (mem_stripSections_of_tsupport h1 h2 (h3.trans hOs)) (hf i) has.1 (hOR _ (hKO haK)).1 haN h4
  -- the values
  obtain ⟨v₀, hv₀, hb₀⟩ := hW 0 b
  obtain ⟨ζ₀, hζ₀, hc₀, ht₀, hW₀, hK₀⟩ := hR.exists_section_eq hJ hu hr hmap hlin hK hO hKO hOs hOR
    (v := fun _ => v₀) (differentiable_const _) fun _ => hv₀
  -- the derivatives
  obtain ⟨v₁, hv₁, hb₁⟩ := hW 1 fun i => b i - deriv (planeForm id (variation (f i) r ζ₀)) a
  obtain ⟨ζ₁, hζ₁, hc₁, ht₁, hW₁, hK₁⟩ := hR.exists_section_eq hJ hu hr hmap hlin hK hO hKO hOs hOR
    (v := fun z => (z - a) • v₁) ((differentiable_id.sub_const a).smul_const v₁)
      fun z => W.smul_mem _ hv₁
  have hd₀ := hd hζ₀ hc₀ ht₀ (hK₀ _ haK).1.self_of_nhds
  have hd₁ := hd hζ₁ hc₁ ht₁ (hK₁ _ haK).1.self_of_nhds
  have hadd : r.operator J (ζ₀ + ζ₁) = r.operator J ζ₀ + r.operator J ζ₁ :=
    (Orientation.isLinearMap_operator r J).map_add
      ⟨ζ₀, mem_stripSections_of_tsupport hζ₀ hc₀ (ht₀.trans hOs)⟩
      ⟨ζ₁, mem_stripSections_of_tsupport hζ₁ hc₁ (ht₁.trans hOs)⟩
  have hsum : ∀ i, planeForm id (variation (f i) r (ζ₀ + ζ₁)) =
      planeForm id (variation (f i) r ζ₀) + planeForm id (variation (f i) r ζ₁) := fun i =>
    funext fun z => (congrArg (derivAt (f i) _) (map_add (r.frame _) _ _)).trans
      (map_add (derivAt (E := Fin d → ℂ) (f i) (r.map (Complex.equivRealProdCLM z))) _ _)
  refine ⟨ζ₀ + ζ₁, hζ₀.add hζ₁, hc₀.add hc₁, (tsupport_add ζ₀ ζ₁).trans (union_subset ht₀ ht₁),
    fun q => ?_, fun q hq => ?_, fun i => ?_⟩
  · rw [Pi.add_apply, map_add]
    exact W.add_mem (hW₀ q) (hW₁ q)
  · filter_upwards [(hK₀ q hq).1, (hK₁ q hq).1] with q' h0 h1
    rw [hadd, Pi.add_apply, h0, h1, Pi.zero_apply, add_zero]
  · rw [hsum]
    have h1 := (hK₁ _ haK).2
    obtain hi | hi : o i = 0 ∨ o i = 1 := by have := ho i; omega
    · rw [hi, Function.iterate_zero, id, Pi.add_apply, ← hb₀ i hi]
      have h2 := variation_eq_derivAt (f := f i) (hK₀ _ haK).2.self_of_nhds
      have h3 := variation_eq_derivAt (f := f i) h1.self_of_nhds
      beta_reduce at h3
      rw [ContinuousLinearEquiv.symm_apply_apply, sub_self, zero_smul] at h3
      exact (congrArg₂ (· + ·) h2 (h3.trans (map_zero (derivAt (f i) _)))).trans (add_zero _)
    · rw [hi, Function.iterate_one, deriv_add (hd₀ i) (hd₁ i), deriv_variation (hf i).isOpen
        (hf i).contMDiffOn haN hc h1 (hd₁ i), hb₁ i hi, add_sub_cancel]

end SeidelSmith
