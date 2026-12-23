/-
Values of the shears of the structures on a product.
-/
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormStock
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Spanning

/-!
# Values of the shears

Let the products of the structures of the fibres with the complex structure of the base be a smooth
path of structures.  A shear that is constant in a chart has an antilinear part, and cut off in the
chart it is a field of shears.  So at every point the shears send a vector that is not tangent to
the fibre to every vector of the fibre.

## Main definitions

* `SeidelSmith.shearField J x C χ`: the antilinear part of the shear `C` in the chart at `x`, times
  the function `χ`.

## Main results

* `SeidelSmith.isAlmostComplexPath_shearedPath`: families over a function on the base.
* `SeidelSmith.exists_shear_eq`: the values of the shears.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients Metric
open FloerAnalysis
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.PathSpace (chartDomain)
open FloerAnalysis.Scaling (mulI)
open FarFloer.Signs (blockMap)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}

/-- The product over a point of the base. -/
theorem shearedPath_eq (s : ℝ) (p : M × B) : shearedPath J s p =
    prodPath (J p.2) (complexStructurePath (d := n) B) s p := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (joinEquiv d n) (Prod.ext (add_zero _) rfl)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The products are smooth when the structure of a fibre is the member of a smooth family that
belongs to the value of a smooth function. -/
theorem isAlmostComplexPath_shearedPath {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {f : B → ℝ}
    (hJ : ∀ r, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J r))
    (hs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (J q.1) x₀ q.2)
      (univ ×ˢ chartDomain (Fin d → ℂ) x₀))
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B)) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath fun b => J (f b)) := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs p v => ?_) fun x => ?_
  · rw [shearedPath_eq]
    exact (isAlmostComplexPath_prodPath (hJ _) hI).1 s hs p v
  · set c₂ := extChartAt 𝓘(ℝ, Fin n → ℂ) x.2
    have h0 : ∀ q ∈ chartDomain (Fin (d + n) → ℂ) x,
        (joinSplitting d n).fst q.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1).target ∧
          (joinSplitting d n).snd q.2 ∈ c₂.target := fun q hq =>
      ⟨⟨trivial, (mem_extChartAt_target_join hq.2).1⟩, trivial, (mem_extChartAt_target_join hq.2).2⟩
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (d + n) → ℂ) =>
        f (c₂.symm ((joinSplitting d n).snd q.2))) (chartDomain (Fin (d + n) → ℂ) x) :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x.2)).contDiffOn.comp
        ((joinSplitting d n).snd.contDiff.comp contDiff_snd).contDiffOn fun q hq => (h0 q hq).2
    have h2 := (hs x.1).comp (h1.prodMk (contDiff_fst.prodMk
      ((joinSplitting d n).fst.contDiff.comp contDiff_snd)).contDiffOn) fun q hq =>
        ⟨mem_univ _, hq.1, (h0 q hq).1⟩
    have h3 := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hI).2 x.2 |>.comp
      (contDiff_fst.prodMk ((joinSplitting d n).snd.contDiff.comp contDiff_snd)).contDiffOn
        fun q hq => ⟨hq.1, (h0 q hq).2⟩
    refine ((joinBlock d n).contDiff.comp_contDiffOn (h2.prodMk h3)).congr fun q hq => ?_
    have h4 := pathInChart_prodPath (J (f (c₂.symm ((joinSplitting d n).snd q.2))))
      (complexStructurePath (d := n) B) q.1 (mem_extChartAt_target_join hq.2).1
      (mem_extChartAt_target_join hq.2).2
    simp only [pathInChart_eq_coefficients] at h4
    refine Eq.trans ?_ h4
    unfold coefficients
    rw [shearedPath_eq]
    rfl

/-- The products are structures of this kind when they are smooth. -/
theorem isSheared_shearedPath
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J)) :
    IsSheared (n := n) J O (shearedPath J) :=
  ⟨hJ, fun _ _ _ => ⟨0, rfl⟩, fun _ _ _ _ => rfl⟩

/-- The shear by zero. -/
theorem shearMap_zero : shearMap (0 : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) = 0 :=
  ContinuousLinearMap.ext fun _ => map_zero ((joinEquiv d n).toLinearEquiv)

/-- Block diagonal maps carry shears to shears. -/
theorem blockMap_comp_shearMap_comp (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (A' B' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (c : ℝ)
    (C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (blockMap (joinSplitting d n) A A').comp
      ((c • shearMap C).comp (blockMap (joinSplitting d n) B B')) =
        shearMap ((c • A).comp (C.comp B')) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  rw [shearMap_joinEquiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    blockMap_join, smul_apply, shearMap_joinEquiv, map_smul, blockMap_join, map_zero]
  exact ((joinEquiv d n).map_smul c _).symm.trans
    (congrArg (joinEquiv d n) (Prod.ext rfl (smul_zero c)))

/-- The antilinear part of a shear. -/
theorem shearMap_add_comp (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    shearMap b + (shearedMap T 0).comp ((shearMap b).comp (shearedMap T 0)) =
      shearMap (b + T.comp (b.comp (mulI (Fin n → ℂ)))) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  rw [shearMap_joinEquiv, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    shearedMap_joinEquiv, shearMap_joinEquiv, shearMap_joinEquiv, shearedMap_joinEquiv]
  refine ((joinEquiv d n).map_add _ _).symm.trans (congrArg (joinEquiv d n)
    (Prod.ext ?_ ?_))
  · simp [mulI]
  · simp

/-- A shear that is constant in a chart is a shear everywhere. -/
theorem exists_chartEndomorphism_eq (x : M × B) (χ : ℝ × (Fin (d + n) → ℂ) → ℝ)
    (C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (s : ℝ) (q : M × B) :
    ∃ T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), chartEndomorphism x χ (shearMap C) s q =
      shearMap (T.comp (C.comp (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2) q.2 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)))) := by
  by_cases hq : q ∈ (chartAt (Fin (d + n) → ℂ) x).source
  · have hq' : q.1 ∈ (chartAt (Fin d → ℂ) x.1).source ∧
        q.2 ∈ (chartAt (Fin n → ℂ) x.2).source := hq
    have ht := mem_extChartAt_target_join
      ((extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).map_source (by rwa [extChartAt_source]))
    have h₁ := (hasMFDerivAt_extChartAt_join (x := x) (q := q)
      (mdifferentiableAt_extChartAt hq'.1).hasMFDerivAt
      (mdifferentiableAt_extChartAt hq'.2).hasMFDerivAt).mfderiv
    have h₂ := (hasMFDerivAt_extChartAt_join_symm (x := x)
      (z := extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x q)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.1) ht.1).hasMFDerivAt
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.2) ht.2).hasMFDerivAt).mfderiv
    have e {L L' T T' : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ} {c : ℝ} (hL : L = L')
        (hT : T = T') : L.comp ((c • shearMap C).comp T) = L'.comp ((c • shearMap C).comp T') := by
      rw [hL, hT]
    exact ⟨_, (chartEndomorphism_of_mem _ _ _ hq).trans
      ((e h₂ h₁).trans (blockMap_comp_shearMap_comp _ _ _ _ _ _))⟩
  · refine ⟨0, (if_neg hq).trans ?_⟩
    rw [ContinuousLinearMap.zero_comp, shearMap_zero]
    rfl

/-- The antilinear part of a shear that is constant in a chart, up to a factor. -/
def shearField (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (x : M × B)
    (C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (χ : ℝ × (Fin (d + n) → ℂ) → ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s q =>
  chartEndomorphism x χ (shearMap C) s q +
    (shearedPath J s q).comp ((chartEndomorphism x χ (shearMap C) s q).comp (shearedPath J s q))

variable {x : M × B} {C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)} {χ : ℝ × (Fin (d + n) → ℂ) → ℝ}

/-- The values of the field are shears, and they are antilinear. -/
theorem exists_shearField_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J))
    (s : ℝ) (q : M × B) :
    ∃ b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ), shearField J x C χ s q = shearMap b ∧
      (s ∈ Icc (0 : ℝ) 1 → ∀ t, flatPath (J q.2) s q.1 (b t) + b (Complex.I • t) = 0) := by
  obtain ⟨_, hb⟩ := exists_chartEndomorphism_eq x χ C s q
  obtain ⟨b, hb⟩ : ∃ b, chartEndomorphism x χ (shearMap C) s q = shearMap b := ⟨_, hb⟩
  set T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := flatPath (J q.2) s q.1
  refine ⟨_, (congrArg (fun X : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    X + (shearedMap T 0).comp (X.comp (shearedMap T 0))) hb).trans (shearMap_add_comp T b),
    fun hs t => ?_⟩
  have hsq : ∀ v, T (T v) = -v := fun v => by
    have h : shearedMap T (0 : (Fin n → ℂ) →L[ℝ] _) (shearedMap T 0 (joinEquiv d n (v, 0))) =
      -joinEquiv d n (v, 0) := hJ.1 s hs q _
    rw [shearedMap_joinEquiv, shearedMap_joinEquiv, ← map_neg] at h
    simpa using congrArg Prod.fst ((joinEquiv d n).injective h)
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hsq]
  have h : ∀ t : Fin n → ℂ, mulI (Fin n → ℂ) (Complex.I • t) = -t := fun t => by
    simp [mulI, smul_smul]
  rw [h, map_neg, map_neg]
  show T (b t) + -b (Complex.I • t) + (b (Complex.I • t) + -T (b t)) = 0
  abel

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] in
/-- Cutting the field off in the chart. -/
theorem shearField_eq_smul {s c : ℝ} {q : M × B}
    (h : chartEndomorphism x χ (shearMap C) s q =
      c • chartEndomorphism x (fun _ => 1) (shearMap C) s q) :
    flatPath (shearField J x C χ) s q = c • flatPath (shearField J x C fun _ => 1) s q := by
  have h' : ∀ X D : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ),
      c • X + D.comp ((c • X).comp D) = c • (X + D.comp (X.comp D)) := fun X D => by
    rw [smul_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact (congrArg (fun X : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    X + (shearedMap (flatPath (J q.2) s q.1) 0).comp
      (X.comp (shearedMap (flatPath (J q.2) s q.1) 0))) h).trans (h' _ _)

/-- The coefficients of the field. -/
theorem coefficients_shearField (x₁ : M × B) {q : ℝ × (Fin (d + n) → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₁).target) :
    coefficients (shearField J x C χ) x₁ q =
      coefficients (chartEndomorphism x χ (shearMap C)) x₁ q +
        (coefficients (shearedPath J) x₁ q).comp
          ((coefficients (chartEndomorphism x χ (shearMap C)) x₁ q).comp
            (coefficients (shearedPath J) x₁ q)) := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₁ hq
  have h : ∀ X D : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ),
      ↑u * (X + D * (X * D)) * ↑u⁻¹ =
        ↑u * X * ↑u⁻¹ + ↑u * D * ↑u⁻¹ * (↑u * X * ↑u⁻¹ * (↑u * D * ↑u⁻¹)) := fun X D => by
    simp only [mul_add, add_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [hu, hu, hu]
  exact h _ _

/-- Over a base that is its own chart the field vanishes at the vectors at which the shear does. -/
theorem flatPath_shearField_eq_zero {J : (Fin n → ℂ) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {x : M × (Fin n → ℂ)} {t : Fin n → ℂ} (h : C t = 0) (h' : C (Complex.I • t) = 0) (s : ℝ)
    (q : M × (Fin n → ℂ)) (a : Fin d → ℂ) :
    flatPath (shearField J x C χ) s q (joinEquiv d n (a, t)) = 0 := by
  obtain ⟨T, hT⟩ := exists_chartEndomorphism_eq x χ C s q
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id] at hT
  set D := flatPath (J q.2) s q.1
  have h₁ : flatPath (shearField J x C χ) s q =
      shearMap (T.comp C + D.comp ((T.comp C).comp (mulI (Fin n → ℂ)))) :=
    (congrArg (fun X : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
      X + (shearedMap D 0).comp (X.comp (shearedMap D 0))) hT).trans (shearMap_add_comp D _)
  have h₂ : C (mulI (Fin n → ℂ) t) = 0 := h'
  rw [h₁, shearMap_joinEquiv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h, h₂, map_zero, map_zero, add_zero]
  exact map_zero (joinEquiv d n)

/-- **Shears cut off in a chart.**  A field that is constant in the chart is continuous near its
centre, has vertical values and can be cut off near every time. -/
theorem exists_isCutOffOf_shearField [T2Space M] [T2Space B]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J)) (hO : IsOpen O) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {p : M × B} (hp : p ∈ O) (C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (∀ᶠ q in 𝓝 (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p),
        ContinuousAt (coefficients (shearField J p C fun _ => 1) p) q) ∧
      (∀ s' q v, ((joinEquiv d n).symm (flatPath (shearField J p C fun _ => 1) s' q v)).2 = 0) ∧
      (∀ a t, C (Complex.I • t) = 0 → flatPath (shearField J p C fun _ => 1) s p
        (joinEquiv d n (a, t)) = joinEquiv d n (C t, 0)) ∧ ∃ r > 0,
      ∀ f : ContDiffBump (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p), f.rOut ≤ r →
        IsShear J O (shearField J p C f) ∧
          IsCutOffOf p f (shearField J p C fun _ => 1) (shearField J p C f) := by
  set c := extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p
  have hD := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2
  refine ⟨?_, fun s' q v => ?_, fun a t hC => ?_, ?_⟩
  · have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ c.target) := isOpen_Ioo.prod (isOpen_extChartAt_target p)
    filter_upwards [hO.mem_nhds ⟨hs, mem_extChartAt_target p⟩] with q hq
    have h1 : ContinuousAt (coefficients (shearedPath J) p) q :=
      ((hD p).continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt
        (hO.mem_nhds hq)
    refine ((continuousAt_const (y := shearMap C)).add
      (h1.clm_comp ((continuousAt_const (y := shearMap C)).clm_comp h1))).congr ?_
    filter_upwards [hO.mem_nhds hq] with q' hq'
    rw [coefficients_shearField p hq'.2, coefficients_chartEndomorphism_self hq'.2, one_smul]
    rfl
  · obtain ⟨b, hb, -⟩ := exists_shearField_eq (x := p) (C := C) (χ := fun _ => 1) hJ s' q
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    have h1 : flatPath (shearField J p C fun _ => 1) s' q (joinEquiv d n (a, t)) =
        joinEquiv d n (b t, 0) :=
      (congrArg (fun X : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
        X (joinEquiv d n (a, t))) hb).trans (shearMap_joinEquiv b a t)
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  · have h1 : flatPath (chartEndomorphism p (fun _ => 1) (shearMap C)) s p = shearMap C := by
      rw [← Orientation.coefficients_self, coefficients_chartEndomorphism_self
        (mem_extChartAt_target p), one_smul]
    have h2 : flatPath (shearField J p C fun _ => 1) s p =
        shearMap (C + (flatPath (J p.2) s p.1).comp (C.comp (mulI (Fin n → ℂ)))) :=
      (congrArg (fun X : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
        X + (shearedMap (flatPath (J p.2) s p.1) 0).comp
          (X.comp (shearedMap (flatPath (J p.2) s p.1) 0))) h1).trans
        (shearMap_add_comp _ C)
    have h3 : C (mulI (Fin n → ℂ) t) = 0 := hC
    rw [h2, shearMap_joinEquiv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h3, map_zero, add_zero]
  · have hn : univ ×ˢ (c.target ∩ c.symm ⁻¹' O) ∈ 𝓝 (s, c p) := by
      refine prod_mem_nhds Filter.univ_mem (Filter.inter_mem (extChartAt_target_mem_nhds p)
        ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_))
      rw [extChartAt_to_inv]
      exact hO.mem_nhds hp
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hn
    refine ⟨r, hr, fun f hf => ?_⟩
    have hf' := (f.tsupport_eq.trans_subset (closedBall_subset_closedBall hf)).trans hsub
    have h0 : ∀ s' q, (q ∈ (chartAt (Fin (d + n) → ℂ) p).source → f (s', c q) = 0) →
        flatPath (shearField J p C f) s' q = 0 := fun s' q h => by
      rw [shearField_eq_smul (c := 0) ((chartEndomorphism_eq_zero h).trans (zero_smul ℝ _).symm),
        zero_smul]
    refine ⟨⟨fun x₁ => ?_, fun s' hs' q => ?_, fun s' _ q hq => h0 s' q
      fun hqs => ?_⟩, fun s' _ q => ⟨fun hq => shearField_eq_smul ?_, fun hq => h0 s' q
        fun h => absurd h hq⟩⟩
    · have h1 := contDiffOn_coefficients_chartEndomorphism f.contDiff f.hasCompactSupport
        (hf'.trans (prod_mono Subset.rfl inter_subset_left)) (shearMap C) x₁
      exact (h1.add ((hD x₁).clm_comp (h1.clm_comp (hD x₁)))).congr fun q hq =>
        coefficients_shearField x₁ hq.2
    · obtain ⟨b, hb, hb'⟩ := exists_shearField_eq (x := p) (C := C) (χ := f) hJ s' q
      exact ⟨b, hb, hb' hs'⟩
    · refine image_eq_zero_of_notMem_tsupport fun h => hq ?_
      have h1 := (hf' h).2.2
      rwa [mem_preimage, c.left_inv (by rwa [extChartAt_source])] at h1
    · have h1 : ∀ (a : ℝ) (X D T : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)),
          D.comp ((a • X).comp T) = a • D.comp (((1 : ℝ) • X).comp T) := fun a X D T => by
        rw [one_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rw [chartEndomorphism_of_mem _ _ _ hq, chartEndomorphism_of_mem _ _ _ hq]
      exact h1 _ _ _ _

/-- A map that depends on one coordinate, takes a given value at a vector and vanishes at its
multiple by `i`. -/
theorem exists_eq_of_apply_ne_zero {t : Fin n → ℂ} {j : Fin n} (hj : t j ≠ 0) (w : Fin d → ℂ) :
    ∃ C : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ), C t = w ∧ C (Complex.I • t) = 0 ∧
      ∀ v, v j = 0 → C v = 0 :=
  ⟨(Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (t j)⁻¹).comp
    (ContinuousLinearMap.proj j))).smulRight w, by simp [hj], by simp [mul_left_comm, hj],
      fun v hv => by simp [hv]⟩

/-- **Values of the shears.** -/
theorem exists_shear_eq [T2Space M] [T2Space B]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J)) (hO : IsOpen O) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {p : M × B} (hp : p ∈ O) {e : Fin (d + n) → ℂ}
    (he : ((joinEquiv d n).symm e).2 ≠ 0) (w : Fin d → ℂ) :
    ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B),
      (∀ᶠ q in 𝓝 (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p),
        ContinuousAt (coefficients Z₀ p) q) ∧
      (∀ s' q v, ((joinEquiv d n).symm (flatPath Z₀ s' q v)).2 = 0) ∧
      flatPath Z₀ s p e = joinEquiv d n (w, 0) ∧ ∃ r > 0,
      ∀ f : ContDiffBump (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p), f.rOut ≤ r →
        ∃ Z : {Z // IsShear J O Z}, IsCutOffOf p f Z₀ Z.1 := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective e
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he
  obtain ⟨C, rfl, hC, -⟩ := exists_eq_of_apply_ne_zero hj w
  obtain ⟨h₁, h₂, h₃, r, hr, h₄⟩ := exists_isCutOffOf_shearField hJ hO hs hp C
  exact ⟨_, h₁, h₂, h₃ a t hC, r, hr, fun f hf => ⟨⟨_, (h₄ f hf).1⟩, (h₄ f hf).2⟩⟩

/-- **Shears in one direction.**  Over a base that is its own chart, the shears that depend on one
coordinate of the vectors of the base take the same values, if the vector has this coordinate. -/
theorem exists_shear_eq_of_apply_ne_zero [T2Space M]
    {J : (Fin n → ℂ) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × (Fin n → ℂ))}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J)) (hO : IsOpen O) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {p : M × (Fin n → ℂ)} (hp : p ∈ O) {e : Fin (d + n) → ℂ} {j : Fin n}
    (he : ((joinEquiv d n).symm e).2 j ≠ 0) (w : Fin d → ℂ) :
    ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × (Fin n → ℂ)),
      (∀ᶠ q in 𝓝 (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p),
        ContinuousAt (coefficients Z₀ p) q) ∧
      (∀ s' q v, ((joinEquiv d n).symm (flatPath Z₀ s' q v)).2 = 0) ∧
      flatPath Z₀ s p e = joinEquiv d n (w, 0) ∧ ∃ r > 0,
      ∀ f : ContDiffBump (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p), f.rOut ≤ r →
        ∃ Z, IsShear J O Z ∧ IsCutOffOf p f Z₀ Z ∧ ∀ s' q (t : Fin n → ℂ), t j = 0 →
          flatPath Z s' q (joinEquiv d n (0, t)) = 0 := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective e
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  obtain ⟨C, rfl, hC, hC'⟩ := exists_eq_of_apply_ne_zero he w
  obtain ⟨h₁, h₂, h₃, r, hr, h₄⟩ := exists_isCutOffOf_shearField hJ hO hs hp C
  exact ⟨_, h₁, h₂, h₃ a t hC, r, hr, fun f hf => ⟨_, (h₄ f hf).1, (h₄ f hf).2, fun s' q t ht =>
    flatPath_shearField_eq_zero (hC' t ht) (hC' _ (by simp [ht])) s' q 0⟩⟩

end SeidelSmith
