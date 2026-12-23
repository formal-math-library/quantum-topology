/-
Tangent vectors and paths of structures on products with joined charts.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedProduct

/-!
# Tangent vectors of products with joined charts

On a product of manifolds with charts in `ℂ^d` and `ℂ^n`, two paths of endomorphisms of the
tangent spaces have a product.  It is block diagonal for the decomposition of `ℂ^{d+n}` into the
two kinds of coordinates, also when it is read in a chart.  The tangent vectors of a product of
subsets are the pairs of tangent vectors.

## Main definitions

* `SeidelSmith.joinSplitting d n`: the decomposition of `ℂ^{d+n}`.
* `SeidelSmith.joinBlock d n`: block diagonal maps, as a linear function of the blocks.
* `SeidelSmith.prodPath J J'`: the product of two paths.

## Main results

* `SeidelSmith.tangentVectors_prod`: the tangent vectors of a product.
* `SeidelSmith.pathInChart_prodPath`: a product of paths in a chart.
-/

open Set HeegaardFloer FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The decomposition of tuples into two parts. -/
def joinSplitting (d n : ℕ) : FibreSplitting d n (d + n) where
  equiv := { joinEquiv d n with map_smul' := joinEquiv_smul }
  mem_realVectors_iff v w := by
    refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h i => ?_⟩
    · simpa using h (Fin.castAdd n i)
    · simpa using h (Fin.natAdd d i)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using h.1 i
      · simpa using h.2 i

variable {d n : ℕ}

section Blocks

variable (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))

/-- A block diagonal map on the two parts of a tuple. -/
theorem blockMap_eq_join (z : Fin (d + n) → ℂ) : blockMap (joinSplitting d n) A B z =
    joinEquiv d n (A ((joinSplitting d n).fst z), B ((joinSplitting d n).snd z)) := by
  show joinEquiv d n (_, 0) + joinEquiv d n (0, _) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- A block diagonal map on two tuples put one after the other. -/
theorem blockMap_join (v : (Fin d → ℂ) × (Fin n → ℂ)) :
    blockMap (joinSplitting d n) A B (joinEquiv d n v) = joinEquiv d n (A v.1, B v.2) :=
  (blockMap_eq_join A B _).trans (congrArg
    (fun w : (Fin d → ℂ) × (Fin n → ℂ) => joinEquiv d n (A w.1, B w.2))
      ((joinEquiv d n).symm_apply_apply v))

/-- A block diagonal map carries the real vectors to the pairs of images of real vectors. -/
theorem image_blockMap_realVectors : blockMap (joinSplitting d n) A B '' realVectors (d + n) =
    joinEquiv d n '' ((A '' realVectors d) ×ˢ (B '' realVectors n)) := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v, rfl⟩ := (joinEquiv d n).surjective z
    obtain ⟨h, h'⟩ := ((joinSplitting d n).mem_realVectors_iff v.1 v.2).1 hz
    exact ⟨_, ⟨mem_image_of_mem _ h, mem_image_of_mem _ h'⟩, (blockMap_join A B v).symm⟩
  · rintro ⟨⟨_, _⟩, ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩
    exact ⟨joinEquiv d n (v, w), ((joinSplitting d n).mem_realVectors_iff v w).2 ⟨hv, hw⟩,
      blockMap_join A B (v, w)⟩

variable {A B} in
/-- The inverse of a block diagonal map. -/
theorem inverse_blockMap (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (blockMap (joinSplitting d n) A B) ∧
      Ring.inverse (blockMap (joinSplitting d n) A B) =
        blockMap (joinSplitting d n) (Ring.inverse A) (Ring.inverse B) := by
  let u : ((Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))ˣ :=
    ⟨blockMap (joinSplitting d n) A B,
      blockMap (joinSplitting d n) (Ring.inverse A) (Ring.inverse B),
      by rw [blockMap_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hB,
        blockMap_one],
      by rw [blockMap_mul, Ring.inverse_mul_cancel _ hA, Ring.inverse_mul_cancel _ hB,
        blockMap_one]⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

variable (d n) in
/-- Block diagonal maps as a linear function of the blocks. -/
def joinBlock : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) →L[ℝ]
    ((Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) where
  toFun q := blockMap (joinSplitting d n) q.1 q.2
  map_add' p q := by
    ext z : 1
    simp only [blockMap_eq_join, add_apply, Prod.fst_add, Prod.snd_add]
    exact map_add (joinEquiv d n) (_, _) (_, _)
  map_smul' c q := by
    ext z : 1
    simp only [blockMap_eq_join, smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    exact map_smul (joinEquiv d n) c (_, _)
  cont := (continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)).add
    (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const))

/-- A linear family of block diagonal maps, at a value of a block diagonal map. -/
theorem joinBlock_comp_apply (D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (z : Fin (d + n) → ℂ)
    (w : (Fin d → ℂ) × (Fin n → ℂ)) :
    (joinBlock d n).comp
        ((D.comp (joinSplitting d n).fst).prod (D'.comp (joinSplitting d n).snd))
        (blockMap (joinSplitting d n) A B z) (joinEquiv d n w) =
      joinEquiv d n (D (A ((joinSplitting d n).fst z)) w.1,
        D' (B ((joinSplitting d n).snd z)) w.2) := by
  refine (blockMap_join _ _ _).trans ?_
  show joinEquiv d n (D ((joinSplitting d n).fst (blockMap (joinSplitting d n) A B z)) w.1,
    D' ((joinSplitting d n).snd (blockMap (joinSplitting d n) A B z)) w.2) = _
  rw [fst_blockMap, snd_blockMap]

end Blocks

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-- The domain of a chart of the product. -/
theorem mem_extChartAt_source_join {x q : M × B} :
    q ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).source ↔
      q.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1).source ∧
        q.2 ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).source := by
  simp only [extChartAt_source]
  rfl

/-- The derivative of the first projection. -/
theorem hasMFDerivAt_joinFst (q : M × B) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun q : M × B => q.1) q
      (joinSplitting d n).fst :=
  (hasMFDerivAt_fst q).comp q (hasMFDerivAt_ofJoined (d := d) (n := n) q)

/-- The derivative of the second projection. -/
theorem hasMFDerivAt_joinSnd (q : M × B) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun q : M × B => q.2) q
      (joinSplitting d n).snd :=
  (hasMFDerivAt_snd q).comp q (hasMFDerivAt_ofJoined (d := d) (n := n) q)

/-- The derivative of a chart of the product. -/
theorem hasMFDerivAt_extChartAt_join {x q : M × B}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {A' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (h : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1) q.1 A)
    (h' : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2) q.2 A') :
    HasMFDerivAt 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x) q (blockMap (joinSplitting d n) A A') := by
  have h₁ := h.comp q (hasMFDerivAt_joinFst (n := n) q)
  have h₂ := h'.comp q (hasMFDerivAt_joinSnd (d := d) q)
  have h₃ := (joinEquiv d n).hasFDerivAt.hasMFDerivAt.comp q
    (I' := 𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ))) ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  exact h₃.congr_mfderiv (ContinuousLinearMap.ext fun z => (blockMap_eq_join A A' z).symm)

/-- The derivative of the inverse of a chart of the product. -/
theorem hasMFDerivAt_extChartAt_join_symm {x : M × B} {z : Fin (d + n) → ℂ}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {A' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (h : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1).symm
      ((joinSplitting d n).fst z) A)
    (h' : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).symm
      ((joinSplitting d n).snd z) A') :
    HasMFDerivAt 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).symm z (blockMap (joinSplitting d n) A A') := by
  have h₁ := h.comp z (joinSplitting d n).fst.hasFDerivAt.hasMFDerivAt
  have h₂ := h'.comp z (joinSplitting d n).snd.hasFDerivAt.hasMFDerivAt
  exact ((hasMFDerivAt_toJoined ((extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).symm z)).comp z
    (h₁.prodMk h₂)).congr_mfderiv
      (ContinuousLinearMap.ext fun v => (blockMap_eq_join A A' v).symm)

/-- The tangent vectors of a product are the pairs of tangent vectors. -/
theorem tangentVectors_prod (T : Set M) (T' : Set B) (q : M × B) :
    tangentVectors (T ×ˢ T') q =
      joinEquiv d n '' (tangentVectors T q.1 ×ˢ tangentVectors T' q.2) := by
  ext v
  constructor
  · rintro ⟨c, hc, hcT, rfl, rfl⟩
    have hd := (hc 0).mdifferentiableAt (by simp)
    refine ⟨(joinEquiv d n).symm (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) c 0 (1 : ℝ)),
      ⟨⟨fun t => (c t).1, contMDiff_fst.comp (contMDiff_ofJoined.comp hc), ?_, rfl, ?_⟩,
      ⟨fun t => (c t).2, contMDiff_snd.comp (contMDiff_ofJoined.comp hc), ?_, rfl, ?_⟩⟩,
      (joinEquiv d n).apply_symm_apply _⟩
    · rintro _ ⟨t, rfl⟩
      exact (hcT ⟨t, rfl⟩).1
    · exact DFunLike.congr_fun ((hasMFDerivAt_joinFst (n := n) (c 0)).comp 0
        hd.hasMFDerivAt).mfderiv (1 : ℝ)
    · rintro _ ⟨t, rfl⟩
      exact (hcT ⟨t, rfl⟩).2
    · exact DFunLike.congr_fun ((hasMFDerivAt_joinSnd (d := d) (c 0)).comp 0
        hd.hasMFDerivAt).mfderiv (1 : ℝ)
  · rintro ⟨⟨v, w⟩, ⟨⟨c, hc, hcT, hc0, rfl⟩, ⟨c', hc', hcT', hc0', rfl⟩⟩, rfl⟩
    refine ⟨fun t => (c t, c' t), contMDiff_toJoined.comp (hc.prodMk hc'), ?_,
      Prod.ext hc0 hc0', ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨hcT ⟨t, rfl⟩, hcT' ⟨t, rfl⟩⟩
    · exact DFunLike.congr_fun ((hasMFDerivAt_toJoined (d := d) (n := n) (c 0, c' 0)).comp 0
        (((hc 0).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
          ((hc' 0).mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv (1 : ℝ)

/-- The product of two paths of structures. -/
def prodPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p =>
  ((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
    (ContinuousLinearMap.prodMap (J s p.1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (J' s p.2 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)))).comp
    ((joinEquiv d n).symm : (Fin (d + n) → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin n → ℂ))

/-- The product of two paths is block diagonal. -/
theorem prodPath_apply (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B) (s : ℝ) (p : M × B) :
    prodPath J J' s p = (blockMap (joinSplitting d n) (J s p.1) (J' s p.2) :
      (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ) :=
  ContinuousLinearMap.ext fun z => (blockMap_eq_join _ _ z).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The product of two paths in a chart. -/
theorem pathInChart_prodPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B) {q : M × B} (s : ℝ) {z : Fin (d + n) → ℂ}
    (hz : (joinSplitting d n).fst z ∈ (chartAt (Fin d → ℂ) q.1).target)
    (hz' : (joinSplitting d n).snd z ∈ (chartAt (Fin n → ℂ) q.2).target) :
    pathInChart 𝓘(ℝ, Fin (d + n) → ℂ) (prodPath J J') q (s, z) =
      joinBlock d n (pathInChart 𝓘(ℝ, Fin d → ℂ) J q.1 (s, (joinSplitting d n).fst z),
        pathInChart 𝓘(ℝ, Fin n → ℂ) J' q.2 (s, (joinSplitting d n).snd z)) := by
  simp only [FloerAnalysis.pathInChart_eq_coefficients]
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q.1).symm
      ((joinSplitting d n).fst z) := mdifferentiableAt_atlas_symm (chart_mem_atlas _ q.1) hz
  have hd' : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) q.2).symm
      ((joinSplitting d n).snd z) := mdifferentiableAt_atlas_symm (chart_mem_atlas _ q.2) hz'
  have h₁ := (hasMFDerivAt_extChartAt_join_symm (x := q) hd.hasMFDerivAt hd'.hasMFDerivAt).mfderiv
  have h₂ := (hasMFDerivAt_extChartAt_join (x := q)
    (q := (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) q).symm z)
    (mdifferentiableAt_extChartAt ((chartAt (Fin d → ℂ) q.1).map_target hz)).hasMFDerivAt
    (mdifferentiableAt_extChartAt ((chartAt (Fin n → ℂ) q.2).map_target hz')).hasMFDerivAt).mfderiv
  have e {a b c a' b' c' : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ} (ha : a = a') (hb : b = b')
      (hc : c = c') : a.comp (b.comp c) = a' * (b' * c') := by
    rw [ha, hb, hc]
    rfl
  refine (e h₂ (prodPath_apply J J' s _) h₁).trans ?_
  exact (congrArg _ (blockMap_mul _ _ _ _ _)).trans (blockMap_mul _ _ _ _ _)

/-- The coefficients of a path are differentiable in the chart. -/
theorem differentiableAt_pathInChart {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (q : M) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J q (s, z))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) q q) := by
  have h := FloerAnalysis.contDiffOn_pathInChart hJ q
  exact ((h.contDiffAt (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    ((chartAt (Fin d → ℂ) q).open_target.mem_nhds (mem_chart_target _ q)))).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-- The derivative of a product of paths in the chart at a point. -/
theorem hasFDerivAt_pathInChart_prodPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J') (q : M × B) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun z => pathInChart 𝓘(ℝ, Fin (d + n) → ℂ) (prodPath J J') q (s, z))
      ((joinBlock d n).comp
        (((fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J q.1 (s, z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) q.1 q.1)).comp (joinSplitting d n).fst).prod
        ((fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin n → ℂ) J' q.2 (s, z))
          (extChartAt 𝓘(ℝ, Fin n → ℂ) q.2 q.2)).comp (joinSplitting d n).snd)))
      (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) q q) := by
  have e₁ : (joinSplitting d n).fst (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) q q) =
      extChartAt 𝓘(ℝ, Fin d → ℂ) q.1 q.1 := congrArg Prod.fst ((joinEquiv d n).symm_apply_apply _)
  have e₂ : (joinSplitting d n).snd (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) q q) =
      extChartAt 𝓘(ℝ, Fin n → ℂ) q.2 q.2 := congrArg Prod.snd ((joinEquiv d n).symm_apply_apply _)
  have h := differentiableAt_pathInChart hJ q.1 hs
  have h' := differentiableAt_pathInChart hJ' q.2 hs
  rw [← e₁] at h
  rw [← e₂] at h'
  have h₁ := (joinBlock d n).hasFDerivAt.comp (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) q q)
    ((h.hasFDerivAt.comp _ (joinSplitting d n).fst.hasFDerivAt).prodMk
      (h'.hasFDerivAt.comp _ (joinSplitting d n).snd.hasFDerivAt))
  rw [e₁, e₂] at h₁
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [(joinSplitting d n).fst.continuous.continuousAt.eventually_mem
      ((chartAt (Fin d → ℂ) q.1).open_target.mem_nhds (e₁ ▸ mem_chart_target _ _)),
    (joinSplitting d n).snd.continuous.continuousAt.eventually_mem
      ((chartAt (Fin n → ℂ) q.2).open_target.mem_nhds (e₂ ▸ mem_chart_target _ _))] with z hz hz'
  exact pathInChart_prodPath J J' s hz hz'

/-- Two tangent vectors side by side depend smoothly on them. -/
theorem contMDiff_joinTangent :
    ContMDiff (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin n → ℂ).tangent)
      𝓘(ℝ, Fin (d + n) → ℂ).tangent ∞
      fun q : TangentBundle 𝓘(ℝ, Fin d → ℂ) M × TangentBundle 𝓘(ℝ, Fin n → ℂ) B =>
        (⟨(q.1.1, q.2.1), joinEquiv d n (q.1.2, q.2.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) 1 B := IsManifold.of_le (n := ∞) (by simp)
  refine ((contMDiff_toJoined.contMDiff_tangentMap (m := ∞) (by simp)).comp
    contMDiff_equivTangentBundleProd_symm).congr fun q => ?_
  exact congrArg (fun A : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    (⟨(q.1.1, q.2.1), A (q.1.2, q.2.2)⟩ : TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)))
    (hasMFDerivAt_toJoined (d := d) (n := n) (q.1.1, q.2.1)).mfderiv.symm

end SeidelSmith
