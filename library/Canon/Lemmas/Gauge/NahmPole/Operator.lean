/-
The linearisation as a bounded operator between the weighted spaces of an atlas.
-/
import Canon.Lemmas.Gauge.NahmPole.Complete
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.FieldChange
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values

/-!
# The linearisation on the weighted spaces

At fields with a Nahm pole `y L` is uniformly degenerate, so `y^{1-λ} L y^λ` has bounded
coefficients on each core and gives a bounded operator `y^λ H¹₀ → y^{λ-1} L²`.  Its values in two
charts are related by the rule of change, as those of the jets are.

## Main results

* `KapustinWitten.exists_clm_eq_smul_linearizationAt`: the bounded coefficients in a chart.
* `KapustinWitten.exists_isLinearisationOn`: the operator.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A field of linear maps, measurable and bounded, acts on square integrable functions. -/
theorem exists_clm_Lp_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : α → V →L[ℝ] E} (hΛ : AEStronglyMeasurable Λ μ) {C : ℝ} (hC : ∀ᵐ z ∂μ, ‖Λ z‖ ≤ C) :
    ∃ T : Lp V 2 μ →L[ℝ] Lp E 2 μ, ∀ u : Lp V 2 μ, T u =ᵐ[μ] fun z => Λ z (u z) := by
  have hm : MemLp Λ ∞ μ := memLp_top_of_bound hΛ C hC
  refine ⟨(ContinuousLinearMap.id ℝ (V →L[ℝ] E)).holderL μ ∞ 2 2 (hm.toLp Λ), fun u => ?_⟩
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.id ℝ (V →L[ℝ] E))
    (r := 2) (hm.toLp Λ) u, hm.coeFn_toLp] with z hz hz'
  exact hz.trans (by rw [ContinuousLinearMap.id_apply, hz'])

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- The jets of a pair with values in the span of the Lie algebra. -/
def IsLieJet (G : Submonoid 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) : Prop :=
  (∀ ν, j.1.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      j.2.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
    ∀ μ ν, j.1.2 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      j.2.2 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)

/-- The jets of a weighted pair have values in the span of the Lie algebra. -/
theorem Atlas.IsWeightedForm.ae_isLieJet {𝒰 : Atlas P o} {lam : ℝ}
    {j : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸}
    (h₁ : 𝒰.IsWeightedForm lam fun c z => (j c z).1)
    (h₂ : 𝒰.IsWeightedForm lam fun c z => (j c z).2) (c : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), IsLieJet G (j c z) := by
  filter_upwards [h₁.1 c, h₂.1 c] with z h h'
  exact ⟨fun ν => ⟨h.1 ν, h'.1 ν⟩, fun μ ν => ⟨h.2 μ ν, h'.2 μ ν⟩⟩

/-- Unweighting keeps the values in the span of the Lie algebra. -/
theorem IsLieJet.unweight {j : OneJet 𝔸 × OneJet 𝔸} (h : IsLieJet G j) (lam y : ℝ) :
    IsLieJet G (unweight lam y j.1, unweight lam y j.2) :=
  ⟨fun ν => ⟨Submodule.smul_mem _ _ (h.1 ν).1, Submodule.smul_mem _ _ (h.1 ν).2⟩,
    fun μ ν => ⟨Submodule.smul_mem _ _ (add_mem (h.2 μ ν).1 (Submodule.smul_mem _ _ (h.1 ν).1)),
      Submodule.smul_mem _ _ (add_mem (h.2 μ ν).2 (Submodule.smul_mem _ _ (h.1 ν).2))⟩⟩

variable [FiniteDimensional ℝ 𝔸]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}

/-- In a chart inside a member of the cover, on jets with values in the Lie algebra, the operator
`y^{1-λ} L y^λ` has coefficients that are continuous up to `y = 0`. -/
theorem exists_clm_eq_smul_linearizationAt (hell : IsEdgeElliptic g o F)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) (lam : ℝ) :
    ∃ Λ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Target 𝔸, ContinuousOn Λ (domain φ) ∧
      ∀ z ∈ domain φ, 0 < z 3 → ∀ j, IsLieJet G j → Λ z j = z 3 ^ (1 - lam) •
        linearization g F φ i z (unweight lam (z 3) j.1, unweight lam (z 3) j.2) := by
  obtain ⟨a, b, ha, hb, hop⟩ := hell.exists_coefficients hφ hi
  let P₀ : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
    (ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  let P₁ : Fin 4 → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)).prodMap
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)) + (if μ = 3 then lam else 0) • P₀
  refine ⟨fun z => ∑ μ, (a μ z).comp (P₁ μ) + (b z).comp P₀,
    (continuousOn_finsetSum _ fun μ _ => (ha μ).clm_comp continuousOn_const).add
      (hb.clm_comp continuousOn_const), fun z hz hy j hj => ?_⟩
  set y := z 3
  set q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ => P₁ μ j
  have hq : ∀ μ, q μ = (fun ν => j.1.2 μ ν + (if μ = 3 then lam else 0) • j.1.1 ν,
      fun ν => j.2.2 μ ν + (if μ = 3 then lam else 0) • j.2.1 ν) := fun μ => rfl
  have key := hop z hz hy (y • P₀ j)
    (fun ν => ⟨Submodule.smul_mem _ _ (hj.1 ν).1, Submodule.smul_mem _ _ (hj.1 ν).2⟩) q
    (fun μ ν => by
      rw [hq μ]
      exact ⟨add_mem (hj.2 μ ν).1 (Submodule.smul_mem _ _ (hj.1 ν).1),
        add_mem (hj.2 μ ν).2 (Submodule.smul_mem _ _ (hj.1 ν).2)⟩)
  simp only [map_smul] at key
  rw [← Finset.smul_sum] at key
  replace key : y • linearization g F φ i z (((y • P₀ j).1, fun μ => (q μ).1),
      ((y • P₀ j).2, fun μ => (q μ).2)) = y • (∑ μ, a μ z (q μ) + b z (P₀ j)) :=
    key.trans (smul_add y _ _).symm
  have hj' : ((unweight lam y j.1, unweight lam y j.2) : OneJet 𝔸 × OneJet 𝔸) = y ^ (lam - 1) •
      (((y • P₀ j).1, fun μ => (q μ).1), ((y • P₀ j).2, fun μ => (q μ).2)) := by
    have hp : y ^ lam = y ^ (lam - 1) * y := by
      rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    simp only [hq]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;>
      simp [unweight, P₀, hp, mul_smul]
  rw [hj', show linearization g F φ i z = jetLinearization _ _ _ _ from rfl, linearization_smul,
    smul_smul, ← Real.rpow_add hy, show 1 - lam + (lam - 1) = (0 : ℝ) by ring, Real.rpow_zero,
    one_smul]
  refine Eq.trans ?_ (smul_right_injective _ hy.ne' key).symm
  simp [q]

/-- The linearisation is a bounded operator between the weighted spaces of every atlas when
`y L` is elliptic uniformly degenerate. -/
theorem exists_isLinearisationOn_of_isEdgeElliptic [CompleteSpace 𝔸] (hell : IsEdgeElliptic g o F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (𝒰 : Atlas P o) (lam : ℝ) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1), IsLinearisationOn g F T := by
  choose Λ hΛc hΛ using fun c => exists_clm_eq_smul_linearizationAt hell (𝒰.isOrientedChart c)
    (𝒰.source_subset c) lam
  have hreg : ∀ c, 𝒰.region c ⊆ coords (𝒰.chart c) '' closure (𝒰.core c) ∧
      coords (𝒰.chart c) '' closure (𝒰.core c) ⊆ domain (𝒰.chart c) := fun c =>
    ⟨fun z hz => ⟨param (𝒰.chart c) z, subset_closure hz.1.2, coords_param hz.1.1⟩,
      image_subset_iff.2 fun x hx => coords_mem_domain (𝒰.closure_core_subset c hx)⟩
  have hbound : ∀ c, ∃ Tc : Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c)) →L[ℝ]
      Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c)),
      ∀ u, Tc u =ᵐ[volume.restrict (𝒰.region c)] fun z => Λ c z (u z) := by
    intro c
    have hK : IsCompact (coords (𝒰.chart c) '' closure (𝒰.core c)) :=
      (𝒰.isCompact_closure_core c).image_of_continuousOn
        ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono
          (𝒰.closure_core_subset c))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hΛc c).mono (hreg c).2)
    exact exists_clm_Lp_of_bound (((hΛc c).mono ((hreg c).1.trans (hreg c).2)).aestronglyMeasurable
        (𝒰.isOpen_region c).measurableSet)
      ((ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).2
        (Filter.Eventually.of_forall fun z hz => hC z ((hreg c).1 hz)))
  choose Tc hTc using hbound
  set S := (ContinuousLinearMap.pi fun c => (Tc c).comp (ContinuousLinearMap.proj c)).comp
    (edgeSobolevSubmodule 𝒰 lam).subtypeL
  set L := fun (c : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸 × OneJet 𝔸) => z 3 ^ (1 - lam) •
    linearization g F (𝒰.chart c) (𝒰.triv c) z (unweight lam (z 3) j.1, unweight lam (z 3) j.2)
    with hL
  -- the values of `S` are those of the linearisation
  have hval : ∀ (f : edgeSobolevSubmodule 𝒰 lam) c, S f c =ᵐ[volume.restrict (𝒰.region c)]
      fun z => L c z (f.1 c z) := by
    intro f c
    filter_upwards [hTc c (f.1 c), Atlas.IsWeightedForm.ae_isLieJet (isWeightedForm_coe f.2).1
      (isWeightedForm_coe f.2).2 c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z h1 h2 hz
    exact h1.trans (hΛ c z hz.1.1 hz.2 _ h2)
  have hmem : ∀ f, S f ∈ edgeLebesgueSubmodule 𝒰 (lam - 1) := by
    intro f
    obtain ⟨w1, w2⟩ := isWeightedForm_coe f.2
    refine ⟨fun c z => L c z (f.1 c z), hval f, fun c => ?_, fun c d => ?_⟩
    · filter_upwards [Atlas.IsWeightedForm.ae_isLieJet w1 w2 c] with z hz
      obtain ⟨h1, h2, h3⟩ := linearization_mem _ hlie (gram g (𝒰.chart c) z)
        (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z)
        (fun μ => (connectionIn_higgsIn_mem F (𝒰.chart c) (𝒰.triv c) z μ).1)
        (fun μ => (connectionIn_higgsIn_mem F (𝒰.chart c) (𝒰.triv c) z μ).2)
        (hz.unweight lam (z 3)).1 (hz.unweight lam (z 3)).2
      exact ⟨fun μ ν => ⟨by
        simp only [hL, linearization, Prod.smul_fst, Pi.smul_apply, (h1 μ ν).1, smul_neg],
        Submodule.smul_mem _ _ (h1 μ ν).2⟩, Submodule.smul_mem _ _ h2, Submodule.smul_mem _ _ h3⟩
    · have hm : ∀ c, MemLp (fun z => f.1 c z) 2 (volume.restrict (𝒰.region c)) := fun c =>
        Lp.memLp _
      filter_upwards [w1.unweight_ae_eq
          (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
        w2.unweight_ae_eq
          (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
        ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z e1 e2 hzc hd
      have hz : z ∈ 𝒰.overlap c d := ⟨hzc, hd⟩
      have hy : (0 : ℝ) < z 3 := hzc.2
      have hy' : (0 : ℝ) < 𝒰.change c d z 3 := (𝒰.change_mem_region hz).2
      have hone : ∀ r : ℝ, 0 < r → r ^ (lam - 1) * r ^ (1 - lam) = 1 := fun r hr => by
        rw [← Real.rpow_add hr, show lam - 1 + (1 - lam) = (0 : ℝ) by ring, Real.rpow_zero]
      have E1 : unweight lam (z 3) (f.1 c z).1 = 𝒰.changeJet c d z
          (unweight lam (𝒰.change c d z 3) (f.1 d (𝒰.change c d z)).1) := e1 hd
      have E2 : unweight lam (z 3) (f.1 c z).2 = 𝒰.changeJet c d z
          (unweight lam (𝒰.change c d z 3) (f.1 d (𝒰.change c d z)).2) := e2 hd
      simp only [hL, E1, E2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_smul,
        hone _ hy, hone _ hy', one_smul, 𝒰.linearizationAt_change g F hz
          (unweight lam (𝒰.change c d z 3) (f.1 d (𝒰.change c d z)).1,
            unweight lam (𝒰.change c d z 3) (f.1 d (𝒰.change c d z)).2)]
      refine ⟨fun μ ν => ?_, rfl, rfl⟩
      simp only [conjTarget, pullTarget, pullTwo, map_sum, map_smul, Atlas.conjMap_apply,
        Atlas.jacobianOf_change]
  refine ⟨S.codRestrict (edgeLebesgueSubmodule 𝒰 (lam - 1)) hmem, fun f c => ?_⟩
  exact hval f c

/-- **The linearisation is a bounded operator between the weighted spaces of every atlas.** -/
theorem exists_isLinearisationOn [CompleteSpace 𝔸] {t : Fin 3 → 𝔸} (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (𝒰 : Atlas P o) (lam : ℝ) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1), IsLinearisationOn g F T :=
  exists_isLinearisationOn_of_isEdgeElliptic (isEdgeElliptic_of_isNahmPole hlie hpole) hlie 𝒰 lam

end KapustinWitten

end
