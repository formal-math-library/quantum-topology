/-
Trivialisations of the tangent bundle along maps from compact star-shaped sets.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.PartitionOfUnity

/-!
# Trivialisations along a map from a star-shaped set

The tangent bundle of a complex manifold is trivial along a continuous map from a compact subset
of a normed space that is star-shaped about the origin.  The frame at a point is carried from
the origin along the ray in small steps, from one point to a nearby one by an average, with a
partition of unity, of the identifications given by finitely many charts.

In particular every disk has a trivialisation, and a homotopy of disks has trivialisations that
depend continuously on the parameter.

## Main results

* `HeegaardFloer.TrivializationFamily.mfderiv_chartAt_symm`: the derivative of the inverse of a
  chart is a change of tangent coordinates.
* `HeegaardFloer.TrivializationFamily.exists_frame`: a continuous frame along the map.
-/

noncomputable section

namespace HeegaardFloer

namespace TrivializationFamily

open Set Metric Filter
open scoped Manifold Topology

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

/-- The change of tangent coordinates from the preferred chart at `x` to that at `y`, at `z`. -/
abbrev change (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] (x y z : X) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  tangentCoordChange 𝓘(ℂ, Fin d → ℂ) x y z

/-- The source of the preferred chart at `x`. -/
abbrev dom (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] (x : X) : Set X :=
  (chartAt (Fin d → ℂ) x).source

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The source of an extended chart is that of the chart. -/
theorem extChartAt_source_eq (x : X) : (extChartAt 𝓘(ℂ, Fin d → ℂ) x).source = dom d x :=
  extChartAt_source _ x

/-- Changes of tangent coordinates compose. -/
theorem change_comp {x y z p : X} (hx : p ∈ dom d x) (hy : p ∈ dom d y) (hz : p ∈ dom d z) :
    (change d y z p).comp (change d x y p) = change d x z p :=
  ContinuousLinearMap.ext fun v => tangentCoordChange_comp
    (by simp only [extChartAt_source_eq]; exact ⟨⟨hx, hy⟩, hz⟩)

/-- The change of tangent coordinates from a chart to itself is the identity. -/
theorem change_self {x p : X} (hx : p ∈ dom d x) :
    change d x x p = ContinuousLinearMap.id ℂ (Fin d → ℂ) :=
  ContinuousLinearMap.ext fun v => tangentCoordChange_self (by rwa [extChartAt_source_eq])

/-- The change of tangent coordinates between two fixed charts is continuous. -/
theorem continuousOn_change (x y : X) : ContinuousOn (change d x y) (dom d x ∩ dom d y) := by
  simpa only [extChartAt_source_eq] using continuousOn_tangentCoordChange (I := 𝓘(ℂ, Fin d → ℂ)) x y

/-- The derivative of the inverse of the chart at `x₀`, at the coordinates of `x`, is the change
of tangent coordinates from the chart at `x₀` to the chart at `x`. -/
theorem mfderiv_chartAt_symm {x₀ x : X} (hx : x ∈ dom d x₀) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
        (chartAt (Fin d → ℂ) x₀ x) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = change d x₀ x x := by
  have h : ((mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
        (chartAt (Fin d → ℂ) x₀ x) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).comp (change d x x₀ x) =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    rw [change, ← mfderiv_chartAt_eq_tangentCoordChange hx]
    exact (mdifferentiable_chart (I := 𝓘(ℂ, Fin d → ℂ)) x₀).symm_comp_deriv hx
  refine ContinuousLinearMap.ext fun (v : Fin d → ℂ) => ?_
  have h2 : change d x x₀ x (change d x₀ x x v) = v :=
    (DFunLike.congr_fun (change_comp hx (mem_chart_source _ x) hx) v).trans
      (DFunLike.congr_fun (change_self hx) v)
  exact (congrArg (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
    (chartAt (Fin d → ℂ) x₀ x)) h2.symm).trans (DFunLike.congr_fun h (change d x₀ x x v))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average, with weights `χ i` at `b'`, of the identifications by the charts at `c i` of the
tangent space at `f b'` with that at `f b`. -/
def step (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {ι : Type*} [Fintype ι] (f : E → X) (c : ι → X) (χ : ι → E → ℝ)
    (b b' : E) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ∑ i, (χ i b' : ℂ) • (change d (c i) (f b) (f b)).comp (change d (f b') (c i) (f b'))

/-- The frame carried `m` steps along the ray to `z`. -/
def rayFrame (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {ι : Type*} [Fintype ι] (f : E → X) (c : ι → X) (χ : ι → E → ℝ)
    (N : ℕ) :
    ℕ → E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)
  | 0, _ => ContinuousLinearMap.id ℂ (Fin d → ℂ)
  | m + 1, z => (rayFrame d f c χ N m z).comp
      (step d f c χ (((m : ℝ) / N) • z) ((((m + 1 : ℕ) : ℝ) / N) • z))

/-- Along a continuous map from a compact star-shaped set there is a continuous frame of the
tangent bundle. -/
theorem exists_frame {K : Set E} (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) {f : E → X} (hf : ContinuousOn f K) :
    ∃ Ψ : E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ∀ a ∈ K,
      (Ψ a).det ≠ 0 ∧ ∀ x₀, f a ∈ dom d x₀ →
        ContinuousWithinAt (fun b => (Ψ b).comp (change d x₀ (f b) (f b))) K a := by
  classical
  have hz : ∀ (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (r : ℝ), r = 0 → (r : ℂ) • A = 0 :=
    fun A r h => ContinuousLinearMap.ext fun v => by simp [h]
  -- finitely many charts and weights
  obtain ⟨t, ht⟩ := (hK.image_of_continuousOn hf).elim_finite_subcover
    (fun x : X => dom d x) (fun x => (chartAt (Fin d → ℂ) x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set U : ↥t → Set K := fun i => (fun a : K => f a) ⁻¹' dom d (i : X) with hU
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := K) isClosed_univ U
    (fun i => (chartAt (Fin d → ℂ) (i : X)).open_source.preimage
      (continuousOn_iff_continuous_domRestrict.1 hf))
    fun a _ => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem f a.2))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  set c : ↥t → X := fun i => (i : X) with hc
  set χ : ↥t → E → ℝ := fun i a => if h : a ∈ K then ρ i ⟨a, h⟩ else 0 with hχ
  have hχc : ∀ i, ContinuousOn (χ i) K := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (χ i) = ρ i := funext fun a => by
      simp only [Set.domRestrict_apply, hχ, dif_pos a.2]
    rw [this]
    exact (ρ i).continuous
  have hsum : ∀ a ∈ K, ∑ i, χ i a = 1 := fun a ha => by
    have := ρ.sum_eq_one (x := ⟨a, ha⟩) (mem_univ _)
    rw [finsum_eq_sum_of_fintype] at this
    simpa [hχ, ha] using this
  -- where a weight may be non-zero, its chart is defined nearby
  have hsupp : ∀ i, ∀ a ∈ K, f a ∉ dom d (c i) → ∀ᶠ b in 𝓝[K] a, χ i b = 0 := by
    intro i a ha h
    have h1 : (⟨a, ha⟩ : K) ∉ tsupport (ρ i) := fun h2 => h (hρ i h2)
    have h2 : ∀ᶠ b : K in 𝓝 ⟨a, ha⟩, ρ i b = 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    rw [nhdsWithin_eq_map_subtype_coe ha, eventually_map]
    filter_upwards [h2] with b hb
    simp only [hχ, dif_pos b.2]
    exact hb
  have hfU : ∀ {x : X} {a : E}, a ∈ K → f a ∈ dom d x → ∀ᶠ b in 𝓝[K] a, f b ∈ dom d x :=
    fun {x a} ha h => (hf a ha).preimage_mem_nhdsWithin
      ((chartAt (Fin d → ℂ) x).open_source.mem_nhds h)
  -- the good pairs form a neighbourhood of the diagonal
  have hdiag : ∀ a ∈ K, ∀ᶠ p in 𝓝[K ×ˢ K] (a, a),
      (∀ i, f a ∉ dom d (c i) → ∀ᶠ b in 𝓝[K] p.2, χ i b = 0) ∧
      (∀ i, f a ∈ dom d (c i) → f p.1 ∈ dom d (c i) ∧ f p.2 ∈ dom d (c i)) ∧
      (step d f c χ p.1 p.2).det ≠ 0 := by
    intro a ha
    have hfst : Tendsto (Prod.fst : E × E → E) (𝓝[K ×ˢ K] (a, a)) (𝓝[K] a) :=
      tendsto_fst.mono_left (le_of_eq (nhdsWithin_prod_eq a a K K))
    have hsnd : Tendsto (Prod.snd : E × E → E) (𝓝[K ×ˢ K] (a, a)) (𝓝[K] a) :=
      tendsto_snd.mono_left (le_of_eq (nhdsWithin_prod_eq a a K K))
    have h0 : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), ∀ i, f a ∉ dom d (c i) →
        ∀ᶠ b in 𝓝[K] p.2, χ i b = 0 :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        hsnd.eventually (eventually_eventually_nhdsWithin.2 (hsupp i a ha h))
    have h1 : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), ∀ i, f a ∈ dom d (c i) →
        f p.1 ∈ dom d (c i) ∧ f p.2 ∈ dom d (c i) :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        (hfst.eventually (hfU ha h)).and (hsnd.eventually (hfU ha h))
    have hbase : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), f p.1 ∈ dom d (f a) ∧ f p.2 ∈ dom d (f a) :=
      (hfst.eventually (hfU ha (mem_chart_source _ _))).and
        (hsnd.eventually (hfU ha (mem_chart_source _ _)))
    -- the step, read in the chart at `f a`
    set R : E × E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun p =>
      ∑ i, if f a ∈ dom d (c i) then
        (χ i p.2 : ℂ) • (change d (c i) (f a) (f p.1)).comp (change d (f a) (c i) (f p.2)) else 0
      with hR
    have hRa : R (a, a) = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      have : ∀ i, (if f a ∈ dom d (c i) then
          (χ i a : ℂ) • (change d (c i) (f a) (f a)).comp (change d (f a) (c i) (f a)) else 0) =
          (χ i a : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ) := fun i => by
        split_ifs with h
        · rw [change_comp (mem_chart_source _ _) h (mem_chart_source _ _),
            change_self (mem_chart_source _ _)]
        · exact (hz _ _ ((hsupp i a ha h).self_of_nhdsWithin ha)).symm
      simp only [hR, this]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum a ha, Complex.ofReal_one, one_smul]
    have hRc : ContinuousWithinAt R (K ×ˢ K) (a, a) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      split_ifs with h
      · have hT : ∀ (x y : X), f a ∈ dom d x → f a ∈ dom d y →
            ContinuousWithinAt (fun b => change d x y (f b)) K a := fun x y hx hy =>
          ((continuousOn_change x y).continuousAt
            (((chartAt (Fin d → ℂ) x).open_source.inter
              (chartAt (Fin d → ℂ) y).open_source).mem_nhds
              ⟨hx, hy⟩)).comp_continuousWithinAt (hf a ha)
        have hχ' : ContinuousWithinAt (fun b => (χ i b : ℂ)) K a :=
          Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hχc i a ha)
        exact (Tendsto.comp hχ' hsnd).smul
          (((isBoundedBilinearMap_comp (𝕜 := ℂ)).continuous.tendsto _).comp
            ((Tendsto.comp (hT _ _ h (mem_chart_source _ _)) hfst).prodMk_nhds
              (Tendsto.comp (hT _ _ (mem_chart_source _ _) h) hsnd)))
      · exact tendsto_const_nhds
    have hdet : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), (R p).det ≠ 0 := by
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
        hRc).eventually_ne ?_
      simp only [Function.comp_apply, hRa]
      exact (LinearMap.det_id (A := ℂ) (M := Fin d → ℂ)).trans_ne one_ne_zero
    filter_upwards [h0, h1, hbase, hdet, eventually_mem_nhdsWithin] with p hp0 hp1 hpa hpd hpK
    refine ⟨hp0, hp1, fun hzero => hpd ?_⟩
    have : R p = (change d (f p.1) (f a) (f p.1)).comp
        ((step d f c χ p.1 p.2).comp (change d (f a) (f p.2) (f p.2))) := by
      simp only [step, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [ContinuousLinearMap.comp_assoc,
          change_comp hpa.2 (mem_chart_source _ _) (hp1 i h).2,
          ← ContinuousLinearMap.comp_assoc,
          change_comp (hp1 i h).1 (mem_chart_source _ _) hpa.1]
      · exact (hz _ _ ((hp0 i h).self_of_nhdsWithin hpK.2)).symm
    rw [this]
    have hmul : ∀ A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), (A.comp B).det = A.det * B.det :=
      fun A B => LinearMap.det_comp _ _
    rw [hmul, hmul, hzero, zero_mul, mul_zero]
  -- a uniform step
  choose! ε hε hεgood using fun a (ha : a ∈ K) => Metric.mem_nhdsWithin_iff.1 (hdiag a ha)
  obtain ⟨δ, hδ, hδball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun a : K => ball (a : E) (ε a)) (fun a => isOpen_ball)
    fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hε a ha)⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (le_max_right R 0) hδ.le) hN
  have hmem : ∀ z ∈ K, ∀ m : ℕ, m ≤ N → ((m : ℝ) / N) • z ∈ K := fun z hz m hm =>
    hray z hz _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hm)⟩
  have hpair : ∀ z ∈ K, ∀ m : ℕ, m + 1 ≤ N → ∃ a ∈ K,
      (∀ i, f a ∉ dom d (c i) → ∀ᶠ b in 𝓝[K] ((((m + 1 : ℕ) : ℝ) / N) • z), χ i b = 0) ∧
      (∀ i, f a ∈ dom d (c i) → f (((m : ℝ) / N) • z) ∈ dom d (c i) ∧
        f ((((m + 1 : ℕ) : ℝ) / N) • z) ∈ dom d (c i)) ∧
      (step d f c χ (((m : ℝ) / N) • z) ((((m + 1 : ℕ) : ℝ) / N) • z)).det ≠ 0 := by
    intro z hz m hm
    have h1 := hmem z hz m (Nat.le_of_succ_le hm)
    have h2 := hmem z hz (m + 1) hm
    obtain ⟨a, ha⟩ := hδball _ h1
    suffices h : ((((m : ℝ) / N) • z), (((m + 1 : ℕ) : ℝ) / N) • z) ∈
        ball ((a : E), (a : E)) (ε a) from ⟨a, a.2, (hεgood a a.2 ⟨h, h1, h2⟩ :)⟩
    rw [← ball_prod_same]
    refine ⟨ha (mem_ball_self hδ), ha ?_⟩
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, Nat.cast_add,
      Nat.cast_one, show ((m : ℝ) + 1) / N - (m : ℝ) / N = 1 / N by ring,
      abs_of_pos (by positivity)]
    calc 1 / (N : ℝ) * ‖z‖ ≤ 1 / N * max R 0 :=
          mul_le_mul_of_nonneg_left ((hR z hz).trans (le_max_left _ _)) (by positivity)
      _ < δ := by
          rw [div_lt_iff₀ hδ] at hN
          rw [one_div_mul_eq_div, div_lt_iff₀ hN0]
          linarith
  have key : ∀ m : ℕ, m ≤ N → ∀ z ∈ K, (rayFrame d f c χ N m z).det ≠ 0 ∧
      ∀ x₀, f (((m : ℝ) / N) • z) ∈ dom d x₀ → ContinuousWithinAt (fun b =>
        (rayFrame d f c χ N m b).comp
          (change d x₀ (f (((m : ℝ) / N) • b)) (f (((m : ℝ) / N) • b)))) K z := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      refine ⟨(LinearMap.det_id (A := ℂ) (M := Fin d → ℂ)).trans_ne one_ne_zero, fun x₀ _ => ?_⟩
      simp only [rayFrame, Nat.cast_zero, zero_div, zero_smul]
      exact continuousWithinAt_const
    | succ m ih =>
      intro hm z hz
      obtain ⟨ihd, ihc⟩ := ih (Nat.le_of_succ_le hm) z hz
      obtain ⟨a, ha, hp0, hp1, hdet⟩ := hpair z hz m hm
      refine ⟨?_, fun x₀ hx₀ => ?_⟩
      · simp only [rayFrame]
        exact (LinearMap.det_comp _ _).trans_ne (mul_ne_zero ihd hdet)
      -- positions of the two points
      set B : E → E := fun b => (((m + 1 : ℕ) : ℝ) / N) • b with hB
      set A : E → E := fun b => ((m : ℝ) / N) • b with hA
      have hAK : MapsTo A K K := fun b hb => hmem b hb m (Nat.le_of_succ_le hm)
      have hBK : MapsTo B K K := fun b hb => hmem b hb (m + 1) hm
      have hfA : ContinuousWithinAt (fun b => f (A b)) K z :=
        (hf _ (hAK hz)).comp (by fun_prop) hAK
      have hfB : ContinuousWithinAt (fun b => f (B b)) K z :=
        (hf _ (hBK hz)).comp (by fun_prop) hBK
      have hBT : Tendsto B (𝓝[K] z) (𝓝[K] B z) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Continuous.continuousWithinAt (by fun_prop : Continuous B)).tendsto)
          (eventually_mem_nhdsWithin.mono hBK)
      -- the terms of the next frame, in the chart at `x₀`
      set T : ↥t → E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun i b =>
        if f (B z) ∈ dom d (c i) ∧ f (A z) ∈ dom d (c i) then
          (χ i (B b) : ℂ) • ((rayFrame d f c χ N m b).comp
            (change d (c i) (f (A b)) (f (A b)))).comp
            (change d x₀ (c i) (f (B b)))
        else 0 with hT
      have hTc : ContinuousWithinAt (fun b => ∑ i, T i b) K z := by
        refine tendsto_finsetSum _ fun i _ => ?_
        simp only [hT]
        split_ifs with h
        · refine ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hχc i _ (hBK hz)).comp (by fun_prop) hBK))).smul ?_
          refine ((isBoundedBilinearMap_comp (𝕜 := ℂ)).continuous.tendsto _).comp
            ((ihc (c i) h.2).prodMk_nhds ?_)
          exact ContinuousAt.comp_continuousWithinAt (f := fun b => f (B b)) (x := z)
            (g := change d x₀ (c i)) ((continuousOn_change x₀ (c i)).continuousAt
            (((chartAt (Fin d → ℂ) x₀).open_source.inter
              (chartAt (Fin d → ℂ) (c i)).open_source).mem_nhds
              ⟨hx₀, h.1⟩)) hfB
        · exact tendsto_const_nhds
      have heq : ∀ᶠ b in 𝓝[K] z,
          (rayFrame d f c χ N (m + 1) b).comp (change d x₀ (f (B b)) (f (B b))) = ∑ i, T i b := by
        have hgood : ∀ᶠ b in 𝓝[K] z, ∀ i,
            (f (B z) ∈ dom d (c i) ∧ f (A z) ∈ dom d (c i) →
              f (B b) ∈ dom d (c i) ∧ f (A b) ∈ dom d (c i)) ∧
            (¬ (f (B z) ∈ dom d (c i) ∧ f (A z) ∈ dom d (c i)) → χ i (B b) = 0) := by
          refine eventually_all.2 fun i => ?_
          by_cases h : f (B z) ∈ dom d (c i) ∧ f (A z) ∈ dom d (c i)
          · filter_upwards [hfB.preimage_mem_nhdsWithin
              ((chartAt (Fin d → ℂ) (c i)).open_source.mem_nhds h.1),
              hfA.preimage_mem_nhdsWithin
              ((chartAt (Fin d → ℂ) (c i)).open_source.mem_nhds h.2)] with b hb1 hb2
            exact ⟨fun _ => ⟨hb1, hb2⟩, fun h' => absurd h h'⟩
          · have hev : ∀ᶠ b in 𝓝[K] B z, χ i b = 0 := by
              by_cases hai : f a ∈ dom d (c i)
              · exact absurd ⟨(hp1 i hai).2, (hp1 i hai).1⟩ h
              · exact hp0 i hai
            filter_upwards [hBT.eventually hev] with b hb
            exact ⟨fun h' => absurd h' h, fun _ => hb⟩
        have hB0 : ∀ᶠ b in 𝓝[K] z, f (B b) ∈ dom d x₀ :=
          hfB.preimage_mem_nhdsWithin ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds hx₀)
        filter_upwards [hgood, hB0] with b hb hb0
        simp only [rayFrame, step, ContinuousLinearMap.comp_finsetSum,
          ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hT]
        split_ifs with h
        · simp only [hA, hB] at hb hb0 ⊢
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
            change_comp hb0 (mem_chart_source _ _) ((hb i).1 h).1,
            ← ContinuousLinearMap.comp_assoc]
        · simp only [hB] at hb ⊢
          rw [(hb i).2 h]
          exact ContinuousLinearMap.ext fun v => by simp
      exact hTc.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hz)
  refine ⟨rayFrame d f c χ N N, fun a ha => ⟨(key N le_rfl a ha).1, fun x₀ hx₀ => ?_⟩⟩
  have h := (key N le_rfl a ha).2 x₀ (by rw [div_self hN0.ne', one_smul]; exact hx₀)
  simpa only [div_self hN0.ne', one_smul] using h

end TrivializationFamily

end HeegaardFloer
