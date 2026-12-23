/-
Gauge transformations supported in a chart.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeSize

/-!
# Gauge transformations supported in a chart

A function on the coordinates of a chart with values in the structure group that is one off a
compact set is a gauge transformation over the whole interior.

## Main definitions

* `FurtherNotions.NahmPole.IsSmallGauge`: gauge transformations near the identity with given support.

## Main results

* `FurtherNotions.NahmPole.exists_isSmallGauge`: small in one chart is small in all.
* `FurtherNotions.NahmPole.exists_supported_gauge`: this gauge transformation.
* `FurtherNotions.NahmPole.exists_supported_fields`: the fields to which it carries given ones.
-/

open Set Filter Gauge KapustinWitten
open FurtherTheory.NahmPole (coords_normal_eq_zero)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {j : P.ι} {S : Set Coord}

/-- The gauge transformation `h` is the identity off `M` and at the boundary, and its size is at
most `η` in the charts of an atlas. -/
structure IsSmallGauge {o : Manifold.Orientation (𝓡∂ 4) W} (𝒰 : Atlas P o)
    (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (M : Set W) (η : ℝ) : Prop where
  eq_one : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ M → h.toFun i i x = 1
  gaugeSize_le : ∀ c, ∀ z ∈ 𝒰.region c, gaugeSize (𝒰.chart c) (𝒰.triv c) h z ≤ η
  isTrivialAt : ∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x

/-- A compact manifold has an atlas. -/
theorem nonempty_atlas [CompactSpace W] [T2Space W] (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) : Nonempty (Atlas P o) := by
  choose φ j hφ hj O hO hxO hOc hOφ using fun y : W => exists_isOrientedChart_core P o y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun y _ => mem_iUnion.2 ⟨y, hxO y⟩
  refine ⟨{ size := t.card
            chart := fun k => φ (t.equivFin.symm k)
            triv := fun k => j (t.equivFin.symm k)
            core := fun k => O (t.equivFin.symm k)
            isOrientedChart := fun _ => hφ _
            source_subset := fun _ => hj _
            isOpen_core := fun _ => hO _
            isCompact_closure_core := fun _ => hOc _
            closure_core_subset := fun _ => hOφ _
            exists_mem_core := fun y => ?_ }⟩
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨t.equivFin ⟨v, hv⟩, by simpa using hyv⟩

/-- **Small gauge transformations.**  A gauge transformation supported over a fixed compact set of
coordinates of one chart and small there is small in the charts of an atlas. -/
theorem exists_isSmallGauge [T2Space W] [CompleteSpace 𝔸] {o : Manifold.Orientation (𝓡∂ 4) W}
    (𝒰 : Atlas P o) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hj : ψ.source ⊆ P.baseSet j)
    {S₀ : Set Coord} (hS₀ : IsCompact S₀) (hS₀d : S₀ ⊆ domain ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ)
      (S : Set Coord) (r : ℝ), IsCompact S → S ⊆ S₀ → 0 ≤ r →
      (∀ i, ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ param ψ '' S → h.toFun i i x = 1) →
      (∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x) →
      (∀ z ∈ S, 0 < z 3 → gaugeSize ψ j h z ≤ r) → IsSmallGauge 𝒰 h (param ψ '' S) (C * r) := by
  have hcl : ∀ S, IsCompact S → S ⊆ domain ψ → IsClosed (param ψ '' S) := fun S hS hSd =>
    (hS.image_of_continuousOn ((contMDiffOn_param hψ).continuousOn.mono hSd)).isClosed
  have hsrc : ∀ S ⊆ domain ψ, param ψ '' S ⊆ ψ.source := fun S hSd => by
    rintro _ ⟨z, hz, rfl⟩
    exact param_mem_source (hSd hz)
  have hC : ∀ c, ∃ C, 0 ≤ C ∧ ∀ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
      ∀ z ∈ coords (𝒰.chart c) '' (closure (𝒰.core c) ∩ param ψ '' S₀), 0 < z 3 →
        gaugeSize (𝒰.chart c) (𝒰.triv c) h z ≤
          C * gaugeSize ψ j h (coords ψ (param (𝒰.chart c) z)) := fun c => by
    have hs : closure (𝒰.core c) ∩ param ψ '' S₀ ⊆ (𝒰.chart c).source := fun y hy =>
      𝒰.closure_core_subset c hy.1
    refine exists_gaugeSize_le (𝒰.isOrientedChart c).1 hψ _ j
      (((𝒰.isCompact_closure_core c).inter_right (hcl _ hS₀ hS₀d)).image_of_continuousOn
        ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono hs)) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyψ := hsrc _ hS₀d hy.2
    refine ⟨coords_mem_domain (hs hy), ?_⟩
    rw [mem_preimage, param_coords (hs hy)]
    exact ⟨hyψ, 𝒰.source_subset c (hs hy), hj hyψ⟩
  choose C hC0 hC using hC
  have hCs : ∀ c, C c ≤ 1 + ∑ c, C c := fun c =>
    (Finset.single_le_sum (fun c _ => hC0 c) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_left one_pos.le)
  have hCp : 0 < 1 + ∑ c, C c :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun c _ => hC0 c)
  refine ⟨1 + ∑ c, C c, hCp, fun h S r hS hSS₀ hr h1 ht hsz => ⟨h1, fun c z hz => ?_, ht⟩⟩
  obtain ⟨⟨hzd, hzc⟩, hpos⟩ := hz
  have hzs := param_mem_source hzd
  by_cases hzM : param (𝒰.chart c) z ∈ param ψ '' S
  · obtain ⟨w, hw, hwz⟩ := hzM
    have hwd := hS₀d (hSS₀ hw)
    have h2 := hC c h z ⟨_, ⟨subset_closure hzc, w, hSS₀ hw, hwz⟩, coords_param hzd⟩ hpos
    rw [← hwz, coords_param hwd] at h2
    have hw3 : 0 < w 3 := (param_mem_interior_iff hψ hwd).1
      (hwz ▸ (param_mem_interior_iff (𝒰.isOrientedChart c).1 hzd).2 hpos)
    exact h2.trans ((mul_le_mul_of_nonneg_left (hsz w hw hw3) (hC0 c)).trans
      (mul_le_mul_of_nonneg_right (hCs c) hr))
  · rw [gaugeSize_eq_zero (𝒰.isOrientedChart c).1 (hcl S hS (hSS₀.trans hS₀d)) (h1 _) hzd hpos
      (𝒰.source_subset c hzs) hzM]
    exact mul_nonneg hCp.le hr

open scoped Classical in
/-- **Gauge transformations supported in a chart.**  A function of the coordinates of a chart with
values in the structure group, equal to one off a compact set, whose size tends to zero at the
boundary, is the local form of a gauge transformation that is the identity off this set and at the
boundary. -/
theorem exists_supported_gauge [T2Space W] [CompleteSpace 𝔸]
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hj : ψ.source ⊆ P.baseSet j) (hS : IsCompact S) (hSd : S ⊆ domain ψ) {f k : Coord → 𝔸}
    (hf : ContDiffOn ℝ ∞ f (domain ψ ∩ {z | 0 < z 3}))
    (hfk : ∀ z ∈ domain ψ ∩ {z | 0 < z 3}, f z ∈ G ∧ k z ∈ G ∧ f z * k z = 1 ∧ k z * f z = 1)
    (h1 : ∀ z ∈ domain ψ, z ∉ S → f z = 1)
    (ht : ∀ z₀ ∈ S, z₀ 3 = 0 → Tendsto (edgeSize f) (𝓝[domain ψ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) :
    ∃ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
      (∀ z ∈ domain ψ, 0 < z 3 → readIn ψ (h.toFun j j) =ᶠ[𝓝 z] f) ∧
      (∀ i, ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ param ψ '' S → h.toFun i i x = 1) ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x := by
  set M := param ψ '' S
  have hM : IsClosed M :=
    (hS.image_of_continuousOn ((contMDiffOn_param hψ).continuousOn.mono hSd)).isClosed
  have hMs : M ⊆ ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact param_mem_source (hSd hz)
  have hpos : ∀ x : interiorOpens W, (x : W) ∈ ψ.source →
      coords ψ x ∈ domain ψ ∩ {z | 0 < z 3} := fun x hx =>
    ⟨coords_mem_domain hx, (param_mem_interior_iff hψ (coords_mem_domain hx)).1
      (by rw [param_coords hx]; exact x.2)⟩
  let a : (Coord → 𝔸) → P.ι → interiorOpens W → 𝔸 := fun q i x =>
    if (x : W) ∈ M then P.transition i j x * q (coords ψ x) * P.transition j i x else 1
  have hin : ∀ i, ∀ x : interiorOpens W, (x : W) ∈ P.baseSet i → (x : W) ∈ ψ.source →
      a f i x = P.transition i j x * f (coords ψ x) * P.transition j i x := fun i x hi hx => by
    by_cases hxM : (x : W) ∈ M
    · exact if_pos hxM
    · have hxS : coords ψ x ∉ S := fun h => hxM ⟨_, h, param_coords hx⟩
      rw [show a f i x = 1 from if_neg hxM, h1 _ (coords_mem_domain hx) hxS, mul_one,
        transition_inverse i j ⟨hi, hj hx⟩]
  have hoff : ∀ q i, ∀ x : interiorOpens W, (x : W) ∉ M → a q i x = 1 := fun q i x hx => if_neg hx
  have hsm : ∀ i, ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ (a f i) ((interiorBundle P).baseSet i) := by
    intro i x hx
    by_cases hxM : (x : W) ∈ M
    · set O : Set (interiorOpens W) := Subtype.val ⁻¹' (P.baseSet i ∩ ψ.source)
      have hO : IsOpen O :=
        ((P.isOpen_baseSet i).inter ψ.open_source).preimage continuous_subtype_val
      have hT : ∀ b c, (∀ y ∈ O, (y : W) ∈ P.baseSet b ∩ P.baseSet c) →
          ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ (fun y : interiorOpens W => P.transition b c y) O :=
        fun b c hbc => (P.contMDiffOn_transition b c).comp contMDiff_subtype_val.contMDiffOn hbc
      have hc : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ (fun y : interiorOpens W => f (coords ψ y)) O :=
        hf.contMDiffOn.comp ((contMDiffOn_coords hψ).comp contMDiff_subtype_val.contMDiffOn
          fun y hy => hy.2) fun y hy => hpos y hy.2
      exact (((contMDiffOn_mul (contMDiffOn_mul (hT i j fun y hy => ⟨hy.1, hj hy.2⟩) hc)
        (hT j i fun y hy => ⟨hj hy.2, hy.1⟩)).congr fun y hy => hin i y hy.1 hy.2).contMDiffAt
          (hO.mem_nhds ⟨hx, hMs hxM⟩)).contMDiffWithinAt
    · exact (contMDiffAt_const.congr_of_eventuallyEq (mem_of_superset
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hM.isOpen_compl.mem_nhds hxM))
        fun y hy => hoff f i y hy)).contMDiffWithinAt
  have hab : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
      a f i x ∈ G ∧ a k i x ∈ G ∧ a f i x * a k i x = 1 ∧ a k i x * a f i x = 1 := by
    intro i x hx
    by_cases hxM : (x : W) ∈ M
    · have hxs := hMs hxM
      have hij := transition_inverse (Q := P) i j ⟨hx, hj hxs⟩
      have hji := transition_inverse (Q := P) j i ⟨hj hxs, hx⟩
      have hi1 := P.transition_mem i j x ⟨hx, hj hxs⟩
      have hi2 := P.transition_mem j i x ⟨hj hxs, hx⟩
      obtain ⟨m1, m2, m3, m4⟩ := hfk _ (hpos x hxs)
      have hmul : ∀ p q : 𝔸, p * q = 1 → P.transition i j x * p * P.transition j i x *
          (P.transition i j x * q * P.transition j i x) = 1 := fun p q hpq => by
        rw [mul_assoc, ← mul_assoc (P.transition j i x), ← mul_assoc (P.transition j i x), hji,
          one_mul, mul_assoc (P.transition i j x), ← mul_assoc p, hpq, one_mul, hij]
      simp only [a, if_pos hxM]
      exact ⟨mul_mem (mul_mem hi1 m1) hi2, mul_mem (mul_mem hi1 m2) hi2, hmul _ _ m3, hmul _ _ m4⟩
    · simp only [a, if_neg hxM, mul_one, and_self, and_true]
      exact G.one_mem
  have hcomp : ∀ i l, ∀ x ∈ (interiorBundle P).baseSet i ∩ (interiorBundle P).baseSet l,
      a f l x = (interiorBundle P).transition l i x * a f i x *
        (interiorBundle P).transition i l x := by
    intro i l x hx
    show a f l x = P.transition l i x * a f i x * P.transition i l x
    by_cases hxM : (x : W) ∈ M
    · have hxj := hj (hMs hxM)
      simp only [a, if_pos hxM]
      rw [← P.transition_mul l i j x ⟨hx.symm, hxj⟩, ← P.transition_mul j i l x ⟨⟨hxj, hx.1⟩, hx.2⟩]
      simp only [mul_assoc]
    · simp only [a, if_neg hxM, mul_one]
      exact (transition_inverse l i hx.symm).symm
  obtain ⟨h, hh⟩ : ∃ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
      ∀ i, ∀ x ∈ (interiorBundle P).baseSet i, h.toFun i i x = a f i x :=
    ⟨ofLocal (a f) (a k) hsm hab hcomp, fun i x hx => ofLocal_toFun hx⟩
  have hj' : ∀ z ∈ domain ψ, 0 < z 3 → readIn ψ (h.toFun j j) =ᶠ[𝓝 z] f := fun z hz hz3 => by
    filter_upwards [(isOpen_domain_inter_pos ψ).mem_nhds ⟨hz, hz3⟩] with w hw
    have hw' := param_mem_source hw.1
    rw [readIn_apply hψ hw.1 hw.2]
    refine (hh j _ (hj hw')).trans ((hin j _ (hj hw') hw').trans ?_)
    show _ * f (coords ψ (param ψ w)) * _ = _
    rw [P.transition_self j _ (hj hw'), one_mul, mul_one, coords_param hw.1]
  have hone : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ M → h.toFun i i x = 1 :=
    fun i x hx hxM => (hh i x hx).trans (hoff f i x hxM)
  refine ⟨h, hj', hone, fun x hx => ?_⟩
  by_cases hxM : x ∈ M
  · have hxs := hMs hxM
    have hzS : coords ψ x ∈ S := by
      obtain ⟨z, hz, hzx⟩ := hxM
      rwa [← hzx, coords_param (hSd hz)]
    have hs : ∀ᶠ y : interiorOpens W in comap Subtype.val (𝓝 x), (y : W) ∈ ψ.source :=
      preimage_mem_comap (ψ.open_source.mem_nhds hxs)
    have hc : Tendsto (fun y : interiorOpens W => coords ψ y) (comap Subtype.val (𝓝 x))
        (𝓝[domain ψ ∩ {z | 0 < z 3}] (coords ψ x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((contMDiffOn_coords hψ).continuousOn.continuousAt
        (ψ.open_source.mem_nhds hxs)).tendsto).comp tendsto_comap, hs.mono hpos⟩
    refine isTrivialAt_of_chart hψ hxs (hj hxs) (((ht _ hzS
      (coords_normal_eq_zero hψ hxs hx)).comp hc).congr' (hs.mono fun y hy => ?_))
    exact (edgeSize_congr (hj' _ (hpos y hy).1 (hpos y hy).2)).symm
  · intro φ hφ hxφ i hi
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
      preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi),
      preimage_mem_comap (hM.isOpen_compl.mem_nhds hxM)] with y hy hyi hyM
    have hp := param_coords hy
    exact (gaugeSize_eq_zero hφ hM (hone i) (coords_mem_domain hy) (readIn_coords hφ h hy hyi).1
      (by rwa [hp]) (by rwa [hp])).symm

/-- **Fields moved by a gauge transformation supported in a chart.** -/
theorem exists_supported_fields [T2Space W] [CompleteSpace 𝔸] (hG : HasCurves G) (F : Fields P)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hj : ψ.source ⊆ P.baseSet j) (hS : IsCompact S)
    (hSd : S ⊆ domain ψ) {f k : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f (domain ψ ∩ {z | 0 < z 3}))
    (hfk : ∀ z ∈ domain ψ ∩ {z | 0 < z 3}, f z ∈ G ∧ k z ∈ G ∧ f z * k z = 1 ∧ k z * f z = 1)
    (h1 : ∀ z ∈ domain ψ, z ∉ S → f z = 1)
    (ht : ∀ z₀ ∈ S, z₀ 3 = 0 → Tendsto (edgeSize f) (𝓝[domain ψ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) :
    ∃ (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (F' : Fields P),
      Carries h F F' ∧
      ((∀ i, ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ param ψ '' S → h.toFun i i x = 1) ∧
        (∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x) ∧
        ∀ z ∈ domain ψ, 0 < z 3 → gaugeSize ψ j h z = edgeSize f z) ∧
      (∀ i, ∀ x : interiorOpens W, (x : W) ∉ param ψ '' S →
        F'.connection.form i x = F.connection.form i x ∧ F'.higgs.1 i x = F.higgs.1 i x) ∧
      ∀ z ∈ domain ψ, 0 < z 3 → ∀ μ,
        F'.connectionIn ψ j z μ =
            k z * F.connectionIn ψ j z μ * f z + k z * fderiv ℝ f z (Pi.single μ 1) ∧
          F'.higgsIn ψ j z μ = k z * F.higgsIn ψ j z μ * f z := by
  obtain ⟨h, hin, hone, htr⟩ := exists_supported_gauge hψ hj hS hSd hf hfk h1 ht
  obtain ⟨F', hF'⟩ := exists_carries hG h F
  have hM : IsClosed (param ψ '' S) :=
    (hS.image_of_continuousOn ((contMDiffOn_param hψ).continuousOn.mono hSd)).isClosed
  refine ⟨h, F', hF', ⟨hone, htr, fun z hz hpos => edgeSize_congr (hin z hz hpos)⟩,
    fun i x hxM => ?_, fun z hz hpos μ => ?_⟩
  · by_cases hx : x ∈ (interiorBundle P).baseSet i
    · have hev : h.toFun i i =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [((interiorBundle P).isOpen_baseSet i).mem_nhds hx,
          continuous_subtype_val.continuousAt.preimage_mem_nhds (hM.isOpen_compl.mem_nhds hxM)]
          with y hy hyM using hone i y hy hyM
      have hv : ∀ v : Fin 1 → TangentSpace (𝓡∂ 4) x, v = ![v 0] := fun v =>
        funext fun l => by rw [Subsingleton.elim l 0]; rfl
      have hc := carries_iff.1 hF' i x hx
      constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_ <;> rw [hv v]
      · rw [(hc (v 0)).1, gauged_congr hev, hev.eq_of_nhds, Ring.inverse_one]
        simp [gauged, mvfderiv_const]
      · rw [(hc (v 0)).2, hev.eq_of_nhds, Ring.inverse_one, one_mul, mul_one]
    · rw [F'.connection.form_eq_zero i x hx, F.connection.form_eq_zero i x hx,
        F'.higgs.2.2.2.1 i x hx, F.higgs.2.2.2.1 i x hx]
      exact ⟨rfl, rfl⟩
  · have hev := hin z hz hpos
    have hk : Ring.inverse (f z) = k z := by
      obtain ⟨-, -, h3, h4⟩ := hfk z ⟨hz, hpos⟩
      exact Ring.inverse_unit ⟨f z, k z, h3, h4⟩
    have hc := hF'.connectionIn_higgsIn hψ hz hpos (hj (param_mem_source hz)) μ
    rwa [hev.fderiv_eq, hev.eq_of_nhds, hk] at hc

end FurtherNotions.NahmPole

end
