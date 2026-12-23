/-
Polyhomogeneity up to the rim of a bounded set from polyhomogeneity near its points.
-/
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.FurtherNotions.NahmPole.RegularAt
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing polyhomogeneous functions

The coefficients of an expansion at `y = 0` are smooth on the boundary part of the set, not up to
its rim.  So a function on a bounded set that is polyhomogeneous near every point of the closed
boundary part is polyhomogeneous on the set: finitely many neighbourhoods suffice, and a partition
of unity in the tangential coordinates puts their expansions together.

## Main results

* `KapustinWitten.HasExpansionTo.cutoff`: an expansion times a function of `x`.
* `FurtherNotions.NahmPole.isPolyhomogeneousOn_of_forall_exists`: gluing.
* `FurtherNotions.NahmPole.isPolyhomogeneousIn_of_isRegularAt`,
  `FurtherNotions.NahmPole.isRegularAt_of_isPolyhomogeneousIn`: fields in a chart and near points.
* `FurtherNotions.NahmPole.isPolyhomogeneousIn_of_forall`: the charts of one atlas suffice.
-/

open Set KapustinWitten
open FurtherTheory.NahmPole (param_mem_boundary)
open scoped Manifold ContDiff

noncomputable section

universe w

namespace KapustinWitten

/-- A smooth function of `x` times a sum of terms is a sum of terms over a set that meets its
support where the coefficients are smooth. -/
theorem cutoff_mem_termSubmodule {X Y : Set (Fin 3 → ℝ)} (hX : IsOpen X) {χ : (Fin 3 → ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ∩ Y ⊆ X) {T : Coord → ℂ} (hT : T ∈ termSubmodule X) :
    (fun z => (χ (Fin.init z) : ℂ) * T z) ∈ termSubmodule Y := by
  induction hT using Submodule.span_induction with
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact zero_mem (termSubmodule Y)
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    funext z
    simp [mul_add]
  | smul r x _ hx =>
    convert Submodule.smul_mem _ r hx using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    convert complexTerm_mem γ p (c := fun x => (χ x : ℂ) * c x) (U := Y) fun x hx => ?_ using 1
    · funext z
      simp only [complexTerm]
      ring
    · by_cases h : x ∈ tsupport χ
      · exact ((Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
          (hc.contDiffAt (hX.mem_nhds (hs ⟨h, hx⟩)))).contDiffWithinAt
      · refine ContDiffAt.contDiffWithinAt
          ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_)
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]

/-- **An expansion over a part of the boundary**, times a function of `x` supported there. -/
theorem HasExpansionTo.cutoff {W V : Set Coord} (hW : IsOpen W) (hV : IsOpen V) {f : Coord → ℂ}
    (hfs : ContDiffOn ℝ ∞ f (W ∩ upperPart)) {N : ℝ} {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ boundaryPart V) (hf : HasExpansionTo (V ∩ W) N f) :
    HasExpansionTo W N fun z => (χ (Fin.init z) : ℂ) * f z := by
  obtain ⟨T, hT, hR⟩ := hf
  have hX := isOpen_boundaryPart (hV.inter hW)
  have hT' := cutoff_mem_termSubmodule hX hχ (Y := boundaryPart W) (fun x hx => ⟨hs hx.1, hx.2⟩) hT
  have hχ' : ContDiff ℝ ∞ fun z : Coord => (χ (Fin.init z) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp tangentialProj.contDiff)
  refine HasExpansionTo.of_overBoundary ⟨_, by rwa [boundaryPart_overBoundary],
    IsConormalNear.of_forall_exists (fun z hz => ?_) fun x hx => ?_⟩
  · exact (hχ'.contDiffAt.mul (hfs.contDiffAt
      ((hW.inter isOpen_upperPart).mem_nhds ⟨hz.1.1, hz.2⟩))).sub
      (contDiffAt_of_mem_termSubmodule (isOpen_boundaryPart hW) hT' ⟨hz.1.2, hz.2⟩)
  rw [boundaryPart_overBoundary] at hx
  by_cases h : x ∈ tsupport χ
  · obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset (hV.inter hW) ⟨hs h, hx⟩
    have hB := isOpen_boundaryBox hU Y
    refine ⟨_, hB, ⟨by simpa [Fin.init_snoc] using hxU, by simpa [snoc_height] using hY⟩,
      (((isConormal_of_contDiffOn hB hχ'.contDiffOn).bilinear hB (ContinuousLinearMap.mul ℝ ℂ)
        (hR U Y hU hY hUW)).mono (zero_add N).ge).congr hB fun z _ => ?_⟩
    simp only [ContinuousLinearMap.mul_apply']
    ring
  · have hO := (isClosed_tsupport χ).isOpen_compl.preimage tangentialProj.continuous
    refine ⟨_, hO, by simpa [tangentialProj_apply, Fin.init_snoc] using h,
      IsConormal.zero.congr hO fun z hz => ?_⟩
    have hz' : χ (Fin.init z) = 0 := image_eq_zero_of_notMem_tsupport hz.1
    simp [hz']

end KapustinWitten

namespace FurtherNotions.NahmPole

/-- **Gluing.**  A function on a bounded set that is smooth where `y > 0` and polyhomogeneous near
the points with `y = 0` of the closure is polyhomogeneous on the set. -/
theorem isPolyhomogeneousOn_of_forall_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set Coord} {f : Coord → E}
    (hS : ∃ U, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3})
    (hSb : Bornology.IsBounded S) (hf : ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}))
    (h : ∀ z ∈ closure S, z 3 = 0 → ∃ V, IsOpen V ∧ z ∈ V ∧ IsPolyhomogeneousOn (V ∩ S) f) :
    IsPolyhomogeneousOn S f := by
  obtain ⟨U, hU, rfl⟩ := hS
  have hfs : ContDiffOn ℝ ∞ f (U ∩ upperPart) :=
    hf.mono fun z hz => ⟨⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩
  choose! V hV hzV hp using h
  obtain ⟨t, htK, ht⟩ := (hSb.isCompact_closure.inter_right (isClosed_eq (continuous_apply 3)
    continuous_const)).elim_nhds_subcover V fun z hz => (hV z hz.1 hz.2).mem_nhds (hzV z hz.1 hz.2)
  have hsnoc : Continuous fun x : Fin 3 → ℝ => (Fin.snoc x 0 : Coord) := continuous_pi fun μ => by
    induction μ using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast a => simp only [Fin.snoc_castSucc]; exact continuous_apply a
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin 3 → ℝ)
    (isClosed_closure.preimage hsnoc) (fun i : t => boundaryPart (V i))
    (fun i => isOpen_boundaryPart (hV i (htK i i.2).1 (htK i i.2).2)) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht ⟨hx, snoc_height x 0⟩)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  refine isPolyhomogeneousOn_of_hasExpansionTo hU hfs fun L N => ?_
  refine (HasExpansionTo.sum Finset.univ (h := fun i z => (ρ i (Fin.init z) : ℂ) * (L (f z) : ℂ))
    fun i _ => HasExpansionTo.cutoff hU (hV i (htK i i.2).1 (htK i i.2).2)
      ((Complex.ofRealCLM.comp L).contDiff.comp_contDiffOn hfs) (ρ i).contMDiff.contDiff (hρ i)
      (hasExpansionTo_of_isPolyhomogeneousOn ((hV i (htK i i.2).1 (htK i i.2).2).inter hU)
        (by rw [inter_assoc]; exact hp i (htK i i.2).1 (htK i i.2).2) L N)).congr fun z hz => ?_
  have h1 : ∑ i, ρ i (Fin.init z) = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (subset_closure ⟨hz.1.2, (snoc_height _ 0).ge⟩)
  show ∑ i, (ρ i (Fin.init z) : ℂ) * (L (f z) : ℂ) = _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {F : Fields P} {𝒰 : Atlas P o} {c : Fin 𝒰.size}

omit [FiniteDimensional ℝ 𝔸] in
/-- The closure of the core in its coordinates lies in the image of the closed core. -/
theorem closure_coreDomain_subset :
    closure (𝒰.coreDomain c) ⊆ coords (𝒰.chart c) '' closure (𝒰.core c) := by
  refine closure_minimal (fun z hz => ⟨_, subset_closure hz.2, coords_param hz.1⟩)
    ((𝒰.isCompact_closure_core c).image_of_continuousOn ?_).isClosed
  exact (contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono (𝒰.closure_core_subset c)

/-- **Fields polyhomogeneous near the boundary points of the closed core** of a chart are
polyhomogeneous in the chart. -/
theorem isPolyhomogeneousIn_of_isRegularAt
    (h : ∀ x ∈ closure (𝒰.core c), x ∈ (𝓡∂ 4).boundary W → IsRegularAt F x) :
    F.IsPolyhomogeneousIn 𝒰 c := by
  have hφ := (𝒰.isOrientedChart c).1
  have hb : Bornology.IsBounded (𝒰.coreDomain c) :=
    (((𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords hφ).continuousOn.mono (𝒰.closure_core_subset c))).isBounded).subset
      (subset_closure.trans closure_coreDomain_subset)
  obtain ⟨O, hO, hOc⟩ := exists_isOpen_coreDomain 𝒰 c
  have hs : ∀ z ∈ 𝒰.coreDomain c ∩ {z | 0 < z 3}, ∀ μ, _ := fun z hz μ =>
    contDiffAt_connectionIn_higgsIn F hφ (𝒰.source_subset c) hz.1.1 hz.2 μ
  have hn : ∀ z ∈ closure (𝒰.coreDomain c), z 3 = 0 →
      IsPolyhomogeneousAt (F.connectionIn (𝒰.chart c) (𝒰.triv c)) z ∧
        IsPolyhomogeneousAt (F.higgsIn (𝒰.chart c) (𝒰.triv c)) z := fun z hz h0 => by
    obtain ⟨x, hx, rfl⟩ := closure_coreDomain_subset hz
    have hxs := 𝒰.closure_core_subset c hx
    exact h x hx (param_coords hxs ▸ param_mem_boundary hφ (coords_mem_domain hxs) h0) _ hφ _
      (𝒰.source_subset c) hxs
  have hV : ∀ {f : Coord → Fin 4 → 𝔸} {z : Coord}, IsPolyhomogeneousAt f z →
      ∃ V, IsOpen V ∧ z ∈ V ∧ IsPolyhomogeneousOn (V ∩ 𝒰.coreDomain c) f :=
    fun ⟨V, hV, hz, hf⟩ => ⟨V, hV, hz, by
      rw [hOc, inter_left_comm]; exact hf.open_inter hO⟩
  exact ⟨isPolyhomogeneousOn_of_forall_exists ⟨O, hO, hOc⟩ hb
      (fun z hz => (contDiffAt_pi.2 fun μ => (hs z hz μ).1).contDiffWithinAt)
      fun z hz h0 => hV (hn z hz h0).1,
    isPolyhomogeneousOn_of_forall_exists ⟨O, hO, hOc⟩ hb
      (fun z hz => (contDiffAt_pi.2 fun μ => (hs z hz μ).2).contDiffWithinAt)
      fun z hz h0 => hV (hn z hz h0).2⟩

/-- **Fields polyhomogeneous in a chart** are so near the boundary points of the core. -/
theorem isRegularAt_of_isPolyhomogeneousIn (h : F.IsPolyhomogeneousIn 𝒰 c) {x : W}
    (hx : x ∈ 𝒰.core c) : IsRegularAt F x := by
  have hxs := 𝒰.mem_source_of_mem_core hx
  obtain ⟨O, hO, hOc⟩ := exists_isOpen_coreDomain 𝒰 c
  have hz : coords (𝒰.chart c) x ∈ O :=
    (hOc.subset ⟨coords_mem_domain hxs, by rwa [mem_preimage, param_coords hxs]⟩).1
  rw [Fields.IsPolyhomogeneousIn, hOc] at h
  exact fun ψ hψ j hj hxψ => IsPolyhomogeneousNear.change ⟨⟨O, hO, hz, h.1⟩, O, hO, hz, h.2⟩
    (𝒰.isOrientedChart c).1 hψ (𝒰.source_subset c) hj hxs hxψ

/-- **The atlas and the trivialisations do not matter**: fields that are polyhomogeneous in the
charts of one atlas are so in the charts of every atlas. -/
theorem isPolyhomogeneousIn_of_forall (h : ∀ c, F.IsPolyhomogeneousIn 𝒰 c) (𝒱 : Atlas P o)
    (c : Fin 𝒱.size) : F.IsPolyhomogeneousIn 𝒱 c :=
  isPolyhomogeneousIn_of_isRegularAt fun x _ _ =>
    let ⟨_, hx⟩ := 𝒰.exists_mem_core x
    isRegularAt_of_isPolyhomogeneousIn (h _) hx

end FurtherNotions.NahmPole

end
