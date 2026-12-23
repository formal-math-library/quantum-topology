/-
Extensions of the fields times the normal coordinate, in several charts.
-/
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.Coefficients
import Canon.Lemmas.Gauge.NahmPole.NormalQuotient

/-!
# Extensions of `y A` and `y Φ` in several charts

If `y A` and `y Φ` extend to functions of class `C^k` on a space over one chart, they do so over
every other chart, and it is enough that they extend near the points over the boundary.

## Main results

* `ComparisonTheorems.IteratedEdge.HasExtension.change`: another chart and another trivialisation.
* `ComparisonTheorems.IteratedEdge.hasExtension_of_local`: the points over the boundary.
* `ComparisonTheorems.IteratedEdge.HasExtension.exists_uniformlyDegenerate`: then `y L` is elliptic
  uniformly degenerate in the chart.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {i j : P.ι}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {β : E → Coord}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y} {γ : Y → Coord} {k : ℕ∞ω}

/-- **Changes of charts and trivialisations.**  If `y A` and `y Φ` extend to functions of class
`C^k` on a space over one chart, they do so on a space over another chart which is mapped to it. -/
theorem HasExtension.change (hk : k ≤ ∞) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hi : φ.source ⊆ P.baseSet i)
    (hj : ψ.source ⊆ P.baseSet j) (hβ : ContDiff ℝ ∞ β) (hβS : MapsTo β S (domain φ)) {τ : E → Y}
    (hτ : ContDiffOn ℝ ∞ τ S) (hmap : ∀ p ∈ S, param φ (β p) ∈ ψ.source ∧ τ p ∈ R ∧
      γ (τ p) = coords ψ (param φ (β p))) (h : HasExtension F ψ j k γ R) :
    HasExtension F φ i k β S := by
  obtain ⟨A, Φ, hA, hΦ, h⟩ := h
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  have hβO : MapsTo β S O := fun p hp => ⟨hβS hp, (hmap p hp).1⟩
  have hbase : ∀ z ∈ O, param φ z ∈ P.baseSet i ∧ param φ z ∈ P.baseSet j := fun z hz =>
    ⟨hi (param_mem_source hz.1), hj hz.2⟩
  -- the normal coordinates
  obtain ⟨q, hq, hqe⟩ : ∃ q : Coord → ℝ, ContDiffOn ℝ ∞ q O ∧
      ∀ z ∈ O, coords ψ (param φ z) 3 = z 3 * q z ∧ 0 < q z := by
    set φ' := φ.restr ψ.source
    have hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W :=
      restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 4)) hφ ψ.open_source
    have hsrc : φ'.source = φ.source ∩ ψ.source := φ.restr_source' _ ψ.open_source
    obtain ⟨q, hq, hqe⟩ := exists_contDiffOn_normal_eq_mul hψ hφ' (hsrc ▸ inter_subset_right)
    have hO : O ⊆ domain φ' := fun z hz => by
      rw [← coords_param hz.1]
      exact coords_mem_domain (φ := φ') (hsrc ▸ ⟨param_mem_source hz.1, hz.2⟩)
    exact ⟨q, hq.mono hO, fun z hz => hqe z (hO hz)⟩
  -- the changes of the trivialisation and of the coordinates
  let Q := domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i)
  have hOQ : O ⊆ Q := fun z hz => ⟨hz.1, (hbase z hz).symm⟩
  let D : Fin 4 → Fin 4 → Coord → ℝ := fun μ ν z =>
    (q z)⁻¹ * fderivWithin ℝ (coords ψ ∘ param φ) O z (Pi.single μ 1) ν
  let dg : Fin 4 → Coord → 𝔸 := fun μ z =>
    fderivWithin ℝ (fun w => P.transition j i (param φ w)) Q z (Pi.single μ 1)
  have hD : ∀ μ ν, ContDiffOn ℝ ∞ (D μ ν) O := fun μ ν =>
    (hq.inv fun z hz => (hqe z hz).2.ne').mul (contDiffOn_pi.1 (((contDiffOn_coords_param hφ
      hψ).fderivWithin (uniqueDiffOn_overlap hφ ψ) (by simp)).clm_apply contDiffOn_const) ν)
  have hdg : ∀ μ, ContDiffOn ℝ ∞ (dg μ) O := fun μ =>
    (((contDiffOn_transition_param hφ j i).fderivWithin (fun z hz => (uniqueDiffWithinAt_inter'
      (((contMDiffOn_param hφ).continuousOn z hz.1).preimage_mem_nhdsWithin
        (((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)).mem_nhds hz.2))).2
          (uniqueDiffOn_domain φ z hz.1)) (by simp)).clm_apply contDiffOn_const).mono hOQ
  have hgi : ContDiffOn ℝ ∞ (fun z => P.transition i j (param φ z)) O :=
    (contDiffOn_transition_param hφ i j).mono fun z hz => ⟨hz.1, hbase z hz⟩
  have hgj : ContDiffOn ℝ ∞ (fun z => P.transition j i (param φ z)) O :=
    (contDiffOn_transition_param hφ j i).mono hOQ
  have hcomp : ∀ {f : Coord → 𝔸}, ContDiffOn ℝ ∞ f O → ContDiffOn ℝ k (fun p => f (β p)) S :=
    fun hf => (hf.comp hβ.contDiffOn hβO).of_le hk
  have hcomp' : ∀ {f : Coord → ℝ}, ContDiffOn ℝ ∞ f O → ContDiffOn ℝ k (fun p => f (β p)) S :=
    fun hf => (hf.comp hβ.contDiffOn hβO).of_le hk
  have hτR : MapsTo τ S R := fun p hp => (hmap p hp).2.1
  have hsum : ∀ {B : Y → Fin 4 → 𝔸}, ContDiffOn ℝ k B R → ∀ μ, ContDiffOn ℝ k
      (fun p => P.transition i j (param φ (β p)) * (∑ ν, D μ ν (β p) • B (τ p) ν) *
        P.transition j i (param φ (β p))) S := fun hB μ =>
    ((hcomp hgi).mul (ContDiffOn.sum fun ν _ => (hcomp' (hD μ ν)).smul
      (contDiffOn_pi.1 (hB.comp (hτ.of_le hk) hτR) ν))).mul (hcomp hgj)
  refine ⟨fun p μ => P.transition i j (param φ (β p)) * (∑ ν, D μ ν (β p) • A (τ p) ν) *
      P.transition j i (param φ (β p)) + β p 3 • (P.transition i j (param φ (β p)) * dg μ (β p)),
    fun p μ => P.transition i j (param φ (β p)) * (∑ ν, D μ ν (β p) • Φ (τ p) ν) *
      P.transition j i (param φ (β p)), contDiffOn_pi.2 fun μ => (hsum hA μ).add
        ((hcomp' (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).smul
          ((hcomp hgi).mul (hcomp (hdg μ)))), contDiffOn_pi.2 fun μ => hsum hΦ μ, fun p hp hy => ?_⟩
  obtain ⟨hz, hzψ⟩ := hβO hp
  obtain ⟨hT3, hq0⟩ := hqe _ (hβO hp)
  obtain ⟨hA', hΦ'⟩ := h (τ p) (hτR hp) (by rw [(hmap p hp).2.2, hT3]; exact mul_pos hy hq0)
  rw [(hmap p hp).2.2] at hA' hΦ'
  have hsc : ∀ (μ : Fin 4) (B : Fin 4 → 𝔸), ∑ ν, D μ ν (β p) • coords ψ (param φ (β p)) 3 • B ν =
      β p 3 • ∑ ν, fderivWithin ℝ (coords ψ ∘ param φ) O (β p) (Pi.single μ 1) ν • B ν := by
    intro μ B
    rw [Finset.smul_sum, hT3]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    simp only [D]
    field_simp
  refine ⟨funext fun μ => ?_, funext fun μ => ?_⟩
  · have hc : ∑ ν, fderivWithin ℝ (coords ψ ∘ param φ) O (β p) (Pi.single μ 1) ν •
        F.connectionIn ψ j (coords ψ (param φ (β p))) ν = F.connectionIn φ j (β p) μ :=
      (component_eq_sum _ hφ hψ hz hy hzψ μ).symm
    rw [Pi.smul_apply, connectionIn_change F hφ hz hy (hbase _ ⟨hz, hzψ⟩).1 (hbase _ ⟨hz, hzψ⟩).2 μ]
    simp only [hA', Pi.smul_apply, hsc, hc, smul_add, mul_smul_comm, smul_mul_assoc, dg, Q]
  · have hc : ∑ ν, fderivWithin ℝ (coords ψ ∘ param φ) O (β p) (Pi.single μ 1) ν •
        F.higgsIn ψ j (coords ψ (param φ (β p))) ν = F.higgsIn φ j (β p) μ :=
      (component_eq_sum _ hφ hψ hz hy hzψ μ).symm
    rw [Pi.smul_apply, higgsIn_change F hφ hz hy (hbase _ ⟨hz, hzψ⟩).1 (hbase _ ⟨hz, hzψ⟩).2 μ]
    simp only [hΦ', Pi.smul_apply, hsc, hc, mul_smul_comm, smul_mul_assoc]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Extensions of class `C^k` that are given locally, of a function on a dense part, agree. -/
theorem exists_contDiffOn_of_local {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S₀ : Set E}
    (hS₀ : S₀ ⊆ S) (hcl : S ⊆ closure S₀) {f : E → V} (h : ∀ p ∈ S, ∃ U, IsOpen U ∧ p ∈ U ∧
      ∃ f' : E → V, ContDiffOn ℝ k f' (U ∩ S) ∧ ∀ q ∈ U ∩ S₀, f' q = f q) :
    ∃ f' : E → V, ContDiffOn ℝ k f' S ∧ ∀ q ∈ S₀, f' q = f q := by
  have key : ∀ {U : Set E} {f' : E → V}, IsOpen U → ContDiffOn ℝ k f' (U ∩ S) →
      (∀ q ∈ U ∩ S₀, f' q = f q) → ∀ q ∈ U ∩ S, extendFrom S₀ f q = f' q := by
    intro U f' hU hf' he q hq
    refine extendFrom_eq (hcl hq.2) ?_
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hq.1)), inter_comm]
    exact ((hf'.continuousOn q hq).tendsto.mono_left
      (nhdsWithin_mono _ (inter_subset_inter_right _ hS₀))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun r hr => he r hr)
  refine ⟨extendFrom S₀ f, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hpU, f', hf', he⟩ := h p hp
    have hUS : U ∩ S ∈ 𝓝[S] p := inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU))
      self_mem_nhdsWithin
    exact ((hf' p ⟨hpU, hp⟩).mono_of_mem_nhdsWithin hUS).congr_of_eventuallyEq
      (eventually_of_mem hUS (key hU hf' he)) (key hU hf' he p ⟨hpU, hp⟩)
  · obtain ⟨U, hU, hqU, f', hf', he⟩ := h q (hS₀ hq)
    rw [key hU hf' he q ⟨hqU, hS₀ hq⟩, he q ⟨hqU, hq⟩]

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinate points of a chart with `y > 0` are dense among all of them. -/
theorem domain_subset_closure : domain φ ⊆ closure (domain φ ∩ {z | 0 < z 3}) := fun z hz => by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hsub : U ∩ (fun w : Coord => w 3) ⁻¹' Ioi 0 ⊆ domain φ ∩ {w : Coord | 0 < w 3} :=
    fun w hw => ⟨hUe ▸ ⟨hw.1, show (0 : ℝ) ≤ w 3 from le_of_lt hw.2⟩, hw.2⟩
  refine closure_mono hsub (hU.inter_closure ⟨(hUe ▸ hz).1, ?_⟩)
  rw [← (isOpenMap_eval (X := fun _ : Fin 4 => ℝ) 3).preimage_closure_eq_closure_preimage
    (continuous_apply 3), closure_Ioi]
  exact nonneg_of_mem_domain hz

/-- It is enough that `y A` and `y Φ` extend near the points over the boundary. -/
theorem hasExtension_of_local (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hk : k ≤ ∞)
    (hi : φ.source ⊆ P.baseSet i) (hβ : ContDiff ℝ ∞ β) (hβS : MapsTo β S (domain φ))
    (hcl : S ⊆ closure (S ∩ {p | 0 < β p 3}))
    (h : ∀ p ∈ S, β p 3 = 0 → ∃ U, IsOpen U ∧ p ∈ U ∧ HasExtension F φ i k β (U ∩ S)) :
    HasExtension F φ i k β S := by
  obtain ⟨f', hf', he⟩ := exists_contDiffOn_of_local (k := k) (inter_subset_left) hcl
    (f := fun p => (β p 3 • F.connectionIn φ i (β p), β p 3 • F.higgsIn φ i (β p))) fun p hp => by
      rcases (nonneg_of_mem_domain (hβS hp)).lt_or_eq with h3 | h3
      · refine ⟨{q | 0 < β q 3}, isOpen_lt continuous_const
          ((continuous_apply 3).comp hβ.continuous), h3, _, fun q hq => ?_, fun q _ => rfl⟩
        have hc := fun μ => contDiffAt_connectionIn_higgsIn F hφ hi (hβS hq.2) hq.1 μ
        have h3 : ContDiffAt ℝ ∞ (fun p => β p 3) q :=
          ((contDiff_apply ℝ ℝ (3 : Fin 4)).comp hβ).contDiffAt
        exact ((h3.smul ((contDiffAt_pi.2 fun μ => (hc μ).1).comp q hβ.contDiffAt)).prodMk
          (h3.smul ((contDiffAt_pi.2 fun μ => (hc μ).2).comp q
            hβ.contDiffAt))).contDiffWithinAt.of_le hk
      · obtain ⟨U, hU, hpU, A, Φ, hA, hΦ, h⟩ := h p hp h3.symm
        exact ⟨U, hU, hpU, fun q => (A q, Φ q), hA.prodMk hΦ, fun q hq =>
          Prod.ext (h q ⟨hq.1, hq.2.1⟩ hq.2.2).1 (h q ⟨hq.1, hq.2.1⟩ hq.2.2).2⟩
  exact ⟨fun p => (f' p).1, fun p => (f' p).2, hf'.fst, hf'.snd, fun p hp hy =>
    Prod.ext_iff.1 (he p ⟨hp, hy⟩)⟩

/-- In a chart on which `y A` and `y Φ` extend, `y L` is elliptic uniformly degenerate. -/
theorem HasExtension.exists_uniformlyDegenerate [FiniteDimensional ℝ 𝔸]
    {o : Manifold.Orientation (𝓡∂ 4) W}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} (hk : k ≤ ∞)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (h : HasExtension F φ i k id (domain φ)) :
    ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn φ L k ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = scaledLinearization g F φ i u z := by
  obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := h.exists_edgeCoefficients (g := g) hk hlie hφ hi
    contDiff_id (mapsTo_id _) domain_subset_closure
  exact ⟨L, ⟨hφ.1, a, b, ha, hb, hb', fun u z hz hy _ => (hL u z hz hy).2, hbij⟩,
    fun u z hz hy _ => (hL u z hz hy).1⟩

end ComparisonTheorems.IteratedEdge

end
