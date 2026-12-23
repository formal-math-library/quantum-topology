/-
A diagram of a sutured manifold identified with the cut gives one of the decomposition.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.Assembly

/-!
# Diagrams from cut maps

Let a sutured manifold be embedded with the cut as image, its annuli about the core: the core
meets the collar of each annulus, twisted level by level, in a star-shaped continuum, with the
part of the sign `±1` on either side, and `R±` go to these parts off the core. Its annuli are then
rings about the core, so an isotopy of the boundary of the cut carries them onto those of a
decomposition, and a balanced diagram is carried to the decomposed manifold.

## Main results

* `FarFloer.Sutured.exists_homeomorph_of_cutMap`: the identification with a decomposition.
* `FarFloer.Sutured.exists_diagram_of_cutMap`: the diagram of the decomposed manifold.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BandUniqueness
open Jordan (dir inside outside)

/-! ### Star-shaped continua in the punctured plane -/

section Radial

variable {k : Circle → ℝ}

/-- A radial continuum of width below one in logarithmic polar coordinates separates the origin
from infinity. -/
theorem inside_and_outside_radial (hk : Continuous k) (hk01 : ∀ u, k u ∈ Ico (0 : ℝ) 1)
    {K : Set ℂ} (hK : ∀ z, z ∈ K ↔ z ≠ 0 ∧ |Real.log ‖z‖| ≤ k (dir z)) :
    (∀ z, z ∈ inside K ↔ z = 0 ∨ Real.log ‖z‖ < -k (dir z)) ∧
      (∀ z ∈ outside K, z ≠ 0 ∧ k (dir z) < Real.log ‖z‖) ∧
      IsPreconnected K ∧ IsPreconnected (inside K) := by
  set A : Set ℂ := {z | z = 0 ∨ Real.log ‖z‖ < -k (dir z)} with hA
  set B : Set ℂ := {z | z ≠ 0 ∧ k (dir z) < Real.log ‖z‖} with hB
  have hkd : ContinuousOn (fun z => k (dir z)) ({0}ᶜ : Set ℂ) :=
    hk.comp_continuousOn Jordan.continuousOn_dir
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz
  have hBo : IsOpen B := by
    convert (hlog.sub hkd).isOpen_inter_preimage isOpen_compl_singleton (isOpen_Ioi (a := 0))
      using 1
    ext z
    simp [B, sub_pos]
  have hsmall : Metric.ball (0 : ℂ) (Real.exp (-1)) ⊆ A := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h
    · exact Or.inl rfl
    · refine Or.inr ?_
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h)).2 (mem_ball_zero_iff.1 hz)
      linarith [(hk01 (dir z)).2]
  have hAo : IsOpen A := by
    have h1 : IsOpen ({0}ᶜ ∩ (fun z : ℂ => Real.log ‖z‖ + k (dir z)) ⁻¹' Iio 0) :=
      (hlog.add hkd).isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
    convert (Metric.isOpen_ball (x := (0 : ℂ)) (ε := Real.exp (-1))).union h1 using 1
    ext z
    constructor
    · rintro (rfl | h)
      · exact Or.inl (Metric.mem_ball_self (Real.exp_pos _))
      · rcases eq_or_ne z 0 with rfl | h0
        · exact Or.inl (Metric.mem_ball_self (Real.exp_pos _))
        · exact Or.inr ⟨h0, show Real.log ‖z‖ + k (dir z) < 0 by linarith⟩
    · rintro (h | ⟨h0, h⟩)
      · exact hsmall h
      · exact Or.inr (by have := show Real.log ‖z‖ + k (dir z) < 0 from h; linarith)
  have hAK : A ⊆ Kᶜ := fun z hz h => by
    obtain ⟨h0, hle⟩ := (hK z).1 h
    linarith [hz.resolve_left h0, (abs_le.1 hle).1]
  have hBK : B ⊆ Kᶜ := fun z hz h => by linarith [hz.2, (abs_le.1 ((hK z).1 h).2).2]
  have hAB : Kᶜ ⊆ A ∪ B := fun z hz => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.1 (show ¬ (z ∈ A ∨ z ∈ B) from h)
    obtain ⟨h0, hl⟩ := not_or.1 ha
    exact hz ((hK z).2 ⟨h0, abs_le.2 ⟨not_lt.1 hl, not_lt.1 fun h' => hb ⟨h0, h'⟩⟩⟩)
  have hdisj : Disjoint A B := disjoint_left.2 fun z hz hz' => by
    linarith [hz.resolve_left hz'.1, hz'.2, (hk01 (dir z)).1]
  have hAb : A ⊆ Metric.closedBall 0 1 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · exact Metric.mem_closedBall_self zero_le_one
    · rw [mem_closedBall_zero_iff, ← Real.log_nonpos_iff (norm_nonneg z)]
      linarith [hz.resolve_left h0, (hk01 (dir z)).1]
  have hAin : A ⊆ inside K := fun z hz => ⟨hAK hz, Metric.isBounded_closedBall.subset
    ((isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo hBo hdisj
      ((connectedComponentIn_subset _ _).trans hAB)
      ⟨z, mem_connectedComponentIn (hAK hz), hz⟩).trans hAb)⟩
  -- the rays from the origin
  have hray : ∀ z ≠ 0, ∀ r : ℝ, 0 < r → dir ((r : ℂ) * z) = dir z ∧
      Real.log ‖(r : ℂ) * z‖ = Real.log r + Real.log ‖z‖ := fun z hz r hr => by
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← Jordan.norm_mul_dir hz, ← mul_assoc, ← Complex.ofReal_mul]
      exact Jordan.dir_ofReal_mul (mul_pos hr (norm_pos_iff.2 hz)) _
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Real.log_mul hr.ne' (norm_ne_zero_iff.2 hz)]
  have hBout : ∀ z ∈ B, z ∈ outside K := fun z hz => by
    refine ⟨hBK hz, fun hb => ?_⟩
    have hsub : (fun r : ℝ => (r : ℂ) * z) '' Ici 1 ⊆ connectedComponentIn Kᶜ z := by
      refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨1, self_mem_Ici, by simp⟩ (image_subset_iff.2 fun r hr => hBK ?_)
      obtain ⟨h1, h2⟩ := hray z hz.1 r (zero_lt_one.trans_le hr)
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le hr).ne') hz.1, ?_⟩
      rw [h1, h2]
      linarith [Real.log_nonneg hr, hz.2]
    obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall (0 : ℂ)
    have hn := norm_pos_iff.2 hz.1
    have := mem_closedBall_zero_iff.1
      (hR ⟨|R| / ‖z‖ + 1, le_add_of_nonneg_left (div_nonneg (abs_nonneg R) hn.le), rfl⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul,
      div_mul_cancel₀ _ hn.ne'] at this
    linarith [le_abs_self R]
  have hin : inside K = A := subset_antisymm (fun z hz => (hAB hz.1).resolve_right fun h =>
    disjoint_left.1 (Jordan.disjoint_inside_outside K) hz (hBout z h)) hAin
  refine ⟨fun z => Set.ext_iff.1 hin z, fun z hz => (hAB hz.1).resolve_left fun h =>
    disjoint_left.1 (Jordan.disjoint_inside_outside K) (hAin h) hz, ?_, hin.symm ▸ ?_⟩
  · -- the continuum
    let g : Circle × ℝ → ℂ := fun p => (Real.exp (p.2 * k p.1) : ℂ) * p.1
    have hg : Continuous g := by fun_prop
    suffices K = g '' (univ ×ˢ Icc (-1 : ℝ) 1) from
      this ▸ (isPreconnected_univ.prod isPreconnected_Icc).image g hg.continuousOn
    ext z
    rw [hK]
    constructor
    · rintro ⟨h0, hle⟩
      refine ⟨(dir z, Real.log ‖z‖ / k (dir z)), ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (hk01 (dir z)).1]
        exact div_le_one_of_le₀ hle (hk01 (dir z)).1
      · show (Real.exp (Real.log ‖z‖ / k (dir z) * k (dir z)) : ℂ) * _ = z
        rw [div_mul_cancel_of_imp fun h => by simpa [h] using hle,
          Real.exp_log (norm_pos_iff.2 h0), Jordan.norm_mul_dir h0]
    · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      simp only [g]
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') u.coe_ne_zero, ?_⟩
      rw [Jordan.dir_ofReal_mul (Real.exp_pos _), Jordan.norm_ofReal_mul_circle (Real.exp_pos _).le,
        Real.log_exp, abs_mul, abs_of_nonneg (hk01 u).1]
      exact mul_le_of_le_one_left (hk01 u).1 (abs_le.2 hs)
  · -- star shaped about the origin
    refine (StarConvex.isPathConnected (a := (0 : ℂ)) (fun z hz a b ha hb hab => ?_)
      (Or.inl rfl)).isConnected.isPreconnected
    rw [smul_zero, zero_add, Complex.real_smul]
    rcases hb.eq_or_lt with rfl | hb0
    · exact Or.inl (by simp)
    · rcases eq_or_ne z 0 with rfl | h0
      · exact Or.inl (by simp)
      · obtain ⟨h1, h2⟩ := hray z h0 b hb0
        refine Or.inr ?_
        rw [h1, h2]
        linarith [Real.log_nonpos hb (by linarith : b ≤ 1), hz.resolve_left h0]

end Radial

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {S : DecomposingSurface γ}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

open Picture in
/-- **A cut map gives rings about the core.**  The annuli are the rings and `R±` the closures of
the parts off them. -/
theorem exists_rings_of_cutMap (hTN : γN.tori = ∅) {f : MN → M} (hf : IsEmbedding f)
    (hr : range f = S.cut) {k : Fin γN.numAnnuli → Circle → ℝ} (hk : ∀ i, Continuous (k i))
    (hk01 : ∀ i z, k i z ∈ Ico (0 : ℝ) 1)
    (φ : Fin γN.numAnnuli → Circle × ℝ ≃ₜ Circle × ℝ) (hφ : ∀ i p, (φ i p).2 = p.2)
    (hcore : ∀ i z, ∀ t, |t| ≤ k i z → f (γN.collar i (φ i (z, t))) ∈ S.bandCore)
    (hupper : ∀ i z, ∀ t ∈ Ioc (k i z) 1, f (γN.collar i (φ i (z, t))) ∈ S.part 1 \ S.bandCore)
    (hlower : ∀ i z, ∀ t ∈ Ico (-1) (-k i z),
      f (γN.collar i (φ i (z, t))) ∈ S.part (-1) \ S.bandCore)
    (hside : ∀ σ, ∀ x ∈ γN.sideR σ, f x ∈ S.part σ \ S.bandCore) :
    ∃ R : Rings (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) S.signPart,
      Subtype.val '' R.rings = f '' γN.annuli ∧
        ∀ σ, (Subtype.val ⁻¹' (f '' γN.sideR σ) : Set S.cutBoundary) =
          closure (S.signPart σ \ R.rings) := by
  have hbd := DecomposingSurface.image_boundary_eq hf hr
  let h : (𝓡∂ 3).boundary MN ≃ₜ S.cutBoundary :=
    (hf.homeomorphImage _).trans (Homeomorph.setCongr hbd)
  let chart : Fin γN.numAnnuli → OpenPartialHomeomorph ℂ S.cutBoundary := fun i =>
    polar.trans ((φ i).toOpenPartialHomeomorph.trans ((h.isOpenEmbedding.comp
      (γN.isOpenEmbedding_collarToBoundary i)).toOpenPartialHomeomorph _))
  have happ : ∀ i z, (chart i z : M) = f (γN.collar i (φ i (dir z, Real.log ‖z‖))) :=
    fun _ _ => rfl
  have hsrc : ∀ i, (chart i).source = {0}ᶜ := fun i => by simp [chart, polar]
  -- the side of every point of a collar off the core
  have hoff : ∀ i (z : Circle) (t : ℝ),
      (k i z < t → f (γN.collar i (φ i (z, t))) ∈ S.part 1 \ S.bandCore) ∧
        (t < -k i z → f (γN.collar i (φ i (z, t))) ∈ S.part (-1) \ S.bandCore) := fun i z t => by
    constructor <;> intro ht
    · rcases le_or_gt t 1 with h1 | h1
      · exact hupper i z t ⟨ht, h1⟩
      · exact hside 1 _ ((γN.collar_mem_sideR_iff 1 i _).2 (by simpa [hφ] using h1.le))
    · rcases le_or_gt (-1) t with h1 | h1
      · exact hlower i z t ⟨h1, ht⟩
      · refine hside (-1) _ ((γN.collar_mem_sideR_iff (-1) i _).2 ?_)
        rw [hφ]
        push_cast
        linarith
  have hK : ∀ i z, z ∈ ({0}ᶜ ∩ chart i ⁻¹' (Subtype.val ⁻¹' S.bandCore) : Set ℂ) ↔
      z ≠ 0 ∧ |Real.log ‖z‖| ≤ k i (dir z) := fun i z => by
    refine and_congr_right fun _ => ?_
    simp only [mem_preimage, happ]
    refine ⟨fun hz => abs_le.2 ⟨not_lt.1 fun hlt => ((hoff i _ _).2 hlt).2 hz,
      not_lt.1 fun hlt => ((hoff i _ _).1 hlt).2 hz⟩, hcore i _ _⟩
  have hrad := fun i => inside_and_outside_radial (hk i) (hk01 i) (hK i)
  have hrings : ∀ y : S.cutBoundary,
      y ∈ ⋃ i, chart i '' ring ↔ (y : M) ∈ f '' γN.annuli := fun y => by
    constructor
    · intro hy
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, mem_iUnion.2 ⟨i, _, show (φ i (dir z, Real.log ‖z‖)).2 ∈ Icc (-1 : ℝ) 1 from
        (hφ i _).symm ▸ (log_mem_iff (ring_subset hz)).2 hz, rfl⟩, (happ i z).symm⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨i, q, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨⟨u, t⟩, rfl⟩ := (φ i).surjective q
      rw [mem_ofPred_eq, hφ] at ht
      have hz : (Real.exp t : ℂ) * u ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') u.coe_ne_zero
      have hlog : Real.log ‖(Real.exp t : ℂ) * u‖ = t := by
        rw [Jordan.norm_ofReal_mul_circle (Real.exp_pos _).le, Real.log_exp]
      refine mem_iUnion.2 ⟨i, _, (log_mem_iff hz).1 (by rwa [hlog]), Subtype.ext ?_⟩
      rw [happ, hlog, Jordan.dir_ofReal_mul (Real.exp_pos _), hxy]
  have hcover : (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) ⊆ ⋃ i, chart i '' ring :=
    fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hbd.superset y.2
    refine (hrings y).2 ⟨x, ?_, hxy⟩
    by_contra hA
    obtain ⟨σ, hσ⟩ : ∃ σ, x ∈ γN.sideR σ := by
      by_contra hn
      simp only [not_exists] at hn
      exact hn (-1) (γN.mem_sideR_of_notMem hTN hx hA (hn 1))
    exact (hside σ x hσ).2 (hxy ▸ hy)
  refine ⟨{
    n := γN.numAnnuli
    chart := chart
    source_eq := hsrc
    disjoint := fun i j hij => disjoint_left.2 fun y hi hj => ?_
    cover := hcover
    isPreconnected := fun i => (hrad i).2.2.1
    isPreconnected_inside := fun i => (hrad i).2.2.2
    zero_mem_inside := fun i => ((hrad i).1 0).2 (Or.inl rfl)
    inner_sign := fun i z hz h0 => ?_
    outer_sign := fun i z hz => ?_ }, ?_, fun σ => ?_⟩
  · exact disjoint_left.1 (γN.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, hf.injective
      ((happ j _).symm.trans ((congrArg Subtype.val ((chart j).right_inv hj)).trans
        ((congrArg Subtype.val ((chart i).right_inv hi)).symm.trans (happ i _))))⟩
  · simp only [DecomposingSurface.signPart, mem_preimage, happ]
    exact (hoff i _ _).2 (((hrad i).1 z).1 hz |>.resolve_left h0)
  · simp only [DecomposingSurface.signPart, mem_preimage, happ]
    exact (hoff i _ _).1 ((hrad i).2.1 z hz).2
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hrings y).1 hy
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨f x, hbd.subset ⟨x, SuturedManifold.annuli_subset_boundary hx, rfl⟩⟩,
        (hrings _).2 ⟨x, hx, rfl⟩, rfl⟩
  · -- the parts off the rings
    have he : S.signPart σ \ (⋃ i, chart i '' ring) =
        Subtype.val ⁻¹' (f '' (γN.sideR σ \ γN.annuli)) := by
      ext y
      rw [Set.mem_sdiff, hrings, mem_preimage]
      constructor
      · rintro ⟨hy, hA⟩
        obtain ⟨x, hx, hxy⟩ := hbd.superset y.2
        have hxA : x ∉ γN.annuli := fun hxA => hA ⟨x, hxA, hxy⟩
        refine ⟨x, ⟨?_, hxA⟩, hxy⟩
        by_contra hσ
        have h' := hside _ x (γN.mem_sideR_of_notMem hTN hx hxA hσ)
        rw [hxy] at h'
        rcases Int.units_eq_one_or σ with rfl | rfl
        exacts [disjoint_left.1 disjoint_signPart hy h',
          disjoint_left.1 disjoint_signPart (show y ∈ S.signPart 1 by rwa [neg_neg] at h') hy]
      · rintro ⟨x, ⟨hx, hxA⟩, hxy⟩
        exact ⟨show (y : M) ∈ S.part σ \ S.bandCore from hxy ▸ hside σ x hx,
          fun ⟨x', hx', he⟩ => hxA (hf.injective (he.trans hxy.symm) ▸ hx')⟩
    refine Eq.trans ?_ (congrArg closure he).symm
    have hsub : f '' (γN.sideR σ \ γN.annuli) ⊆ range (Subtype.val : S.cutBoundary → M) := by
      rw [Subtype.range_coe]
      exact (image_mono (sdiff_subset.trans (γN.sideR_subset_boundary σ))).trans hbd.subset
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset hsub]
    congr 1
    refine subset_antisymm ?_ (closure_minimal (image_mono sdiff_subset)
      ((γN.isClosed_sideR σ).isCompact.image hf.continuous).isClosed)
    refine (image_mono fun x hx => ?_).trans (image_closure_subset_closure_image hf.continuous)
    by_cases hA : x ∈ γN.annuli
    swap
    · exact subset_closure ⟨hx, hA⟩
    obtain ⟨i, ⟨u, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    have h1 : 1 ≤ ((σ : ℤ) : ℝ) * t := (γN.collar_mem_sideR_iff σ i _).1 hx
    have hlim : Tendsto (fun s : ℝ => γN.collar i (u, t * s)) (𝓝[>] 1)
        (𝓝 (γN.collar i (u, t))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact ((γN.collar_isEmbedding i).continuous.comp (by fun_prop :
        Continuous fun s : ℝ => (u, t * s))).tendsto' _ _ (by simp)
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => ?_)
    refine ⟨(γN.collar_mem_sideR_iff σ i _).2 ?_, fun h' => ?_⟩
    · rw [← mul_assoc]
      exact h1.trans (le_mul_of_one_le_right (zero_le_one.trans h1) (le_of_lt hs))
    · have hts := (mem_annuli_collar_iff i _).1 h'
      have hlt : 1 < ((σ : ℤ) : ℝ) * t * s :=
        lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (zero_lt_one.trans_le h1) hs)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hlt <;>
        linarith [hts.1, hts.2]

/-- **A cut map and a decomposition.**  A sutured manifold with a cut map is homeomorphic to every
decomposition along the surface by a map of annuli, `R₊` and `R₋` onto the same parts that is
somewhere in every component an orientation preserving local diffeomorphism. -/
theorem exists_homeomorph_of_cutMap (hT : γ.tori = ∅) (h : S.IsDecomposition γ') {f : MN → M}
    (hf : IsEmbedding f) (hr : range f = S.cut)
    {R : Rings (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) S.signPart}
    (hR : Subtype.val '' R.rings = f '' γN.annuli)
    (hRσ : ∀ σ, (Subtype.val ⁻¹' (f '' γN.sideR σ) : Set S.cutBoundary) =
      closure (S.signPart σ \ R.rings))
    (hkeep : ∀ x : MN, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f y ∧ oN.PreservesAt o f y) :
    ∃ F : MN ≃ₜ M', F '' γN.annuli = γ'.annuli ∧ F '' γN.rPlus = γ'.rPlus ∧
      F '' γN.rMinus = γ'.rMinus ∧
      ∀ x : MN, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F y ∧ oN.PreservesAt o' F y := by
  obtain ⟨q, hqs, hqp⟩ := exists_picture h
  obtain ⟨R', hR'⟩ := q.exists_rings hT
  have hbp := DecomposingSurface.image_boundary_eq hf hr
  have hbq := DecomposingSurface.image_boundary_eq q.isEmbedding q.range_eq
  let hb : (𝓡∂ 3).boundary MN ≃ₜ S.cutBoundary :=
    (hf.homeomorphImage _).trans (Homeomorph.setCongr hbp)
  have : CompactSpace ((𝓡∂ 3).boundary MN) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := MN) (n := ∞) (by simp)).isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M') := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M') (n := ∞) (by simp)).isCompact
  have : CompactSpace S.cutBoundary := hb.compactSpace
  have : LocallyConnectedSpace MN := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) MN
  -- the isotopy of the boundary of the cut
  obtain ⟨G, hGc, hG0, hG1, hGσ⟩ := R.exists_isotopy
    (S.isCompact_bandCore.isClosed.preimage continuous_subtype_val) Picture.disjoint_signPart R'
  have hside : ∀ σ, G 1 '' (S.signPart σ \ R.rings) = S.signPart σ \ R'.rings := by
    intro σ
    refine subset_antisymm (image_subset_iff.2 fun y hy => ⟨hGσ σ y hy.1 hy.2, fun hy' => ?_⟩)
      fun z hz => ?_
    · obtain ⟨w, hw, hwy⟩ := hG1.superset hy'
      exact hy.2 ((G 1).injective hwy ▸ hw)
    · obtain ⟨y, rfl⟩ := (G 1).surjective z
      have hyR : y ∉ R.rings := fun hy => hz.2 (hG1.subset (mem_image_of_mem _ hy))
      have hyZ : (y : M) ∉ S.bandCore := fun hy => hyR (R.cover hy)
      obtain ⟨τ, hτ⟩ := (S.cutBoundary_cover hT y.2).resolve_left hyZ
      by_cases hτσ : τ = σ
      · exact ⟨y, ⟨⟨hτσ ▸ hτ, hyZ⟩, hyR⟩, rfl⟩
      · have hm := hGσ τ y ⟨hτ, hyZ⟩ hyR
        rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
        exacts [absurd rfl hτσ, absurd hm (disjoint_left.1 Picture.disjoint_signPart hz.1),
          absurd hz.1 (disjoint_left.1 Picture.disjoint_signPart hm), absurd rfl hτσ]
  -- the identification with the same cut
  let F₀ : MN ≃ₜ M' := (hf.toHomeomorph.trans
    (Homeomorph.setCongr (hr.trans q.range_eq.symm))).trans q.isEmbedding.toHomeomorph.symm
  have hF₀ : ∀ x, q.toFun (F₀ x) = f x := fun x =>
    congrArg Subtype.val (q.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr (hr.trans q.range_eq.symm) (hf.toHomeomorph x)))
  have hF₀b : ∀ x, F₀ x ∈ (𝓡∂ 3).boundary M' ↔ x ∈ (𝓡∂ 3).boundary MN := fun x => by
    rw [← q.isEmbedding.injective.mem_set_image, hbq, hF₀, ← hbp, hf.injective.mem_set_image]
  let G' : unitInterval → (𝓡∂ 3).boundary MN → (𝓡∂ 3).boundary M' := fun s b =>
    q.boundaryHomeomorph.symm (G s (hb b))
  have hG' : ∀ s b, q.toFun (G' s b) = G s (hb b) := fun s b =>
    congrArg Subtype.val (q.boundaryHomeomorph.apply_symm_apply (G s (hb b)))
  obtain ⟨c, hc, hc0⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary MN → MN,
      IsOpenEmbedding c ∧ ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, -, h₁, h₂, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := MN)
    exact ⟨c, h₁, h₂⟩
  obtain ⟨c', hc', hc0'⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M' → M',
      IsOpenEmbedding c ∧ ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, -, h₁, h₂, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M')
    exact ⟨c, h₁, h₂⟩
  -- a point to be kept in every component
  choose y hyc hyi hyd hyo using hkeep
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover (fun x : MN => connectedComponent x)
    (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  have hnb : ∀ x, y x ∉ (𝓡∂ 3).boundary MN := fun x h' =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (y x)).1 (hyi x) h'
  have hK : IsCompact (y '' ↑T) := (T.finite_toSet.image y).isCompact
  obtain ⟨δ, hδ, hKδ⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc.continuous
    hc.injective hK fun b ⟨x, _, he⟩ => hnb x (by rw [he, hc0]; exact b.2)
  obtain ⟨δ', hδ', hKδ'⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc'.continuous
    hc'.injective (hK.image F₀.continuous) fun b ⟨_, ⟨x, _, rfl⟩, he⟩ =>
      hnb x ((hF₀b _).1 (by rw [he, hc0']; exact b.2))
  set ε : ℝ := min δ δ' / 3
  have hε : 0 < ε := div_pos (lt_min hδ hδ') (by norm_num)
  have h3 : 3 * ε = min δ δ' := by simp only [ε]; ring
  obtain ⟨F, hFc, hFout⟩ := Manifold.exists_homeomorph_collarInsertion hc hc' F₀ G'
    (q.boundaryHomeomorph.symm.continuous.comp
      (hGc.comp (continuous_fst.prodMk (hb.continuous.comp continuous_snd))))
    (fun s => q.boundaryHomeomorph.symm.bijective.comp ((G s).bijective.comp hb.bijective))
    (fun b => q.isEmbedding.injective (by rw [hF₀, hc0, hc0', hG', hG0]; rfl)) hε
  have hF : ∀ b : (𝓡∂ 3).boundary MN, F b = G' 1 b := fun b => by
    have h' := hFc (halfLineMk 0, b) (by rw [halfLineCoord_mk_of_nonneg le_rfl]; linarith)
    rwa [hc0 b, hc0' (G' 1 b)] at h'
  -- parts of the boundary are carried as the isotopy carries their images
  have himg : ∀ {A : Set MN} {A' : Set M'}, A ⊆ (𝓡∂ 3).boundary MN → A' ⊆ (𝓡∂ 3).boundary M' →
      G 1 '' (Subtype.val ⁻¹' (f '' A)) = Subtype.val ⁻¹' (q.toFun '' A') → F '' A = A' := by
    intro A A' hA hA' he
    refine subset_antisymm (image_subset_iff.2 fun a ha => ?_) fun z hz => ?_
    · rw [mem_preimage, ← q.isEmbedding.injective.mem_set_image, hF ⟨a, hA ha⟩, hG']
      exact he.subset (mem_image_of_mem _ (mem_image_of_mem f ha))
    · obtain ⟨v, ⟨a, ha, hav⟩, hv⟩ := he.superset
        (show q.boundaryHomeomorph ⟨z, hA' hz⟩ ∈ Subtype.val ⁻¹' (q.toFun '' A') from
          mem_image_of_mem q.toFun hz)
      refine ⟨a, ha, q.isEmbedding.injective ?_⟩
      rw [hF ⟨a, hA ha⟩, hG', show hb ⟨a, hA ha⟩ = v from Subtype.ext hav, hv]
      rfl
  have hσ : ∀ σ, F '' γN.sideR σ = γ'.sideR σ := fun σ =>
    himg (γN.sideR_subset_boundary σ) (γ'.sideR_subset_boundary σ) <| by
      rw [hRσ, q.preimage_image_sideR hT hR', (G 1).image_closure, hside]
  have hA : F '' γN.annuli = γ'.annuli := by
    refine himg SuturedManifold.annuli_subset_boundary SuturedManifold.annuli_subset_boundary ?_
    have hq : q.toFun '' γ'.annuli = Subtype.val '' R'.rings := by
      rw [hR', ← q.image_annuli hT, q.tori_eq_empty hT, union_empty]
    rw [← hR, hq, preimage_image_eq _ Subtype.val_injective,
      preimage_image_eq _ Subtype.val_injective, hG1]
  refine ⟨F, hA, by simpa only [SuturedManifold.sideR_one] using hσ 1,
    by simpa only [SuturedManifold.sideR_neg_one] using hσ (-1), fun x => ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (hTcov (mem_univ x))
  refine ⟨y x₀, connectedComponent_eq hx ▸ hyc x₀, hyi x₀, ?_⟩
  -- near the kept point nothing has moved
  have hev : F =ᶠ[𝓝 (y x₀)] F₀ := by
    have hy : y x₀ ∈ y '' ↑T := mem_image_of_mem y hx₀
    have h1 : y x₀ ∉ c '' {r | halfLineCoord r.1 ≤ 3 * ε} := fun ⟨r, hr', he⟩ =>
      disjoint_left.1 hKδ hy ⟨r, le_trans (show halfLineCoord r.1 ≤ _ from hr')
        (h3 ▸ min_le_left δ δ'), he⟩
    have h2 : F₀ (y x₀) ∉ c' '' {r | halfLineCoord r.1 ≤ 3 * ε} := fun ⟨r, hr', he⟩ =>
      disjoint_left.1 hKδ' (mem_image_of_mem F₀ hy) ⟨r,
        le_trans (show halfLineCoord r.1 ≤ _ from hr') (h3 ▸ min_le_right δ δ'), he⟩
    filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous _).isOpen_compl.mem_nhds h1,
      ((isClosed_image_halfLineCoord_le hc'.continuous _).preimage
        F₀.continuous).isOpen_compl.mem_nhds h2] with z hz1 hz2
    exact hFout z hz1 hz2
  have hi₂ : (𝓡∂ 3).IsInteriorPoint (F₀ (y x₀)) :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h' => hnb x₀ ((hF₀b _).1 h')
  obtain ⟨hdq, hoq⟩ := isLocalDiffeomorphAt_and_preservesAt hqs hqp hi₂
  have hcomp : q.toFun ∘ F₀ = f := funext hF₀
  have hd₀ : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F₀ (y x₀) :=
    Manifold.isLocalDiffeomorphAt_of_comp_left q.isEmbedding.injective hdq (hcomp.symm ▸ hyd x₀)
  exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd₀ hev.symm,
    (Manifold.Orientation.PreservesAt.of_comp_left hoq (hcomp.symm ▸ hyo x₀)
      (hdq.mdifferentiableAt (by simp)) (hd₀.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        hev.symm⟩

/-- **A diagram from a cut map.**  A balanced diagram of a sutured manifold identified with the cut
gives one of the decomposed manifold with the same surface and circles. -/
theorem exists_diagram_of_cutMap (hT : γ.tori = ∅) (h : S.IsDecomposition γ')
    (hγ' : γ'.IsBalanced) {f : MN → M} (hf : IsEmbedding f) (hr : range f = S.cut)
    {k : Fin γN.numAnnuli → Circle → ℝ} (hk : ∀ i, Continuous (k i))
    (hk01 : ∀ i z, k i z ∈ Ico (0 : ℝ) 1)
    (φ : Fin γN.numAnnuli → Circle × ℝ ≃ₜ Circle × ℝ) (hφ : ∀ i p, (φ i p).2 = p.2)
    (hcore : ∀ i z, ∀ t, |t| ≤ k i z → f (γN.collar i (φ i (z, t))) ∈ S.bandCore)
    (hupper : ∀ i z, ∀ t ∈ Ioc (k i z) 1, f (γN.collar i (φ i (z, t))) ∈ S.part 1 \ S.bandCore)
    (hlower : ∀ i z, ∀ t ∈ Ico (-1) (-k i z),
      f (γN.collar i (φ i (z, t))) ∈ S.part (-1) \ S.bandCore)
    (hside : ∀ σ, ∀ x ∈ γN.sideR σ, f x ∈ S.part σ \ S.bandCore)
    (hkeep : ∀ x : MN, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f y ∧ oN.PreservesAt o f y)
    (DN : BalancedDiagram γN) :
    ∃ (D₁ : BalancedDiagram γ') (hd : D₁.size = DN.size) (e : D₁.Surface ≃ₜ DN.Surface),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e ∧
      (∀ k, e '' range (D₁.lower k) = range (DN.lower (Fin.cast hd k))) ∧
      ∀ k, e '' range (D₁.upper k) = range (DN.upper (Fin.cast hd k)) := by
  obtain ⟨R, hR, hRσ⟩ :=
    exists_rings_of_cutMap DN.tori_eq_empty hf hr hk hk01 φ hφ hcore hupper hlower hside
  obtain ⟨F, hA, hP, hM, hor⟩ := exists_homeomorph_of_cutMap hT h hf hr hR hRσ hkeep
  obtain ⟨p, -, -⟩ := exists_picture h
  have hT' : γ'.tori = ∅ := p.tori_eq_empty hT
  have hb : F '' (𝓡∂ 3).boundary MN = (𝓡∂ 3).boundary M' := by
    rw [SuturedManifold.boundary_eq_union_annuli γN DN.tori_eq_empty,
      SuturedManifold.boundary_eq_union_annuli γ' hT', image_union, image_union, hP, hM, hA]
  -- every boundary component meets an annulus
  have hB : ∀ x ∈ (𝓡∂ 3).boundary MN,
      (connectedComponentIn ((𝓡∂ 3).boundary MN) x ∩ γN.annuli).Nonempty := fun x hx => by
    obtain ⟨y, hy, hyA⟩ := hγ'.2.2 (F x) (hb.subset (mem_image_of_mem F hx))
    rw [← hb, ← F.image_connectedComponentIn hx] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← hA, F.injective.mem_set_image] at hyA
    exact ⟨z, hz, hyA⟩
  obtain ⟨Φ, π, ρ, hπ, ho, hP', hM', hA', hstd⟩ :=
    SuturedManifold.exists_diffeomorph_of_homeomorph DN.tori_eq_empty hT' hB F hA hP hM hor
  obtain ⟨D₁, hd, e, he, -, hl, hu⟩ := DN.exists_transported Φ ho hP' hM' hA' hT' hπ.2
    (fun i => (ρ i).surjective) hstd
  exact ⟨D₁, hd, e, he, hl, hu⟩

end FarFloer.Sutured

end
