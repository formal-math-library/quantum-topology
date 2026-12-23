/-
Lemmas only: the index of the domains of the waves and a band sum.
-/
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleAdmissible
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# The index in the middle of a slide

For a small wave and a band sum the means at the two crossings of a band agree, so the point
measures of two generators cancel the corner term of the Euler measure, and the index of a domain
free of the basepoints is the sum of its values on the lenses other than the merged one (Lipshitz,
*A cylindrical reformulation of Heegaard Floer homology*, Corollary 4.3).  If that is zero from
the top, the corner at the top of the band `j` makes the last value zero as well.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.maslovIndex_middle_eq`: the index.
* `FloerTheory.BorderedUniqueness.Lower.eventually_middle_index`: the signs.
-/

open Set Function Filter Topology Manifold HeegaardFloer Manifold3 FloerAnalysis AlgebraicTopology
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {B : Set D.Surface} {s j : Fin D.d}
  {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η τ : ℝ} {g : ℝ → ℝ} {c : Fin D.d → Circle → D.Surface}
  (hG : IsBandFamily (range D.w) G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) (hg : IsStrandWidth g ε η)
  (hslid : range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
    (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
    ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
  (hτ0 : 0 < τ) (hτ : τ < η) (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
  (hcf : IsDiagramFamily D c) (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c)

include hG hψ hc hε hη hτ0 hτ in
/-- A generator has one of the two zeros in every band. -/
theorem exists_zeros_of_generator (x : (withCircles hM hcf hx).Generator) :
    ∃ P : Fin D.d → D.Surface, x.1 = SymmetricProductSpace.mk P ∧
      ∀ k, P k = G k (0, 0) ∨ P k = G k (π, 0) := by
  obtain ⟨⟨Q, hQ, hQx⟩, Q', hQ', hQ'x⟩ := x.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQ'x.trans hQx.symm)
  exact ⟨Q, hQx.symm, fun i => (eq_zeros_of_mem_middle hG hψ hc hε hη hτ0 hτ hcf (hQ i)
    (show Q i ∈ range (c (σ i)) from congrFun hσ i ▸ hQ' (σ i))).2⟩

include hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx in
/-- **The index** of a domain free of the basepoints is the sum of its values on the lenses, but
for the merged one. -/
theorem maslovIndex_middle_eq (hψw : Disjoint (pathRect ψ δ 1) (range D.w))
    {x y : (withCircles hM hcf hx).Generator}
    {φ : WhitneyClass (torus (range ∘ bandCurve G (τ, 0))) (torus (range ∘ c)) x.1 y.1}
    {f : D.Surface → ℤ} {μ : ℤ}
    (hf : IsDomain (range ∘ bandCurve G (τ, 0)) (range ∘ c) φ f) (hfw : ∀ m, f (D.w m) = 0)
    (hμ : IsMaslovIndex (range ∘ bandCurve G (τ, 0)) (range ∘ c) φ μ) :
    μ = ∑ c' ∈ Finset.univ.erase (s, false), f (G c'.1 (middleSample τ c')) := by
  classical
  set a := range ∘ bandCurve G (τ, 0)
  set b := range ∘ c
  set R := middleRegion G ψ s j u₀ w₀ δ η τ g
  set v : Fin D.d × Bool → ℤ := fun c' => f (G c'.1 (middleSample τ c')) with hv'
  have hreg := middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ
  have hinj := middleRegion_injective hG hψ hc hε hη hg hτ0 hτ
  have hclA : ∀ i, IsClosed (a i) := (withCircles hM hcf hx).isCurveFamily_lower.isClosed_range
  have hclB : ∀ i, IsClosed (b i) := (withCircles hM hcf hx).isCurveFamily_upper.isClosed_range
  have hfc : ∀ p ∈ offCurves a b, ∀ q ∈ connectedComponentIn (offCurves a b) p, f q = f p :=
    fun p hp q hq => hf.eq_of_mem_connectedComponentIn hclA hclB hp hq
  have hsum : ∀ q ∈ offCurves a b, f q = ∑ c', v c' * (R c').indicator 1 q := fun q hq =>
    eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hfc hfw hq
  have hv : ∀ c', ∀ q ∈ R c', f q = v c' := fun c' q hq => by
    have hm : G c'.1 (middleSample τ c') ∈ R c' :=
      (sample_mem_iff hG hψ hc hε hη hg hτ0 hτ).2 rfl
    refine hfc _ (RegionTable.mem_offCurves (hreg c').1 hm) _ ?_
    rw [RegionTable.eq_component (hreg c').1 hm]
    exact hq
  have hcover : ∀ q ∈ offCurves a b, (∀ c', q ∉ R c') → f q = 0 := fun q hq hqR => by
    rw [hsum q hq]
    exact Finset.sum_eq_zero fun c' _ => by rw [indicator_of_notMem (hqR c'), mul_zero]
  -- the means at the crossings
  set N : Fin D.d → ℚ := fun k => ∑ c', (v c' : ℚ) *
    if c'.1 = k ∨ c' = (s, false) ∧ k = j then 1 / 4 else 0
  have hN : ∀ k, ∀ θ : ℝ, θ = 0 ∨ θ = π → pointMeasureAt a b f (G k (θ, 0)) = N k := by
    intro k θ hθ
    have hp : IsCrossing a b (G k (θ, 0)) := (FarFloer.Based.BP.isCrossing_iff
      (withCircles hM hcf hx)).2 (zero_mem_inter hG hψ hc hε hτ0 hM hcf hx hη hτ k hθ)
    have hmem : ∀ i, quadrantPoint (crossingChart hp) i ∈ offCurves a b := fun i =>
      Isotopy.chartPoint_sector_notMem (Classical.choose_spec hp) (CornerChart.middle_mem_sector i)
    rw [show N k = ∑ c', (v c' : ℚ) * pointMeasureAt a b ((R c').indicator 1) (G k (θ, 0)) from
      Finset.sum_congr rfl fun c' _ => by
        rw [(middleRegion_measures hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx k hθ c').1]]
    simp only [pointMeasureAt, dif_pos hp, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum _ (hmem i)]
    push_cast
    rfl
  have hcr : ∀ p, IsCrossing a b p ↔
      p ∈ Finset.univ.image fun q : Fin D.d × Bool => G q.1 (if q.2 then π else 0, 0) := by
    intro p
    rw [FarFloer.Based.BP.isCrossing_iff (withCircles hM hcf hx), Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 h1
      obtain ⟨l, hl⟩ := mem_iUnion.1 h2
      rcases (eq_zeros_of_mem_middle hG hψ hc hε hη hτ0 hτ hcf hk hl).2 with rfl | rfl
      exacts [⟨(k, false), Finset.mem_univ _, rfl⟩, ⟨(k, true), Finset.mem_univ _, rfl⟩]
    · rintro ⟨⟨k, t⟩, -, rfl⟩
      exact zero_mem_inter hG hψ hc hε hτ0 hM hcf hx hη hτ k (by cases t <;> simp)
  have hpm : ∀ z : (withCircles hM hcf hx).Generator, pointMeasure a b f z.1 = ∑ k, N k := by
    intro z
    obtain ⟨P, hP, hPk⟩ := exists_zeros_of_generator hG hψ hc hε hη hτ0 hτ hM hcf hx z
    rw [pointMeasure, hP, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
    exact Finset.sum_congr rfl fun k _ => (hPk k).elim (fun e => (congrArg _ e).trans
      (hN k 0 (.inl rfl))) fun e => (congrArg _ e).trans (hN k π (.inr rfl))
  have hzinj : Injective fun q : Fin D.d × Bool => G q.1 (if q.2 then π else 0, 0) := by
    rintro ⟨k, t⟩ ⟨l, u⟩ h
    simp only at h
    obtain rfl := hG.eq_of_apply_eq k l _ _ (by simp) (by simp) h
    have := Prod.ext_iff.1 ((hG.isBand k).eq_of_abs_lt (by simp) (by simp) h
      (by cases t <;> cases u <;> simp [abs_of_pos Real.pi_pos] <;> linarith [Real.pi_pos]))
    cases t <;> cases u <;> simp [Real.pi_ne_zero, Real.pi_ne_zero.symm] at this ⊢
  have hχ : ∑ c', (v c' : ℚ) * eulerCharacteristic ↥(R c') =
      ((∑ c' ∈ Finset.univ.erase (s, false), v c' : ℤ) : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s, false)), (hreg _).2, if_pos rfl,
      Int.cast_sum]
    simp only [Int.cast_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun c' h' => by
      rw [(hreg c').2, if_neg (Finset.ne_of_mem_erase h'), Int.cast_one, mul_one]
  have hm : (μ : ℚ) = eulerMeasure a b f + pointMeasure a b f x.1 + pointMeasure a b f y.1 :=
    (withCircles hM hcf hx).maslovIndex_eq_measures x y (φ := φ) (μ := μ) (f := f) hμ hf
  rw [hpm, hpm, HS.eulerMeasure_eq_sub_sum (a := a) (b := b) (fun c' => (hreg c').1) hinj hv
    (fun q hq h0 => not_forall_not.1 fun h => h0 (hcover q hq h)) (fun p => (hcr p).symm),
    hχ, Finset.sum_image fun _ _ _ _ h => hzinj h, Fintype.sum_prod_type] at hm
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, hN _ 0 (.inl rfl),
    hN _ π (.inr rfl), Finset.sum_add_distrib] at hm
  exact_mod_cast (by linarith : (μ : ℚ) =
    ((∑ c' ∈ Finset.univ.erase (s, false), v c' : ℤ) : ℚ))

/-- **Non-negative free domains of the waves and a band sum** have index at least zero, and at
least one from the top unless they vanish. -/
theorem eventually_middle_index {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w) G)
    {B : Set D.Surface} {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hψw : Disjoint (pathRect ψ δ 1) (range D.w)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ (hc : IsDiagramFamily D c), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
        (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c)
        (x y : (withCircles hM hc hx).Generator)
        (φ : WhitneyClass (torus (range ∘ bandCurve G (τ, 0))) (torus (range ∘ c)) x.1 y.1)
        (f : D.Surface → ℤ) (μ : ℤ),
        IsDomain (range ∘ bandCurve G (τ, 0)) (range ∘ c) φ f → (∀ m, f (D.w m) = 0) →
        (∀ q ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c), 0 ≤ f q) →
        IsMaslovIndex (range ∘ bandCurve G (τ, 0)) (range ∘ c) φ μ →
        0 ≤ μ ∧ (x.1 = halfTurnPoint G → μ ≤ 0 →
          ∀ q ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c), f q = 0) := by
  classical
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with ε hε
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with η hη c hsum hc
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hsum.pos.2)] with τ hτ0 hτ
  intro hM hx x y φ f μ hf hfw hpos hμ
  simp only [mem_Ioi] at hτ0
  simp only [mem_Iio] at hε hη hτ
  obtain ⟨g, hgc, hg0, hg1, hgb, -, hslid⟩ := hsum.range_slid
  have hg : IsStrandWidth g ε η := ⟨hgc, hg0, hg1, hgb⟩
  have hidx := maslovIndex_middle_eq hG hψ hsum hε hη hg hslid hτ0 hτ hM hc hx hψw hf hfw hμ
  set v : Fin D.d × Bool → ℤ := fun c' => f (G c'.1 (middleSample τ c'))
  have hv0 : ∀ c', 0 ≤ v c' := fun c' =>
    hpos _ (RegionTable.mem_offCurves
      (middleRegion_mem_regions hG hψ hsum hε hη hg hslid hτ0 hτ c').1
      ((sample_mem_iff hG hψ hsum hε hη hg hτ0 hτ).2 rfl))
  refine ⟨hidx ▸ Finset.sum_nonneg fun c' _ => hv0 c', fun htop hle q hq => ?_⟩
  have hlens : ∀ c' ≠ (s, false), v c' = 0 := fun c' hne =>
    (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hv0 c').1
      (le_antisymm (hidx ▸ hle) (Finset.sum_nonneg fun c' _ => hv0 c')) c'
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  -- the corner at the top of `j`
  have hfc := fun z (hz : z ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) w hw =>
    hf.eq_of_mem_connectedComponentIn (withCircles hM hc hx).isCurveFamily_lower.isClosed_range
      (withCircles hM hc hx).isCurveFamily_upper.isClosed_range (p := z) (s := w) hz hw
  have hp := zero_mem_inter hG hψ hsum hε hτ0 hM hc hx hη hτ j (θ := π) (.inr rfl)
  obtain ⟨-, Ψ, hΨ, hax, -⟩ := middleRegion_measures hG hψ hsum hε hη hg hslid hτ0 hτ hM hc hx
    j (θ := π) (.inr rfl) (s, false)
  have halt := alternatingSum_middle_eq hG hψ hsum hε hη hg hslid hτ0 hτ hM hc hx hψw hfc hfw j
    (.inr rfl) hΨ hax
  have hcorner := (hf.hasCorners (withCircles hM hc hx).isCurveFamily_lower
    (withCircles hM hc hx).isCurveFamily_upper hx).alternatingSum_eq hfc hp one_ne_zero hΨ hax
  obtain ⟨P, hP, hPk⟩ := exists_zeros_of_generator hG hψ hsum hε hη hτ0 hτ hM hc hx y
  have hband : ∀ k, P k = G j (π, 0) → k = j := fun k e => by
    rcases hPk k with h | h <;> rw [h] at e <;>
      exact hG.eq_of_apply_eq k j _ _ (by simp) (by simp) e
  rw [htop, hP, halfTurnPoint, DomainBoundary.count_points_mk, DomainBoundary.count_points_mk,
    show (Finset.univ.filter fun k => G k (π, 0) = G j (π, 0)) = {j} by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hG.eq_of_apply_eq k j _ _ (by simp) (by simp), fun e => e ▸ rfl⟩,
    Finset.card_singleton] at hcorner
  have hcard : (Finset.univ.filter fun k => P k = G j (π, 0)).card ≤ 1 :=
    Finset.card_le_one.2 fun k hk l hl =>
      (hband k (Finset.mem_filter.1 hk).2).trans (hband l (Finset.mem_filter.1 hl).2).symm
  rw [hcorner, show f (G j (middleSample τ (j, true))) = 0 from hlens (j, true) (by simp),
    show f (G j (middleSample τ (j, false))) = 0 from hlens (j, false) (by simp [hψ.ne.symm]),
    if_pos rfl, Real.cos_pi] at halt
  have hcard' : ((Finset.univ.filter fun k => P k = G j (π, 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  push_cast at halt
  have hb : v (s, false) = 0 := by
    have h0 : (0 : ℝ) ≤ v (s, false) := Int.cast_nonneg (hv0 _)
    have : (v (s, false) : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [eq_sum_middleRegion hG hψ hsum hε hη hg hslid hτ0 hτ hM hc hx hψw hfc hfw hq]
  refine Finset.sum_eq_zero fun c' _ => mul_eq_zero_of_left ?_ _
  rcases eq_or_ne c' (s, false) with rfl | h
  exacts [hb, hlens c' h]

end FloerTheory.BorderedUniqueness.Lower

end
