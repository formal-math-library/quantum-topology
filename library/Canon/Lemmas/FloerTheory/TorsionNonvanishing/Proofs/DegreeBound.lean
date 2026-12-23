/-
The degrees on a torsion part of a winding are bounded.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.ExchangeValue
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ArcBound
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Classify
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EulerBound
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FixedPointMeasures
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WoundValues
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.IND.PeriodicMeasures

/-!
# The bound of the degrees

The domain of a class between two torsion generators, less its value at the base point, and
moved by periodic domains, still gives their difference of degrees as its Euler measure plus
its point measures at both.  With whole turns taken off its arcs on the wound circles these
measures are bounded independently of the number of turns (Ozsváth and Szabó, *Holomorphic disks
and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FloerTheory.TorsionNonvanishing.measures_add_sum`: periodic domains of index zero do not move
  the sum of the measures.
* `FloerTheory.TorsionNonvanishing.measures_eq_maslov_sub`: the degree between torsion generators.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_degree_bound`: the bound.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- Functions on the regions with zero Euler measure plus point measures at two tuples do not
move this sum when they are added with integer factors. -/
theorem measures_add_sum (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (y z : SymmetricProductSpace S d) {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p, f q = f p)
    {ι : Type*} (s : Finset ι) (c : ι → ℤ) {P : ι → S → ℤ}
    (hP : ∀ l ∈ s, ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p, P l q = P l p)
    (h0 : ∀ l ∈ s, eulerMeasure (range ∘ a) (range ∘ b) (P l) +
      pointMeasure (range ∘ a) (range ∘ b) (P l) y +
      pointMeasure (range ∘ a) (range ∘ b) (P l) z = 0) :
    let g : S → ℤ := f + ∑ l ∈ s, c l • P l
    eulerMeasure (range ∘ a) (range ∘ b) g + pointMeasure (range ∘ a) (range ∘ b) g y +
        pointMeasure (range ∘ a) (range ∘ b) g z =
      eulerMeasure (range ∘ a) (range ∘ b) f + pointMeasure (range ∘ a) (range ∘ b) f y +
        pointMeasure (range ∘ a) (range ∘ b) f z := by
  classical
  intro g
  have hreg : ∀ {u : S → ℤ}, (∀ p ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p, u q = u p) →
      ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ q ∈ R, u q = regionValue u R :=
    fun hu _ hR _ hq => RegionTable.apply_eq_regionValue hu hR hq
  have hsm : ∀ (m : ℤ) (u : S → ℤ) (x : SymmetricProductSpace S d),
      pointMeasure (range ∘ a) (range ∘ b) (m • u) x =
        m * pointMeasure (range ∘ a) (range ∘ b) u x := by
    intro m u x
    rw [pointMeasure, pointMeasure, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    unfold pointMeasureAt
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      rw [← Finset.mul_sum, mul_div_assoc]
    · simp
  suffices key : ∀ t ⊆ s, eulerMeasure (range ∘ a) (range ∘ b) (f + ∑ l ∈ t, c l • P l) +
      pointMeasure (range ∘ a) (range ∘ b) (f + ∑ l ∈ t, c l • P l) y +
      pointMeasure (range ∘ a) (range ∘ b) (f + ∑ l ∈ t, c l • P l) z =
    eulerMeasure (range ∘ a) (range ∘ b) f + pointMeasure (range ∘ a) (range ∘ b) f y +
      pointMeasure (range ∘ a) (range ∘ b) f z from key s Finset.Subset.rfl
  intro t
  induction t using Finset.induction with
  | empty => simp
  | @insert l t hl ih =>
    intro hts
    obtain ⟨hls, hts⟩ := Finset.insert_subset_iff.1 hts
    set u := f + ∑ l ∈ t, c l • P l
    have hu : ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p, u q = u p :=
      fun p hp q hq => by
        simp only [u, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hf p hp q hq]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by rw [hP l (hts hl) p hp q hq]
    rw [Finset.sum_insert hl, show f + (c l • P l + ∑ l ∈ t, c l • P l) =
      (1 : ℤ) • u + c l • P l by rw [one_smul]; simp only [u]; abel,
      HS.eulerMeasure_combination ha hb hab hsa hsb (hreg hu) (hreg (hP l hls)), pointMeasure_add,
      pointMeasure_add, hsm, hsm, hsm, hsm, Int.cast_one, one_mul, one_mul, one_mul]
    linear_combination ih hts + (c l : ℚ) * h0 l hls

/-- **The degree between torsion generators from the measures.**  The domain of a class between
them, lowered by `c₀` and moved by periodic domains, has their drop in degree as its Euler
measure plus its point measures at the two ends. -/
theorem measures_eq_maslov_sub {D : PointedDiagram} (hk : D.k = 1) {y z : D.Generator}
    (hy : IsTorsionAt D y) (hz : IsTorsionAt D z)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (c₀ : ℤ) {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) {P : ι → D.Surface → ℤ}
    (hP : ∀ l ∈ s, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w)
      (P l)) :
    let g : D.Surface → ℤ := (fun p => f p - c₀) + ∑ l ∈ s, c l • P l
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) g +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) g y.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) g z.1 = ((μ - 2 * c₀ : ℤ) : ℚ) := by
  intro g
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hχ : (AlgebraicTopology.eulerCharacteristic D.Surface : ℚ) = 2 - 2 * D.d := by
    have := congrArg (fun i : ℤ => (i : ℚ)) D.isOfType.eulerCharacteristic_eq_of_punctured
    have hg : D.d = D.genus := by have := D.d_add_one; omega
    simpa [hg] using this
  have hf₀ : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
        f q - c₀ = f p - c₀ := fun p hp q hq => by
    rw [hf.eq_of_mem_connectedComponentIn D.isCurveFamily_lower.isClosed_range
      D.isCurveFamily_upper.isClosed_range hp hq]
  rw [measures_add_sum D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.contMDiff_lower
    D.contMDiff_upper y.1 z.1 hf₀ s c
    (fun l hl => DomainBoundary.eq_on_regions_of_isPeriodicDomain (hP l hl)) fun l hl => by
      have h₁ := (isTorsionAt_iff hk y).1 hy _ (hP l hl)
      have h₂ := (isTorsionAt_iff hk z).1 hz _ (hP l hl)
      simp only [periodicIndex] at h₁ h₂
      linear_combination (h₁ + h₂) / 2]
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R,
      f q - c₀ = regionValue (fun p => f p - c₀) R :=
    fun _ hR _ hq => RegionTable.apply_eq_regionValue hf₀ hR hq
  have h := D.maslovIndex_eq_measures y z hμ hf
  rw [show f = fun p => (fun p => f p - c₀) p + c₀ from funext fun p =>
      (sub_add_cancel (f p) c₀).symm, eulerMeasure_add_const D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const _ c₀ fun p hp => D.isCrossing_of_mem_points y hp,
    pointMeasure_add_const _ c₀ fun p hp => D.isCrossing_of_mem_points z hp, hχ] at h
  push_cast
  linarith

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **The degrees on a torsion part are bounded.**  For enough turns and small flat translates
any two generators of the part of a torsion generator of a winding differ in degree by at most
a bound that does not depend on the number of turns. -/
theorem exists_degree_bound (hd : 0 < d) :
    ∃ (C : ℤ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsFlatTranslate δ h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, ∀ A, ∀ x,
        IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x →
        ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
          (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
            (hw.z_notMem A)).HasDegreeDifference y z m → |m| ≤ C := by
  classical
  have : ConnectedSpace X := F.isOfType.connectedSpace
  have : CompactSpace X := F.isOfType.compactSpace
  have : Nonempty X := ⟨F.z⟩
  obtain ⟨B, N₀, hB⟩ := F.exists_level_bound hd
  obtain ⟨L, hL⟩ := F.exists_span_bound B
  obtain ⟨Ce, hCe⟩ := F.exists_eulerMeasure_bound L
  obtain ⟨Co, hCo⟩ := F.exists_pointMeasure_outside_bound L
  obtain ⟨Cl, hCl⟩ := F.exists_pointMeasure_level_bound L B
  refine ⟨⌈Ce + 2 * d * max Co Cl⌉, max N₀ (B + 1), fun N hN => ?_⟩
  obtain ⟨δ₀, hδ₀, hlev⟩ := hB N (le_of_max_le_left hN)
  obtain ⟨δ, ⟨⟨⟨hδL, hδe⟩, hδo⟩, hδl⟩, hδ, hle⟩ :=
    ((((hL.and hCe).and hCo).and hCl).and (Ioc_mem_nhdsGT hδ₀)).exists
  refine ⟨δ, hδ, fun h hf hw A x hx y ⟨my, hy⟩ z ⟨mz, hz⟩ m hm => ?_⟩
  have hyT := AbsoluteGrading.isTorsionAt_of_hasDegreeDifference hx hy
  have hzT := AbsoluteGrading.isTorsionAt_of_hasDegreeDifference hx hz
  obtain ⟨φ, μ, nw, hμ, hnw, rfl⟩ := hm
  let γ : Fin d → Circle → X := F.family A (-(N : ℤ)) h
  let py : SymmetricProductSpace X d := y.1
  let pz : SymmetricProductSpace X d := z.1
  obtain ⟨f, hf'⟩ : ∃ f : X → ℤ, IsDomain (x := py) (y := pz) (range ∘ F.lower) (range ∘ γ) φ f :=
    exists_isDomain φ
  let i₀ : Fin 1 := 0
  have hfz : f F.z = nw i₀ := ((hf' F.z (hw.z_notMem A) _).1 (hnw i₀)).symm
  have ha : IsCurveFamily F.lower := F.isCurveFamily_lower
  have hγ : IsCurveFamily γ := hw.isSmallTranslate.isCurveFamily A
  -- the arcs of the domain, with whole turns taken off on the wound circles
  obtain ⟨sa, ta, sb, tb, hsy, htz, hsz, hty, hja, hjb⟩ := exists_boundary_jumps ha hγ hf'
  obtain ⟨P, u, v, hP, -, -, hPj, hidx⟩ := hw.exists_periodicBasis A
  let c : Fin k → ℤ := fun b => ⌊(tb (F.idx b) - sb (F.idx b)) / (2 * π)⌋
  let ta' : Fin d → ℝ := fun j => ta j + ((∑ b ∈ A, c b * u b j : ℤ) : ℝ) * (2 * π)
  let tb' : Fin d → ℝ := fun j => tb j + ((∑ b ∈ A, c b * v b j : ℤ) : ℝ) * (2 * π)
  let g₀ : X → ℤ := fun p => f p - nw i₀
  let g : X → ℤ := g₀ + ∑ b ∈ A, c b • P b
  have hPc : ∀ b ∈ A, ∀ p ∈ (circleSet F.lower ∪ circleSet γ)ᶜ,
      ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet γ)ᶜ p, P b q = P b p :=
    fun b hb p hp q hq => DomainBoundary.eq_on_regions_of_isPeriodicDomain (hP b hb) p hp q hq
  have hg₀ : ∀ p ∈ (circleSet F.lower ∪ circleSet γ)ᶜ,
      ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet γ)ᶜ p, g₀ q = g₀ p :=
    fun p hp q hq => congrArg (· - nw i₀) (hf'.eq_of_mem_connectedComponentIn
      ha.isClosed_range hγ.isClosed_range hp hq)
  have hcount : ∀ (θ s t : ℝ) (M : ℤ),
      crossCount θ s (t + M * (2 * π)) = crossCount θ s t + M := fun θ s t M => by
    rw [← crossCount_add θ s t (t + M * (2 * π)), DomainDetermines.crossCount_add_int_mul]
  have hjump : ∀ (e : Fin d → Circle → X) (w : Fin k → Fin d → ℤ) (j : Fin d) (θ s t : ℝ),
      HasJump f (e j) θ (crossCount θ s t) → (∀ b ∈ A, HasJump (P b) (e j) θ (w b j)) →
      HasJump g (e j) θ (crossCount θ s (t + ((∑ b ∈ A, c b * w b j : ℤ) : ℝ) * (2 * π))) := by
    intro e w j θ s t h1 h2
    filter_upwards [h1, (Filter.eventually_all_finset A).2 h2] with ε e1 e2
    rw [hcount, ← e1, ← Finset.sum_congr rfl fun b hb => congrArg (c b * ·) (e2 b hb)]
    simp only [g, g₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  set L' := ∑ j, (|ta' j - sa j| + |tb' j - sb j|)
  have hgL' : F.IsArcFunction γ g sa ta' sb tb' L' := by
    refine ⟨?_, fun p hp q hq => ?_, fun j θ hθ => ?_, fun j θ hθ => ?_, fun j => ?_, fun j => ?_⟩
    · simp only [g, g₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hfz, sub_self, zero_add]
      exact Finset.sum_eq_zero fun b hb => by simp [(hP b hb).2.1 F.z rfl]
    · simp only [g, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hg₀ p hp q hq]
      congr 1
      exact Finset.sum_congr rfl fun b hb => by rw [hPc b hb p hp q hq]
    · exact hjump F.lower u j θ _ _ (hja j θ fun l e => hθ (mem_iUnion.2 ⟨l, e⟩))
        fun b hb => (hPj b hb j θ).1 hθ
    · exact hjump γ v j θ _ _ (hjb j θ fun l e => hθ (mem_iUnion.2 ⟨l, e⟩))
        fun b hb => (hPj b hb j θ).2 hθ
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        (Finset.single_le_sum (f := fun j => |ta' j - sa j| + |tb' j - sb j|)
          (fun _ _ => by positivity) (Finset.mem_univ j))
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
        (Finset.single_le_sum (f := fun j => |ta' j - sa j| + |tb' j - sb j|)
          (fun _ _ => by positivity) (Finset.mem_univ j))
  -- the ends
  let vy : Fin d → X := fun j => γ j (Circle.exp (tb' j))
  let vz : Fin d → X := fun j => γ j (Circle.exp (sb j))
  have hexp : ∀ j, Circle.exp (tb' j) = Circle.exp (tb j) := fun j => by
    simp only [tb', Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hvy : SymmetricProductSpace.mk vy = py := by simp only [vy, hexp]; exact hty
  have hvz : SymmetricProductSpace.mk vz = pz := hsz
  have hlow : ∀ j, vy j ∈ circleSet F.lower ∧ vz j ∈ circleSet F.lower := fun j =>
    ⟨mem_lower_of_mem_torus y.2.1 hvy j, mem_lower_of_mem_torus z.2.1 hvz j⟩
  have hbd : ∀ j, F.IsBoundedPoint A (-(N : ℤ)) h B (vz j) ∧
      F.IsBoundedPoint A (-(N : ℤ)) h B (vy j) := fun j =>
    ⟨hlev h (hf.mono hle) hw A z hzT vz hvz j, hlev h (hf.mono hle) hw A y hyT vy hvy j⟩
  have hshort : ∀ i ∈ A, |tb' (F.idx i) - sb (F.idx i)| ≤ 2 * π := fun i hi => by
    have hs : (∑ b ∈ A, c b * v b (F.idx i)) = -c i := by
      rw [Finset.sum_eq_single_of_mem i hi fun b _ hb => by rw [(hidx b).1, if_neg hb.symm,
        mul_zero], (hidx i).1, if_pos rfl, mul_neg_one]
    have h0 := Int.floor_le ((tb (F.idx i) - sb (F.idx i)) / (2 * π))
    have h1 := Int.lt_floor_add_one ((tb (F.idx i) - sb (F.idx i)) / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at h0
    rw [div_lt_iff₀ Real.two_pi_pos] at h1
    simp only [tb', hs, c, Int.cast_neg]
    exact abs_le.2 ⟨by linarith [Real.two_pi_pos], by linarith⟩
  have hspan := hδL _ h hf hw A g sa ta' sb tb' L' hgL' hshort hbd
  have hg : F.IsArcFunction γ g sa ta' sb tb' L :=
    { hgL' with abs_lower_le := fun j => (hspan j).1, abs_upper_le := fun j => (hspan j).2 }
  -- the bounds of the measures
  have hpt : ∀ p, p ∈ circleSet F.lower → p ∈ circleSet γ → F.IsBoundedPoint A (-(N : ℤ)) h B p →
      |pointMeasureAt (range ∘ F.lower) (range ∘ γ) g p| ≤ max Co Cl := by
    intro p hpl hpγ hpb
    by_cases hout : ∀ i ∈ A, ∀ q : ℝ × ℝ, |q.2| ≤ 19 / 20 → F.dual i q ≠ p
    · exact (hδo _ h hf hw A g sa ta' sb tb' hg p ⟨hpl, hpγ⟩ hout).trans (le_max_left _ _)
    push Not at hout
    obtain ⟨i, hi, ⟨r, t⟩, ht, rfl⟩ := hout
    simp only at ht
    have ht' : |t| < 39 / 40 := ht.trans_lt (by norm_num)
    obtain ⟨l, rfl⟩ : ∃ l : ℤ, r = F.windAngle (-(N : ℤ)) h i t + l * (2 * π) := by
      by_contra! hne
      exact hw.isSmallTranslate.dual_notMem_family ht' (fun _ => hne) (fun hn => absurd hi hn) hpγ
    rw [(F.isBand_dual i).periodic_int l] at hpl hpb ⊢
    have hlv := hpb i hi t ht' rfl
    have hmid : 13 / 20 < |t| := by
      by_contra! hle'
      obtain ⟨h1, h2⟩ := abs_le.1 hle'
      rw [turns_middle (by linarith) h2, Int.cast_neg, abs_neg, Int.cast_natCast,
        Nat.abs_cast] at hlv
      have : N ≤ B := by exact_mod_cast hlv
      have := le_of_max_le_right hN
      omega
    exact (hδl _ h hf hw A g sa ta' sb tb' hg i hi (hbd _).1 (hbd _).2 t hmid ht' hlv hpl).trans
      (le_max_right _ _)
  have hsum : ∀ w : Fin d → X, (∀ j, w j ∈ circleSet F.lower ∧ w j ∈ circleSet γ ∧
      F.IsBoundedPoint A (-(N : ℤ)) h B (w j)) →
      |pointMeasure (range ∘ F.lower) (range ∘ γ) g (SymmetricProductSpace.mk w)| ≤
        d * max Co Cl := fun w hw' => by
    rw [IND.pointMeasure_mk]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun j _ => hpt _ (hw' j).1 (hw' j).2.1 (hw' j).2.2).trans_eq ?_)
    simp
  have hb1 := hδe _ h hf hw A g sa ta' sb tb' hg (fun j => (hlow j).2) fun j => (hlow j).1
  have hb2 := hsum vy fun j => ⟨(hlow j).1, mem_iUnion.2 ⟨j, mem_range_self _⟩, (hbd j).2⟩
  have hb3 := hsum vz fun j => ⟨(hlow j).2, mem_iUnion.2 ⟨j, mem_range_self _⟩, (hbd j).1⟩
  rw [hvy] at hb2
  rw [hvz] at hb3
  -- the degree
  have hkey : eulerMeasure (range ∘ F.lower) (range ∘ γ) g +
      pointMeasure (range ∘ F.lower) (range ∘ γ) g py +
      pointMeasure (range ∘ F.lower) (range ∘ γ) g pz = ((μ - 2 * nw i₀ : ℤ) : ℚ) :=
    measures_eq_maslov_sub
      (D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) rfl
      hyT hzT hμ hf' (nw i₀) A c fun b hb => by
        have e : (range fun _ : Fin 1 => F.z) = {F.z} := range_const
        exact Eq.mp (congrArg (fun O : Set X => IsPeriodicDomain univ (circleSet F.lower)
          (circleSet γ) O (P b)) e.symm) (hP b hb)
  have e : maslovDifference μ nw = μ - 2 * nw i₀ :=
    congrArg (fun c => μ - 2 * c) (Fin.sum_univ_one nw)
  have hval : |((maslovDifference μ nw : ℤ) : ℚ)| ≤ Ce + 2 * d * max Co Cl := by
    rw [e, ← hkey]
    exact (abs_add_three _ _ _).trans (by linarith)
  exact_mod_cast hval.trans (Int.le_ceil _)

end WindFrame

end FloerTheory.TorsionNonvanishing
