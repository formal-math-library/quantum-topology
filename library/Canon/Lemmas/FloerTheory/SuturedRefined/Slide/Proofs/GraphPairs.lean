/-
Lemmas only: realisations and classes of pairs whose lower circles are small graphs in bands.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.BandClasses

/-!
# Pairs of small graphs

Pairs with one upper family whose lower families are small graphs in one set of bands are realised
together, since an isotopy of the surface pushes the graphs to one another along the bands.  A
crossing moved a little onto a small graph has the class of the crossing with the cores.

## Main results

* `FarFloer.Sutured.Nodes.exists_isRealisedBy_graph`: realisations of small graphs.
* `FarFloer.Sutured.Nodes.exists_nhds_classes_graph`: classes from the cores to small graphs.
-/

noncomputable section

open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily AmbientIsotopy)
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open scoped Manifold ContDiff Topology

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {K' : Set C.Closed} {a : Fin D.size → Circle → C.Closed}
  {G : Fin D.size → ℝ × ℝ → C.Closed}

/-- A diagram with the lower circles moved by an isotopy of the surface. -/
theorem exists_pushed_lower (E : BalancedDiagram γ) {L : Set E.Surface} (hL : IsCompact L)
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : CurveFamily.Crosses (fun i => Φ.map 1 ∘ E.lower i) E.upper) :
    ∃ E' : BalancedDiagram γ, range E'.inclusion = range E.inclusion ∧
      E'.inclusion '' circleSet E'.lower = E.inclusion '' (Φ.map 1 '' circleSet E.lower) ∧
      E'.inclusion '' circleSet E'.upper = E.inclusion '' circleSet E.upper := by
  have hγ := γ.isReversal_reversed
  have hcr' : CurveFamily.Crosses (E.reversal hγ).lower
      fun i => Φ.map 1 ∘ (E.reversal hγ).upper i :=
    MOV.crosses_symm hcr
  obtain ⟨F⟩ := (E.reversal hγ).nonempty_slabFlow
  obtain ⟨w', hgl, hlow, hA, hB, -⟩ := F.exists_isPushed_pushedDiagram hL Φ hcr'
  refine ⟨((E.reversal hγ).pushedDiagram hL Φ hcr' hgl hlow hA hB).reversal hγ.symm, rfl, ?_, rfl⟩
  show E.inclusion '' circleSet (fun i => Φ.map 1 ∘ E.lower i) = _
  rw [Manifold3.circleSet_comp]

/-- Graphs in bands at double height are the preimages of those at single height. -/
theorem graph_readMap {n : ℕ} {G : Fin n → ℝ × ℝ → C.Closed}
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {G' : Fin n → ℝ × ℝ → E.Surface}
    (hG' : IsBandLift (readMap C e) G G') {f : Fin n → ℝ → ℝ} (hf : ∀ i v, |2 * f i v| ≤ 1) :
    (⋃ i, range fun v => G' i (v, 2 * f i v)) =
      (readMap C e).symm '' ⋃ i, range fun v => G i (v, f i v) := by
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  refine congrArg range (funext fun v => ?_)
  obtain ⟨hsrc, himg⟩ := hG'.2 i v _ (hf i v)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at himg
  rw [comp_apply, ← himg, (readMap C e).left_inv hsrc]

/-- **Small graphs are realised together.** -/
theorem exists_isRealisedBy_graph (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {f g : Fin D.size → ℝ → ℝ} (hf : IsSmallFamily fun i v => 2 * f i v)
    (hg : IsSmallFamily fun i v => 2 * g i v) {b b' : Fin D.size → Circle → C.Closed}
    (hb : circleSet b = ⋃ i, range fun v => G i (v, f i v))
    (hb' : circleSet b' = ⋃ i, range fun v => G i (v, g i v))
    (hb's : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hb'd : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (has : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hat : circleSet a ⊆ C.map.target) (hcr : CurveFamily.Crosses b' a)
    (hE : IsRealisedBy (C := C) (hs := hs) (b, a) E) :
    ∃ E', IsRealisedBy (C := C) (hs := hs) (b', a) E' := by
  have := E.t2Space_surface
  have := E.secondCountableTopology_surface
  have : LocallyCompactSpace E.Surface := ChartedSpace.locallyCompactSpace ℂ E.Surface
  have : SigmaCompactSpace E.Surface := inferInstance
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  set ι := readMap C e
  obtain ⟨G', hG'⟩ := exists_bandLift ι contMDiffOn_readMap.1 contMDiffOn_readMap.2 hG
    (by rw [readMap_target]; exact hK)
  obtain ⟨L, hL, Φ, hΦ, -⟩ := exists_graphPush hG'.1 hf hg
  have hle : ∀ {h : Fin D.size → ℝ → ℝ}, (IsSmallFamily fun i v => 2 * h i v) →
      ∀ i v, |2 * h i v| ≤ 1 := fun hh i v => ((hh i).2.2.1 v).le
  have hmoved : Φ.map 1 '' circleSet E.lower = ι.symm '' circleSet b' := by
    rw [eq_readMap_symm he hE.lower, show ((b, a) : CirclePair (cappedDiagram C hs)).1 = b from rfl,
      hb, hb', ← graph_readMap hG' (hle hf), ← graph_readMap hG' (hle hg)]
    simp only [image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun v => hΦ i v)
  have hb't : circleSet b' ⊆ C.map.target := fun y hy => by
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 (hb'.subset hy)
    refine not_not.1 fun h => hG.notMem i _ ?_ (hK h)
    show |g i v| < 1
    have := (hg i).2.2.1 v
    rw [abs_mul, abs_two] at this
    linarith [abs_nonneg (g i v)]
  have hcr' : CurveFamily.Crosses (fun i => Φ.map 1 ∘ E.lower i) E.upper :=
    crosses_readMap hb's hb'd has had hcr hb't hat
      (fun i => (E.lower_isSmoothEmbedding i).diffeomorph_comp (Φ.map 1))
      (SmallIsotopy.pairwise_disjoint_comp (Φ.map 1).injective E.lower_pairwise_disjoint)
      E.upper_isSmoothEmbedding E.upper_pairwise_disjoint
      ((Manifold3.circleSet_comp _ _).trans hmoved) (eq_readMap_symm he hE.upper)
  obtain ⟨E', hr, hl, hu⟩ := exists_pushed_lower E hL Φ hcr'
  exact ⟨E', hr.trans hE.range_inclusion, by rw [hl, hmoved, image_readMap_symm he],
    hu.trans hE.upper⟩

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield in
/-- **Classes from the cores to small graphs.** -/
theorem exists_nhds_classes_graph (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {b : Fin D.size → Circle → C.Closed}
    (hb : circleSet b = ⋃ i, range fun v => G i (v, 0))
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (b, a)) :
    ∃ U : C.Closed → Set C.Closed, (∀ z ∈ circleSet a ∩ circleSet b, U z ∈ 𝓝 z) ∧
      ∃ τ > 0, ∀ f : Fin D.size → ℝ → ℝ, IsSmallFamily (fun i v => 2 * f i v) →
        (∀ i v, |f i v| < τ) → ∀ b' : Fin D.size → Circle → C.Closed,
        circleSet b' = (⋃ i, range fun v => G i (v, f i v)) →
        ∀ E E', IsRealisedBy (C := C) (hs := hs) (b, a) E →
        IsRealisedBy (C := C) (hs := hs) (b', a) E' →
        ∀ (r : Fin D.size → C.Closed) (T : C.Closed → C.Closed),
        range r ⊆ circleSet a ∩ circleSet b → (∀ k, T (r k) ∈ U (r k)) →
        ∀ s s', E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s →
          E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ T ∘ r)) s' → s = s' := by
  classical
  by_cases hex : ∃ E, IsRealisedBy (C := C) (hs := hs) (b, a) E
  swap
  · exact ⟨fun _ => univ, fun z _ => univ_mem, 1, one_pos,
      fun f _ _ b' _ E _ hE => absurd ⟨E, hE⟩ hex⟩
  obtain ⟨E₀, hE₀⟩ := hex
  have hn₀ := hE₀.size_eq hp
  have := E₀.t2Space_surface
  have := E₀.secondCountableTopology_surface
  have : LocallyCompactSpace E₀.Surface := ChartedSpace.locallyCompactSpace ℂ E₀.Surface
  have : SigmaCompactSpace E₀.Surface := inferInstance
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E₀ D hE₀.range_inclusion.symm
  set ι := readMap C e
  obtain ⟨G', hG'⟩ := exists_bandLift ι contMDiffOn_readMap.1 contMDiffOn_readMap.2 hG
    (by rw [readMap_target]; exact hK)
  have hlow : circleSet E₀.lower = ⋃ i, range fun v => G' i (v, 0) := by
    rw [eq_readMap_symm he hE₀.lower,
      show ((b, a) : CirclePair (cappedDiagram C hs)).1 = b from rfl, hb]
    simpa using (graph_readMap hG' (f := fun _ _ => 0) (by simp)).symm
  have : Nonempty E₀.Surface := ⟨E₀.lower ⟨0, hn₀ ▸ hs⟩ 1⟩
  have : Finite E₀.Generator :=
    (FloerAnalysis.finite_generators E₀.isCurveFamily_lower E₀.isCurveFamily_upper
      E₀.transverse).to_subtype
  choose P hP using fun y : E₀.Generator =>
    SymmetricProductSpace.mk_surjective (y : E₀.SymProduct)
  choose W hW hkey using fun y : E₀.Generator =>
    exists_nhds_isGeneratorSpinc_lower E₀ hfield (P y)
  -- each crossing on its core
  have hon : ∀ y k, ∃ i u, G' i (u, 0) = P y k := fun y k => by
    obtain ⟨σ, -, hσ, -, -⟩ := E₀.exists_perm_mem_circles (hP y)
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hlow.subset (mem_iUnion.2 ⟨σ k, hσ k⟩))
    exact ⟨i, u, hu⟩
  choose I u hu using hon
  have hball : ∀ y k, ∃ ε > (0 : ℝ), ∀ p : ℝ × ℝ, |p.1 - u y k| < ε → |p.2| < ε →
      G' (I y k) p ∈ W y k := fun y k => by
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1
      ((hG'.1.isBand (I y k)).contMDiff.continuous.tendsto (u y k, 0) ((hu y k).symm ▸ hW y k))
    exact ⟨ε, hε, fun p h₁ h₂ => hεW (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨h₁, h₂⟩)⟩
  choose ε hε hεW using hball
  have htwo : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_const (y := (2 : ℝ))).mul continuous_id).tendsto (0 : ℝ)
  obtain ⟨τ, hτε, hτ⟩ := (((eventually_all.2 fun y => eventually_all.2 fun k =>
    htwo.eventually_lt_const (hε y k)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  refine ⟨fun z => {w | ∀ y k, P y k = ι.symm z →
      w ∈ G (I y k) '' (Ioo (u y k - ε y k) (u y k + ε y k) ×ˢ Ioo (-1) 1)}, fun z hz => ?_,
    τ, hτ, fun f hf hfτ b' hb' E E' hE hE' r T hr hT s s' hcl hcl' => ?_⟩
  · show ∀ᶠ w in 𝓝 z, ∀ y k, P y k = ι.symm z →
      w ∈ G (I y k) '' (Ioo (u y k - ε y k) (u y k + ε y k) ×ˢ Ioo (-1) 1)
    refine eventually_all.2 fun y => eventually_all.2 fun k => ?_
    by_cases hk : P y k = ι.symm z
    swap
    · exact Eventually.of_forall fun w h => absurd h hk
    have hzt : z ∈ ι.target := readMap_target (e := e) ▸ hp.subset_target.2 hz.1
    have hz' : G (I y k) (u y k, 0) = z := by
      have h := (hG'.2 (I y k) (u y k) 0 (by simp)).2
      rw [zero_div] at h
      rw [← h, hu, hk, ι.right_inv hzt]
    filter_upwards [(hG.isBandSystem.isOpen_image (I y k) _ (isOpen_Ioo.prod isOpen_Ioo)
      fun x hx => ⟨mem_univ _, hx.2⟩).mem_nhds
      ⟨(u y k, 0), ⟨⟨sub_lt_self _ (hε y k), lt_add_of_pos_right _ (hε y k)⟩, by norm_num⟩,
        hz'⟩] with w hw
      using fun _ => hw
  obtain ⟨L, hL, Φ, hΦ, hΦt⟩ := exists_graphPush hG'.1
    (f := fun _ _ => 0) (fun _ => ⟨contDiff_const, fun _ => rfl, fun _ => by simp,
      fun _ => by simp⟩) hf
  have hle : ∀ i v, |2 * f i v| ≤ 1 := fun i v => ((hf i).2.2.1 v).le
  obtain ⟨x, p₀, hp₀, hP₀, hsx⟩ := hfield (hE.sameCurves hE₀) hcl
  have hPx : range (E₀.inclusion ∘ P x) = range (D.inclusion ∘ C.map.symm ∘ r) := by
    rw [← hP₀, range_comp, range_comp, range_eq_of_mk_eq ((hP x).trans hp₀.symm)]
  obtain ⟨x', q', hq', hQ', hsx'⟩ := hcl'
  obtain ⟨e', -, he'⟩ :=
    BalancedDiagram.exists_diffeomorph_of_range_eq E' D hE'.range_inclusion.symm
  obtain ⟨-, idx, -⟩ := exists_index_readMap (e := e') hp.subset_target.2 hp.upper.isSmoothEmbedding
    hp.upper.disjoint E'.upper_isSmoothEmbedding E'.upper_pairwise_disjoint
    (eq_readMap_symm he' hE'.upper)
  have hn' : E'.size = D.size := Fin.equiv_iff_eq.1 ⟨idx⟩
  obtain ⟨p', hp', hjp⟩ := exists_matched_tuple hn' (hn'.trans hn₀.symm) (hP x) hPx hq' hQ'
  refine (E'.existsUnique_isGeneratorSpinc x').unique ?_ hsx'
  refine hkey x x (hP x) hL Φ E' (hE'.range_inclusion.trans hE₀.range_inclusion.symm)
    (hE'.upper.trans hE₀.upper.symm) ?_ (hn'.trans hn₀.symm) x' p' hp' (fun k => ?_) s hsx
  · rw [hE'.lower, show ((b', a) : CirclePair (cappedDiagram C hs)).1 = b' from rfl, hb',
      ← image_readMap_symm he, ← graph_readMap hG' hle, hlow]
    simp only [image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun v => congrArg E₀.inclusion (hΦ i v).symm)
  obtain ⟨j, hj, hj'⟩ := hjp k
  set k₀ := Fin.cast (hn'.trans hn₀.symm) k
  set i := I x k₀
  obtain ⟨p, ⟨hp₁, hp₂⟩, hpw⟩ :=
    hT j x k₀ (E₀.isEmbedding.injective (hj.trans (inclusion_readMap_symm he _).symm))
  -- the moved crossing lies on the graph over this part of the band
  have hwb : p.2 = f i p.1 := by
    obtain ⟨σ, -, hσ, -, -⟩ := E'.exists_perm_mem_circles hp'
    have hwlow := hE'.lower.subset (mem_image_of_mem E'.inclusion
      (mem_iUnion.2 ⟨σ k, hσ k⟩ : p' k ∈ circleSet E'.lower))
    obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := hwlow
    obtain ⟨l, v, hv⟩ := mem_iUnion.1 (hb'.subset hw)
    have hlt : |f l v| < 1 := by
      have := (hf l).2.2.1 v
      rw [abs_mul, abs_two] at this
      linarith [abs_nonneg (f l v)]
    have hwt : ∀ {l : Fin D.size} {q : ℝ × ℝ}, |q.2| < 1 → G l q ∈ C.map.target :=
      fun hq => not_not.1 fun h => hG.notMem _ _ hq (hK h)
    have hwT : G l (v, f l v) = G i p := by
      rw [hpw]
      refine C.map.symm.injOn (hwt hlt) (hpw ▸ hwt (abs_lt.2 hp₂))
        (D.isEmbedding.injective ?_)
      exact (congrArg (fun z => D.inclusion (C.map.symm z)) hv).trans (hwe.trans hj')
    obtain rfl := hG.eq_of_apply_eq l i (v, _) p hlt (abs_lt.2 hp₂) hwT
    obtain ⟨h2, m, hm⟩ := (hG.isBand i).injective (v, _) p hlt (abs_lt.2 hp₂) hwT
    simp only at h2 hm
    have hper := (hf i).2.1.sub_int_mul_eq (x := v) m
    simp only at hper
    rw [← h2, show p.1 = v - m * (2 * Real.pi) by linarith]
    linarith
  refine ⟨G' i (p.1, 0), ?_, fun σ _ => ?_⟩
  · rw [hj', hΦ, ← hwb]
    obtain ⟨hsrc, himg⟩ := hG'.2 i p.1 _ (hle i p.1)
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at himg
    rw [← hwb] at himg hsrc
    show D.inclusion (C.map.symm (T (r j))) = _
    rw [← hpw, ← himg, ← inclusion_readMap_symm he, ι.left_inv hsrc]
  · obtain ⟨θ, hθ, hΦθ⟩ := hΦt σ
    rw [hΦθ i p.1]
    refine hεW x k₀ _ (abs_lt.2 ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩) ?_
    simp only [zero_add, sub_zero, ← hwb, abs_mul, abs_two, abs_of_nonneg hθ.1]
    calc θ * (2 * |p.2|) ≤ 2 * |p.2| := mul_le_of_le_one_left (by positivity) hθ.2
      _ < 2 * τ := by linarith [hwb ▸ hfτ i p.1]
      _ < ε x k₀ := hτε x k₀

end FarFloer.Sutured.Nodes

end
