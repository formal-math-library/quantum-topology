/-
Metrics and fields that fit on the two sides of an excision along tori.
-/
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Conical
import Canon.Lemmas.FurtherProofs.Excision.CollarFunctions
import Canon.Lemmas.FurtherProofs.Excision.FoldedShape
import Canon.Lemmas.FurtherProofs.Excision.Proofs.StraightField

/-!
# Metrics and fields that fit exist

On a twisted link with two collared tori an embedding in Euclidean space, changed near the tori to
that of the flat torus times the line, gives a metric on the bifold that is flat near the tori and
the same in both collars.  With a field that is tangent to the link and straight on the tori it
passes to the other side of an excision along the tori.

## Main results

* `FarTopology.Excision.IsCollarPair.exists_flatShape`: the metric and the field on one side.
* `FarTopology.Excision.TorusExcision.exists_isMatched`: **metrics and fields that fit exist.**
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas
open GaugeAnalysis.ExcisionDataExample (exists_torusCoord)

noncomputable section

namespace FarTopology.Excision

variable {X : TwistedLink}

/-- A smooth weight that is positive on the link and vanishes on a closed set off the link and near
the other zeros of the two functions. -/
theorem exists_weight {f g : X.Y → ℝ}
    (hcov : ∀ p, ∃ i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link,
      ∃ x ∈ boxDomain i, boxChart i x = p) {T : Set X.Y} (hT : IsClosed T)
    (hlink : ∀ p ∈ X.link, p ∈ Tᶜ) : ∃ w : X.Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w ∧ (∀ y, 0 ≤ w y) ∧
      (∀ y ∈ X.link, 0 < w y) ∧
      (∀ y ∉ X.link, f y = 0 → g y = 0 → ∀ᶠ z in 𝓝 y, w z = 0) ∧ ∀ y ∈ T, w y = 0 := by
  let O : Set X.Y := (⋃ b : LinkBox X.orientation X.link f g, b.φ.source) ∩ Tᶜ
  have hO : IsOpen O := (isOpen_iUnion fun b => b.φ.open_source).inter hT.isOpen_compl
  have hlO : X.link ⊆ O := fun p hp => by
    obtain ⟨i, x, hx, rfl⟩ := hcov p
    cases i with
    | inl b => exact ⟨mem_iUnion.2 ⟨b, b.φ.map_target (boxMap_mem (.inl b) hx)⟩, hlink _ hp⟩
    | inr b => exact absurd hp (b.notMem x hx)
  obtain ⟨w, hw0, hw1, hw01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl X.isClosed_link (disjoint_compl_left_iff.2 hlO)
  have hev : ∀ y ∉ O, ∀ᶠ z in 𝓝 y, w z = 0 := fun y hy => hw0.filter_mono (nhds_le_nhdsSet hy)
  refine ⟨w, w.contMDiff, fun y => (hw01 y).1, fun y hy => ?_, fun y hy hf hg => hev y ?_,
    fun y hy => (hev y fun h => h.2 hy).self_of_nhds⟩
  · rw [hw1.self_of_nhdsSet y hy]
    exact one_pos
  · rintro ⟨h, -⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2⟩ := b.coord y hb
    exact hy ((b.mem_iff y hb).2 ⟨h1.trans hf, h2.trans hg⟩)

/-- **A metric and a field on one side**, flat near the tori and the same in both collars. -/
theorem IsCollarPair.exists_flatShape {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X F c) : ∃ (f g : X.Y → ℝ) (n : ℕ)
    (S : FlatShape X c f g (Fin 5 ⊕ Fin n)), IsShared c f ∧ IsShared c g ∧ IsShared c S.weight ∧
      ∀ a, IsShared c (S.toFun a) := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hcov₀⟩ := exists_boxCover X.orientation X.isSmoothLink
  -- a function that is one near the tori and zero off the collars up to the height two
  have h2 : ∀ p : TorusLine, (2 : ℝ) ≤ |p.2| → plateau 4 p = 0 := fun p hp =>
    plateau_eq_zero (by rw [← sq_abs]; nlinarith)
  set χ := spread c (plateau 4) with hχ
  have hχs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ := hc.contMDiff_spread (contDiff_plateau 4) h2
  have hχ0 : ∀ y ∉ ⋃ k, c k '' (univ ×ˢ Icc (-2) 2), χ y = 0 := fun y hy =>
    hc.spread_eq_zero h2 hy
  have hχ1 : ∀ k p, |p.2| < 3 / 2 → χ (c k p) = 1 := fun k p hp =>
    (hc.spread_apply k p).trans (plateau_eq_one (by rw [← sq_abs]; nlinarith [abs_nonneg p.2]))
  have hshared : ∀ G : X.Y → ℝ, IsShared c fun y => (1 - χ y) * G y := fun G p hp => by
    simp only [hχ1 _ p hp, sub_self, zero_mul]
  have hthick := hc.isClosed_thick 2
  set T : Set X.Y := ⋃ k, c k '' (univ ×ˢ Icc (-2) 2) with hT
  have hlink : ∀ p ∈ X.link, p ∈ Tᶜ := fun p hp h => by
    obtain ⟨k, q, -, rfl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hc.1 k).2.2.2.1 ⟨q, rfl⟩ hp
  -- the functions of the link, cut off
  have hcut : ∀ {G : X.Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ G →
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => (1 - χ y) * G y := fun hG =>
    (contMDiff_const.sub hχs).mul hG
  have hoff : ∀ G : X.Y → ℝ, EqOn (fun y => (1 - χ y) * G y) G Tᶜ := fun G y hy => by
    simp [hχ0 y hy]
  have hcov : ∀ p, ∃ i : LinkBox X.orientation X.link (fun y => (1 - χ y) * f₀ y)
      (fun y => (1 - χ y) * g₀ y) ⊕ FreeBox X.orientation X.link,
        ∃ x ∈ boxDomain i, boxChart i x = p := fun p => by
    by_cases hp : p ∈ X.link
    · obtain ⟨i, -, h⟩ := exists_linkBox_subset hcov₀ hp hthick.isOpen_compl (hlink p hp)
        (hoff f₀) (hoff g₀)
      exact ⟨i, h⟩
    · obtain ⟨i, -, h⟩ := exists_freeBox_subset X.isClosed_link hp isOpen_univ (mem_univ p)
      exact ⟨i, h⟩
  obtain ⟨V, hV, hV0, hVlink, hVc⟩ := hc.exists_field (hcut hf₀) (hcut hg₀) hcov
  obtain ⟨w, hw, hw0, hwK, hwz, hwT⟩ := exists_weight hcov hthick hlink
  have hwc : ∀ k p, |p.2| < 3 / 2 → w (c k p) = 0 := fun k p hp =>
    hwT _ (mem_iUnion.2 ⟨k, p, ⟨trivial, abs_le.1 (by linarith)⟩, rfl⟩)
  obtain ⟨n, e, he, -, hei⟩ := exists_embedding_euclidean_of_compact (M := X.Y) (I := 𝓡 3)
  let G : Fin 5 → TorusLine → ℝ := fun a p => plateau 9 p * flatCoord a p
  let H : Fin 5 ⊕ Fin n → X.Y → ℝ := Sum.elim (fun a => spread c (G a))
    fun a y => (1 - χ y) * e y a
  have hflat : ∀ k q, |q 2| ≤ 2 → ∀ a : Fin 5,
      H (.inl a) ∘ c k ∘ torusCoord =ᶠ[𝓝 q] flatCoord a ∘ torusCoord := fun k q hq a => by
    have hcont : ContinuousAt (fun z : Coord 3 => |z 2|) q := by fun_prop
    filter_upwards [hcont.eventually (gt_mem_nhds (by linarith : |q 2| < 5 / 2))] with z hz
    have h1 : plateau 9 (torusCoord z) = 1 := plateau_eq_one (by
      show z 2 ^ 2 ≤ 9 - 1
      rw [← sq_abs]
      nlinarith [abs_nonneg (z 2)])
    refine (hc.spread_apply (G := G a) k (torusCoord z)).trans ?_
    simp only [G, h1, one_mul]
    rfl
  have hsmooth : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (H a) := by
    rintro (a | a)
    · refine hc.contMDiff_spread (G := G a) (R := 3)
        ((contDiff_plateau 9).mul (contDiff_flatCoord a)) fun p hp => ?_
      simp only [G, plateau_eq_zero (r := 9) (p := p) (by rw [← sq_abs]; nlinarith), zero_mul]
    · exact hcut ((contDiff_piLp_apply 2).contMDiff.comp he)
  refine ⟨_, _, n,
    { smooth_left := hcut hf₀
      smooth_right := hcut hg₀
      toFun := H
      smooth := hsmooth
      immersed := ?_
      weight := w
      smooth_weight := hw
      weight_nonneg := hw0
      weight_pos := hwK
      weight_eq_zero := hwz
      covered := hcov
      field := V
      smooth_field := hV
      field_ne_zero := hV0
      tangent := hVlink
      weight_collar := fun k q hq => hwc k _ (hq.trans_lt (by norm_num))
      length_collar := ?_
      field_collar := hVc }, hshared f₀, hshared g₀,
    fun p hp => (hwc _ p hp).trans (hwc _ p hp).symm, ?_⟩
  · intro y v hv
    by_cases hy : y ∈ T
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨q, hq, rfl⟩ := exists_torusCoord p
      have hq2 : |q 2| ≤ 2 := abs_le.2 (hq ▸ hp.2)
      have hl := hc.isLocalDiffeomorphAt_coord k q
      obtain ⟨u, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
      have hu : ∀ a, fderiv ℝ (flatCoord a ∘ torusCoord) q u = 0 := fun a => by
        have h1 := mfderiv_comp (g := H (.inl a)) (f := c k ∘ torusCoord) q
          ((hsmooth (.inl a)).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
        rw [(hflat k q hq2 a).mfderiv_eq, mfderiv_eq_fderiv] at h1
        exact (DFunLike.congr_fun h1 u).trans (hv (.inl a))
      have h3 := sum_fderiv_flatCoord q u
      simp only [hu] at h3
      have hu0 : (show Coord 3 from u) = 0 := norm_eq_zero.1 (by simpa using h3.symm)
      exact (congrArg _ hu0).trans (map_zero _)
    · refine hei y (Eq.trans ?_ (map_zero _).symm)
      have hd : ∀ a, (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 3) (𝓡 n) e y v) a = 0 :=
          fun a => by
        have h1 : H (.inr a) =ᶠ[𝓝 y] ⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ e := by
          filter_upwards [hthick.isOpen_compl.mem_nhds hy] with z hz using hoff (fun y => e y a) hz
        have h2 := mfderiv_comp (g := ⇑(EuclideanSpace.proj (𝕜 := ℝ) a)) (f := e) y
          (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt.mdifferentiableAt
          (he.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
        exact (DFunLike.congr_fun h2 v).symm.trans
          ((DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ))) v).symm.trans (hv (.inr a)))
      exact PiLp.ext hd
  · intro k q hq u
    have hzero : ∀ a : Fin n, H (.inr a) ∘ c k ∘ torusCoord =ᶠ[𝓝 q] fun _ => 0 := fun a => by
      have hcont : ContinuousAt (fun z : Coord 3 => |z 2|) q := by fun_prop
      filter_upwards [hcont.eventually (gt_mem_nhds (by linarith : |q 2| < 3 / 2))] with z hz
      simp [H, hχ1 k (torusCoord z) hz]
    rw [Fintype.sum_sum_type, ← sum_fderiv_flatCoord q u,
      Finset.sum_congr rfl fun a _ => by rw [(hflat k q (by linarith) a).fderiv_eq],
      Finset.sum_eq_zero (s := Finset.univ) (f := fun a : Fin n => _) fun a _ => by
        rw [(hzero a).fderiv_eq]; simp, add_zero]
  · rintro (a | a)
    · exact fun p _ => (hc.spread_apply (G := G a) 0 p).trans (hc.spread_apply 1 p).symm
    · exact hshared fun y => e y a

/-- **Metrics and fields that fit exist** for every excision, on bifolds in normal coordinates. -/
theorem TorusExcision.exists_isMatched {X' : TwistedLink} (D : TorusExcision X X') :
    ∃ (p : PositiveAtlas X.orientation X.link) (p' : PositiveAtlas X'.orientation X'.link)
      (g : BifoldMetric p.atlas) (g' : BifoldMetric p'.atlas) (ξ : OrbifoldField g)
      (ξ' : OrbifoldField g'),
        (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i)) ∧
        (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p'.atlas.domain i)) ∧
        (∀ y ∈ X.link, p.atlas.IsConicalAt y) ∧ (∀ y ∈ X'.link, p'.atlas.IsConicalAt y) ∧
        D.IsMatched ξ ξ' := by
  obtain ⟨f, g, n, S, hf, hg, hw, hF⟩ := D.isCollarPair.exists_flatShape
  let S' := S.push hf hg hw hF
  exact ⟨⟨linkAtlas S.covered, isPositive_linkAtlas _,
      isOriented_of_isPositiveAtlas (isPositive_linkAtlas _)⟩,
    ⟨linkAtlas S'.covered, isPositive_linkAtlas _,
      isOriented_of_isPositiveAtlas (isPositive_linkAtlas _)⟩, S.metric S.covered,
    S'.metric S'.covered, S.unitField, S'.unitField, fun i => convex_boxDomain i,
    fun i => convex_boxDomain i, fun _ => isConicalAt_linkAtlas _, fun _ => isConicalAt_linkAtlas _,
    S.isMatched hf hg hw hF⟩

end FarTopology.Excision
