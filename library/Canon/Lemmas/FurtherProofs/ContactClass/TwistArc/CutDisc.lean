/-
Surfaces cut along strips into a disc.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.SuperlevelSurface
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutHeight
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TypeCompact

/-!
# Surfaces cut along strips into a disc

The positive part of a closed surface with a height, less the middle lines of `d` strips across it,
has Euler characteristic larger by `d`.  A superlevel set whose interior is connected and of Euler
characteristic one is a closed disc, by the classification of surfaces.

## Main results

* `FurtherProofs.ContactClass.exists_superlevel_homeomorph_closedBall`: the disc.
* `FurtherProofs.ContactClass.IsPlaneStrips.eulerCharacteristic_compl`: the count.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- **A superlevel disc.**  A regular superlevel set whose interior is mapped one to one onto a
connected set of Euler characteristic one, by a map that is continuous on all of it and takes the
boundary elsewhere, is a closed disc. -/
theorem exists_superlevel_homeomorph_closedBall (o : Manifold.Orientation (𝓡 2) Y) {H : Y → ℝ}
    (hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y)) {V : Set Y}
    (hV : IsPreconnected V) (hχ : eulerCharacteristic V = 1) {θ : Y → Y}
    (hθ : ContinuousOn θ {y | 0 ≤ H y})
    (hθi : InjOn θ {y | 0 < H y}) (hθV : θ '' {y | 0 < H y} = V)
    (hθb : ∀ y, H y = 0 → θ y ∉ V) :
    ∃ D : closedBall (0 : ℂ) 1 ≃ₜ {y | 0 ≤ H y}, ∀ x, H (D x) = 0 ↔ ‖(x : ℂ)‖ = 1 := by
  obtain ⟨_, _, -, -, hb, ⟨oR⟩, -⟩ := exists_superlevelSurface o hH hreg
  have : CompactSpace {y | 0 ≤ H y} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hH.continuous).isCompact
  let r : {y | 0 ≤ H y} → Y := fun x => θ x
  have hr : Continuous r := continuousOn_iff_continuous_domRestrict.1 hθ
  have hint : ∀ x : {y | 0 ≤ H y}, x ∈ (𝓡∂ 2).interior {y | 0 ≤ H y} ↔ 0 < H x := fun x => by
    rw [← ModelWithCorners.compl_boundary, hb]
    exact ⟨fun h => lt_of_le_of_ne x.2 (Ne.symm h), fun h => h.ne'⟩
  have hpre : (𝓡∂ 2).interior {y | 0 ≤ H y} = r ⁻¹' V := by
    ext x
    rw [hint]
    exact ⟨fun h => hθV.le ⟨x, h, rfl⟩, fun h => lt_of_le_of_ne x.2 fun h0 => hθb x h0.symm h⟩
  have hbij : Bijective (V.restrictPreimage r) := by
    refine ⟨fun x y hxy => ?_, fun ⟨v, hv⟩ => ?_⟩
    · refine Subtype.ext (Subtype.ext (hθi ?_ ?_ (congrArg Subtype.val hxy)))
      exacts [(hint _).1 (hpre.ge x.2), (hint _).1 (hpre.ge y.2)]
    · obtain ⟨y, hy, rfl⟩ := hθV.ge hv
      exact ⟨⟨⟨y, (show 0 < H y from hy).le⟩, hv⟩, rfl⟩
  let E : (𝓡∂ 2).interior {y | 0 ≤ H y} ≃ₜ V := (Homeomorph.setCongr hpre).trans
    ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hr.restrictPreimage
      (hr.isClosedMap.restrictPreimage V))
  have hne : V.Nonempty := nonempty_iff_ne_empty.2 fun h => by
    have := isEmpty_coe_sort.2 h
    rw [eulerCharacteristic_of_isEmpty] at hχ
    exact zero_ne_one hχ
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 ⟨hne, hV⟩
  have : ConnectedSpace ((𝓡∂ 2).interior {y | 0 ≤ H y}) :=
    E.symm.surjective.connectedSpace E.symm.continuous
  have : ConnectedSpace {y | 0 ≤ H y} := Manifold.connectedSpace_of_connectedSpace_interior (𝓡∂ 2) _
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation oR
  set b := Nat.card (ConnectedComponents ((𝓡∂ 2).boundary {y | 0 ≤ H y}))
  have hχ' := (hg.interior (𝓡∂ 2) finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured
  rw [eulerCharacteristic_congr E, hχ] at hχ'
  obtain ⟨rfl, hb1⟩ : g = 0 ∧ b = 1 := by
    push_cast at hχ'
    omega
  rw [hb1] at hg
  obtain ⟨D⟩ := hg.nonempty_homeomorph_closedBall
  refine ⟨Complex.closedBallHomeomorphEuclidean.trans D.symm, fun x => ?_⟩
  rw [← Surface.not_isPlanarAt_closedBall_iff, ← Surface.isPlanarAt_homeomorph_iff
    (Complex.closedBallHomeomorphEuclidean.trans D.symm)]
  set z := (Complex.closedBallHomeomorphEuclidean.trans D.symm) x
  have hz := hint z
  rw [Surface.interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, mem_ofPred_eq] at hz
  rw [hz, not_lt]
  exact ⟨le_of_eq, fun h => le_antisymm h z.2⟩

/-- **The Euler characteristic of a surface less strips.**  The positive part of a surface of genus
`g` with `n` boundary circles, less the middle lines of `d` strips, has Euler characteristic
`2 - 2 g - n + d`. -/
theorem IsPlaneStrips.eulerCharacteristic_compl (o : Manifold.Orientation (𝓡 2) Y) {h : Y → ℝ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) {d g n : ℕ}
    {e : Fin d → ℝ × ℝ → Y} (he : IsPlaneStrips h e)
    (hg : Surface.IsOfType {y | 0 ≤ h y} g n 0) :
    eulerCharacteristic ↥({y | 0 < h y} \ ⋃ i, e i '' (Icc 0 1 ×ˢ {0})) = 2 - 2 * g - n + d := by
  obtain ⟨_, _, -, -, hb, -, -⟩ := exists_superlevelSurface o hh hreg
  have : CompactSpace {y | 0 ≤ h y} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hh.continuous).isCompact
  have hint : ∀ x : {y | 0 ≤ h y}, x ∈ (𝓡∂ 2).interior {y | 0 ≤ h y} ↔ 0 < h x := fun x => by
    rw [← ModelWithCorners.compl_boundary, hb]
    exact ⟨fun h => lt_of_le_of_ne x.2 (Ne.symm h), fun h => h.ne'⟩
  let j : (𝓡∂ 2).interior {y | 0 ≤ h y} → Y := fun x => (x : {y | 0 ≤ h y})
  have hje : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hjr : range j = {y | 0 < h y} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (hint _).1 x.2,
      fun hy => ⟨⟨⟨y, (show 0 < h y from hy).le⟩, (hint _).2 hy⟩, rfl⟩⟩
  have hj : IsOpenEmbedding j := ⟨hje, hjr ▸ isOpen_lt continuous_const hh.continuous⟩
  -- the bands
  let γ := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2)
  have hγ : IsOpenEmbedding γ := γ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hγr : range γ = Ioo 0 1 := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (1 / 2 : ℝ) (1 / 2),
      γ.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ (by norm_num),
      Real.ball_eq_Ioo]
    norm_num
  have hγI : ∀ x, γ x ∈ Ioo (0 : ℝ) 1 := fun x => hγr.le (mem_range_self x)
  have hmem : ∀ k (z : ℂ), ∃ x, j x = e k (γ z.re, z.im) := fun k z =>
    hjr.ge (he.pos k z.im _ (hγI _))
  choose b hb using hmem
  have hbo : ∀ k, IsOpenEmbedding (b k) := fun k => by
    rw [← IsOpenEmbedding.of_comp_iff _ hj, show j ∘ b k = e k ∘ Prod.map γ id ∘
      Complex.equivRealProdCLM from funext (hb k)]
    exact ((he.isLocalDiffeomorph k).isLocalHomeomorph.isOpenEmbedding_of_injective
      fun p q hpq => (he.eq_of_apply_eq hpq).2).comp
        ((hγ.prodMap .id).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding)
  have hbl : ∀ k, b k '' {z | z.im = 0} = j ⁻¹' (e k '' (Icc 0 1 ×ˢ {0})) := fun k => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(γ z.re, z.im), ⟨Ioo_subset_Icc_self (hγI z.re), hz⟩, (hb k z).symm⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, hx⟩
      obtain rfl : u = 0 := hu
      have hs' : s ∈ Ioo (0 : ℝ) 1 := (he.height_pos_iff k s 0).1 (hx ▸ hjr.le (mem_range_self x))
      obtain ⟨t, rfl⟩ := hγr.ge hs'
      exact ⟨(t : ℂ), Complex.ofReal_im t, hje.injective ((hb k t).trans hx)⟩
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) {y | 0 ≤ h y}
  obtain ⟨E, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := {y | 0 ≤ h y})
  obtain ⟨-, hc⟩ := Surface.eulerCharacteristic_compl_points_union_arcs
    (fun i : Empty => nomatch i) (fun i => nomatch i) (fun i => nomatch i) b hbo
    (fun _ i => nomatch i) (fun k => by
      rw [range_eq_empty, union_empty, hbl k]
      exact (((isCompact_Icc.prod isCompact_singleton).image
        (he.isLocalDiffeomorph k).contMDiff.continuous).isClosed).preimage hje.continuous)
    (fun k l hkl => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨z', -, hz⟩
      have := congrArg j hz
      rw [hb, hb] at this
      exact hkl (he.eq_of_apply_eq this).1.symm)) (hN.of_homotopyEquiv E)
  set R : Set ((𝓡∂ 2).interior {y | 0 ≤ h y}) := (range fun i : Empty => (nomatch i : ℂ → _) 0) ∪
    ⋃ k, b k '' {z | z.im = 0} with hR
  have hRj : ∀ x, x ∈ R ↔ j x ∈ ⋃ i, e i '' (Icc 0 1 ×ˢ {0}) := fun x => by
    rw [hR, range_eq_empty, empty_union, mem_iUnion, mem_iUnion]
    exact exists_congr fun k => by rw [hbl k, mem_preimage]
  have hV : range (fun x : ↥Rᶜ => j x) = {y | 0 < h y} \ ⋃ i, e i '' (Icc 0 1 ×ˢ {0}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hjr.le (mem_range_self _), (hRj x).not.1 x.2⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, rfl⟩ := hjr.ge hy
      exact ⟨⟨x, (hRj x).not.2 hy'⟩, rfl⟩
  rw [← eulerCharacteristic_congr ((hje.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr hV)), hc,
    (hg.interior (𝓡∂ 2) finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured]
  simp

end FurtherProofs.ContactClass
