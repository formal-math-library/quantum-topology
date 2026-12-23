/-
Collars over the open interval and over the line of the boundary of an open set of space.
-/
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Lemmas.Links2.Collar.BoundaryCollar
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.TQFT.BHMV.Collar

/-!
# Collars of the boundary of an open set of space

The proofs about universal constructions of field theories use collars `c : F × (0, 1) → U` of the
missing boundary of an open set `U` of space.  With the heights `(0, 1)` read on the line they are
the official collars of the boundary.  The surface `F` is compact for both.

## Main results

* `Published2.Links.Collar.isBoundaryCollar_iff`
-/

open Set Function Topology
open scoped Manifold ContDiff
open Skein.OtherBridge

namespace Published2.Links.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- A surface with a collar in the sense of the proofs is compact. -/
theorem compactSpace {oP : Canon.ManifoldOrientation (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {oU : Canon.ManifoldOrientation (𝓡 3) U} {c : F × Canon.openUnitInterval → U}
    (hc : Canon.IsBoundaryCollar oP oU c) : CompactSpace F := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let t₀ : Canon.openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset (hc.isCompact_compl t₀)
  obtain ⟨t₁, ht₁⟩ := hc.exists_disjoint L hL
  have hfr : frontier L ⊆ range c := fun x hx => by
    by_contra hn
    exact hx.2 (hKL fun ⟨p, _, e⟩ => hn ⟨p, e⟩)
  have hP : IsCompact (c ⁻¹' frontier L) := hc.isOpenEmbedding.isInducing.isCompact_preimage'
    (hL.of_isClosed_subset isClosed_frontier hL.isClosed.frontier_subset) hfr
  refine ⟨?_⟩
  convert hP.image continuous_fst
  refine (eq_univ_of_forall fun f => ?_).symm
  by_contra hn
  -- the line of the collar over `f` leaves the compact set through its frontier
  have : PreconnectedSpace Canon.openUnitInterval := Subtype.preconnectedSpace isPreconnected_Ioo
  have hS : IsPreconnected (range fun s : Canon.openUnitInterval => c (f, s)) :=
    isPreconnected_range (hc.contMDiff.continuous.comp (Continuous.prodMk_right f))
  rcases hS.subset_or_subset isOpen_interior hL.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (by
      rintro _ ⟨s, rfl⟩
      by_contra hs
      rw [mem_union, not_or, notMem_compl_iff] at hs
      exact hn ⟨(f, s), ⟨subset_closure hs.2, hs.1⟩, rfl⟩) with h | h
  · obtain ⟨s, hs⟩ := exists_between t₁.2.2
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨t₁.2.1.trans hs.1, hs.2⟩
    exact disjoint_left.1 ht₁ (interior_subset (h ⟨⟨s, hs'⟩, rfl⟩))
      ⟨(f, ⟨s, hs'⟩), ⟨mem_univ _, hs.1⟩, rfl⟩
  · refine h ⟨t₀, rfl⟩ (interior_subset (hKL ?_))
    rintro ⟨p, hp, e⟩
    rw [hc.injective e] at hp
    exact lt_irrefl t₀ hp.2

/-- **Collars over the interval and over the line.**  For an oriented surface `F` without boundary,
the collars `F × (0, 1) → U` of the proofs are the official collars `F × ℝ → U`, with the heights
changed by `s ↦ log (s / (1 - s))`. -/
theorem isBoundaryCollar_iff [I.Boundaryless] {oF : Manifold.Orientation I F}
    {oU : Manifold.Orientation (𝓡 3) U} {c : F × Canon.openUnitInterval → U} :
    Canon.IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther) oU.toOther c ↔
      Published2.Collar.IsBoundaryCollar oF oU (c ∘ toThickening) := by
  have himage : ∀ t, (c ∘ toThickening) '' {p | t < p.2} = c '' (univ ×ˢ Ioi (unitHeight t)) := by
    intro t
    rw [image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_univ _, Real.sigmoid_lt_iff.2 hq⟩
    · refine fun hp => ⟨fromThickening p, ?_, toThickening_fromThickening p⟩
      have h : unitHeight t < p.2 := hp.2
      rw [← unitHeight_lineHeight p.2] at h
      exact Real.sigmoid_lt_iff.1 h
  constructor
  · intro hc
    have := compactSpace hc
    have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    have hsm : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (c ∘ toThickening) :=
      hc.contMDiff.comp contMDiff_toThickening
    have hor : Canon.IsOrientationPreserving (Skein.thickenedOrientation oF).toOther oU.toOther
        (c ∘ toThickening) := fun p =>
      Canon.PreservesOrientationAt.comp (hc.isOrientationPreserving _)
        (isOrientationPreserving_toThickening oF p)
        (hc.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_toThickening.mdifferentiableAt (by simp))
    refine Published2.Collar.isBoundaryCollar_iff.2
      ⟨⟨Canon.isLocalDiffeomorph_of_bijective_mfderiv hsm fun p => (hor p).bijective,
        hc.injective.comp toThickening_injective,
        (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hor⟩,
      fun t => himage t ▸ hc.isCompact_compl _, fun K hK => ?_⟩
    obtain ⟨t, ht⟩ := hc.exists_disjoint K hK
    exact ⟨lineHeight t, by rwa [himage, unitHeight_lineHeight]⟩
  · intro he
    have hce : c = (c ∘ toThickening) ∘ fromThickening := funext fun p =>
      congrArg c (toThickening_fromThickening p).symm
    have hsm : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ c :=
      hce ▸ he.1.1.contMDiff.comp contMDiff_fromThickening
    have hor : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation oF.toOther)
        oU.toOther c := by
      rw [hce]
      exact fun p => Canon.PreservesOrientationAt.comp
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 he.1.2.2.1 _)
        (isOrientationPreserving_fromThickening oF p)
        (he.1.1.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_fromThickening.mdifferentiableAt (by simp))
    refine ⟨hsm, fun p => (hor p).bijective, ?_, hor, fun t => ?_, fun K hK => ?_⟩
    · let φ : F × Canon.openUnitInterval ≃ₜ F × ℝ :=
        { toFun := fromThickening
          invFun := toThickening
          left_inv := toThickening_fromThickening
          right_inv := fromThickening_toThickening
          continuous_toFun := (contMDiff_fromThickening (I := I)).continuous
          continuous_invFun := (contMDiff_toThickening (I := I)).continuous }
      rw [hce]
      exact he.1.isOpenEmbedding.comp φ.isOpenEmbedding
    · have := he.isCompact_compl (lineHeight t)
      rwa [himage, unitHeight_lineHeight] at this
    · obtain ⟨t, ht⟩ := he.exists_disjoint hK
      exact ⟨unitHeight t, by rwa [himage] at ht⟩

end Published2.Links.Collar
