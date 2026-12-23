/-
The discs over the bigon with one pole in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CoordinateProducts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetCoordinates

/-!
# The discs over the bigon with one pole

The total space of the discs with poles is the product of the target, some planes and a pair of
planes.  Let the structures there be multiplication by `i` off a compact part of the manifold.  Then
the discs over the bigon with one pole are holomorphic for multiplication by `i` where their
coordinates are large, if they have bounds in the planes.

## Main results

* `SymplecticKhovanov.isComplexAt_stripForm`: discs where their structures are multiplication by
  `i`.
* `SymplecticKhovanov.exists_isPoleDisc`: the discs over the bigon with one pole.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- A disc is holomorphic for multiplication by `i` where its structure is multiplication by `i`. -/
theorem isComplexAt_stripForm {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p (v : Fin d → ℂ), A s p (A s p v) = -v)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) A u) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (h : A z.re (stripForm u (Complex.equivRealProdCLM z)) =
      complexStructurePath (d := d) X z.re (stripForm u (Complex.equivRealProdCLM z))) :
    IsComplexAt (d := d) (stripForm u) (Complex.equivRealProdCLM z) := by
  let D : ℝ × ℝ →L[ℝ] Fin d → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) (Complex.equivRealProdCLM z)
  exact (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => D (1, 0) + T (D (0, 1))) h).symm.trans
    (StripDisc.mfderiv_stripForm_equation hA hu (p := Complex.equivRealProdCLM z) hz)

variable {d N : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [Nonempty M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X}
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F']
  [NormedSpace ℂ F'] {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X} {f : X → ℂ} {Ψ : X → F'}
  {L V : Set (M × (Fin N → ℂ))} {C K : Set M} {ρ : ℝ}

/-- The structures are multiplication by `i` off a part of the manifold, if those on the fibres are
so and are not sheared there. -/
theorem eq_complexStructurePath_of_notMem (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    (hA : IsSheared (fun ζ => (isChartExtension_prodMap hj).extendPath (J ζ)) O A)
    (hO : ∀ p ∈ O, p.1.1 ∈ j '' C) (hJ : ∀ ζ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ C ×ˢ univ,
      J ζ s p = complexStructurePath (d := d + N) _ s p)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p.1.1 ∉ j '' C) :
    A s p = complexStructurePath (d := d + N + (1 + 1)) _ s p :=
  (hA.eq_product _ hs _ fun h => hp (hO _ h)).trans ((congrArg
    (fun T : (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ => shearedMap T 0)
      ((isChartExtension_prodMap hj).extendPath_eq (hJ _) hs
        fun ⟨q, hq, hqp⟩ => hp ⟨q.1, hq.1, congrArg Prod.fst hqp⟩)).trans
          (shearedMap_complexStructurePath _ _))

/-- **The discs over the bigon with one pole** are holomorphic for multiplication by `i` where their
coordinates are large, if the structures are multiplication by `i` over the manifold off the compact
set `C`, and the discs have bounds in the planes. -/
theorem exists_isPoleDisc (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    (hA : IsSheared (fun ζ => (isChartExtension_prodMap hj).extendPath (J ζ)) O A)
    (hC : IsCompact C) (hO : ∀ p ∈ O, p.1.1 ∈ j '' C)
    (hJ : ∀ ζ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ C ×ˢ univ,
      J ζ s p = complexStructurePath (d := d + N) _ s p)
    (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ)
    (hΦ : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) (hU : {x | x ∈ U → f x ≠ 0} = range j)
    (hK : IsCompact K) (hL : ∀ p ∈ L, p.1 ∈ K) (hV : ∀ p ∈ V, p.1 ∈ K) :
    ∃ R, ∀ {ε a r x y u},
      IsDiscBetween (restingSet (Prod.map j id '' L)) (movingSet (fun _ => id) (Prod.map j id '' V))
        A x y u → IsOverBigon 0 u →
          HasResidue {p | p.1.1 ∈ U} (fun p => f p.1.1) (stripForm u) a r →
            (∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → dist z a < ε →
              IsComplexAt (d := d + N + (1 + 1)) (stripForm u) (Complex.equivRealProdCLM z)) →
              IsPoleDisc A (Prod.map (Prod.map Φ id) (Prod.map planeEmbedding planeEmbedding))
                {p | p.1.1 ∈ U} (fun p => f p.1.1) R ε a r u := by
  -- the coordinates on compact parts
  obtain ⟨R₁, hR₁⟩ := ((hK.union hC).image
    hj.isOpenEmbedding.continuous).exists_bound_of_continuousOn
      (hΦ.outer.contMDiffOn.continuousOn.mono (hU.ge.trans' (image_subset_range j _)))
  obtain ⟨R₂, hR₂⟩ := (isCompact_range planeBigon.continuous).exists_bound_of_continuousOn
    contMDiff_planeEmbedding.continuous.continuousOn
  set R := max (max R₁ (max ρ 0)) (max ‖planeEmbedding rightCorner‖ R₂)
  refine ⟨R, fun {ε a r x y u} hu hub hr hε => ?_⟩
  have hsnd : ∀ z, (u z).2 = (rightCorner, planeBigon z) := fun z => by
    have hc : Continuous fun z => (u z).2 := continuous_snd.comp u.continuous
    refine StripPath.denseRange_stripPoint.induction_on z (isClosed_eq hc
      (continuous_const.prodMk planeBigon.continuous)) fun a => ?_
    have h1 := hub ((a.2 : ℝ), a.1) ⟨a.2.2, mem_univ _⟩
    rwa [add_zero, ← StripPath.stripArc_eq_stripForm, ← StripPath.stripArc_eq_stripForm] at h1
  have hbound (z) (hz : (u z).1.1 ∈ j '' (K ∪ C)) :
      ‖Prod.map (Prod.map Φ id) (Prod.map planeEmbedding planeEmbedding) (u z)‖ ≤ R := by
    have h1 : ‖Prod.map planeEmbedding planeEmbedding (u z).2‖ ≤ R := by
      rw [hsnd]
      exact (max_le_max le_rfl (hR₂ _ (mem_range_self z))).trans (le_max_right _ _)
    exact max_le (max_le ((hR₁ _ hz).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (((pi_norm_le_iff_of_nonneg (le_max_right ρ 0)).2 fun k => (hρ x y u hu z k).trans
        (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_left _ _)))) h1
  refine ⟨hu.isHolomorphicDisk, hr, fun z hz => ?_,
    fun z hz hzR => hzR.elim (fun h1 => ?_) (hε z hz)⟩
  · obtain ⟨m, hm, hmz⟩ : ∃ m ∈ K, j m = (u z).1.1 := by
      rcases le_total 0 (z : ℂ).re with h | h
      · obtain ⟨p, hp, hpz⟩ := (hu.isWhitneyDisk.2.2.1 z hz h).1
        exact ⟨p.1, hL p hp, congrArg Prod.fst hpz⟩
      · obtain ⟨p, ⟨q, hq, hqp⟩, hpz⟩ := (hu.isWhitneyDisk.2.2.2 z hz h).2.2
        exact ⟨q.1, hV q hq, congrArg Prod.fst (hqp.trans hpz)⟩
    exact ⟨hU.superset ⟨m, hmz⟩, hbound z ⟨m, .inl hm, hmz⟩⟩
  · obtain ⟨w, hw⟩ : ∃ w, u w = stripForm u (Complex.equivRealProdCLM z) :=
      ⟨StripPath.stripPoint (z.im, ⟨z.re, Ioo_subset_Icc_self hz⟩),
        StripPath.stripArc_eq_stripForm u z.im ⟨z.re, Ioo_subset_Icc_self hz⟩⟩
    have h2 : (u w).1.1 ∉ j '' C := fun h3 => by
      refine h1.not_ge ?_
      rw [planeForm, Function.comp_apply, Function.comp_apply, ← hw]
      exact hbound w (image_mono subset_union_right h3)
    refine isComplexAt_stripForm hA.isAlmostComplexPath.1 hu.isHolomorphicDisk hz ?_
    rw [← hw]
    exact eq_complexStructurePath_of_notMem hj hA hO hJ (Ioo_subset_Icc_self hz) h2

end SymplecticKhovanov
