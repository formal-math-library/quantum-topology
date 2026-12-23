/-
Complexes with dots of an open part of a manifold.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonPart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenSection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SameComplex

/-!
# Dots in an open part

An open part of a manifold that contains the holomorphic discs has the complex with dots of the
manifold.

## Main results

* `SeidelSmith.ContainsStrips.exists_sameComplex`: the complexes are isomorphic.
* `SeidelSmith.ContainsStrips.hasDots`, `SeidelSmith.ContainsStrips.hasDots_preimage`: the
  cohomology with dots is the same.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function MeasureTheory
open EmbeddedKahler (IsCutOutWithIndex)
open FarFloer.Signs (liftBorder)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d m : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {deg : X → ℤ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A disc satisfies the condition along a map when its image satisfies the condition. -/
theorem PointCondition.comp_mem_fibre_iff {d₀ : ℕ} {Z₀ : Type*} [TopologicalSpace Z₀]
    [ChartedSpace (Fin d₀ → ℂ) Z₀] (h : PointCondition d X) {j : C(Z₀, X)}
    (hj : ContMDiff 𝓘(ℝ, Fin d₀ → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) {c : ℂ}
    {w : C(closedBall (0 : ℂ) 1, Z₀)} :
    stripForm (j.comp w) centre ∈ h.fibre c ↔ stripForm w centre ∈ (h.comap hj).fibre c := by
  rw [show stripForm (j.comp w) centre = j (stripForm w centre) from
    MaslovTransport.diskExtension_comp j w _]
  rfl

namespace ContainsStrips

/-- The map is an embedding. -/
theorem isSmoothEmbedding (hj : ContainsStrips j K J Tα Tβ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j :=
  ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hj.isLocalDiffeomorph.contMDiff fun z =>
    ((hj.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).injective,
    (hj.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hj.injective).isEmbedding⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
theorem contMDiff (hj : ContainsStrips j K J Tα Tβ) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j :=
  hj.isLocalDiffeomorph.contMDiff

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
/-- The open part is a crossed section. -/
theorem isCrossedSection (hj : ContainsStrips j K J Tα Tβ) :
    IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) K J (j ⁻¹' Tα) (j ⁻¹' Tβ) Tα Tβ :=
  isCrossedSection_of_isLocalDiffeomorph hj.isLocalDiffeomorph hj.injective hj.intertwinesPaths

/-- The discs are discs of the open part. -/
theorem exists_comp_eq (hj : ContainsStrips j K J Tα Tβ) {x y : Z}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J (j x) (j y) u) :
    ∃ w, IsDiscBetween (j ⁻¹' Tα) (j ⁻¹' Tβ) K x y w ∧ j.comp w = u := by
  obtain ⟨w, rfl⟩ := SeidelSmith.exists_comp_eq hj.isSmoothEmbedding.isEmbedding
    (hj.containsDiscs _ hu.left_mem _ hu.right_mem u hu.isWhitneyDisk hu.isHolomorphicDisk)
  exact ⟨w, ⟨hu.left_mem, hu.right_mem, (isWhitneyDisk_comp_iff hj.injective).1 hu.isWhitneyDisk,
    (isHolomorphicDisk_comp_iff hj.isSmoothEmbedding hj.intertwinesPaths).1 hu.isHolomorphicDisk⟩,
    rfl⟩

/-- Linearised equations at the discs of the open part. -/
theorem isLinearization_crossedRep (hj : ContainsStrips j K J Tα Tβ) {x y : Z}
    {φ : WhitneyClass (j ⁻¹' Tα) (j ⁻¹' Tβ) x y} {w : C(closedBall (0 : ℂ) 1, Z)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K (j ⁻¹' Tα) (j ⁻¹' Tβ) x y φ) (r : StripRep d Z)
    (hr : r.IsOver φ)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension w (stripPoint p))
    (hl : r.IsLinearization K) :
    (crossedRep (trivialSplitting d) 0 j (fun _ => 0) r).IsLinearization J :=
  isLinearization_crossedRep_trivialSplitting hj.isLocalDiffeomorph hj.injective hj.intertwinesPaths
    hw hr hmap hl

/-- Discs have the same indices in the manifold as in the open part. -/
theorem isCutOutWithIndex_comp (hj : ContainsStrips j K J Tα Tβ) {x y : Z}
    {φ : WhitneyClass (j ⁻¹' Tα) (j ⁻¹' Tβ) x y} {w : C(closedBall (0 : ℂ) 1, Z)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K (j ⁻¹' Tα) (j ⁻¹' Tβ) x y φ) {n : ℕ}
    (hn : IsCutOutWithIndex K φ w n) : IsCutOutWithIndex J (crossedClass
      hj.isCrossedSection.mapsTo_fst hj.isCrossedSection.mapsTo_snd φ) (j.comp w) n := by
  obtain ⟨r, b, hr, hmap, hl, hb₀, hb₁, hb⟩ := hn
  exact ⟨_, liftBorder (trivialSplitting d) b, hj.isCrossedSection.isOver_crossedRep hr, fun p hp =>
    (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j w _).symm,
    hj.isLinearization_crossedRep hw r hr hmap hl, hb₀, hb₁,
    hj.isCrossedSection.isFraming_liftBorder hb⟩

/-- The indices of the discs are given by the same degrees. -/
theorem hasIndices (hj : ContainsStrips j K J Tα Tβ) (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (h : HasIndices K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j)) : HasIndices J Tα Tβ deg := by
  intro x hx y hy φ u hu
  have hJ := hj.isAlmostComplexPath
  obtain ⟨x, rfl⟩ := hj.inter_subset hx
  obtain ⟨y, rfl⟩ := hj.inter_subset hy
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ hx hy).1 hu
  obtain ⟨w, hw, rfl⟩ := hj.exists_comp_eq hu'
  have hw' := (mem_moduliSpace_iff hK hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩
  obtain ⟨⟨n, hn⟩, hn'⟩ := h x hx y hy _ w hw'
  have h1 := hj.isCutOutWithIndex_comp hw' hn
  exact ⟨⟨n, h1⟩, fun k hk => h1.index_eq hJ hk ▸ hn' n hn⟩

/-- With finitely many isolated discs in the manifold there are finitely many in the open part. -/
theorem ae_finite_rigidMembers (hj : ContainsStrips j K J Tα Tβ) {h : PointCondition d X}
    (hfin : ∀ᵐ c : ℂ, ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (h.rigidMembers J Tα Tβ c x y).Finite) :
    ∀ᵐ c : ℂ, ∀ x ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ y ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      ((h.comap hj.contMDiff).rigidMembers K (j ⁻¹' Tα) (j ⁻¹' Tβ) c x y).Finite := by
  filter_upwards [hfin] with c hc x hx y hy
  refine (hc _ hx _ hy).of_injOn (f := fun w => j.comp w) ?_ fun w _ w' _ hw =>
    ContinuousMap.ext fun z => hj.injective (DFunLike.congr_fun hw z)
  rintro w ⟨φ, hw, h2⟩
  exact ⟨_, ⟨hj.isCrossedSection.comp_mem_moduliSpace hj.isAlmostComplexPath hw.1,
    (h.comp_mem_fibre_iff _).2 hw.2⟩, hj.isCutOutWithIndex_comp hw.1 h2⟩

/-- **An open part that contains the discs** has the complex with dots of the manifold. -/
theorem exists_sameComplex (hj : ContainsStrips j K J Tα Tβ)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hdegK : HasIndices K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j)) (h : Fin m → PointCondition d X)
    (hfin : ∀ k, ∀ᵐ c : ℂ, ∀ x ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ y ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (((h k).comap hj.contMDiff).rigidMembers K (j ⁻¹' Tα) (j ⁻¹' Tβ) c x y).Finite)
    (F : Type) [Field F]
    (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ) :
    ∃ o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ), SameComplex F o J deg h o' K (deg ∘ j) (fun k => (h k).comap hj.contMDiff) 0 := by
  have hdeg := hj.hasIndices hK hdegK
  have hJ := hj.isAlmostComplexPath
  have hs := hj.isCrossedSection
  obtain ⟨o', ho⟩ := hs.exists_isRestriction (mem_singleton J) hJ o
  have hσ : Bijective hs.point := by
    refine ⟨fun x y hxy => Subtype.ext (hj.injective (congrArg Subtype.val hxy)), fun p => ?_⟩
    obtain ⟨z, hz⟩ := hj.inter_subset p.2
    exact ⟨⟨z, mem_preimage.2 (hz ▸ p.2.1), mem_preimage.2 (hz ▸ p.2.2)⟩, Subtype.ext hz⟩
  have key := (SameComplex.of_equiv (F := F) (s := 0) (Equiv.ofBijective _ hσ) (o := o') (J := K)
    (deg := deg ∘ j) (h := fun k => (h k).comap hj.contMDiff) (o' := o) (J' := J) (deg' := deg)
    (h' := h) (fun x y => ?_) (fun x => (add_zero _).symm) fun k => ?_).symm
  · exact ⟨o', by rwa [neg_zero] at key⟩
  · refine signedCount_eq_of_diskSign_eq hJ hK hj.injective
      (hj.finite_rigidStrips _ (hs.point x).2 _ (hs.point y).2)
      (Φ := crossedClass hs.mapsTo_fst hs.mapsTo_snd) (fun u hu => ?_) fun φ w hw => ?_
    · obtain ⟨w, hw, rfl⟩ := hj.exists_comp_eq hu
      exact ⟨w, hw, rfl, rfl⟩
    · obtain ⟨⟨n, hn⟩, hn'⟩ := hdegK x x.2 y y.2 φ w hw
      by_cases h1 : n = 1
      · exact ho.diskSign_eq (mem_singleton J) hJ hw (h1 ▸ hn)
          (hj.isLinearization_crossedRep hw)
      · have h2 : ¬ deg (j x) - deg (j y) = 1 := fun h3 => h1 (by
          exact_mod_cast (hn' n hn).trans h3)
        exact (of_not_not fun h0 => h2 ((hdegK.rigidStrips_eq hK x.2 y.2).subset
          (mem_rigidStrips_of_diskSign_ne_zero h0)).1).trans (of_not_not fun h0 => h2
            ((hdeg.rigidStrips_eq hJ (hs.point x).2 (hs.point y).2).subset
              (mem_rigidStrips_of_diskSign_ne_zero (Ne.symm h0))).1)
  · filter_upwards [hfin k] with c hc x y
    refine PointCondition.dotCount_eq_of_dotSign_eq (x' := hs.point x) (y' := hs.point y)
      hj.injective (.inl (hc _ x.2 _ y.2))
      (Φ := crossedClass hs.mapsTo_fst hs.mapsTo_snd) (fun φ w hw =>
        ⟨hs.comp_mem_moduliSpace hJ hw.1, ((h k).comp_mem_fibre_iff _).2 hw.2⟩)
      (fun ψ u hu => ?_) fun φ w hw => ?_
    · obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ (hs.point x).2 (hs.point y).2).1 hu.1
      obtain ⟨w, hw, rfl⟩ := hj.exists_comp_eq hu'
      exact ⟨_, w, ⟨(mem_moduliSpace_iff hK x.2 y.2).2 ⟨hw, rfl⟩,
        ((h k).comp_mem_fibre_iff _).1 hu.2⟩, rfl, rfl⟩
    · obtain ⟨⟨n, hn⟩, -⟩ := hdegK x x.2 y y.2 φ w hw.1
      exact ho.dotSign_eq (mem_singleton J) hJ hK hn hw.2.1 (hj.isLinearization_crossedRep hw.1)

variable {F : Type} [Field F] {V : DottedSpace F}

/-- **The manifold has the cohomology with dots of an open part** that contains the discs. -/
theorem hasDots (hj : ContainsStrips j K J Tα Tβ) (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hdegK : HasIndices K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j)) {h : Fin m → PointCondition d X}
    (hfin : ∀ k, ∀ᵐ c : ℂ, ∀ x ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ y ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (((h k).comap hj.contMDiff).rigidMembers K (j ⁻¹' Tα) (j ⁻¹' Tβ) c x y).Finite)
    (hne : Nonempty (CoherentOrientation {J} Tα Tβ)) (hV : HasDots F K (j ⁻¹' Tα) (j ⁻¹' Tβ)
      (deg ∘ j) (fun k => (h k).comap hj.contMDiff) V) : HasDots F J Tα Tβ deg h V :=
  V.shift_zero ▸ hV.of_sameComplex hne (hj.exists_sameComplex hK hdegK h hfin F)

/-- **The open part has the cohomology with dots of the manifold**, if its systems of orientations
are unique up to signs of the common points. -/
theorem hasDots_preimage (hj : ContainsStrips j K J Tα Tβ)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hdegK : HasIndices K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j)) {h : Fin m → PointCondition d X}
    (hfin : ∀ k, ∀ᵐ c : ℂ, ∀ x ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ y ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (((h k).comap hj.contMDiff).rigidMembers K (j ⁻¹' Tα) (j ⁻¹' Tβ) c x y).Finite)
    (hu : ∀ o o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ), ∃ f, DiffersAtGenerators o o' f) (hV : HasDots F J Tα Tβ deg h V) :
    HasDots F K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j) (fun k => (h k).comap hj.contMDiff) V := by
  obtain ⟨o⟩ := hV.nonempty
  obtain ⟨o', ho⟩ := hj.exists_sameComplex hK hdegK h hfin F o
  refine V.shift_zero ▸ hV.of_sameComplex ⟨o'⟩ fun o₁ => ⟨o, ?_⟩
  obtain ⟨f, hf⟩ := hu o' o₁
  simpa using (ho.trans (.of_differsAtGenerators hf hK)).symm

end ContainsStrips

end SeidelSmith
