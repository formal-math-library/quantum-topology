/-
The complex of two subsets with a core is that of the core.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.KernelSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex

/-!
# The complex of a core

Let two subsets have a core.  The holomorphic discs between them are those of the core, and those
that are cut out in the core are cut out, with the same index, when the gradings change by a
constant.  So the two complexes are isomorphic up to a shift.

## Main results

* `SeidelSmith.IsCoreFor.hasIndices`: discs are cut out.
* `SeidelSmith.IsCoreFor.nonempty_discCohomology_equiv`: the cohomology.
-/

open Set Metric HeegaardFloer FloerAnalysis Manifold
open FloerAnalysis.Orientation (IsTamedPath)
open EmbeddedKahler (IsCutOutWithIndex gradedCohomology rigidStrips)
open scoped ContDiff ENNReal

noncomputable section

namespace SeidelSmith

/-- Cohomology of a complex with shifted degrees. -/
theorem nonempty_gradedCohomology_shift {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {D : V →ₗ[R] V} {C C' : ℤ → Submodule R V} {c : ℤ} (h : ∀ i, C' i = C (i + c)) (k : ℤ) :
    Nonempty (gradedCohomology D C (k + c) ≃ₗ[R] gradedCohomology D C' k) := by
  obtain rfl : C' = fun i => C (i + c) := funext h
  exact ⟨Submodule.quotEquivOfEq _ _ (by beta_reduce; rw [sub_add_eq_add_sub])⟩

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}

namespace IsCoreFor

variable (h : IsCoreFor J' J j π a V Tα Tβ) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J')
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}
  (hν : StripIndex.IsPhasedPair ν Tα Tβ gα gβ) {deg : X → ℤ}
  (hdeg : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)

include h hJ' hT hJ hI hν hdeg

/-- **Discs that are cut out in the core are cut out**, with the same index, if this is the
difference of the degrees of the ends. -/
theorem isCutOutWithIndex_comp {x y : Z} {φ' : WhitneyClass (j ⁻¹' Tα) (j ⁻¹' Tβ) x y}
    {v : C(closedBall (0 : ℂ) 1, Z)} (hv : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' v) {n : ℕ}
    (hcut : IsCutOutWithIndex J' φ' v n) (hx : j x ∈ Tα ∩ Tβ) (hy : j y ∈ Tα ∩ Tβ)
    (hvV : ∀ z, j (v z) ∈ V) (hn : (n : ℤ) = deg (j x) - deg (j y))
    (hw : IsWhitneyDisk Tα Tβ (j x) (j y) (j.comp v)) :
    IsCutOutWithIndex J (Quot.mk _ ⟨j.comp v, hw⟩ : WhitneyClass Tα Tβ (j x) (j y)) (j.comp v)
      n := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hu := (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).2 hv
  obtain ⟨Φ, Ψ, U, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ (3 : ℝ≥0∞) hx hy hw hu
  have hD : IsDiscBetween Tα Tβ J (j x) (j y) (j.comp v) := ⟨hx, hy, hw, hu⟩
  obtain ⟨hr, -⟩ := hT.linearisation_eq hJ hp (by norm_num) hD hΦ hξ
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp (by norm_num) hD hΦ hξ
  exact hT.isCutOutWithIndex_of_independent hJ hI hν hdeg hx hy hr hm hl hn fun ξ hξ =>
    h.not_linearIndependent hJ.1 hJ' hv hvV (h.subset_fst hx.1) (h.subset_fst hy.1) hr hm hl hcut hξ

variable {deg' : Z → ℤ} (hreg : HasIndices J' (j ⁻¹' Tα) (j ⁻¹' Tβ) deg') {c : ℤ}
  (hc : ∀ ζ, j ζ ∈ Tα ∩ Tβ → deg (j ζ) = deg' ζ + c)
  (hV : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ u : C(closedBall (0 : ℂ) 1, X),
    IsWhitneyDisk Tα Tβ x y u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → ∀ z, u z ∈ V)

include hreg hc hV

/-- **Discs are cut out**, if those in the core are. -/
theorem hasIndices : HasIndices J Tα Tβ deg := by
  refine hT.hasIndices hJ hI hν hdeg fun x hx y hy φ u hu => ?_
  obtain ⟨-, hw, rfl, hh⟩ := hu
  have hVu := hV x hx y hy u hw hh
  obtain ⟨v, rfl⟩ := exists_comp_eq h.isSmoothEmbedding.isEmbedding
    (h.mem_range_of_disc hx hw hh hVu)
  obtain ⟨x, rfl⟩ := (h.mem_range x hx.1 x hx.2 rfl).1
  obtain ⟨y, rfl⟩ := (h.mem_range y hy.1 y hy.2 rfl).1
  have hw' := (isWhitneyDisk_comp_iff h.isSmoothEmbedding.isEmbedding.injective).1 hw
  have hh' := (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).1 hh
  obtain ⟨⟨n, hn⟩, hn'⟩ := hreg x hx y hy _ v ⟨hJ', hw', rfl, hh'⟩
  refine ⟨n, h.isCutOutWithIndex_comp hJ' hT hJ hI hν hdeg hh' hn hx hy hVu ?_ hw⟩
  rw [hn' n hn, hc x hx, hc y hy]
  ring

/-- The rigid strips are those of the core. -/
theorem ncard_rigidStrips {x y : Z} (hx : j x ∈ Tα ∩ Tβ) (hy : j y ∈ Tα ∩ Tβ) :
    (rigidStrips J Tα Tβ (j x) (j y)).ncard =
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) x y).ncard := by
  refine ncard_rigidStrips_comp h.isSmoothEmbedding h.intertwinesPaths hJ.1 hJ'
    (fun u hw hu => h.mem_range_of_disc hx hw hu (hV _ hx _ hy u hw hu)) fun v hw' hw hh => ?_
  have hu := (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).2 hh
  obtain ⟨⟨n, hn⟩, hn'⟩ := hreg x hx y hy _ v ⟨hJ', hw', rfl, hh⟩
  have hcx := hc x hx
  have hcy := hc y hy
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := (h.hasIndices hJ' hT hJ hI hν hdeg hreg hc hV _ hx _ hy _ _
      ⟨hJ.1, hw, rfl, hu⟩).2 1 h1
    have h3 := hn' n hn
    obtain rfl : n = 1 := by omega
    exact hn
  · have h2 := hn' 1 h1
    exact h.isCutOutWithIndex_comp hJ' hT hJ hI hν hdeg hh h1 hx hy (hV _ hx _ hy _ hw hu)
      (by omega) hw

/-- **The complex of a core.** -/
theorem nonempty_discCohomology_equiv (k : ℤ) :
    Nonempty (DiscCohomology J Tα Tβ deg (k + c) ≃ₗ[ZMod 2]
      DiscCohomology J' (j ⁻¹' Tα) (j ⁻¹' Tβ) deg' k) := by
  let σ : ↥(j ⁻¹' Tα ∩ j ⁻¹' Tβ) ≃ ↥(Tα ∩ Tβ) :=
    Equiv.ofBijective (fun ζ => ⟨j ζ, ζ.2⟩) ⟨fun ζ ζ' hζ => Subtype.ext
      (h.isSmoothEmbedding.isEmbedding.injective (congrArg Subtype.val hζ)), fun x => by
        obtain ⟨ζ, hζ⟩ := (h.mem_range x x.2.1 x x.2.2 rfl).1
        exact ⟨⟨ζ, by rw [← preimage_inter, mem_preimage, hζ]; exact x.2⟩, Subtype.ext hζ⟩⟩
  have hσ : ∀ (i : ℤ) (v : ↥(j ⁻¹' Tα ∩ j ⁻¹' Tβ) →₀ ZMod 2),
      Finsupp.domLCongr (R := ZMod 2) σ v ∈ Finsupp.supported _ (ZMod 2) {x | deg x.1 = i + c} ↔
        v ∈ Finsupp.supported _ (ZMod 2) {x | deg' x.1 = i} := fun i v => by
    rw [Finsupp.mem_supported', Finsupp.mem_supported', ← σ.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      σ.symm_apply_apply]
    exact imp_congr_left (not_congr (by
      rw [mem_ofPred, mem_ofPred, show (σ x : X) = j x from rfl, hc x x.2, add_left_inj]))
  obtain ⟨e⟩ := nonempty_gradedCohomology_shift (D := discDifferential J Tα Tβ)
    (C := fun i => Finsupp.supported _ _ {x | deg x.1 = i})
    (C' := fun i => Finsupp.supported _ _ {x | deg x.1 = i + c}) (c := c) (fun i => rfl) k
  obtain ⟨e'⟩ := nonempty_gradedCohomology_equiv (D := discDifferential J' (j ⁻¹' Tα) (j ⁻¹' Tβ))
    (D' := discDifferential J Tα Tβ) (Finsupp.domLCongr σ) (linearCombination_domLCongr σ
      (n := fun x y => ((rigidStrips J' _ _ x.1 y.1).ncard : ZMod 2))
      (n' := fun x y => ((rigidStrips J _ _ x.1 y.1).ncard : ZMod 2)) fun x y =>
      congrArg _ (h.ncard_rigidStrips hJ' hT hJ hI hν hdeg hreg hc hV x.2 y.2)) hσ k
  exact ⟨e.trans e'.symm⟩

end IsCoreFor

end SeidelSmith
