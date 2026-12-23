/-
Bicollars, bands and maps of a regluing of a split 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.HeegaardBand
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Published2.Bicollars.Between

/-!
# Bicollars, twist bands and regluing maps

The proofs on finite type invariants cut a 3-manifold along the common surface `H₁ ∩ H₂` of two
pieces, and glue the pieces again after a twist of the surface.  Here their three notions are
compared with the official ones.

* A bicollar of the proofs has exactly the levels up to zero in `H₁` and exactly those from zero on
  in `H₂`.  This says no more than the official definition.
* A map of the surface which turns a band and fixes the other points is the official Dehn twist.
* The two maps of the pieces into the reglued manifold exist exactly for the official regluings.

## Main results

* `Published2.Links.Regluing.isBicollar_iff`
* `Published2.Links.Regluing.isTwistBand_iff`, `Published2.Links.Regluing.isTwistBand_iff_eq_twist`
* `Published2.Links.Regluing.exists_isRegluingData_iff`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.Regluing

open FiniteTypeFoundations.Regluing (IsBicollar IsTwistBand IsRegluingData bandTwist)
open Published2.Bicollars (IsBicollarBetween)
open Published2.DehnTwist (AnnularBand)
open Published2.Links.DehnTwist (stepProfile)
open Published2.Links.HeegaardBand (annulusBand bandTwist_eq bandTwist_eq_extend)

variable {M : Type} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- **Bicollars.**  A map is a bicollar of the surface `H₁ ∩ H₂` in the sense of the proofs exactly
if it is an official bicollar between `H₁` and `H₂`: no level above zero meets `H₁`, since the
common points would lie on the surface, which is the level zero. -/
theorem isBicollar_iff {c : ↥(H₁ ∩ H₂) × ℝ → M} :
    IsBicollar H₁ H₂ c ↔ IsBicollarBetween H₁ H₂ c := by
  constructor
  · exact fun h => ⟨h.isOpenEmbedding, h.apply_zero, fun x t => (h.mem_fst_iff x t).2,
      fun x t => (h.mem_snd_iff x t).2⟩
  · intro h
    have key : ∀ x t, c (x, t) ∈ H₁ ∩ H₂ → t = 0 := fun x t hx =>
      (congrArg Prod.snd (h.isOpenEmbedding.injective (h.apply_zero ⟨_, hx⟩))).symm
    refine ⟨h.isOpenEmbedding, h.apply_zero, fun x t => ⟨fun hx => ?_, h.mem_left x t⟩,
      fun x t => ⟨fun hx => ?_, h.mem_right x t⟩⟩
    · by_contra! ht
      exact ht.ne' (key x t ⟨hx, h.mem_right x t ht.le⟩)
    · by_contra! ht
      exact ht.ne (key x t ⟨h.mem_left x t ht.le, hx⟩)

/-- A map which turns a band by `k` turns and fixes the points off it is the twist `bandTwist` of
the proofs. -/
theorem isTwistBand_iff_eq_bandTwist {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {k : ℤˣ}
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} :
    IsTwistBand b k τ ↔ IsEmbedding b ∧ IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}) ∧
      τ = bandTwist b k := by
  constructor
  · refine fun h => ⟨h.isEmbedding, h.isOpen_image, funext fun x => ?_⟩
    rw [bandTwist]
    by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      rw [h.apply_band, h.isEmbedding.injective.extend_apply, Function.comp_apply]
    · rw [h.apply_of_notMem x hx, Function.extend_apply' _ _ _ hx, id]
  · rintro ⟨hb, ho, rfl⟩
    exact ⟨hb, ho, fun p => hb.injective.extend_apply _ _ p,
      fun _ hx => Function.extend_apply' _ _ _ hx⟩

/-- **Twists along all bands.**  The map `τ` of the surface is, in the sense of the proofs, the
twist by `k` turns along the band `b` exactly if `b` is an embedding whose open band is open in the
surface and `τ` is the official twist of the annulus by `k` turns, carried over by `b` and extended
by the identity. -/
theorem isTwistBand_iff {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {k : ℤˣ}
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} :
    IsTwistBand b k τ ↔ IsEmbedding b ∧ IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}) ∧
      τ = Function.extend b (b ∘ annulusBand.twist stepProfile k) id := by
  rw [isTwistBand_iff_eq_bandTwist]
  exact and_congr_right fun hb => by rw [bandTwist_eq_extend hb.injective]

/-- **Twists along smooth bands.**  Let the surface `H₁ ∩ H₂` have a smooth structure and let `b` be
an annular band in it.  The map `τ` is the twist by `k` turns along `b` in the sense of the proofs
exactly if it is the official Dehn twist along `b` by `k` turns. -/
theorem isTwistBand_iff_eq_twist [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H ↥(H₁ ∩ H₂)] [IsManifold I ∞ ↥(H₁ ∩ H₂)] (b : AnnularBand I ↥(H₁ ∩ H₂))
    {k : ℤˣ} {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} :
    IsTwistBand b k τ ↔ τ = b.twist stepProfile k := by
  rw [isTwistBand_iff_eq_bandTwist, bandTwist_eq]
  refine ⟨fun h => h.2.2, fun h => ⟨b.isEmbedding, ?_, h⟩⟩
  exact Surface.isOpen_image_annulus_band b.contMDiff b.bijective_mfderiv
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)) fun _ hp => hp

/-- **Regluings.**  Let `H₁` and `H₂` split the oriented 3-manifold `M` along a two-sided surface
and let `ψ` be a homeomorphism of the surface.  Maps of the two pieces into `N` as in the proofs
exist exactly if `N` is an official regluing of the pieces by `ψ`. -/
theorem exists_isRegluingData_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hψ : IsHomeomorph ψ) :
    (∃ j₁ j₂, IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) ↔ Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN :=
  ⟨fun h => FiniteTypeFoundations.Regluing.isOrientedRegluing_iff.2 ⟨hs, hψ, h⟩,
    fun h => (FiniteTypeFoundations.Regluing.isOrientedRegluing_iff.1 h).2.2⟩

end Published2.Links.Regluing
