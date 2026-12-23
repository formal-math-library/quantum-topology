import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Exists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreSigns
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.RegularPairs

/-!
# Cohomology with signs along the steps between pairs

Pairs of products of spheres that are connected by isotopies, diffeomorphisms and cores have the
same Floer cohomology with signs, for all systems of orientations.

## Main results

* `SeidelSmith.IsSpherePair.sameSignedCohomology_self`: all systems have the same cohomology.
* `SeidelSmith.IsPotentialPair.sameSignedCohomology`: the cohomology of a core.
* `SeidelSmith.MarkedPair.IsSame.sameSignedCohomology`: the steps.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer Set TopologicalSpace
open FarFloer.Sutured (restrictPath inclMap)
open SymplecticKhovanov (IsSpherePower)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {ι : M → E} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}

namespace IsSpherePair

variable (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
include h

omit [FiniteDimensional ℂ E] in
theorem isCompact_fst : IsCompact L₀ := isCompact_of_isSpherePower h.isSpherePower_fst

omit [FiniteDimensional ℂ E] in
theorem isCompact_snd : IsCompact L₁ := isCompact_of_isSpherePower h.isSpherePower_snd

omit [FiniteDimensional ℂ E] in
theorem nonempty_fst : (ι ⁻¹' L₀).Nonempty := by
  obtain ⟨f, -, -, -, hf, -⟩ := h.isSpherePower_fst
  obtain ⟨p, hp⟩ : (univ.pi fun _ : Fin n =>
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    univ_pi_nonempty_iff.2 fun _ => NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨x, hx⟩ := h.isGradedLagrangian_fst.1 (hf.mapsTo hp)
  exact ⟨x, mem_preimage.2 (hx ▸ hf.mapsTo hp)⟩

/-- The two submanifolds are flat in suitable charts. -/
theorem isStraightPair : IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) :=
  isStraightPair_preimage h.isKahlerEmbedding h.isGradedLagrangian_fst.2.1
    h.isGradedLagrangian_snd.2.1 h.isGradedLagrangian_fst.1 h.isGradedLagrangian_snd.1 h.inf_eq_bot

omit [FiniteDimensional ℂ E] in
/-- The structures are tamed. -/
theorem isTamedPath : IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J :=
  let ⟨_, _, hJ⟩ := h.isTamedStructure
  hJ.isTamedPath_preimage h.isKahlerEmbedding h.isGradedLagrangian_fst h.isGradedLagrangian_snd

/-- **All systems of orientations** of a regular pair of products of spheres have the same
cohomology with signs. -/
theorem sameSignedCohomology_self [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] (R : Type*) [CommRing R] :
    SameSignedCohomology R J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg 0 := by
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  exact hJ.sameSignedCohomology hK h.isKahlerEmbedding h.isVolumeFormOn h.isGradedLagrangian_fst
    h.isGradedLagrangian_snd h.isCompact_fst h.isCompact_snd h.inf_eq_bot h.isRegularFor
    h.hasMaslovDegree h.dim_eq h.isSpherePower_fst h.isSpherePower_snd R

/-- The discs of a regular pair of products of spheres have the indices that the degrees give. -/
theorem hasIndices : HasIndices J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hι := h.isKahlerEmbedding
  have h₀ := h.isGradedLagrangian_fst
  have h₁ := h.isGradedLagrangian_snd
  exact h.isStraightPair.hasIndices h.isTamedPath (isAlmostComplexPath_complexStructurePath hι)
    (isPhasedPair_pullbackVolume hι h.isVolumeFormOn h₀.2.2.2.2 h₁.2.2.2.2)
    (fun x hx => exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx
      (h.hasMaslovDegree x hx.1 hx.2)) h.isRegularFor

/-- The rigid strips are finite in number. -/
theorem finite_rigidStrips : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, ∀ y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
    (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite := by
  obtain rfl := h.dim_eq
  exact h.toIsRegularPair.finite_rigidStrips h.isVolumeFormOn h.isGradedLagrangian_fst
    h.isGradedLagrangian_snd h.isCompact_fst h.isCompact_snd

/-- In an open part that contains the submanifolds, two systems of orientations differ by signs of
the common points. -/
theorem exists_differsAtGenerators_opens [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] (O : Opens M)
    (hO : ι ⁻¹' L₀ ∪ ι ⁻¹' L₁ ⊆ O) (o o' : CoherentOrientation {restrictPath O J}
      (((↑) : O → M) ⁻¹' (ι ⁻¹' L₀)) (((↑) : O → M) ⁻¹' (ι ⁻¹' L₁))) :
    ∃ f, DiffersAtGenerators o o' f := by
  obtain rfl := h.dim_eq
  exact h.toIsRegularPair.exists_differsAtGenerators_opens h.isVolumeFormOn h.isGradedLagrangian_fst
    h.isGradedLagrangian_snd h.isCompact_fst h.isCompact_snd h.isSpherePower_fst
    h.isSpherePower_snd O hO o o'

end IsSpherePair

namespace IsPotentialPair

variable {Ψ : E → ℝ} (h : IsPotentialPair n η Ψ L₀ a₀ L₁ a₁ ι J deg)
include h

/-- The two submanifolds of a pair that is exact for a potential are flat in suitable charts. -/
theorem isStraightPair : IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) :=
  isStraightPair_preimage h.isKahlerEmbedding h.isSubmanifold_fst h.isSubmanifold_snd h.subset_fst
    h.subset_snd h.inf_eq_bot

/-- The structures are tamed. -/
theorem isTamedPath : IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J :=
  let ⟨_, _, hJ⟩ := h.isTamedFor
  hJ.isTamedPath h.isKahlerEmbedding h.contDiff h.levi_pos h.isSubmanifold_fst h.isSubmanifold_snd
    h.isExactFor_fst h.isExactFor_snd

/-- The gradings are phases of the two submanifolds. -/
theorem isPhasedPair : StripIndex.IsPhasedPair (pullbackVolume h.isKahlerEmbedding η) (ι ⁻¹' L₀)
    (ι ⁻¹' L₁) (a₀ ∘ ι) (a₁ ∘ ι) :=
  isPhasedPair_pullbackVolume h.isKahlerEmbedding h.isVolumeFormOn h.isGrading_fst h.isGrading_snd

/-- The discs have the indices that the degrees give. -/
theorem hasIndices : HasIndices J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hι := h.isKahlerEmbedding
  refine h.isStraightPair.hasIndices h.isTamedPath (isAlmostComplexPath_complexStructurePath hι)
    h.isPhasedPair (fun x hx => ?_) h.isRegularFor
  obtain ⟨d', e, α, he, hs, hα, hΛ₀, hΛ₁, hk⟩ := h.hasAngleDegree x hx
  exact exists_isEndBasis_of_angles hι h.isSubmanifold_fst h.isSubmanifold_snd h.subset_fst
    h.subset_snd hx he hs hα hΛ₀ hΛ₁ hk

/-- Two systems of orientations differ by signs of the common points. -/
theorem exists_differsAtGenerators [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) (ι ⁻¹' L₀)
      (ι ⁻¹' L₁)) : ∃ f, DiffersAtGenerators o o' f := by
  have hi := h.isKahlerEmbedding.1.isEmbedding
  have : T2Space M := hi.t2Space
  have := (simplyConnected_preimage_of_isSpherePower hi h.subset_fst h.isSpherePower_fst).1
  have := (simplyConnected_preimage_of_isSpherePower hi h.subset_snd h.isSpherePower_snd).1
  exact h.isStraightPair.exists_differsAtGenerators
    ((isCompact_of_isSpherePower h.isSpherePower_fst).isClosed.preimage hi.continuous)
    ((isCompact_of_isSpherePower h.isSpherePower_snd).isClosed.preimage hi.continuous)
    h.isTamedPath h.isPhasedPair o o'

/-- There are systems of orientations for the product with `ℂ^2`. -/
theorem nonempty_coherentOrientation_prod [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] :
    Nonempty (CoherentOrientation
      ({flatProduct 2 J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 2) → ℂ) (M × (Fin 2 → ℂ))))
      ((ι ⁻¹' L₀) ×ˢ imaginaryVectors 2) ((ι ⁻¹' L₁) ×ˢ realVectors 2)) := by
  have hι := h.isKahlerEmbedding
  have hi := hι.1.isEmbedding
  have : T2Space M := hi.t2Space
  obtain ⟨_, hf₀⟩ := simplyConnected_preimage_of_isSpherePower hi h.subset_fst h.isSpherePower_fst
  obtain ⟨_, hf₁⟩ := simplyConnected_preimage_of_isSpherePower hi h.subset_snd h.isSpherePower_snd
  rw [← h.dim_eq] at hf₀ hf₁
  have hfin : (ι ⁻¹' (L₀ ∩ L₁)).Finite :=
    (finite_inter_of_transverse h.isSubmanifold_fst h.isSubmanifold_snd
      (isCompact_of_isSpherePower h.isSpherePower_fst)
      (isCompact_of_isSpherePower h.isSpherePower_snd) h.inf_eq_bot).preimage hi.injective.injOn
  exact SeidelSmith.nonempty_coherentOrientation_prod hι h.isStraightPair h.isTamedPath hfin hf₀ hf₁

end IsPotentialPair

section Core

variable {F Z X : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {m n' : ℕ} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {η' : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {μ : F → F [⋀^Fin d]→ₗ[ℂ] ℂ} {Ψ : F → ℝ} {κ : Z → E} {ι : X → F}
  {A B : Set E} {K₀ K₁ : Set F} {b₀ b₁ : F → ℝ} {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg' : Z → ℤ} {deg : X → ℤ} {j : C(Z, X)} {π : X → Z}
  {a : X → ℂ} {V : Set X} {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)} {c : ℤ}

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The dimensions of a core. -/
theorem IsCore.add_four_eq {Tα Tβ : Set X} (h : IsCore m d j π a V Tα Tβ)
    (hne : (j ⁻¹' Tα).Nonempty) : m + 4 = d + 2 := by
  obtain ⟨ζ, hζ⟩ := hne
  obtain ⟨z, N, hzN, -, hz⟩ := h.exists_coordinates ζ (h.subset_fst hζ)
  obtain ⟨T, -⟩ := hz.isProductRegion.isInvertible _ hzN
  have h1 : d * 2 = m * 2 + (2 + 2) := by
    simpa [Module.finrank_pi_fintype] using T.toLinearEquiv.finrank_eq
  omega

omit [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The holomorphic discs of a core lie near the two subsets. -/
theorem IsCoreFor.containsDiscs_preimage {Tα Tβ : Set X} (h : IsCoreFor J' J j π a V Tα Tβ)
    (hV : ContainsDiscs J Tα Tβ V) : ContainsDiscs J' (j ⁻¹' Tα) (j ⁻¹' Tβ) (j ⁻¹' V) :=
  fun _ hx _ hy u hu hh z => hV _ hx _ hy (j.comp u)
    ((isWhitneyDisk_comp_iff h.isSmoothEmbedding.isEmbedding.injective).2 hu)
    ((isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).2 hh) z

/-- **The core of two submanifolds that are exact for a potential** has their cohomology with
signs. -/
theorem IsPotentialPair.sameSignedCohomology (h : IsPotentialPair n' μ Ψ K₀ b₀ K₁ b₁ ι J deg)
    (h' : IsSpherePair n η' A a₀ B a₁ κ J' deg') (hC : IsCore m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hJ : IsCoreFor J' J j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hν : IsCoreFrame m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁) ν)
    (hπ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (w : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w : Fin m → ℂ) = 0 → J s x w = Complex.I • w)
    (hV : ContainsDiscs J (ι ⁻¹' K₀) (ι ⁻¹' K₁) V) (hA : ∀ ζ, ι (j ζ) ∈ K₀ ↔ κ ζ ∈ A)
    (hB : ∀ ζ, ι (j ζ) ∈ K₁ ↔ κ ζ ∈ B) (hdeg : ∀ ζ, κ ζ ∈ A ∩ B → deg (j ζ) = deg' ζ + c)
    (R : Type*) [CommRing R] :
    SameSignedCohomology R J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg J' (κ ⁻¹' A) (κ ⁻¹' B) deg' c := by
  have hA' : j ⁻¹' (ι ⁻¹' K₀) = κ ⁻¹' A := ext hA
  have hB' : j ⁻¹' (ι ⁻¹' K₁) = κ ⁻¹' B := ext hB
  have hι := h.isKahlerEmbedding
  have : T2Space X := hι.1.isEmbedding.t2Space
  -- the core
  have s' := h'.sameSignedCohomology_self R
  have hind' := h'.hasIndices
  have hT' := h'.isStraightPair
  have hJt' := h'.isTamedPath
  have hfin' := h'.finite_rigidStrips
  let W : Opens Z := ⟨j ⁻¹' V, hC.isOpen.preimage j.continuous⟩
  have hAW : κ ⁻¹' A ∪ κ ⁻¹' B ⊆ W := by
    rw [← hA', ← hB']
    exact union_subset (fun _ h => hC.subset_fst h) fun _ h => hC.subset_snd h
  have hu' := h'.exists_differsAtGenerators_opens W hAW
  rw [← hA', ← hB'] at s' hind' hT' hJt' hfin' hAW hu' ⊢
  -- the systems that come from the product with `ℂ^2`
  obtain ⟨o₀⟩ := h.nonempty_coherentOrientation_prod
  obtain ⟨o, o', ho⟩ := hJ.exists_signedCohomology_equiv hV h.hasIndices hind'
    (fun ζ hζ => hdeg ζ ⟨(hA ζ).1 hζ.1, (hB ζ).1 hζ.2⟩) hC hν hπ
    (isAlmostComplexPath_complexStructurePath hι) h.isStraightPair h.isTamedPath hT' hJt' hfin'
    (W := W) rfl (hC.add_four_eq (hA'.symm ▸ h'.nonempty_fst) ▸ joinSplitting m 4) o₀
  -- the part of the core near the submanifolds
  have s₁ := (containsStrips_inclMap W hJt'.1 (inter_subset_left.trans
    (subset_union_left.trans hAW)) (hJ.containsDiscs_preimage hV) hfin').sameSignedCohomology
      (isAlmostComplexPath_restrictPath W hJt'.1) deg' hu' s'.nonempty_fst
        (s'.nonempty_fst.elim fun o => .inl ⟨o, s'.comp_self_fst o⟩) (R := R)
  have h0 := s₁.comp_self_snd o'
  have s₂ : SameSignedCohomology R J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg (restrictPath W J')
      (((↑) : W → Z) ⁻¹' (j ⁻¹' (ι ⁻¹' K₀))) (((↑) : W → Z) ⁻¹' (j ⁻¹' (ι ⁻¹' K₁)))
      (fun ζ => deg' ζ) c := by
    refine .of_forall_exists (fun o₁ => ⟨o', ?_⟩) hu' ⟨o⟩ ⟨o', h0⟩
    obtain ⟨f, hf⟩ := h.exists_differsAtGenerators o o₁
    have he := fun k => nonempty_signedCohomology_equiv (J := J) hf R deg k
    exact ⟨iff_of_true h0 ((he 0).2 ((ho R).1.1 h0)), fun k =>
      (he (k + c)).1.map2 (fun e e' => e.symm.trans e') ((ho R).2 k)⟩
  have s₃ := s₂.trans s₁.symm
  rwa [neg_zero, zero_add] at s₃

end Core

omit [FiniteDimensional ℂ E] in
/-- Only the degrees of the common points matter for a regular pair. -/
theorem IsSpherePair.congr (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg) {deg₁ : M → ℤ}
    (hd : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, deg₁ x = deg x) : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg₁ :=
  { h with hasMaslovDegree := fun x h₀ h₁ => hd x ⟨h₀, h₁⟩ ▸ h.hasMaslovDegree x h₀ h₁ }

section Image

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (Fin d → ℂ) M']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
  (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (hJ : IntertwinesOn e univ J J')
include hJ

/-- Structures to which a diffeomorphism carries almost complex structures are almost complex. -/
theorem IntertwinesOn.isAlmostComplexPath (h : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J' :=
  isAlmostComplexPath_congr (fun s hs => funext fun p =>
    hJ.transport_eq e s hs p ⟨e.symm p, trivial, e.apply_symm_apply p⟩)
    (ModuliTransport.isAlmostComplexPath_of_intertwines
      (NearlySymmetricTransport.intertwines_transport e _) h)

/-- The rigid strips of the image of a pair are finite in number. -/
theorem IsSpherePair.finite_rigidStrips_image (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg) :
    ∀ x ∈ e '' (ι ⁻¹' L₀) ∩ e '' (ι ⁻¹' L₁), ∀ y ∈ e '' (ι ⁻¹' L₀) ∩ e '' (ι ⁻¹' L₁),
      (rigidStrips J' (e '' (ι ⁻¹' L₀)) (e '' (ι ⁻¹' L₁)) x y).Finite := by
  rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩ _ ⟨⟨y, hy, rfl⟩, hy'⟩
  have hx₂ := And.intro hx (e.injective.mem_set_image.1 hx')
  have hy₂ := And.intro hy (e.injective.mem_set_image.1 hy')
  rw [rigidStrips_image e isOpen_univ hJ h.isTamedPath.1 (hJ.isAlmostComplexPath e h.isTamedPath.1)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => ⟨_, trivial, e.apply_symm_apply _⟩)
    hx₂ hy₂]
  exact (h.finite_rigidStrips x hx₂ y hy₂).image _

end Image

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace MarkedPair.isManifold

/-- **Pairs that are connected by the steps** have the same cohomology with signs. -/
theorem MarkedPair.IsSame.sameSignedCohomology {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {S : Set T} {P Q : MarkedPair T} {c : ℤ} (h : P.IsSame S Q c) (R : Type*) [CommRing R] :
    SameSignedCohomology R P.path P.fst P.snd P.degree Q.path Q.fst Q.snd Q.degree c := by
  induction h with
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
  | isotopy hY h h' hL hv hS =>
    obtain rfl := h.dim_eq
    exact IsRegularPair.sameSignedCohomology_of_areJoined hY h.isVolumeFormOn
      h.isGradedLagrangian_fst (isCompact_of_isSpherePower h.isSpherePower_fst) hL
      h.toIsRegularPair h'.toIsRegularPair h.isSpherePower_fst h.isSpherePower_snd R
  | diffeomorph h h' e hO hJ h₀ h₁ hO₀ hO₁ hc hc' hdeg hv hS =>
    obtain rfl := h.dim_eq
    have h₂ := h.congr hdeg
    exact (h₂.toIsRegularPair.sameSignedCohomology_of_intertwinesOn h.isVolumeFormOn
      h.isGradedLagrangian_fst h.isGradedLagrangian_snd h.isCompact_fst h.isCompact_snd
      h.isSpherePower_fst h.isSpherePower_snd e hO hJ (union_subset hO₀ hO₁) hc
      h'.isAlmostComplexPath h₀ h₁ hc' rfl h'.finite_rigidStrips (h₂.sameSignedCohomology_self R)
      (h'.sameSignedCohomology_self R).nonempty_fst).congr fun x hx => (hdeg x hx).symm
  | transport h e hJ hdeg hv hS =>
    exact (((h.congr hdeg).sameSignedCohomology_self R).image e hJ h.isTamedPath.1
      (hJ.isAlmostComplexPath e h.isTamedPath.1) (preimage_image_eq _ e.injective)
      (preimage_image_eq _ e.injective) rfl h.finite_rigidStrips
      (h.finite_rigidStrips_image e hJ)).congr fun x hx => (hdeg x hx).symm
  | core h h' hc hJ hν hπ hV hA hB hdeg hv hS =>
    exact h.sameSignedCohomology h' hc hJ hν hπ hV hA hB hdeg R

end SeidelSmith
