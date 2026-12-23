import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Signs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CoreDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.FiniteMembers

/-!
# Cohomology with dots along the steps between pairs

Diffeomorphisms that carry the discs of a pair of products of spheres carry its Floer cohomology
with dots, and the core of two submanifolds has theirs.

## Main results

* `SeidelSmith.IsSpherePair.ae_finite_rigidMembers`: finitely many discs satisfy a condition.
* `SeidelSmith.IsSpherePair.hasDots_of_intertwinesOn`: diffeomorphisms.
* `SeidelSmith.IsPotentialPair.hasDots`: cores.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer MeasureTheory Set TopologicalSpace
open FarFloer.Sutured (restrictPath inclMap)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {ι : M → E} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}

/-- For almost every value, finitely many isolated discs of a pair satisfy a condition. -/
theorem IsSpherePair.ae_finite_rigidMembers (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
    (P : PointCondition d M) (hP : ∀ c, IsClosed (P.fibre c)) :
    ∀ᵐ c : ℂ, ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, ∀ y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
      (P.rigidMembers J (ι ⁻¹' L₀) (ι ⁻¹' L₁) c x y).Finite := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  obtain ⟨θ, gα, gβ, K', hconf⟩ := exists_isConfinedPair_of_pos h.isKahlerEmbedding h.isTamedPath
    hJ.pos hK hJ.eq_complexStructure h.isGradedLagrangian_fst h.isGradedLagrangian_snd
    h.isCompact_fst h.isCompact_snd h.inf_eq_bot
  exact hconf.ae_finite_rigidMembers h.hasIndices P hP

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] in
/-- Only the degrees of the common points matter. -/
theorem HasDots.congr {F : Type} [Field F] {Tα Tβ : Set M} {deg deg' : M → ℤ} {m : ℕ}
    {H : Fin m → PointCondition d M} {V : DottedSpace F} (h : HasDots F J Tα Tβ deg H V)
    (hd : ∀ x ∈ Tα ∩ Tβ, deg x = deg' x) : HasDots F J Tα Tβ deg' H V := by
  have hs (k : ℤ) : {x : ↥(Tα ∩ Tβ) | deg x = k} = {x : ↥(Tα ∩ Tβ) | deg' x = k} :=
    Set.ext fun x => by rw [mem_ofPred, mem_ofPred, hd x x.2]
  exact ⟨h.nonempty, by simpa only [hs] using h.exists_isClassMap, h.dot_eq_zero⟩

section Diffeomorph

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (Fin d → ℂ) M']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'} {deg' : M' → ℤ}
  {m : ℕ} {H : Fin m → PointCondition d M'} {F : Type} [Field F] {V : DottedSpace F}

/-- **Diffeomorphisms that carry the discs** of a pair, on an open part that contains them, to those
of two subsets keep the cohomology with dots. -/
theorem IsSpherePair.hasDots_of_intertwinesOn (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
    (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') {O : Set M} (hO : IsOpen O)
    (hJ : IntertwinesOn e O J J') (hLO : ι ⁻¹' L₀ ∪ ι ⁻¹' L₁ ⊆ O)
    (hc : ContainsDiscs J (ι ⁻¹' L₀) (ι ⁻¹' L₁) O) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    {Tα Tβ : Set M'} (hα : e '' (ι ⁻¹' L₀) = Tα) (hβ : e '' (ι ⁻¹' L₁) = Tβ)
    (hc' : ContainsDiscs J' Tα Tβ (e '' O))
    (hdeg : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, deg' (e x) = deg x)
    (hfin' : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J' Tα Tβ x y).Finite)
    (hne : Nonempty (CoherentOrientation {J'} Tα Tβ)) (hH : ∀ k c, IsClosed ((H k).fibre c))
    (hV : HasDots F J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg (fun k => (H k).comap e.contMDiff) V) :
    HasDots F J' Tα Tβ deg' H V := by
  subst hα hβ
  have : T2Space M := h.isKahlerEmbedding.1.isEmbedding.t2Space
  have h := h.congr hdeg
  have hV := hV.congr fun x hx => (hdeg x hx).symm
  let U : Opens M := ⟨O, hO⟩
  have hJU := isAlmostComplexPath_restrictPath U h.isTamedPath.1
  have hj := containsStrips_inclMap U h.isTamedPath.1
    (inter_subset_left.trans (subset_union_left.trans hLO)) hc h.finite_rigidStrips
  have hj' := containsStrips_opens e U hJ hJ'
    (fun x hx => image_mono (subset_union_left.trans hLO) hx.1) hc' hfin'
  have hfin := fun k => hj.ae_finite_rigidMembers (h.ae_finite_rigidMembers
    ((H k).comap e.contMDiff) fun c => (hH k c).preimage e.continuous)
  have hi := h.hasIndices.opens h.isStraightPair h.isTamedPath U
  have hVU := hj.hasDots_preimage (deg := fun x => deg' (e x)) hJU hi hfin
    (h.exists_differsAtGenerators_opens U hLO) hV
  have hs (A : Set M) : (⟨fun z => e z, e.continuous.comp continuous_subtype_val⟩ : C(U, M')) ⁻¹'
      (e '' A) = ((↑) : U → M) ⁻¹' A :=
    congrArg (((↑) : U → M) ⁻¹' ·) (e.injective.preimage_image A)
  have key := hj'.hasDots (deg := deg') (h := H) (V := V) hJU
  rw [hs, hs] at key
  exact key hi hfin hne hVU

end Diffeomorph

section Core

variable {Y Z X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  {m n' : ℕ} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {η' : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {μ : Y → Y [⋀^Fin d]→ₗ[ℂ] ℂ} {Ψ : Y → ℝ} {κ : Z → E} {ι : X → Y}
  {A B : Set E} {K₀ K₁ : Set Y} {b₀ b₁ : Y → ℝ} {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg' : Z → ℤ} {deg : X → ℤ} {j : C(Z, X)} {π : X → Z}
  {a : X → ℂ} {V : Set X} {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)} {c : ℤ}

/-- **The cohomology with dots of the core** of two submanifolds that are exact for a potential is
theirs. -/
theorem IsPotentialPair.hasDots (h : IsPotentialPair n' μ Ψ K₀ b₀ K₁ b₁ ι J deg)
    (h' : IsSpherePair n η' A a₀ B a₁ κ J' deg') (hC : IsCore m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hJ : IsCoreFor J' J j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hν : IsCoreFrame m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁) ν)
    (hπ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (w : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w : Fin m → ℂ) = 0 → J s x w = Complex.I • w)
    (hV : ContainsDiscs J (ι ⁻¹' K₀) (ι ⁻¹' K₁) V) (hA : ∀ ζ, ι (j ζ) ∈ K₀ ↔ κ ζ ∈ A)
    (hB : ∀ ζ, ι (j ζ) ∈ K₁ ↔ κ ζ ∈ B) (hdeg : ∀ ζ, κ ζ ∈ A ∩ B → deg (j ζ) = deg' ζ + c)
    {l : ℕ} {H : Fin l → PointCondition d X} (hH : ∀ k z, IsClosed ((H k).fibre z)) {F : Type}
    [Field F] {U : DottedSpace F} (hU : HasDots F J' (κ ⁻¹' A) (κ ⁻¹' B) deg'
      (fun k => (H k).comap hJ.isSmoothEmbedding.contMDiff) U) :
    HasDots F J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg H (U.shift c) := by
  have hA' : j ⁻¹' (ι ⁻¹' K₀) = κ ⁻¹' A := ext hA
  have hB' : j ⁻¹' (ι ⁻¹' K₁) = κ ⁻¹' B := ext hB
  have hι := h.isKahlerEmbedding
  have : T2Space X := hι.1.isEmbedding.t2Space
  have : T2Space Z := h'.isKahlerEmbedding.1.isEmbedding.t2Space
  -- the core
  have hind' := h'.hasIndices
  have hT' := h'.isStraightPair
  have hJt' := h'.isTamedPath
  have hfin' := h'.finite_rigidStrips
  have hfin := fun k => h'.ae_finite_rigidMembers ((H k).comap hJ.isSmoothEmbedding.contMDiff)
    fun z => (hH k z).preimage j.continuous
  let W : Opens Z := ⟨j ⁻¹' V, hC.isOpen.preimage j.continuous⟩
  have hAW : κ ⁻¹' A ∪ κ ⁻¹' B ⊆ W := by
    rw [← hA', ← hB']
    exact union_subset (fun _ h => hC.subset_fst h) fun _ h => hC.subset_snd h
  have hu' := h'.exists_differsAtGenerators_opens W hAW
  have hne := h'.nonempty_fst
  rw [← hA'] at hne
  rw [← hA', ← hB'] at hind' hT' hJt' hfin' hfin hAW hu' hU
  -- the part of the core near the submanifolds
  have hj := containsStrips_inclMap W hJt'.1 (inter_subset_left.trans
    (subset_union_left.trans hAW)) (hJ.containsDiscs_preimage hV) hfin'
  have hfinW := fun k => hj.ae_finite_rigidMembers (hfin k)
  have hUW := hj.hasDots_preimage (isAlmostComplexPath_restrictPath W hJt'.1)
    (hind'.opens hT' hJt' W) hfinW hu' hU
  -- the systems that come from the product with `ℂ^2`
  obtain ⟨o₀⟩ := h.nonempty_coherentOrientation_prod
  obtain ⟨o, o', ho⟩ := hJ.exists_sameComplex h.hasIndices hind'
    (isAlmostComplexPath_complexStructurePath hι) h.isStraightPair h.isTamedPath hT' hJt' hV
    (fun ζ hζ => hdeg ζ ⟨(hA ζ).1 hζ.1, (hB ζ).1 hζ.2⟩) hC hν hπ hfin' (W := W) rfl
    (hC.add_four_eq hne ▸ joinSplitting m 4) o₀ H hfinW F
  refine hUW.of_sameComplex ⟨o⟩ fun o₁ => ⟨o', ?_⟩
  obtain ⟨f, hf⟩ := h.exists_differsAtGenerators o o₁
  have key := (SameComplex.of_differsAtGenerators (F := F) (deg := deg) (h := H) hf
    h.isTamedPath.1).symm.trans ho
  rwa [neg_zero, add_zero] at key

end Core

end SeidelSmith
