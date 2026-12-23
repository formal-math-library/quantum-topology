/-
Floer cohomology of two submanifolds with a core.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreDegrees
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreStructures

/-!
# Floer cohomology near a core

Let two submanifolds of a Kähler submanifold be exact for a potential, and let them have a core, on
which they are two graded Lagrangian submanifolds.  Then there are regular structures for which
their Floer cohomology is that of the core, up to a shift.

## Main definitions and results

* `SeidelSmith.IsRegularCore`: regular structures for the submanifolds and for the core.
* `SeidelSmith.IsCore.exists_discCohomology_equiv`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis HeegaardFloer Manifold Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι' : Z → E}
  {η' : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {A B : Set E} {a₀ a₁ : E → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {ι : X → F}
  {η : F → F [⋀^Fin d]→ₗ[ℂ] ℂ} {K₀ K₁ : Set F} {b₀ b₁ : F → ℝ} {Ψ : F → ℝ}
  {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V : Set X}

variable (ι' A B a₀ a₁ ι K₀ K₁ b₀ b₁ Ψ) in
/-- The structures `J` on `X` and `J'` on `Z` are tamed and regular, for two submanifolds of `X` and
for their core in `Z`.  They agree on the core, near which all discs stay, and `J` is `i` in the
normal directions.  The degrees of the common points differ by `c`. -/
structure IsRegularCore (J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) (deg' : Z → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) (j : C(Z, X)) (π : X → Z) (a : X → ℂ)
    (V : Set X) (c : ℤ) : Prop extends IsCoreFor J' J j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁) where
  isTamedStructure : ∃ C, IsCompact C ∧ IsTamedStructure ι' C J'
  isRegularFor_core : IsRegularFor J' (ι' ⁻¹' A) (ι' ⁻¹' B)
  hasMaslovDegree : ∀ q, ι' q ∈ A ∩ B → HasMaslovDegree (range ι') (ι' q) (tangent A (ι' q))
    (a₀ (ι' q)) (tangent B (ι' q)) (a₁ (ι' q)) (deg' q)
  isTamedFor : ∃ C, IsCompact C ∧ IsTamedFor ι Ψ C J
  isRegularFor : IsRegularFor J (ι ⁻¹' K₀) (ι ⁻¹' K₁)
  hasAngleDegree : ∀ q, ι q ∈ K₀ ∩ K₁ → HasAngleDegree (range ι) (ι q) (tangent K₀ (ι q)) (b₀ (ι q))
    (tangent K₁ (ι q)) (b₁ (ι q)) (deg q)
  apply_normal : ∀ s x (w : Fin d → ℂ), (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w :
    Fin m → ℂ) = 0 → (J s x w : Fin d → ℂ) = Complex.I • w
  disc_mem : ∀ x ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, ∀ y ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, ∀ u : C(closedBall (0 : ℂ) 1, X),
    IsWhitneyDisk (ι ⁻¹' K₀) (ι ⁻¹' K₁) x y u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      ∀ z, u z ∈ V
  degree_eq : ∀ ζ, j ζ ∈ V → deg (j ζ) = deg' ζ + c

/-- **The Floer cohomology of two submanifolds with a core** is that of the core, up to a shift. -/
theorem IsCore.exists_discCohomology_equiv (h : IsCore m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hι' : IsKahlerEmbedding (d := m) ι') (hη' : IsVolumeFormOn (range ι') η')
    (hA : IsGradedLagrangian (range ι') η' A a₀) (hB : IsGradedLagrangian (range ι') η' B a₁)
    (hcA : IsCompact A) (hcB : IsCompact B) (ht' : ∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η) (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Ψ y v)
    (hK₀ : HigherBord.IsSubmanifold d K₀) (hK₁ : HigherBord.IsSubmanifold d K₁)
    (hr₀ : K₀ ⊆ range ι) (hr₁ : K₁ ⊆ range ι) (he₀ : IsExactFor Ψ K₀) (he₁ : IsExactFor Ψ K₁)
    (hg₀ : IsGrading η K₀ b₀) (hg₁ : IsGrading η K₁ b₁)
    (ht : ∀ y ∈ K₀ ∩ K₁, tangent K₀ y ⊓ tangent K₁ y = ⊥)
    (hjA : ∀ ζ, ι (j ζ) ∈ K₀ ↔ ι' ζ ∈ A) (hjB : ∀ ζ, ι (j ζ) ∈ K₁ ↔ ι' ζ ∈ B)
    (hi : ∀ ζ, ι' ζ ∈ A ∩ B → ∀ v : Fin d → ℂ,
      differentialAt (d := d) ι (j ζ) v ∈ tangent K₀ (ι (j ζ)) →
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) v : Fin m → ℂ) = 0 →
          Complex.I • differentialAt (d := d) ι (j ζ) v ∈ tangent K₁ (ι (j ζ)))
    {α₀ α₁ : ℝ} {c : ℤ} (hc : (c : ℝ) = α₁ - α₀ + 1)
    (hb₀ : ∀ ζ, ι' ζ ∈ A → |b₀ (ι (j ζ)) - (a₀ (ι' ζ) + α₀)| < 1 / 4)
    (hb₁ : ∀ ζ, ι' ζ ∈ B → |b₁ (ι (j ζ)) - (a₁ (ι' ζ) + α₁)| < 1 / 4)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {Θ : F → G} (hΘ : Differentiable ℂ Θ)
    {R : ℝ} (hRV : ∀ x, ‖Θ (ι x)‖ ≤ R → x ∈ V) (hR₀ : ∀ y ∈ K₀, ‖Θ y‖ < R)
    (hR₁ : ∀ y ∈ K₁, ‖Θ y‖ < R) :
    ∃ (J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) (deg' : Z → ℤ)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ),
      IsRegularCore ι' A B a₀ a₁ ι K₀ K₁ b₀ b₁ Ψ J' deg' J deg j π a V c ∧
      ∀ k : ℤ, Nonempty (DiscCohomology J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg (k + c) ≃ₗ[ZMod 2]
        DiscCohomology J' (ι' ⁻¹' A) (ι' ⁻¹' B) deg' k) := by
  have : T2Space X := hι.1.isEmbedding.t2Space
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hs := hι.1.contMDiff
  obtain ⟨deg', hdeg'⟩ := exists_maslovDegree hι' hA hB ht'
  obtain ⟨J', C', J, C, hC', hreg, hoff, hC, hCO, hJ, hcore, hker⟩ := h.exists_isCoreFor hι' hA hB
    hcA hcB ht' hι hΨ hpos (fun ζ hζ => h.subset_fst ((hjA ζ).2 hζ.1)) (O := {x | ‖Θ (ι x)‖ < R})
    (isOpen_lt (hΘ.continuous.comp hs.continuous).norm continuous_const)
    fun ζ hζ => hR₀ _ ((hjA ζ).2 hζ.1)
  have hA' : j ⁻¹' (ι ⁻¹' K₀) = ι' ⁻¹' A := ext hjA
  have hB' : j ⁻¹' (ι ⁻¹' K₁) = ι' ⁻¹' B := ext hjB
  -- the common points
  have hdeg : ∀ x ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, HasAngleDegree (range ι) (ι x) (tangent K₀ (ι x))
      (b₀ (ι x)) (tangent K₁ (ι x)) (b₁ (ι x)) (deg' (π x) + c) := by
    intro x hx
    obtain ⟨ζ, rfl⟩ := (h.mem_range x hx.1 x hx.2 rfl).1
    have hζ : ι' ζ ∈ A ∩ B := ⟨(hjA ζ).1 hx.1, (hjB ζ).1 hx.2⟩
    rw [h.apply_section ζ (h.subset_fst hx.1)]
    refine h.hasAngleDegree hι' hA.2.1 hB.2.1 hA.1 hB.1 hι hK₀ hK₁ hr₀ hr₁ hg₀ hg₁ hjA hjB hζ
      (ht _ hx) (hi ζ hζ) (hdeg' ζ hζ) ?_
    have h0 := abs_lt.1 (hb₀ ζ hζ.1)
    have h1 := abs_lt.1 (hb₁ ζ hζ.2)
    rw [hc, abs_lt]
    constructor <;> linarith
  -- discs stay near the core
  have hV : ∀ x ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, ∀ y ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, ∀ u : C(closedBall (0 : ℂ) 1, X),
      IsWhitneyDisk (ι ⁻¹' K₀) (ι ⁻¹' K₁) x y u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
        ∀ z, u z ∈ V := by
    intro x _ y _ u hw hu z
    have hd : ∀ p : X, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, G) (Θ ∘ ι) p
        (((fderiv ℂ Θ (ι p)).restrictScalars ℝ).comp (differentialAt (d := d) ι p)) := fun p =>
      ((hΘ (ι p)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p
        ((hs p).mdifferentiableAt (by simp)).hasMFDerivAt
    refine hRV _ (norm_disc_le hd (fun p v => ?_) hu.1 (fun z hz hRz => (hu.2 z hz).trans ?_)
      (fun z hz => ?_) z)
    · exact (congrArg (fderiv ℂ Θ (ι p)) (hι.2.2 p v)).trans ((fderiv ℂ Θ (ι p)).map_smul _ _)
    · rw [hJ.eq_complexStructure _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ fun hp =>
        lt_asymm hRz (hCO hp)]
    · rcases le_total 0 (z : ℂ).re with h0 | h0
      · exact (hR₀ _ (hw.2.2.1 z hz h0)).le
      · exact (hR₁ _ (hw.2.2.2 z hz h0)).le
  have hT := isStraightPair_preimage hι hK₀ hK₁ hr₀ hr₁ ht
  have hJT := hJ.isTamedPath hι hΨ hpos hK₀ hK₁ he₀ he₁
  have hν := isPhasedPair_pullbackVolume hι hη hg₀ hg₁
  have hbasis : ∀ x ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      StripIndex.IsEndBasis (ι ⁻¹' K₀) (ι ⁻¹' K₁) x B θ ∧
        StripIndex.degree (b₀ ∘ ι) (b₁ ∘ ι) θ x = (deg' (π x) + c : ℤ) := by
    intro x hx
    obtain ⟨d', e, α, he, hs, hα, hΛ₀, hΛ₁, hk⟩ := hdeg x hx
    exact exists_isEndBasis_of_angles hι hK₀ hK₁ hr₀ hr₁ hx he hs hα hΛ₀ hΛ₁ hk
  have hind : HasIndices J' (j ⁻¹' (ι ⁻¹' K₀)) (j ⁻¹' (ι ⁻¹' K₁)) deg' := by
    rw [hA', hB']
    exact hasIndices_of_isRegularPath hι' hη' hA hB hreg hdeg'
  have hc' : ∀ ζ, j ζ ∈ ι ⁻¹' K₀ ∩ ι ⁻¹' K₁ → deg' (π (j ζ)) + c = deg' ζ + c := fun ζ hζ => by
    rw [h.apply_section ζ (h.subset_fst hζ.1)]
  have hX := (isFloerPath_complexStructurePath hι).1
  refine ⟨J', deg', J, fun x => deg' (π x) + c, ⟨hcore, ⟨C', hC', hreg.1.1, fun s hs p v hv =>
      (hreg.1.2.1 s hs p v v).2 hv, hoff⟩, hreg.2.2, hdeg', ⟨C, hC, hJ⟩, fun x hx y hy φ u hu =>
      (hcore.hasIndices hreg.1.1 hT hJT hX hν hbasis hind hc' hV x hx y hy φ u hu).1, hdeg, hker,
    hV, fun ζ hζ => by rw [h.apply_section ζ hζ]⟩, fun k => ?_⟩
  have h1 := hcore.nonempty_discCohomology_equiv hreg.1.1 hT hJT hX hν hbasis hind hc' hV k
  rwa [hA', hB'] at h1

end SeidelSmith
