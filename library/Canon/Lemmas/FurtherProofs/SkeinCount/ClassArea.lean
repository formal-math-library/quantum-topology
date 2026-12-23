/-
The area of a curve is determined by its class.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.SolidTorus
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# The area of a class

The areas of the curves with boundary on a Lagrangian are the values of a homomorphism on the
relative classes.

## Main results

* `SkeinCount.exists_area_hom`: the homomorphism.
* `SkeinCount.exists_area_conifold`: the resolved conifold and a Lagrangian solid torus.
-/

open AlgebraicTopology Set SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The manifold `M` is a **smooth retract** of an open subset of a vector space. -/
def IsSmoothRetract {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (κ : M → W) (O : Set W) (ρ : W → M),
    ContMDiff I 𝓘(ℝ, W) ∞ κ ∧ IsOpen O ∧ ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O ∧ (∀ x, κ x ∈ O) ∧
      ∀ x, ρ (κ x) = x

/-- A singular chain is carried by a set when its simplices lie in the set. -/
theorem mem_singularChainsIn_iff_range {Y : Type} [TopologicalSpace Y] {L : Set Y} {k : ℕ}
    {y : singularChain Y k} :
    y ∈ singularChainsIn Y L k ↔ ∀ τ ∈ (schainEquiv Y k y).support, range τ ⊆ L := by
  rw [← smallSupp_schainEquiv_iff]
  simp [SmallSupp, IsSmall]

/-- A chain of class zero is a boundary plus a chain in the subset. -/
theorem relativeClass_eq_zero_of_relChainClass {Y : Type} [TopologicalSpace Y] {L : Set Y}
    {z : singularChain Y 2} (hz : singularChainBoundary Y 2 z ∈ singularChainsIn Y L 1)
    (h : relChainClass L 2 z = 0) : relativeClass L (schainEquiv Y 2 z) = 0 := by
  obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (d := 1) hz (by simp)
    (h.trans relChainClass_zero.symm)
  refine (relativeClass_eq_zero_iff _ ?_).2 ⟨schainEquiv Y 3 (-w), schainEquiv Y 2 (-u), ?_,
    mem_singularChainsIn_iff_range.1 (neg_mem hu)⟩
  · rw [← schainEquiv_boundary]
    exact mem_singularChainsIn_iff_range.1 hz
  · rw [← schainEquiv_boundary, ← map_add, map_neg, hw]
    congr 1
    abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A fundamental cycle of a surface is homologous, relative to the boundary, to a smooth chain that
computes the integrals of two-forms. -/
theorem exists_smooth_homologousRel {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle o z) :
    ∃ c : Manifold.SmoothSimplex (𝓡∂ 2) S 2 →₀ ℤ,
      HomologousRel ((𝓡∂ 2).boundary S) z (Manifold.toSingularChain 2 c) ∧
      ∀ β : (y : S) → TangentSpace (𝓡∂ 2) y [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡∂ 2) β →
        Manifold.integral (𝓡∂ 2) o β = Manifold.chainIntegral (𝓡∂ 2) β c := by
  have : IsManifold (𝓡∂ (1 + 1)) ∞ S := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S)
  exact StatementNotions.exists_smooth_homologousRel_boundary (m := 1) hz

omit [FiniteDimensional ℝ E] in
/-- The area of a curve is that of a smooth chain of the same class. -/
theorem exists_smoothChain_of_hasClass {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {L : Set X}
    {u : S → X} {A : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hA : HasClass L u A)
    {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm 𝓘(ℝ, E) τ) :
    ∃ c : Manifold.SmoothSimplex 𝓘(ℝ, E) X 2 →₀ ℤ,
      singularChainBoundary X 2 (Manifold.toSingularChain 2 c) ∈ singularChainsIn X L 1 ∧
      relChainClass L 2 (Manifold.toSingularChain 2 c) = A ∧
      Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
        (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u τ) = Manifold.chainIntegral 𝓘(ℝ, E) τ c := by
  obtain ⟨_, hL, z, hz, rfl⟩ := hasClass_iff.1 hA
  obtain ⟨c, hc, hint⟩ := exists_smooth_homologousRel hz
  have hz' := push_mem hu.continuous hL hz
  have hp := hc.push ⟨u, hu.continuous⟩ hL
  rw [← Manifold.toSingularChain_pushChain hu] at hp
  exact ⟨Manifold.pushChain hu 2 c, Manifold.boundary_mem_of_homologousRel hp hz',
    (relChainClass_eq_of_homologousRel (n := 2) hz' hp).symm,
    (hint _ (hτ.pullback hu)).trans (Manifold.chainIntegral_pushChain hu _ c).symm⟩

/-- **The area of a curve is determined by its class**, and it is additive in the class. -/
theorem exists_area_hom (σ : SymplecticForm 𝓘(ℝ, E) X) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : IsSmoothRetract I M) {i : M → X} (hi : Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, E) i)
    (h0 : Manifold.pullback I 𝓘(ℝ, E) i σ.toFun = 0) {L : Set X} (hL : range i = L) :
    ∃ a : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2 →+ ℝ,
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (u : S → X) (A),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u → HasClass L u A →
          Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
            (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ.toFun) = a A := by
  subst hL
  obtain ⟨hσ, hdσ⟩ := StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ
  obtain ⟨V, _, _, ι, U, r, hι, hU, hr, hmem, hrι⟩ := hX
  obtain ⟨W, _, _, κ, O, ρ, hκ, hO, hρ, hmem', hρκ⟩ := hM
  -- the chains with boundary on the Lagrangian
  let Z : Submodule ℤ (Manifold.SmoothSimplex 𝓘(ℝ, E) X 2 →₀ ℤ) :=
    (singularChainsIn X (range i) 1).comap
      (singularChainBoundary X 2 ∘ₗ Manifold.toSingularChain 2)
  let Φ : Z →+ relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 :=
    AddMonoidHom.mk' (fun c => relChainClass (range i) 2 (Manifold.toSingularChain 2 c.1))
      fun c d => by
        rw [Submodule.coe_add, map_add]
        exact relChainClass_add (n := 2) c.2 d.2
  obtain ⟨a, ha⟩ := StatementNotions.CurveArea.exists_comp_eq Φ
    ((Manifold.chainIntegral 𝓘(ℝ, E) σ.toFun).comp Z.subtype).toAddMonoidHom fun c hc => by
      refine StatementNotions.CurveArea.chainIntegral_eq_zero_of_relativeClass_eq_zero hi hι hU hr
        hmem hrι hκ hO hρ hmem' hρκ hσ hdσ h0 ?_ ?_
      · rw [← Manifold.schainEquiv_toSingularChain, ← schainEquiv_boundary]
        exact mem_singularChainsIn_iff_range.1 c.2
      · rw [← Manifold.schainEquiv_toSingularChain]
        exact relativeClass_eq_zero_of_relChainClass c.2 hc
  refine ⟨a, fun S _ _ _ _ u A hu hA => ?_⟩
  obtain ⟨c, hc, rfl, h⟩ := exists_smoothChain_of_hasClass hu hA hσ
  exact h.trans (DFunLike.congr_fun ha ⟨c, hc⟩).symm

omit [FiniteDimensional ℝ E] in
/-- Vector spaces are smooth retracts of themselves. -/
theorem isSmoothRetract_self : IsSmoothRetract 𝓘(ℝ, E) E :=
  ⟨E, _, _, id, univ, id, contMDiff_id, isOpen_univ, contMDiffOn_id, fun _ => trivial, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Open subsets of vector spaces are smooth retracts of themselves. -/
theorem isSmoothRetract_opens {U : TopologicalSpace.Opens E} [Nonempty U] :
    IsSmoothRetract 𝓘(ℝ, E) U := by
  classical
  let ρ : E → U := fun x => if h : x ∈ U then ⟨x, h⟩ else Classical.arbitrary U
  have h : ∀ x : U, ρ x = x := fun x => dif_pos x.2
  refine ⟨E, _, _, Subtype.val, U, ρ, contMDiff_subtype_val, U.isOpen, fun x hx => ?_, fun x => x.2,
    h⟩
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U)).1
    (contMDiffAt_id.congr_of_eventuallyEq (.of_forall h))).contMDiffWithinAt

/-- The circle is a smooth retract of an open subset of the plane. -/
theorem isSmoothRetract_circle : IsSmoothRetract (𝓡 1) Circle := by
  obtain ⟨O, ρ, hO, hρ, hmem, h⟩ := StatementNotions.CurveArea.exists_torusRetraction
  refine ⟨ℂ, _, _, fun x => (x : ℂ), {z | (z, 0) ∈ O}, fun z => (ρ (z, 0)).1,
    Manifold.contMDiff_circle_coe, hO.preimage (by fun_prop), ?_, fun x => hmem (x, 0),
    fun x => congrArg Prod.fst (h (x, 0))⟩
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun z : ℂ => (z, (0 : ℂ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact contMDiff_fst.comp_contMDiffOn (hρ.comp h1.contMDiffOn fun z hz => hz)

variable {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {i : thickening Homfly.Annulus.region → X}

/-- **The area of a curve in the resolved conifold** with boundary on a Lagrangian solid torus is
determined by its class, and it is additive in the class. -/
theorem exists_area_conifold (σ : SymplecticForm 𝓘(ℝ, E) X)
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = ConifoldTransition.resolvedConifold)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (h0 : Manifold.pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0) :
    ∃ a : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℝ,
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (u : S → X) (A),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u → HasClass (range i) u A →
          Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
            (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ.toFun) = a A := by
  obtain ⟨c, hc⟩ := exists_annulusHomotopyEquiv
  have : Nonempty (thickening Homfly.Annulus.region) := ⟨c.invFun 1⟩
  have : Nonempty X := ⟨i (c.invFun 1)⟩
  obtain ⟨U, r, hU, hr, hmem, hre⟩ := StatementNotions.CurveArea.exists_conifoldRetraction
    he.isEmbedding he.contMDiff (fun x => he.isImmersion.injective_mfderiv (by simp) x) hr
  have hX : IsSmoothRetract 𝓘(ℝ, E) X := ⟨_, _, _, e, U, r, he.contMDiff, hU, hr, hmem, hre⟩
  have hM : IsSmoothRetract (𝓡 3) (thickening Homfly.Annulus.region) := isSmoothRetract_opens
  have hi' : Manifold.IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i := ⟨hi.isEmbedding, hi.contMDiff,
      fun x => hi.isImmersion.injective_mfderiv (by simp) x⟩
  exact exists_area_hom σ hX hM hi' h0 rfl

end SkeinCount
