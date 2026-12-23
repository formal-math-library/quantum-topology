/-
The framed perverse sheaf and framed Lagrangians.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology.FramedSheaf
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedComparison

/-!
# The framed perverse sheaf and framed Lagrangians

The framed perverse sheaf of a Heegaard splitting is the perverse sheaf of its framed Lagrangians in
every model of the twisted character variety.  Over a field it is that of the pair of Lagrangians of
each marked splitting with the same standard generators.

## Main results

* `FarTopology.SkeinFloer.SurfaceGenerators.exists_isIntersection`: the representation variety.
* `FarTopology.SkeinFloer.SurfaceGenerators.isFramedSheaf_iff`: framed Lagrangians.
* `FarTopology.SkeinFloer.SurfaceGenerators.isFramedSheaf_ofMarking_iff`: marked splittings.
-/

open CharacterVariety FurtherTheory.LagrangianFloer Manifold Matrix Opposite Set TopologicalSpace
  Topology TrivSqZeroExt
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer.SurfaceGenerators

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (T : SurfaceGenerators h)

/-- The base point and the standard generators of framed Lagrangians. -/
abbrev ofFramedLagrangians (L : FramedLagrangians h) : SurfaceGenerators h :=
  ⟨⟨L.basePoint, L.basePoint.2.1⟩, L.generators⟩

/-- **The framed Lagrangians of the handlebodies meet in the representation variety**, whatever
their spin structures. -/
theorem exists_isIntersection
    {L₀ L₁ : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g)}
    (h₀ : L₀.carrier = T.lagrangian U₀ inter_subset_left)
    (h₁ : L₁.carrier = T.lagrangian U₁ inter_subset_right) :
    ∃ j : T.intersection → TwistedCharacterVariety (g + 1),
      IsIntersection ⟨L₀, L₁⟩ j ∧
      ∀ x, ∃ ρ, IsExtension ρ x.1 ∧ j x = TwistedCharacterVariety.mk ρ := by
  obtain ⟨j, hj, hr, hjρ⟩ := FurtherNotions.exists_isEmbedding h T.basePoint T.generators
  refine ⟨j, ⟨hj, hr.trans (congrArg₂ (· ∩ ·) h₀ h₁).symm⟩, fun x => ?_⟩
  obtain ⟨ρ, h2, h3, h4⟩ := FurtherNotions.exists_twistedRep (.refl _) (x := specialAt x.2.1.1.1)
    (Subtype.ext ((commutatorProduct_tupleArray _).symm.trans (commutatorProduct_of_mem x.2.1)))
  exact ⟨ρ, ⟨fun s => congrArg Subtype.val (h2 s), h3, h4⟩,
    hjρ x ρ (fun s => congrArg Subtype.val (h2 s)) h3 h4⟩

/-- The perverse sheaf of the framed Lagrangians of the handlebodies is that of all framed
Lagrangians with the same base point and standard generators. -/
theorem isPerverseSheafOfPair_iff (L : FramedLagrangians h)
    {L₀ L₁ : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g)}
    (h₀ : L₀.carrier = (ofFramedLagrangians L).lagrangian U₀ inter_subset_left)
    (h₁ : L₁.carrier = (ofFramedLagrangians L).lagrangian U₁ inter_subset_right)
    {j : L.intersection → TwistedCharacterVariety (g + 1)} (hj : IsIntersection ⟨L₀, L₁⟩ j)
    (hjρ : ∀ x, ∃ ρ, IsExtension ρ x.1 ∧ j x = TwistedCharacterVariety.mk ρ) (k : Type) [CommRing k]
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k hj K ↔
      FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K := by
  refine FurtherNotions.isPerverseSheafOfPair_framedLagrangians_iff L h₀ h₁ hj
    (fun x ρ h2 h3 h4 => ?_) k K
  obtain ⟨ρ', h5, h6⟩ := hjρ x
  have hx := commutatorProduct_of_mem x.2.1
  rw [h6, matrices_injective (((FurtherNotions.matrices_eq_stabilise_iff hx ρ').2 h5).trans
    ((FurtherNotions.matrices_eq_stabilise_iff hx ρ).2 ⟨h2, h3, h4⟩).symm)]

/-- **The framed perverse sheaf** is the perverse sheaf of all framed Lagrangians with the same base
point and standard generators. -/
theorem isFramedSheaf_ofFramedLagrangians_iff (L : FramedLagrangians h) (k : Type) [CommRing k]
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    IsFramedSheaf k (ofFramedLagrangians L) K ↔
      FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K := by
  refine ⟨fun ⟨L₀, L₁, j, hj, h₀, h₁, hjρ, hK⟩ =>
    (isPerverseSheafOfPair_iff L h₀ h₁ hj hjρ k K).1 hK, fun hK => ?_⟩
  obtain ⟨⟨L₀, h₀⟩, L₁, h₁⟩ := FurtherNotions.exists_spinLagrangian h _ L.generators
  obtain ⟨j, hj, hjρ⟩ := (ofFramedLagrangians L).exists_isIntersection h₀ h₁
  exact ⟨L₀, L₁, j, hj, h₀, h₁, hjρ, (isPerverseSheafOfPair_iff L h₀ h₁ hj hjρ k K).2 hK⟩

/-- The framed perverse sheaf as that of framed Lagrangians with given standard generators. -/
theorem isFramedSheaf_iff (k : Type) [CommRing k]
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))) :
    IsFramedSheaf k T K ↔ FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k
      (FramedLagrangians.ofGenerators h T.basePoint T.generators).isIntersection K :=
  isFramedSheaf_ofFramedLagrangians_iff (.ofGenerators h T.basePoint T.generators) k K

/-! ### Standard generators in place of markings -/

section Words

variable {w₀ w₁ : Fin g → FreeGroup (Fin g ⊕ Fin g)}
  (h₀ : Function.Bijective (FreeGroup.lift fun j => inclusionMap inter_subset_left _
    (T.generators (surfaceClass g (w₀ j)))))
  (h₁ : Function.Bijective (FreeGroup.lift fun j => inclusionMap inter_subset_right _
    (T.generators (surfaceClass g (w₁ j)))))

/-- The marking with the same base point and standard generators, and with given words. -/
abbrev markingOfWords : SplittingMarking g U₀ U₁ :=
  ⟨T.basePoint, T.generators, w₀, w₁, h₀, h₁⟩

/-- The framed perverse sheaf is that of the pair of the marking. -/
theorem isPerverseSheafOfPair_markingOfWords_iff (k : Type) [Field k]
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))) :
    IsFramedSheaf k T K ↔ IsPerverseSheafOfPair (T.markingOfWords h₀ h₁).framedPair k K :=
  (T.isFramedSheaf_iff k K).trans ((FramedLagrangians.ofGenerators h T.basePoint
    T.generators).isPerverseSheafOfPair_markingOfWords_iff h₀ h₁ k K)

end Words

/-- A marking with the same base point and standard generators. -/
abbrev marking : SplittingMarking g U₀ U₁ :=
  T.markingOfWords
    (FurtherTheory.SkeinFloer.exists_words h _ T.generators).choose_spec.choose_spec.1
    (FurtherTheory.SkeinFloer.exists_words h _ T.generators).choose_spec.choose_spec.2

variable (h) in
/-- The base point and the standard generators of a marking. -/
abbrev ofMarking (μ : SplittingMarking g U₀ U₁) : SurfaceGenerators h :=
  ⟨μ.base, μ.surfaceGroup⟩

variable (h) in
/-- The framed perverse sheaf is that of the pair of every marking. -/
theorem isFramedSheaf_ofMarking_iff (μ : SplittingMarking g U₀ U₁) (k : Type) [Field k]
    (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))) :
    IsFramedSheaf k (ofMarking h μ) K ↔ IsPerverseSheafOfPair μ.framedPair k K :=
  (ofMarking h μ).isPerverseSheafOfPair_markingOfWords_iff μ.fst_basis μ.snd_basis k K

/-- Standard generators as a marked splitting. -/
instance : CoeHead (SurfaceGenerators h) (SplittingMarking g U₀ U₁) :=
  ⟨marking⟩

/-- The standard generators of a marked splitting. -/
instance : CoeTail (SplittingMarking g U₀ U₁) (SurfaceGenerators h) :=
  ⟨ofMarking h⟩

/-- The perverse sheaf of a marked splitting is the framed perverse sheaf. -/
instance (μ : SplittingMarking g U₀ U₁) (k : Type) [Field k]
    (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))) :
    CoeTail (IsPerverseSheafOfPair μ.framedPair k K) (IsFramedSheaf k (ofMarking h μ) K) :=
  ⟨(isFramedSheaf_ofMarking_iff h μ k K).2⟩

/-- The rank of the hypercohomology for the marking is the one for the standard generators. -/
instance (k : Type) [Field k] (i : ℤ) (N : ℕ) : CoeTail
    (∀ K : CochainComplex.Plus (T.marking.framedPair.intersection.Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair T.marking.framedPair k K →
        Module.rank k ((ClassicalLanglands.hypercohomology k
          T.marking.framedPair.intersection i).obj K) = (N : Cardinal))
    (∀ K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k)), IsFramedSheaf k T K →
      Module.rank k ((ClassicalLanglands.hypercohomology k T.intersection i).obj K) =
        (N : Cardinal)) :=
  ⟨fun H K hK => H K ((T.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)⟩

/-- The base point, as that of the marking. -/
abbrev base : ↥(U₀ ∩ U₁) :=
  T.marking.base

/-- The pair of Lagrangians of the marking. -/
abbrev framedPair : PairData (SurfaceTuple g) :=
  T.marking.framedPair

/-- The standard generators of the surface in the group of the space. -/
abbrev spaceGenerator (s : Fin g ⊕ Fin g) : FundamentalGroup Y T.base.1 :=
  T.marking.spaceGenerator s

/-- Every point of the intersection is the tuple of values of a representation of the space. -/
theorem exists_rep_of_mem_intersection (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (T : SurfaceGenerators h) (x : T.marking.framedPair.intersection) :
    ∃ η : FundamentalGroup Y T.marking.base.1 →* SL(2, ℂ),
      ∀ s, matrixAt x.1 s = (η (T.marking.spaceGenerator s)).1 :=
  T.marking.exists_rep_of_mem_intersection h x

/-- When the first-order deformations of every representation of the group of the space are
conjugations, a family of charts has an open set of critical points with connected fibres over the
intersection.  (The number of characters is stated for the two names of the base point.) -/
theorem exists_charts_of_rigid (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (T : SurfaceGenerators h)
    (hrig : ∀ (ρ : FundamentalGroup Y T.marking.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y T.marking.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) :
    (characterSet (FundamentalGroup Y T.base.1)).ncard =
      (characterSet (FundamentalGroup Y T.marking.base.1)).ncard ∧
    ∃ (c : ChartFamily T.marking.framedPair) (S : Opens c.crit),
      (∀ x : T.marking.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x) ∧
      IsOpenMap (fun z : S => c.toIntersection z.1) ∧
      ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}) :=
  ⟨rfl, (T.marking.exists_charts_of_rigid h hrig).2⟩

/-- Generators of the stalks of the vanishing cycles on pieces `Z i` of the intersection, in the
degrees `-m i`. -/
def StalkGenerators (k : Type) [Field k] {ι : Type}
    (Z : ι → Opens T.marking.framedPair.intersection) (m : ι → ℕ) : Type :=
  SkeinFloer.StalkGenerators T.marking.framedPair k Z fun i => -(m i : ℤ)

variable {T} in
/-- Generators of the stalks of the vanishing cycles give generators of the cohomology sheaves of
the framed perverse sheaf on the pieces. -/
theorem StalkGenerators.exists_pieceGenerators {k : Type} [Field k] {ι : Type}
    {Z : ι → Opens T.marking.framedPair.intersection} {m : ι → ℕ} (G : T.StalkGenerators k Z m)
    (hcover : ⨆ i, Z i = ⊤) (c : ChartFamily T.marking.framedPair) (S : Opens c.crit)
    (hsurj : ∀ x : T.marking.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x)
    (hopen : IsOpenMap fun z : S => c.toIntersection z.1)
    (hconn : ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}))
    {K : CochainComplex.Plus (T.marking.framedPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsFramedSheaf k T K) :
    ∃ s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤),
      ∀ j, IsPieceGenerator (degreePiece Z (fun i => -(m i : ℤ)) j) (K.obj.homology j) (s j) :=
  SkeinFloer.StalkGenerators.exists_pieceGenerators G hcover c S hsurj hopen hconn
    ((T.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)

/-- Oriented pieces of constant orbit dimension have generators of the stalks. -/
theorem nonempty_stalkGenerators (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (T : SurfaceGenerators h) (k : Type) [Field k]
    (hrig : ∀ (ρ : FundamentalGroup Y T.marking.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y T.marking.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    {ι : Type} (Z : ι → Opens T.marking.framedPair.intersection) (m : ι → ℕ)
    (hd : Pairwise fun a b => Disjoint (Z a) (Z b))
    (hdim : ∀ i, ∀ x ∈ Z i, ∀ η : FundamentalGroup Y T.marking.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (T.marking.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i)
    (hν : ∀ i, (Z i : Set T.marking.framedPair.intersection).Nonempty → ∃ (n : ℕ)
      (e : Fin T.marking.framedPair.halfDim ≃ Fin n ⊕ Fin (m i))
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin (m i)]→ₗ[ℂ] ℂ),
      IsOrientingForm T.marking.framedPair e
        (Subtype.val '' (Z i : Set T.marking.framedPair.intersection)) ν)
    (hpull : ∀ (n l : ℕ) (e : Fin T.marking.framedPair.halfDim ≃ Fin n ⊕ Fin l)
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin l]→ₗ[ℂ] ℂ)
      (c' c : ChartFamily T.marking.framedPair) (f : ChartFamily.Hom c' c) (z : c'.crit)
      (D : OrientedDatum c e ν (f.critMap z)),
      stalkHomologyMap (f.vanishingCyclesPullback k) z (-(l : ℤ)) (D.element k) =
        (D.pullback f).element k) :
    Nonempty (T.StalkGenerators k Z m) :=
  T.marking.nonempty_stalkGenerators h k hrig Z m hd hdim hν hpull

end FarTopology.SkeinFloer.SurfaceGenerators

namespace FurtherTheory.SkeinFloer.LagrangianFloer.FramedLagrangians

open FarTopology.SkeinFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  (h : Manifold3.IsHeegaardSplitting g U₀ U₁)

/-- Framed perverse sheaves exist if perverse sheaves of marked splittings do. -/
theorem exists_isPerverseSheafOfPair_iff (k : Type) [Field k] :
    (∃ (T : SurfaceGenerators h) (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))),
      IsFramedSheaf k T K) ↔
    ∃ (μ : SplittingMarking g U₀ U₁)
      (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
      IsPerverseSheafOfPair μ.framedPair k K :=
  ⟨fun ⟨T, K, hK⟩ => ⟨T.marking, K, (T.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK⟩,
    fun ⟨μ, K, hK⟩ => ⟨.ofMarking h μ, K,
      (SurfaceGenerators.isFramedSheaf_ofMarking_iff h μ k K).2 hK⟩⟩

/-- The ranks for framed perverse sheaves are those for marked splittings. -/
theorem forall_rank_hypercohomology_eq_iff (k : Type) [Field k] (i : ℤ) (N : ℕ) :
    (∀ (T : SurfaceGenerators h)
      (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))), IsFramedSheaf k T K →
        Module.rank k ((ClassicalLanglands.hypercohomology k T.intersection i).obj K) =
          (N : Cardinal)) ↔
    ∀ (μ : SplittingMarking g U₀ U₁)
      (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
      IsPerverseSheafOfPair μ.framedPair k K →
        Module.rank k ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
          (N : Cardinal) :=
  ⟨fun H μ K hK => H (.ofMarking h μ) K
      ((SurfaceGenerators.isFramedSheaf_ofMarking_iff h μ k K).2 hK),
    fun H T K hK => H T.marking K ((T.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)⟩

end FurtherTheory.SkeinFloer.LagrangianFloer.FramedLagrangians

end
