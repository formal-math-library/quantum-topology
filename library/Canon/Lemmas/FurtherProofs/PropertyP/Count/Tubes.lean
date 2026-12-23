/-
Regions for the paths of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.EndRegions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion

/-!
# Regions for the paths of insertions

To compare two families of insertions on a twisted space, one needs two systems of regions for the
paths, such that every point far from the surfaces lies in at most one of all these regions.

## Main definitions

* `FurtherProofs.PropertyP.quietConnections X E₀ T T'`: the connections of energy at most `E₀`
  which solve the equation without perturbation between the times `T` and `T'`.
* `FurtherProofs.PropertyP.IsTubeSystem X W L D O E₀ T T'`: regions with loops for them.
* `FurtherProofs.PropertyP.Insertions.HasTubes`: insertions whose regions contain such loops.

## Main result

* `FurtherProofs.PropertyP.IsFreePart.exists_isTubeSystem`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable (X : TwistedSpace)

/-- The connections of energy at most `E₀` which are anti-self-dual at the times between `T` and
`T'`. -/
def quietConnections (E₀ T T' : ℝ) : Set (Fin 4 → X → ℍ[ℝ]) :=
  {A | IsConnection (𝓡 4) pairTwist A ∧
    Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame) ∧
    ∫ x, energyDensity X.isLocalFrameOn A x ∂frameVolume X.frame ≤ E₀ ∧
    ∀ x, X.time x ∈ Icc T T' → ∀ i, selfDualCurvature X.isLocalFrameOn A i x = 0}

/-- Connected regions `O i` before the time `T'`, disjoint off the sets `D i`, with loops for the
connections of energy at most `E₀` which are anti-self-dual between `T` and `T'`. -/
structure IsTubeSystem {ι : Type*} (W : Set X) (L D O : ι → Set X) (E₀ T T' : ℝ) : Prop
    extends IsRegionSystem (Fin 2 → ℤˣ) W L D O where
  lt (i : ι) {x : X} : x ∈ O i → X.time x < T'
  hasLoops (i : ι) : HasLoops X.frame pairTwist (quietConnections X E₀ T T') (O i)

variable {X}

theorem quietConnections_mono {E₀ E₁ T T₁ T₁' T' : ℝ} (hE : E₀ ≤ E₁) (hT : T ≤ T₁)
    (hT' : T₁' ≤ T') : quietConnections X E₀ T T' ⊆ quietConnections X E₁ T₁ T₁' := fun _ hA =>
  ⟨hA.1, hA.2.1, hA.2.2.1.trans hE, fun x hx => hA.2.2.2 x ⟨hT.trans hx.1, hx.2.trans hT'⟩⟩

theorem HasLoops.mono {S S' : Set (Fin 4 → X → ℍ[ℝ])} {O : Set X}
    (h : HasLoops X.frame pairTwist S O) (hS : S' ⊆ S) : HasLoops X.frame pairTwist S' O := by
  obtain ⟨n, y, g, c, hc, h1⟩ := h
  exact ⟨n, y, g, c, hc, fun A hA => h1 A (hS hA)⟩

/-- The regions of the insertions lie before the time `T'`, each point is in at most three of them,
and they contain connected parts `O i` with loops for the connections of energy at most `E₀` which
are anti-self-dual between `T` and `T'`, and with compact parts `L i` of the domains. -/
structure Insertions.HasTubes {ι κ : Type} (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ)
    (O L : ι → Set X) (E₀ T T' : ℝ) : Prop where
  smul_mem_region (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.region i → g • x ∈ C.region i
  smul_mem_domain (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.domain i → g • x ∈ C.domain i
  ncard_le (x : X) : {i | x ∈ C.region i}.ncard ≤ 3
  lt (i : ι) {x : X} : x ∈ C.region i → X.time x < T'
  isOpen (i : ι) : IsOpen (O i)
  isConnected (i : ι) : IsConnected (O i)
  smul_mem (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ O i → g • x ∈ O i
  subset (i : ι) : O i ⊆ C.region i
  base_mem (i : ι) : C.base i ∈ O i
  hasLoops (i : ι) : HasLoops X.frame pairTwist (quietConnections X E₀ T T') (O i)
  isCompact (i : ι) : IsCompact (L i)
  subset_inter (i : ι) : L i ⊆ O i ∩ C.domain i

/-- **Two systems of regions** in a free part, with loops for connections of bounded energy, which
meet only in the sets `D i`. -/
theorem IsFreePart.exists_isTubeSystem (hX : X.IsConnected)
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {W : Set X} (hW : IsFreePart X P W)
    {ι : Type*} [Finite ι] {L D L' U : ι → Set X} (hL : ∀ i, IsCompact (L i))
    (hLD : ∀ i, L i ⊆ D i) (hD : ∀ i, IsOpen (D i)) (hDW : ∀ i, D i ⊆ W)
    (hDG : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ D i, g • x ∈ D i) (hL' : ∀ i, IsCompact (L' i))
    (hLU : ∀ i, L' i ⊆ U i) (hU : ∀ i, IsOpen (U i)) (hUD : ∀ i, U i ⊆ D i)
    (hUG : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ U i, g • x ∈ U i) (E₀ T : ℝ) :
    ∃ (O R : ι → Set X) (T' : ℝ), T ≤ T' ∧ IsTubeSystem X W L D O E₀ T T' ∧
      IsTubeSystem X W L' U R E₀ T T' ∧
        Pairwise fun i j => Disjoint ((O i ∪ R i) \ D i) ((O j ∪ R j) \ D j) := by
  obtain ⟨T₀, hT₀⟩ := hW.exists_subset
  have hne : W.Nonempty := by
    have h0 := le_max_right T₀ 0
    refine ⟨(X.ends ⟨0, hX.1⟩).toFun (max T₀ 0 + 1, 0), hT₀ ?_⟩
    show T₀ < X.time _
    rw [X.isEndSystem.height _ _ _ (by linarith)]
    linarith [le_max_left T₀ 0]
  obtain ⟨O, T', hO, h⟩ := X.isEndSystem.toIsTorusTime.exists_isRegionSystem X.isLocalFrameOn
    X.isTwist hasNoInvariants_pairTwist ⟨0, hX.1⟩ hW.isOpen ⟨hne, hW.isPreconnected⟩
    (fun g x => hW.smul_mem g) hT₀ (L := Sum.elim L L') (D := Sum.elim D U)
    (Sum.forall.2 ⟨hL, hL'⟩) (Sum.forall.2 ⟨hLD, hLU⟩) (Sum.forall.2 ⟨hD, hU⟩)
    (Sum.forall.2 ⟨hDW, fun i => (hUD i).trans (hDW i)⟩) (Sum.forall.2 ⟨hDG, hUG⟩) E₀ T
  have hloops : ∀ s, HasLoops X.frame pairTwist (quietConnections X E₀ T (max T T')) (O s) :=
    fun s => HasLoops.mono (h s).2 (quietConnections_mono le_rfl le_rfl (le_max_right T T'))
  have hlt : ∀ s, ∀ x ∈ O s, X.time x < max T T' := fun s x hx =>
    ((h s).1 x hx).trans_le (le_max_right _ _)
  refine ⟨fun i => O (.inl i), fun i => O (.inr i), max T T', le_max_left _ _,
    ⟨⟨fun i => hO.isOpen _, fun i => hO.isConnected _, fun i g x => hO.smul_mem _ g,
      fun i => hO.isCompact_closure _, fun i => hO.closure_subset _, fun i => hO.subset (.inl i),
      fun hij => hO.disjoint (Sum.inl_injective.ne hij)⟩, fun i => hlt _ _, fun i => hloops _⟩,
    ⟨⟨fun i => hO.isOpen _, fun i => hO.isConnected _, fun i g x => hO.smul_mem _ g,
      fun i => hO.isCompact_closure _, fun i => hO.closure_subset _, fun i => hO.subset (.inr i),
      fun hij => hO.disjoint (Sum.inr_injective.ne hij)⟩, fun i => hlt _ _, fun i => hloops _⟩,
    fun i j hij => ?_⟩
  have h1 : ∀ i, (O (.inl i) ∪ O (.inr i)) \ D i ⊆
      (O (.inl i) \ D i) ∪ (O (.inr i) \ U i) := fun i x hx =>
    hx.1.imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, fun hU => hx.2 (hUD i hU)⟩
  refine Disjoint.mono (h1 i) (h1 j) ?_
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨hO.disjoint (i := .inl i) (j := .inl j) (Sum.inl_injective.ne hij),
    hO.disjoint (i := .inl i) (j := .inr j) (by simp)⟩,
    hO.disjoint (i := .inr i) (j := .inl j) (by simp),
    hO.disjoint (i := .inr i) (j := .inr j) (Sum.inr_injective.ne hij)⟩

end FurtherProofs.PropertyP
