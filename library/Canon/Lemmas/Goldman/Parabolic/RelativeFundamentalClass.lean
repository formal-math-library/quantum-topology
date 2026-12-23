/-
The relative fundamental class of a surface as a class of bar chains.
-/
import Canon.Goldman.RelativeFundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.FurtherNotions.RelativeClass.GroupCycle
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# The relative fundamental class

A bar chain represents the relative fundamental class of a compact connected oriented surface as
soon as its boundary is the sum of the boundary loops, when there are any, and two such chains for
the same loops differ by a boundary. For a standard system of generators they are the bar chains
that differ by a boundary from the chain of the relation, so that the pairing of parabolic cocycles
may be computed on that chain.

## Main results

* `Goldman.IsRelativeFundamentalGroupCycle.d₂₁_eq`: the boundary of a relative fundamental cycle.
* `Goldman.IsRelativeFundamentalGroupCycle.of_d₂₁_eq`: the boundary suffices.
* `Goldman.IsRelativeFundamentalGroupCycle.sub_mem_boundaries₂`: uniqueness.
* `Surface.IsStandardGeneratorSystem.isRelativeFundamentalGroupCycle_iff`: the relative fundamental
  cycles for standard generators.
* `Surface.IsStandardGeneratorSystem.parabolicCupPairing_eq`: the pairing on any relative
  fundamental cycle.
-/

open Goldman
open FundamentalGroup (Concat)
open scoped Manifold ContDiff

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {r : ℕ}

namespace Goldman.IsRelativeFundamentalGroupCycle

variable {ℓ : Fin r → Concat S x} {z z' : Concat S x × Concat S x →₀ ℤ}

/-- **The boundary of a relative fundamental cycle** is the sum of the boundary loops. -/
theorem d₂₁_eq (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    (groupHomology.d₂₁ (Rep.trivial ℤ (Concat S x) ℤ)).hom z = ∑ j, Finsupp.single (ℓ j) 1 := by
  obtain ⟨_, l, w, q, -, -, -, -, -, hdw, hℓ, hz⟩ := h
  have : PathConnectedSpace S := ⟨⟨x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
  have h0 : (groupHomology.d₂₁ (Rep.trivial ℤ (Concat S x) ℤ)).hom
      (z - Finsupp.mapDomain (edgePair q) w) = 0 := groupHomology.boundaries₂_le_cycles₂ _ hz
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, d₂₁_trivial_apply, linearCombination_boundary_edgePair, hdw, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, hℓ]

/-- A relative fundamental cycle comes from a singular one. -/
theorem isFundamentalGroupCycle (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    IsFundamentalGroupCycle o x z :=
  let ⟨_, _, w, q, _, _, _, _, hw, _, _, hz⟩ := h
  ⟨w, q, hw, hz⟩

/-- The loops of a relative fundamental cycle go to the boundary circles, once round and back. -/
theorem exists_boundaryCircles (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    ∃ γ : Fin r → ℝ → S, (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧ ℓ j = Concat.mk (p.trans (l.trans p.symm)) := by
  obtain ⟨γ, l, -, q, hγ, hd, hU, hl, -, -, hℓ, -⟩ := h
  exact ⟨γ, hγ, hd, hU, fun j =>
    ⟨q _, l j, hl j, (hℓ j).symm.trans (FurtherNotions.edgeLoop_pathSimplex q _)⟩⟩

/-- Without boundary circles there is no boundary. -/
theorem boundarylessManifold (h : IsRelativeFundamentalGroupCycle o x ℓ z) (hr : r = 0) :
    BoundarylessManifold (𝓡∂ 2) S := by
  obtain ⟨γ, -, hU, -⟩ := h.exists_boundaryCircles.imp fun _ h => h.2
  subst hr
  exact ModelWithCorners.Boundaryless.of_boundary_eq_empty (by simpa using hU.symm)

variable [T2Space S]

/-- A surface with a relative fundamental cycle is compact and connected. -/
theorem isCompactConnected (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    CompactSpace S ∧ ConnectedSpace S := by
  obtain ⟨w, q, hw, -⟩ := h.isFundamentalGroupCycle
  have : PathConnectedSpace S := ⟨⟨x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
  exact ⟨hw.compactSpace (d := 1), inferInstance⟩

/-- **The boundary determines the relative fundamental class**: a chain whose boundary is the sum
of the boundary loops represents it, if there are any loops. -/
theorem of_d₂₁_eq [CompactSpace S] [ConnectedSpace S]
    (h : ∃ γ : Fin r → ℝ → S, (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧ ℓ j = Concat.mk (p.trans (l.trans p.symm)))
    (hz : (groupHomology.d₂₁ (Rep.trivial ℤ (Concat S x) ℤ)).hom z =
      ∑ j, Finsupp.single (ℓ j) 1)
    (h0 : r = 0 → IsFundamentalGroupCycle o x z) : IsRelativeFundamentalGroupCycle o x ℓ z := by
  obtain ⟨γ, hγ, hd, hU, hℓ⟩ := h
  choose p l hl hℓ using hℓ
  obtain rfl : ℓ = fun j => Concat.mk ((p j).trans ((l j).trans (p j).symm)) := funext hℓ
  obtain ⟨w, q, hw, hdw, hq, hz⟩ :=
    FurtherNotions.exists_isFundamentalCycle_edgePair hγ hd hU p l hl hz h0
  exact ⟨γ, l, w, q, hγ, hd, hU, hl, hw, hdw, hq, hz⟩

/-- A two-cocycle takes the same value on all relative fundamental cycles. -/
theorem linearCombination_congr (h : IsRelativeFundamentalGroupCycle o x ℓ z)
    (h' : IsRelativeFundamentalGroupCycle o x ℓ z') {M : Type} [AddCommGroup M]
    {f : Concat S x → Concat S x → M}
    (hf : ∀ γ δ η, f δ η + f γ (δ * η) = f (γ * δ) η + f γ δ) (h1 : f 1 1 = 0) :
    Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z =
      Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z' := by
  have := h.isCompactConnected.1
  have := h.isCompactConnected.2
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have := h.boundarylessManifold hr
    exact h.isFundamentalGroupCycle.linearCombination_congr h'.isFundamentalGroupCycle hf h1
  · obtain ⟨γ, hγ, -⟩ := h.exists_boundaryCircles
    obtain ⟨_, _, _, _, _, hp, hr'⟩ :=
      FurtherNotions.exists_isPresentedBySurfaceRelation o x ⟨_, (hγ ⟨0, hr⟩).2.2.2.1⟩
    exact hp.linearCombination_eq hr' hf h1 (h.d₂₁_eq.trans h'.d₂₁_eq.symm)

/-- **Uniqueness**: relative fundamental cycles with the same boundary loops differ by a
boundary. -/
theorem sub_mem_boundaries₂ (h : IsRelativeFundamentalGroupCycle o x ℓ z)
    (h' : IsRelativeFundamentalGroupCycle o x ℓ z') :
    z - z' ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) :=
  sub_mem_boundaries₂_of_forall (h.d₂₁_eq.trans h'.d₂₁_eq.symm)
    fun hf h1 => h.linearCombination_congr h' hf h1

end Goldman.IsRelativeFundamentalGroupCycle

namespace Surface.IsStandardGeneratorSystem

variable {g : ℕ} {a b : Fin g → Concat S x} {ℓ : Fin r → Concat S x}
  {z : Concat S x × Concat S x →₀ ℤ}

/-- A surface with an empty system of boundary loops has no boundary. -/
theorem boundarylessManifold (h : IsStandardGeneratorSystem o x a b ℓ) (hr : r = 0) :
    BoundarylessManifold (𝓡∂ 2) S := by
  obtain ⟨γ, -, -, hU, -⟩ := h.2.1
  subst hr
  exact ModelWithCorners.Boundaryless.of_boundary_eq_empty (by simpa using hU.symm)

variable [T2Space S]

/-- **The chain of the relation represents the relative fundamental class.** -/
theorem isRelativeFundamentalGroupCycle [CompactSpace S] [ConnectedSpace S]
    (h : IsStandardGeneratorSystem o x a b ℓ) :
    IsRelativeFundamentalGroupCycle o x ℓ (relatorChain a b ℓ) :=
  .of_d₂₁_eq h.exists_boundaryLoops
    (d₂₁_relatorChain h.isPresentedBySurfaceRelation.relation) h.2.2

/-- A chain of the relative fundamental class differs from the chain of the relation by a
boundary. -/
theorem sub_relatorChain_mem_boundaries₂ (h : IsStandardGeneratorSystem o x a b ℓ)
    (hz : IsRelativeFundamentalGroupCycle o x ℓ z) :
    z - relatorChain a b ℓ ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) :=
  have := hz.isCompactConnected.1
  have := hz.isCompactConnected.2
  hz.sub_mem_boundaries₂ h.isRelativeFundamentalGroupCycle

/-- **The relative fundamental class**: the relative fundamental cycles are the chains that
differ by a boundary from the chain of the relation. -/
theorem isRelativeFundamentalGroupCycle_iff [CompactSpace S] [ConnectedSpace S]
    (h : IsStandardGeneratorSystem o x a b ℓ) :
    IsRelativeFundamentalGroupCycle o x ℓ z ↔
      z - relatorChain a b ℓ ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) := by
  refine ⟨h.sub_relatorChain_mem_boundaries₂, fun hz => ?_⟩
  obtain ⟨γ, l, w, q, hγ, hd, hU, hl, hw, hdw, hℓ, hc⟩ := h.isRelativeFundamentalGroupCycle
  refine ⟨γ, l, w, q, hγ, hd, hU, hl, hw, hdw, hℓ, ?_⟩
  have := Submodule.add_mem _ hz hc
  rwa [sub_add_sub_cancel] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- **The pairing of parabolic cocycles does not depend on the relative fundamental cycle**: it
is the pairing on the handles and along the word. -/
theorem parabolicCupPairing_eq (h : IsStandardGeneratorSystem o x a b ℓ)
    {z : Concat S x × Concat S x →₀ ℤ}
    (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : ∀ (w : G) X Y, B (LieGroup.adRepresentation I G w X)
      (LieGroup.adRepresentation I G w Y) = B X Y)
    (φ : Concat S x →* G)
    {u v : Concat S x → GroupLieAlgebra I G}
    (hu : ∀ γ δ, u (γ * δ) = u γ + LieGroup.adRepresentation I G (φ γ) (u δ))
    (hv : ∀ γ δ, v (γ * δ) = v γ + LieGroup.adRepresentation I G (φ γ) (v δ))
    (ξ : Fin r → GroupLieAlgebra I G) :
    parabolicCupPairing I B φ z ℓ ξ u v =
      QuasiHamiltonian.parabolicPairing ((LieGroup.adRepresentation I G).comp φ) B a b ℓ u v ξ := by
  rw [← parabolicCupPairing_relatorChain I B φ hB hu hv a b ℓ ξ, parabolicCupPairing,
    parabolicCupPairing, cupPairing_eq_linearCombination_comp, cupPairing_eq_linearCombination_comp]
  congr 1
  let f : Concat S x → Concat S x → ℝ := fun γ δ =>
    B (u γ) (((LieGroup.adRepresentation I G).comp φ) γ (v δ))
  have hf : ∀ γ δ η, f δ η + f γ (δ * η) = f (γ * δ) η + f γ δ :=
    cupProduct_cocycle (fun w => hB (φ w)) hu hv
  have h1 : f 1 1 = 0 := by
    simp only [f, cocycle_one (ρ := (LieGroup.adRepresentation I G).comp φ) hu, map_zero,
      LinearMap.zero_apply]
  have := hz.isCompactConnected.1
  have := hz.isCompactConnected.2
  exact hz.linearCombination_congr h.isRelativeFundamentalGroupCycle hf h1

end Surface.IsStandardGeneratorSystem
