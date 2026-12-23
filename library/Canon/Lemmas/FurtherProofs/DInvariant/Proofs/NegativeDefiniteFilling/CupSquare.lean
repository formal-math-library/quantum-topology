import Canon.FloerAnalysis.RelativeClass
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.RelativeCup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.EulerClassModTwo

/-!
# Squares of classes of a compact manifold with boundary

A collar shows that the value of a relative class on the fundamental class does not depend on the
chosen fundamental cycle.  So the intersection form on classes relative to the boundary is well
defined, and a class of the manifold with a unique relative lift has a unique square, which is
negative for a negative definite four-manifold unless the class is zero.

## Main results

* `FurtherProofs.DInvariant.Manifold.IsFundamentalCycle.linearCombination_eq_of_boundary`:
  independence of the cycle.
* `FurtherProofs.DInvariant.FloerAnalysis.existsUnique_isCupSquare`: existence and uniqueness of
  the square.
* `FurtherProofs.DInvariant.FloerAnalysis.IsCupSquare.nonpos`,
  `FurtherProofs.DInvariant.FloerAnalysis.IsCupSquare.class_eq_zero`: its sign. -/

open scoped Manifold ContDiff

open Set AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- Every class relative to the boundary of a compact smooth manifold is represented by a cocycle
which vanishes on a neighbourhood of the boundary. -/
theorem exists_isOpen_forall_exists_isVanishingOn (R : Type) [CommRing R] (A : Type)
    [AddCommGroup A] [Module R A] (n : ℕ) :
    ∃ N : Set M, IsOpen N ∧ (𝓡∂ (m + 1)).boundary M ⊆ N ∧
      ∀ c : relativeCohomology R M A ((𝓡∂ (m + 1)).boundary M) n,
        ∃ φ : relativeCocycles R M A ((𝓡∂ (m + 1)).boundary M) n,
          Submodule.Quotient.mk φ = c ∧ IsVanishingOn φ.1 N := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  obtain ⟨c, -, hc, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  refine ⟨c '' {p | halfLineCoord p.1 < 1},
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const),
    fun x hx => ⟨(halfLineMk 0, ⟨x, hx⟩), ?_, hc0 ⟨x, hx⟩⟩, fun a => ?_⟩
  · show halfLineCoord (halfLineMk 0) < 1
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact zero_lt_one
  · let G : C(unitInterval × M, M) := (collarCollapse hc).toContinuousMap
    have h0 : ∀ x, G (0, x) = x := (collarCollapse hc).apply_zero
    have hS : ∀ t, ∀ x ∈ (𝓡∂ (m + 1)).boundary M, G (t, x) ∈ (𝓡∂ (m + 1)).boundary M := by
      intro t x hx
      have h := collarCollapse_apply_zero hc t (⟨x, hx⟩ : (𝓡∂ (m + 1)).boundary M)
      rw [hc0] at h
      show collarCollapse hc (t, x) ∈ _
      rw [h]
      exact hx
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hg : MapsTo (homotopySlice G 1) ((𝓡∂ (m + 1)).boundary M) ((𝓡∂ (m + 1)).boundary M) :=
      fun x hx => hS 1 x hx
    have hid : MapsTo (ContinuousMap.id M) ((𝓡∂ (m + 1)).boundary M)
        ((𝓡∂ (m + 1)).boundary M) := fun _ hx => hx
    refine ⟨relativeCocycleMap R A n (homotopySlice G 1) hg φ, ?_, fun σ hσ => ?_⟩
    · rw [← relativeCohomology.map_mk, ← relativeCohomology.map_eq_of_homotopy R A n
        hid hg G h0 (fun _ => rfl) hS,
        relativeCohomology.map_id, LinearMap.id_apply]
    · refine mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => ?_
      obtain ⟨p, hp, hpt⟩ := hσ t
      show collarCollapse hc (1, SingularSimplex.toMap σ t) ∈ _
      rw [← hpt, collarCollapse_one_apply_of_le hc (le_of_lt hp), hc0]
      exact p.2.2

/-- **The fundamental class of a compact manifold with boundary is unique on cohomology**: a
relative cocycle has the same value on all fundamental cycles. -/
theorem IsFundamentalCycle.linearCombination_eq_of_boundary {o : Manifold.Orientation (𝓡∂ (m + 1))
    M}
    {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A] {n : ℕ}
    {z z' : singularChain M n} (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z')
    (φ : relativeCocycles R M A ((𝓡∂ (m + 1)).boundary M) n) :
    Finsupp.linearCombination ℤ φ.1 z = Finsupp.linearCombination ℤ φ.1 z' := by
  obtain ⟨N, hN, hbN, hrep⟩ := exists_isOpen_forall_exists_isVanishingOn (m := m) (M := M) R A n
  obtain ⟨ψ, hψ, hψN⟩ := hrep (Submodule.Quotient.mk φ)
  have hi : ∀ x ∈ Nᶜ, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbN h)
  have hmem : ∀ u : singularChain M n,
      singularChainBoundary M n u ∈ singularChainsIn M ((𝓡∂ (m + 1)).boundary M) (n - 1) →
      singularChainBoundary M n u ∈ singularChainsIn M Nᶜᶜ (n - 1) := fun u hu => by
    rw [compl_compl]
    exact singularChainsIn_mono hbN _ hu
  have hψz : ∀ u : singularChain M n,
      singularChainBoundary M n u ∈ singularChainsIn M ((𝓡∂ (m + 1)).boundary M) (n - 1) →
      Finsupp.linearCombination ℤ φ.1 u = Finsupp.linearCombination ℤ ψ.1 u := fun u hu => by
    rw [← relativeCohomology.evalChain_mk u hu φ, ← relativeCohomology.evalChain_mk u hu ψ, hψ]
  rw [hψz z hz.2.1, hψz z' hz'.2.1]
  have hloc : ∀ x ∈ Nᶜ, HomologousRel {x}ᶜ (z' - z) 0 := fun x hx => by
    obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hz.1 (hi x hx)
      (hz.2.2 x (hi x hx)) (hz'.2.2 x (hi x hx))
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  obtain ⟨e, u, hu, he⟩ :=
    (isLocallyDetected_of_isInteriorPoint hz.1 hN.isClosed_compl.isCompact hi).2 (z' - z)
      (by rw [map_sub]; exact Submodule.sub_mem _ (hmem z' hz'.2.1) (hmem z hz.2.1)) hloc
  have h1 : Finsupp.linearCombination ℤ ψ.1 (singularChainBoundary M (n + 1) e) = 0 := by
    have h := linearCombination_singularCoboundaryTo (R := R) (n + 1) ψ.1 e
    rw [← h]
    show Finsupp.linearCombination ℤ (singularCoboundary R M A n ψ.1) e = 0
    rw [show singularCoboundary R M A n ψ.1 = 0 from ψ.2.2]
    simp
  have hu' : Finsupp.linearCombination ℤ ψ.1 u = 0 := by
    refine hψN.linearCombination_eq_zero ?_
    rwa [compl_compl] at hu
  rw [he, map_sub, map_sub, map_zero, map_sub, hu', sub_zero, zero_sub, neg_eq_zero,
    sub_eq_zero] at h1
  exact h1.symm

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The forgetful map factors through the classes relative to the empty set. -/
theorem forget_map_id_empty {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (c : relativeCohomology ℚ X ℚ S n) :
    relativeCohomology.forget ℚ X ℚ ∅ n
        (relativeCohomology.map ℚ ℚ n (ContinuousMap.id X) (mapsTo_empty _ _) c) =
      relativeCohomology.forget ℚ X ℚ S n c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The value of the cup square of a relative class on a fundamental cycle is a function of the
class alone. -/
theorem cupValue_eq_of_mk_eq [T2Space X] [CompactSpace X] {z z' : singularChain X (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oX z) (hz' : Manifold.IsFundamentalCycle oX z')
    {φ φ' : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2}
    (h : (Submodule.Quotient.mk φ : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) =
      Submodule.Quotient.mk φ') :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ'.1 φ'.1) z' := by
  rw [hz.linearCombination_eq_of_boundary (R := ℚ) (A := ℚ) hz'
    ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ.2 φ.2⟩]
  have h2 : relativeCupProduct (LinearMap.mul ℚ ℚ) (Submodule.Quotient.mk φ)
        (Submodule.Quotient.mk φ) =
      relativeCupProduct (LinearMap.mul ℚ ℚ) (Submodule.Quotient.mk φ')
        (Submodule.Quotient.mk φ') := by rw [h]
  exact congrArg (relativeCohomology.evalChain ℚ ℚ z' hz'.2.1) h2

/-- A class has at most one square when its relative lifts are unique. -/
theorem IsCupSquare.unique [T2Space X] [CompactSpace X]
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q q' : ℚ} (h : IsCupSquare oX c q)
    (h' : IsCupSquare oX c q') : q = q' := by
  obtain ⟨z, φ, hz, hφ, rfl⟩ := h
  obtain ⟨z', φ', hz', hφ', rfl⟩ := h'
  refine cupValue_eq_of_mk_eq hz hz' (hb.1 ?_)
  rw [← forget_map_id_empty (Submodule.Quotient.mk φ),
    ← forget_map_id_empty (Submodule.Quotient.mk φ'), hφ, hφ']

/-- **Squares exist and are unique** when the relative lifts are unique. -/
theorem existsUnique_isCupSquare [T2Space X] [CompactSpace X]
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle oX z)
    (c : relativeCohomology ℚ X ℚ (∅ : Set X) 2) : ∃! q, IsCupSquare oX c q := by
  obtain ⟨d, hd⟩ := hb.2 (relativeCohomology.forget ℚ X ℚ ∅ 2 c)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  refine ⟨_, ⟨z, φ, hz,
    relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2 ?_, rfl⟩,
    fun q hq => hq.unique hb ⟨z, φ, hz,
      relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2 ?_, rfl⟩⟩ <;>
  rw [forget_map_id_empty, hd]

/-- In a negative definite four-manifold squares are not positive. -/
theorem IsCupSquare.nonpos [T2Space X] [CompactSpace X] (hX : IsNegativeDefinite oX)
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q : ℚ} (h : IsCupSquare oX c q) : q ≤ 0 := by
  obtain ⟨⟨z₀, hz₀⟩, hneg⟩ := hX
  obtain ⟨z, φ, hz, -, rfl⟩ := h
  rw [cupValue_eq_of_mk_eq hz hz₀ (φ := φ) rfl]
  by_cases h0 : (Submodule.Quotient.mk φ : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) = 0
  · rw [cupValue_eq_of_mk_eq hz₀ hz₀ (φ := φ) (φ' := 0) (h0.trans (by simp))]
    simp
  · exact (hneg _ h0 _ ⟨z₀, φ, hz₀, rfl, rfl⟩).le

/-- In a negative definite four-manifold only the zero class has square zero. -/
theorem IsCupSquare.class_eq_zero [T2Space X] [CompactSpace X] (hX : IsNegativeDefinite oX)
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q : ℚ} (h : IsCupSquare oX c q) :
    q = 0 → c = 0 := by
  obtain ⟨⟨z₀, hz₀⟩, hneg⟩ := hX
  obtain ⟨z, φ, hz, hφ, rfl⟩ := h
  intro h0
  rw [cupValue_eq_of_mk_eq hz hz₀ (φ := φ) rfl] at h0
  by_cases h1 : (Submodule.Quotient.mk φ : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) = 0
  · rw [← hφ, h1, map_zero]
  · exact absurd h0 (hneg _ h1 _ ⟨z₀, φ, hz₀, rfl, rfl⟩).ne

end FurtherProofs.DInvariant.FloerAnalysis

end
