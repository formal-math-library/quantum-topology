/-
The Chern square of a pointed triple and its four-manifold.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.TwoFamilyDomain
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.BoundaryClass
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.ChernRelation
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.ChernSquare

/-!
# The Chern square of a pointed triple in its four-manifold

Let `X` be the four-manifold of a pointed Heegaard triple, and `ψ` a class of triangles that belongs
to the `Spin^c` structure `s` of `X`: on the two-cycle of each triply periodic domain the first
Chern class of `s` has the value that `ψ` gives.  Then the square `c₁(s_z(ψ))²` that is read from
the triple is the square `c₁(s)²` of the four-manifold.  The one exists exactly when the other does,
which is when the class is torsion on the boundary.

## Main definitions

* `FloerAnalysis.TripleManifold.IsOfClass h z s ψ`: the class `ψ` belongs to `s`.

## Main results

* `FloerAnalysis.TripleManifold.IsOfClass.hasChernValue`: the value on all cycles of a domain.
* `FloerAnalysis.TripleManifold.hasTriangleChernSquare_iff`: the squares are equal.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer SingularSimplex Bruschlinsky Module
open FundamentalGroup SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}
  {x y v : SymmetricProductSpace S d}

/-- The class `ψ` of triangles belongs to the `Spin^c` structure `s` of the four-manifold: on the
two-cycle of each triply periodic domain the first Chern class of `s` has the value that `ψ`
gives. -/
def IsOfClass (h : Space ι ≃ₜ X) (z : S) (s : SpinCStructure o)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) : Prop :=
  ∀ P ja jb jc l, HasPeriodicBoundary a b c z P ja jb jc → HasTriangleChernPairing z ψ P l →
    ∃ ζ, IsDomainCycle h a b c ja jb jc ζ ∧ IsCobordismMap.HasChernValue s ζ l

variable {s : SpinCStructure o}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {q : ℚ}

/-- The first Chern class has the value of the class of triangles on every two-cycle of a triply
periodic domain. -/
theorem IsOfClass.hasChernValue (hψ : IsOfClass h z s ψ) (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsEmbedding (ι i)) {P : S → ℤ} {ja jb jc : Fin d → ℤ} {l : ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (hl : HasTriangleChernPairing z ψ P l)
    {ζ : singularChain X 2} (hζ : IsDomainCycle h a b c ja jb jc ζ) :
    IsCobordismMap.HasChernValue s ζ l := by
  have : CompactSpace S := hT.1.compactSpace
  obtain ⟨ζ', hζ', -, S', φ, hS, hφ, rfl⟩ := hψ P ja jb jc l hP hl
  exact ⟨hζ.boundary_eq_zero, S', φ, hS, hφ, IsDomainCycle.linearCombination_eq hι
    (a := fun i => circleMap (hT.2.1.1 i)) (b := fun i => circleMap (hT.2.2.1.1 i))
    (c := fun i => circleMap (hT.2.2.2.1.1 i)) hζ' hζ (mem_singularCocycles_iff.1 φ.2.2)⟩

/-- **The square of the first Chern class** of a `Spin^c` structure of the four-manifold is that of
each class of triangles that belongs to the structure. -/
theorem hasTriangleChernSquare (hT : IsPointedTriple a b c z) (hX : IsTripleManifold a b c o h)
    (hψ : IsOfClass h z s ψ) (hq : IsChernSquare o s q) : HasTriangleChernSquare z ψ q := by
  have : CompactSpace S := hT.1.compactSpace
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hT.1 hT.2.1
  obtain ⟨S', c₁, -, rfl, hc, hw, y, w, hy, rfl, rfl⟩ := hq
  obtain ⟨A, hA, B, hB, hC, ⟨y', hy', hAB⟩, hval⟩ := exists_relation hT hX hQ halt hn hdim w
  have h0 : ∀ {V : Set X} {u : singularChain X 2}, (∀ x ∈ V, shadow h x = vertex 2) →
      u ∈ singularChainsIn X V 2 → Finsupp.linearCombination ℤ w.1 u = 0 := fun hV hu =>
    IsVanishingOn.linearCombination_eq_zero (mem_relativeCochains_iff_forall.1 w.2.1)
      (singularChainsIn_mono (fun x hx => (hX.mem_boundary_iff_shadow x).2 ⟨2, hV x hx⟩) 2 hu)
  have h1 := hasTriangleChernSquare_of_relation hT ψ hQ (Submodule.neg_mem _ hA) hB hC (by abel)
    fun P ja jb jc l hP hl => by
      obtain ⟨p, u, hu, v, hv, u', hu', hd, hζ⟩ := exists_isDomainCycle (h := h) hT
        hX.isHandlebodyOf hP
      obtain ⟨hζ0, S'', φ, hS, hφ, rfl⟩ := hψ.hasChernValue hT
        (fun i => (hX.isHandlebodyOf i).isEmbedding) hP hl hζ
      rw [intCast_eq_of_isChernClass hS.symm hc hw hφ hζ0, map_sub, map_add, map_add,
        h0 (V := range (edge h)) (by rintro _ ⟨p, rfl⟩; exact shadow_base h _)
          (singularChainPush_mem_singularChainsIn_of_forall 2 (edge h) mem_range_self p),
        h0 (by rintro _ ⟨p, rfl⟩; exact shadow_handle h _ _) hu,
        h0 (by rintro _ ⟨p, rfl⟩; exact shadow_handle h _ _) hv, hval jc u' hu' hd]
      simpa only [zero_add, zero_sub] using LinearMap.IsAlt.neg halt _ _
  rw [map_sub, halt.self_eq_zero, sub_zero, ← hAB] at h1
  exact IsCupSquare.eq ⟨y', w, hy', rfl, rfl⟩ ⟨y, w, hy, rfl, rfl⟩ ▸ h1

/-- **The number `c₁(s_z(ψ))²` of a pointed triple** is the square of the first Chern class of the
`Spin^c` structure of its four-manifold to which the class `ψ` of triangles belongs; one exists
exactly when the other does. -/
theorem hasTriangleChernSquare_iff (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) (hψ : IsOfClass h z s ψ) :
    HasTriangleChernSquare z ψ q ↔ IsChernSquare o s q := by
  refine ⟨fun hq => ?_, hasTriangleChernSquare hT hX hψ⟩
  have : CompactSpace S := hT.1.compactSpace
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  obtain ⟨S', rfl⟩ := Quot.exists_rep s
  obtain ⟨x, hx, -⟩ := S'.existsUnique_isChernClass
  obtain ⟨x', hx', -⟩ := existsUnique_isRationalImage x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw⟩ := exists_map_id_eq_of_map_fibre_eq_zero hX.mem_boundary_iff_shadow x' fun m => by
    obtain ⟨n, hn, hφ⟩ := exists_zsmul_mem_of_forall_isDomainCycle hT hX.isHandlebodyOf
      (mem_singularCocycles_iff.1 φ.2.2) (fun {ja jb jc ζ} h0 hj hζ => by
        obtain ⟨P, hP⟩ := exists_hasPeriodicBoundary hT ψ hj
        obtain ⟨hζ0, S'', φ', hS, hφ', h1⟩ := hψ.hasChernValue hT
          (fun i => (hX.isHandlebodyOf i).isEmbedding) hP (hasTriangleChernPairing_zero hT hq hP h0)
          hζ
        rw [h1]
        exact linearCombination_eq_of_mk_eq (S'.existsUnique_isChernClass.unique hx
          ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS _).1 hφ')) hζ0) m
    exact IsCobordismMap.map_isRationalImage_eq_zero_of_zsmul _ hx' hn hφ
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) o
  have h1 : IsChernSquare o (Quot.mk _ S') (cupValue w.1 y) :=
    ⟨S', _, x', rfl, hx, hx', y, w, hy, hw, rfl⟩
  rwa [hq.unique hT (hasTriangleChernSquare hT hX hψ h1)]

end FloerAnalysis.TripleManifold

end
