import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.CupSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.ChernSquare

/-!
# The number of a structure

Let `W` be a bordism of rational homology spheres `M`, `N`, with loops `l` in `M`, `γ` in `N` and
a chain `A` of `W` with boundary `γ` less `l`.  For a structure `s` take an integral cocycle `ψ` of
its Chern class and rational primitives `ζM`, `ζN` of its restrictions to the ends.  The number
`Λ = ζN γ - ζM l - ψ A` depends on `s` alone, and on the trace of a surgery it gives the square.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.HasTraceValue γ l A s Λ`: `Λ` is the number of `s`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_hasTraceValue`: it exists.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.HasTraceValue.unique`: it is one
  number.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.HasTraceValue.mul_chernSquare_eq`: `a
  c₁(s)² = -Λ²`. -/

open Set AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis SingularSimplex

open CategoryTheory Simplicial

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

open TraceSquare _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- `Λ` is the value of primitives on the loops of the ends less that of a Chern cocycle of `s`
on the chain. -/
def HasTraceValue (γ : C(ℝ, N.carrier)) (l : C(ℝ, M.carrier)) (A : singularChain W.carrier 2)
    (s : SpinCStructure W.orientation) (Λ : ℚ) : Prop :=
  ∃ (S : AlmostComplexPair W.orientation)
    (ψ : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2)
    (ζM : singularCochain M.carrier ℚ 1) (ζN : singularCochain N.carrier ℚ 1),
    S.spinC = s ∧ S.IsChernClass (Submodule.Quotient.mk ψ) ∧
    singularCoboundary ℚ M.carrier ℚ 1 ζM =
      singularCochainMap ℚ ℚ 2 W.inEnd (fun σ => (ψ.1 σ : ℚ)) ∧
    singularCoboundary ℚ N.carrier ℚ 1 ζN =
      singularCochainMap ℚ ℚ 2 W.outEnd (fun σ => (ψ.1 σ : ℚ)) ∧
    Λ = ζN (seg γ 0 1) - ζM (seg l 0 1) -
      Finsupp.linearCombination ℤ (fun σ => (ψ.1 σ : ℚ)) A

/-- The rational cochain of an integral cocycle. -/
theorem rat_mem_relativeCocycles {X : Type} [TopologicalSpace X]
    (ψ : relativeCocycles ℤ X ℤ (∅ : Set X) 2) :
    (fun σ => (ψ.1 σ : ℚ)) ∈ relativeCocycles ℚ X ℚ (∅ : Set X) 2 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
    mem_singularCocycles_iff.2 (funext fun σ => ?_)⟩
  have h := congrFun (mem_singularCocycles_iff.1 ψ.2.2) σ
  simp only [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h ⊢
  rw [← Int.cast_zero (R := ℚ), ← h]
  simp

/-- On a rational homology sphere a rational two-cocycle has a primitive. -/
theorem exists_primitive_of_isRationalHomologySphere {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (o : Manifold.Orientation (𝓡 3) Y)
    {φ : singularCochain Y ℚ 2} (hφ : singularCoboundary ℚ Y ℚ 2 φ = 0) :
    ∃ ζ, singularCoboundary ℚ Y ℚ 1 ζ = φ := by
  have := hY.subsingleton_singularCohomologyB_two o
  have h0 := @Subsingleton.elim (singularCohomologyB ℚ Y ℚ 2) this
    (Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩) 0
  exact mem_singularCoboundaries_succ_iff.1
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))

/-- **The number exists.** -/
theorem exists_hasTraceValue (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) (γ : C(ℝ, N.carrier))
    (l : C(ℝ, M.carrier)) (A : singularChain W.carrier 2) (s : SpinCStructure W.orientation) :
    ∃ Λ, HasTraceValue γ l A s Λ := by
  obtain ⟨S, rfl⟩ : ∃ S : AlmostComplexPair W.orientation, S.spinC = s := Quot.exists_rep s
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hψ := mem_singularCocycles_iff.1 (rat_mem_relativeCocycles ψ).2
  obtain ⟨ζM, hζM⟩ := exists_primitive_of_isRationalHomologySphere hM M.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.inEnd (fun σ => (ψ.1 σ : ℚ)))
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.inEnd, hψ, map_zero])
  obtain ⟨ζN, hζN⟩ := exists_primitive_of_isRationalHomologySphere hN N.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.outEnd (fun σ => (ψ.1 σ : ℚ)))
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.outEnd, hψ, map_zero])
  exact ⟨_, S, ψ, ζM, ζN, rfl, hc, hζM, hζN, rfl⟩

/-- A closed cochain vanishes on a loop of a rational homology sphere. -/
theorem apply_seg_eq_zero {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {φ : singularCochain Y ℚ 1}
    (hφ : singularCoboundary ℚ Y ℚ 1 φ = 0) (L : C(ℝ, Y)) (hL : L 0 = L 1) :
    φ (seg L 0 1) = 0 := by
  have h1 := mem_oneCocycles_comap (R := ℚ) (ContinuousMap.id Y) (φ := φ) (Z := univ)
    (fun _ => mem_univ _) fun σ _ => congrFun hφ σ
  rw [singularCochainMap_id, LinearMap.id_apply] at h1
  exact map_seg_eq_zero_of_isRationalHomologySphere hY h1 L hL

/-- **The number is unique.** -/
theorem HasTraceValue.unique {γ : C(ℝ, N.carrier)} {l : C(ℝ, M.carrier)}
    {A : singularChain W.carrier 2} (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) (hγ : γ 0 = γ 1) (hl : l 0 = l 1)
    (hA : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 - Finsupp.single (seg (W.inEnd.comp l) 0 1) 1)
    {s : SpinCStructure W.orientation} {Λ Λ' : ℚ} (h : HasTraceValue γ l A s Λ)
    (h' : HasTraceValue γ l A s Λ') : Λ = Λ' := by
  obtain ⟨S, ψ, ζM, ζN, rfl, hc, hM₁, hN₁, rfl⟩ := h
  obtain ⟨S', ψ', ζM', ζN', hS', hc', hM₂, hN₂, rfl⟩ := h'
  obtain ⟨c₀, -, hu⟩ := S.existsUnique_isChernClass
  have hcl : (Submodule.Quotient.mk ψ' : relativeCohomology ℤ W.carrier ℤ (∅ : Set W.carrier) 2) =
      Submodule.Quotient.mk ψ :=
    (hu _ ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' _).1 hc')).trans (hu _ hc).symm
  obtain ⟨χ, -, hχ⟩ :=
    mem_relativeCoboundaries_succ_iff.1 ((relativeCohomology.mk_eq_mk_iff ψ' ψ).1 hcl)
  set η : singularCochain W.carrier ℚ 1 := fun σ => (χ σ : ℚ)
  have hη : (fun σ => (ψ'.1 σ : ℚ)) =
      (fun σ => (ψ.1 σ : ℚ)) + singularCoboundary ℚ W.carrier ℚ 1 η := funext fun σ => by
    have h := congrFun hχ σ
    simp only [singularCoboundary_apply_eq_sum, Pi.sub_apply] at h
    simp only [η, Pi.add_apply, singularCoboundary_apply_eq_sum]
    rw [eq_add_of_sub_eq h.symm]
    simp [add_comm]
  have key : ∀ {Y : Type} [TopologicalSpace Y] (j : C(Y, W.carrier))
      {ζ ζ' : singularCochain Y ℚ 1},
      singularCoboundary ℚ Y ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j (fun σ => (ψ.1 σ : ℚ)) →
      singularCoboundary ℚ Y ℚ 1 ζ' = singularCochainMap ℚ ℚ 2 j (fun σ => (ψ'.1 σ : ℚ)) →
      singularCoboundary ℚ Y ℚ 1 (ζ' - ζ - singularCochainMap ℚ ℚ 1 j η) = 0 := by
    intro Y _ j ζ ζ' h₁ h₂
    rw [map_sub, map_sub, h₁, h₂, hη, map_add, singularCochainMap_singularCoboundary ℚ ℚ 1 j,
      add_sub_cancel_left, sub_self]
  have e₁ := apply_seg_eq_zero hM (key W.inEnd hM₁ hM₂) l hl
  have e₂ := apply_seg_eq_zero hN (key W.outEnd hN₁ hN₂) γ hγ
  simp only [Pi.sub_apply, singularCochainMap_apply, map_seg_apply] at e₁ e₂
  rw [hη, linearCombination_add_cochain, linearCombination_coboundary_of_boundary hA]
  linarith

variable {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier}
  {h : Plane × Plane → W.carrier}

/-- **The square from the number**, on the trace of a surgery along a framed circle. -/
theorem HasTraceValue.mul_chernSquare_eq
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ}
    (ha : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = a * g (seg (meridianLoop Fs) 0 1))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, W.outEnd (γ t) = c ((longitudeLoop Fs t : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {s : SpinCStructure W.orientation} {Λ q : ℚ}
    (hΛ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A s Λ)
    (hq : IsChernSquare W.orientation s q) : a * q = -Λ ^ 2 := by
  obtain ⟨S, ψ, ζM, ζN, rfl, hc, hζM, hζN, rfl⟩ := hΛ
  obtain ⟨S', c₁, d, hS', hc₁, hd, hq⟩ := hq
  obtain ⟨c₀, -, hu⟩ := S.existsUnique_isChernClass
  obtain rfl : c₁ = Submodule.Quotient.mk ψ :=
    (hu _ ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' _).1 hc₁)).trans (hu _ hc).symm
  obtain rfl : d = Submodule.Quotient.mk ⟨_, rat_mem_relativeCocycles ψ⟩ :=
    (existsUnique_isRationalImage _).unique hd ⟨ψ, ⟨_, rat_mem_relativeCocycles ψ⟩,
      fun _ => rfl, rfl, rfl⟩
  exact mul_cupSquare_eq_neg_sq hS hM hN ha ⟨_, rat_mem_relativeCocycles ψ⟩ hζM hζN γ hγ hA hAb hq

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
