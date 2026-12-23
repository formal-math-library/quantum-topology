import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Relation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Primitive.ChernPrimitive
import Canon.Lemmas.Topology.PoleDegree

/-!
# Primitives by sections

A rational cochain of the pairs of tangent vectors is a primitive by pairs of a two-cochain when
every section by independent pairs pulls it back to a primitive of the pulled back cochain and its
values on two loops over one loop differ by minus the turns of the determinant.  Over a chain its
values on the boundary are those of the two-cochain, and over a disc it differs from any
primitive of the two-cochain by zero.

## Main definitions

* `FloerTheory.NegativeDefinite.IsPairPrimitive S ψ η`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.pairSection`: the section of two fields
  along a map.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isPairPrimitive`: a Chern cocycle
  has one.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsPairPrimitive.linearCombination_boundary`:
  over a chain.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsPairPrimitive.loopValue_disc`: over a
  disc. -/

open Set Metric AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  TopologicalSpace Bundle

open scoped Manifold ContDiff Topology Real Bundle

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)

/-- The rational cochain `η` of the pairs is a primitive by pairs of `ψ`. -/
structure IsPairPrimitive (ψ : singularCochain X ℚ 2) (η : singularCochain S.Pairs ℚ 1) : Prop where
  /-- Independent sections pull it back to primitives. -/
  coboundary : ∀ {A : Type} [TopologicalSpace A] (s : C(A, S.Pairs)),
    (∀ a, s a ∈ S.independentPairs) →
      singularCoboundary ℚ A ℚ 1 (singularCochainMap ℚ ℚ 1 s η) =
        singularCochainMap ℚ ℚ 2 ((pairPoint S).comp s) ψ
  /-- The values on two loops differ by minus the turns of the determinant. -/
  turn : ∀ f f' : C(Circle, S.Pairs), (∀ z, f z ∈ S.independentPairs) →
    ∀ w : ℝ → (ℂ × ℂ) × (ℂ × ℂ),
      (∀ θ, (f' (Circle.exp θ)).1 = ⟨(f (Circle.exp θ)).1.proj,
        (S.complexComb (f (Circle.exp θ)).1.2.1 (f (Circle.exp θ)).1.2.2 (w θ).1,
          S.complexComb (f (Circle.exp θ)).1.2.1 (f (Circle.exp θ)).1.2.2 (w θ).2)⟩) →
      ∀ k : ℤ, PoleDegree.Winds (fun θ => coordDet (w θ)) k →
        loopValue η f' - loopValue η f = -(k : ℚ)

/-- **A Chern cocycle has a rational primitive by pairs.** -/
theorem exists_isPairPrimitive [T2Space X] [CompactSpace X]
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    (ψ : relativeCocycles ℤ X ℤ (∅ : Set X) 2) (hψ : Submodule.Quotient.mk ψ = c) :
    ∃ η, IsPairPrimitive S (fun σ => (ψ.1 σ : ℚ)) η := by
  obtain ⟨η, h₁, h₂⟩ := exists_chernPrimitive S hc ψ hψ
  refine ⟨fun σ => (η σ : ℚ), fun {A} _ s hs => funext fun σ => ?_, fun f f' hf w hw k hk => ?_⟩
  · have h := congrArg (Int.cast : ℤ → ℚ) (congrFun (h₁ s hs) σ)
    simpa [singularCoboundary, singularCochainMap, LinearMap.funLeft_apply, Int.cast_sum,
      zsmul_eq_mul] using h
  · obtain ⟨ℓ, hℓ, hℓe, hℓn⟩ := hk
    have e : ∀ g : C(Circle, S.Pairs), g (Circle.exp (2 * π)) = g (Circle.exp 0) := fun g => by
      rw [Circle.exp_two_pi, Circle.exp_zero]
    have h := h₂ ((loopPath f).cast rfl (e f).symm) ((loopPath f').cast rfl (e f').symm)
      (fun t => hf _) (fun t => w ((1 - (t : ℝ)) * 0 + t * (2 * π)))
      (fun t => hw _) ⟨fun t => ℓ ((1 - (t : ℝ)) * 0 + t * (2 * π)), by fun_prop⟩
      (fun t => (hℓe _).symm) k (by
        simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
        simp only [sub_self, sub_zero, zero_mul, mul_zero, one_mul, zero_add]
        linear_combination hℓn)
    show ((η (SingularSimplex.ofPath (loopPath f')) : ℤ) : ℚ) -
      ((η (SingularSimplex.ofPath (loopPath f)) : ℤ) : ℚ) = -(k : ℚ)
    exact_mod_cast h

variable {S}

/-- The section of two fields along a map that misses the punctures. -/
def pairSection {A : Type} [TopologicalSpace A] (S : AlmostComplexPair oX) {p : A → X}
    {u w : ∀ a, TangentSpace (𝓡∂ 4) (p a)}
    (hu : Continuous fun a => (⟨p a, u a⟩ : TangentBundle (𝓡∂ 4) X))
    (hw : Continuous fun a => (⟨p a, w a⟩ : TangentBundle (𝓡∂ 4) X))
    (hp : ∀ a, p a ∉ S.punctures) : C(A, S.Pairs) :=
  ⟨fun a => ⟨⟨p a, (u a, w a)⟩, hp a⟩,
    ((FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type)).continuous_iff.2 (hu.prodMk hw)).subtype_mk hp⟩

variable {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}

/-- **Over a chain.** -/
theorem IsPairPrimitive.linearCombination_boundary (h : IsPairPrimitive S ψ η) {A : Type}
    [TopologicalSpace A] (s : C(A, S.Pairs)) (hs : ∀ a, s a ∈ S.independentPairs)
    (C : singularChain A 2) :
    Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ 1 s η) (singularChainBoundary A 2 C) =
      Finsupp.linearCombination ℤ ψ (singularChainPush 2 ((pairPoint S).comp s) C) := by
  rw [← linearCombination_singularCoboundary_eq (R := ℚ) 1, h.coboundary s hs,
    linearCombination_singularCochainMap_eq]

/-- The boundary circle of the closed disc. -/
def discRim : C(Circle, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨(z : ℂ), mem_closedBall_zero_iff.2 (le_of_eq (Circle.norm_coe z))⟩, by fun_prop⟩

/-- **Over a disc.**  On the boundary of a disc the primitive by pairs has the value of any
primitive of the two-cochain along a map through which the disc factors. -/
theorem IsPairPrimitive.loopValue_disc (h : IsPairPrimitive S ψ η)
    {s : C(closedBall (0 : ℂ) 1, S.Pairs)} (hs : ∀ a, s a ∈ S.independentPairs) {M : Type}
    [TopologicalSpace M] {j : C(M, X)} {ζ : singularCochain M ℚ 1}
    (hζ : singularCoboundary ℚ M ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ)
    {i : C(closedBall (0 : ℂ) 1, M)} (hi : ∀ a, (s a).1.proj = j (i a)) :
    loopValue η (s.comp discRim) = loopValue ζ (i.comp discRim) := by
  set φ : singularCochain (closedBall (0 : ℂ) 1) ℚ 1 :=
    singularCochainMap ℚ ℚ 1 s η - singularCochainMap ℚ ℚ 1 i ζ with hφdef
  have e : (pairPoint S).comp s = j.comp i := ContinuousMap.ext hi
  have hφ : singularCoboundary ℚ _ ℚ 1 φ = 0 := by
    rw [hφdef, map_sub, h.coboundary s hs, ← singularCochainMap_singularCoboundary, hζ, e,
      singularCochainMap_comp, LinearMap.comp_apply, sub_self]
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hΘ := isPathInvariant_ofPath hφ
  have he : discRim (Circle.exp (2 * π)) = discRim (Circle.exp 0) := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  have h0 : loopValue φ discRim = 0 :=
    (IsPathInvariant.congr (fun ⦃x y⦄ (γ : Path x y) => φ (SingularSimplex.ofPath γ))
      (loopPath discRim) ((loopPath discRim).cast rfl he.symm) fun _ => rfl).trans
      ((hΘ.homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _))).trans (hΘ.refl _))
  rw [hφdef] at h0
  rw [← loopValue_map (R := ℚ), ← loopValue_map (R := ℚ) ζ]
  exact sub_eq_zero.1 h0

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
