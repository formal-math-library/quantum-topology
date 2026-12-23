/-
The signature of the trace of a framed link as that of a form on values of closed cochains.
-/
import Canon.Lemmas.Bordism.NovikovAdditivity
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Values
import Canon.Lemmas.Goeritz.Signature

/-!
# The signature of the trace of a framed link

The signature of the trace of a framed link is that of the form `-∑ a, g (λ a) * g (μ a)` on the
closed cochains `g` of the exterior, where `λ a` and `μ a` are the longitude and the meridian of the
component `a`.  The form may be read on any finite-dimensional space of values through which it
factors.

## Main results

* `FloerTheory.CobordismDegree.sig_eq_of_relation`: forms which agree along a relation.
* `FloerTheory.CobordismDegree.IsLinkBordism.isSignature`: the signature of the trace.
-/

open Set Metric Filter Topology AlgebraicTopology Module
open SingularSimplex
open FloerTheory.NegativeDefinite.TraceSquare BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

/-- Two real forms which agree along a relation that is onto both spaces have the same signature. -/
theorem sig_eq_of_relation {V V' : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] {Q : QuadraticForm ℝ V}
    {Q' : QuadraticForm ℝ V'} (E : Submodule ℝ (V × V')) (h : ∀ p ∈ E, Q p.1 = Q' p.2)
    (h1 : ∀ v, ∃ v', (v, v') ∈ E) (h2 : ∀ v', ∃ v, (v, v') ∈ E) :
    Goeritz.sig Q = Goeritz.sig Q' := by
  rw [← Goeritz.sig_comp_of_surjective Q ((LinearMap.fst ℝ V V').comp E.subtype) fun v => by
      obtain ⟨v', hv⟩ := h1 v
      exact ⟨⟨_, hv⟩, rfl⟩,
    ← Goeritz.sig_comp_of_surjective Q' ((LinearMap.snd ℝ V V').comp E.subtype) fun v' => by
      obtain ⟨v, hv⟩ := h2 v'
      exact ⟨⟨_, hv⟩, rfl⟩]
  exact congrArg _ (QuadraticMap.ext fun p => h p p.2)

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

namespace IsLinkBordism

/-- **The signature of the trace of a framed link** is that of a form on a space of values of the
closed cochains of the exterior which is minus the sum of the products of the values on the two
loops of each component. -/
theorem isSignature (hS : IsLinkBordism S W c h) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : singularCochain ↥(linkExterior S) ℝ 1 →ₗ[ℝ] V) (V' : Submodule ℝ V)
    (hV : ∀ p, p ∈ V' ↔ ∃ g, singularCoboundary ℝ _ ℝ 1 g = 0 ∧ T g = p) (Q : QuadraticForm ℝ V)
    (hQ : ∀ g, singularCoboundary ℝ _ ℝ 1 g = 0 →
      Q (T g) = -∑ a, g (seg (hS.longitude a) 0 1) * g (seg (hS.meridian a) 0 1)) :
    Manifold.IsSignature 1 W.orientation (Goeritz.sig (Q.restrict V')) := by
  have := W.finiteDimensional_relativeCohomology_boundary 1
  obtain ⟨z, hz⟩ : ∃ z : singularChain W.carrier (1 + 1 + (1 + 1)),
      Manifold.IsFundamentalCycle W.orientation z := W.exists_isFundamentalCycle
  let E : Submodule ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) (1 + 1) × V') :=
    { carrier := {p | ∃ (w : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2)
        (g : singularCochain ↥(linkExterior S) ℝ 1), hS.IsTrace w.1 g ∧
          Submodule.Quotient.mk w = p.1 ∧ T g = p.2}
      zero_mem' := ⟨0, 0, ⟨0, isVanishingOn_zero _ _, by simp, by simp⟩, rfl, map_zero T⟩
      add_mem' := by
        rintro p q ⟨w, g, hg, h1, h2⟩ ⟨w', g', hg', h1', h2'⟩
        refine ⟨w + w', g + g', hg.add hg', ?_, ?_⟩
        · rw [Submodule.Quotient.mk_add, h1, h1']
          rfl
        · rw [map_add, h2, h2']
          rfl
      smul_mem' := by
        rintro r p ⟨w, g, hg, h1, h2⟩
        refine ⟨r • w, r • g, hg.smul r, ?_, ?_⟩
        · rw [Submodule.Quotient.mk_smul, h1]
          rfl
        · rw [map_smul, h2]
          rfl }
  refine isSignature_of_cupForm (m := 1 + 1) rfl hz (sig_eq_of_relation E ?_ (fun v => ?_)
    fun p => ?_)
  · rintro ⟨_, p⟩ ⟨w, g, hg, rfl, hp⟩
    have hg0 := hg.coboundary_eq_zero (mem_relativeCochains_iff_forall.1 w.2.1)
    show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 w.1 w.1) z = Q p
    rw [hg.linearCombination_cochainCup hz hg, ← hQ g hg0, hp]
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hw : IsVanishingOn w.1 ((𝓡∂ 4).boundary W.carrier) :=
      mem_relativeCochains_iff_forall.1 w.2.1
    obtain ⟨g, hg⟩ := hS.exists_isTrace w.2.2
      (hw.mono (range_subset_iff.2 fun y => inEnd_mem_boundary y))
    exact ⟨⟨T g, (hV _).2 ⟨g, hg.coboundary_eq_zero hw, rfl⟩⟩, w, g, hg, rfl, rfl⟩
  · obtain ⟨g, hg0, hg⟩ := (hV p).1 p.2
    obtain ⟨w, hw⟩ := hS.exists_isTrace_of_closed hg0
    exact ⟨Submodule.Quotient.mk w, w, g, hw, rfl, hg⟩

end IsLinkBordism

end FloerTheory.CobordismDegree

end
