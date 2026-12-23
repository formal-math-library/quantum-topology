/-
A cocycle with the value one on the orientation at a point.
-/
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The cocycle of a point

An oriented manifold of dimension `n` has at every point `x` an `n`-cocycle that vanishes on the
simplices off `x` and has the value `1` on the chains that represent the orientation at `x`.

## Main result

* `AlgebraicTopology.IsOrientation.exists_pointCocycle`
-/

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **The cocycle of a point.** -/
theorem IsOrientation.exists_pointCocycle (hn : n ≠ 0) (hO : IsOrientation O) (x : M) :
    ∃ θ ∈ relativeCocycles ℤ M ℤ {x}ᶜ n, ∀ z : singularChain M n, O z x →
      singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) →
        Finsupp.linearCombination ℤ θ z = 1 := by
  obtain ⟨U, hU, z₀, -, hz₀⟩ := hO.exists_nhds x
  have h₀ := hz₀ x (mem_of_mem_nhds hU)
  choose l hl using fun c : relativeCycles M {x}ᶜ n => hO.exists_homologousRel_zsmul hn h₀ c c.2
  have huniq : ∀ {c : singularChain M n} {k m : ℤ}, HomologousRel {x}ᶜ c (k • z₀) →
      HomologousRel {x}ᶜ c (m • z₀) → k = m := fun {c k m} hk hm => by
    refine sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul hn h₀ ?_)
    have := (hk.symm.trans hm).add (HomologousRel.refl {x}ᶜ (-(m • z₀)))
    rwa [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul] at this
  obtain ⟨θ, hθ, hθl⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' l fun a b => huniq (hl (a + b)) (by
      rw [add_smul]; exact (hl a).add (hl b))).toIntLinearMap
    (fun c hc => huniq (hl c) (by rw [zero_smul]; exact HomologousRel.of_mem hc))
    (fun w c hc => huniq (hl c) ⟨-w, 0, Submodule.zero_mem _, by rw [map_neg, hc]; simp⟩)
  exact ⟨θ, hθ, fun z hz hbd => (hθl ⟨z, hbd⟩).trans (huniq (hl ⟨z, hbd⟩) (by
    rw [one_smul]; exact hO.homologousRel hz h₀))⟩

end AlgebraicTopology
