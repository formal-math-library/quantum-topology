/-
Spheres through generators near a generic configuration.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator

/-!
# Spheres near a generic configuration

Let a complex structure be generic near the points of a set `P`: no holomorphic sphere passes
through a divisor of points near distinct points of `P`.  If the upper circles cross the lower ones
only near `P`, no sphere passes through a generator.

## Main results

* `FurtherProofs.ContactClass.exists_isOpen_sphere_eq`
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- **Spheres through generators near generic points are constant.** -/
theorem exists_isOpen_sphere_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {A : Fin d → Set S} (hA : Pairwise (Disjoint on A))
    (hAc : ∀ i, IsClosed (A i)) {P : Set S} {W : S → Set S} (hWo : ∀ c, IsOpen (W c))
    (hWP : ∀ c ∈ P, c ∈ W c)
    (hW : ∀ c : Fin d → S, Injective c → (∀ i, c i ∈ P) → ∀ a : Fin d → S, (∀ i, a i ∈ W (c i)) →
      ∀ f f' : ℂ → SymmetricProductSpace S d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f' →
        (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a → ∀ z, f z = f 0) :
    ∃ U, IsOpen U ∧ P ⊆ U ∧ ∀ B : Fin d → Set S, (∀ i j, A i ∩ B j ⊆ U) →
      ∀ f f' : ℂ → SymmetricProductSpace S d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f' →
        (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 ∈ torus A ∩ torus B → ∀ z, f z = f 0 := by
  -- the neighbourhoods, cut down so that they meet only the lower circles through their points
  let V : S → Set S := fun c => W c ∩ ⋂ (i : Fin d) (_ : c ∉ A i), (A i)ᶜ
  have hV : ∀ c, IsOpen (V c) := fun c => (hWo c).inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (hAc i).isOpen_compl)
  refine ⟨⋃ c ∈ P, V c, isOpen_biUnion fun c _ => hV c, fun c hc => mem_iUnion₂.2
    ⟨c, hc, hWP c hc, mem_iInter₂.2 fun _ h => h⟩, fun B hB f f' hf hf' hff h0 => ?_⟩
  obtain ⟨⟨p, hp, hpf⟩, p', hp', he⟩ := h0
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (he.trans hpf.symm)
  have hc : ∀ i, ∃ c ∈ P, p i ∈ V c := fun i => by
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (hB i (σ i) ⟨hp i, by rw [hσ]; exact hp' (σ i)⟩)
    exact ⟨c, hc, h⟩
  choose c hcP hcV using hc
  have hcA : ∀ i, c i ∈ A i := fun i => by_contra fun h =>
    mem_iInter₂.1 (hcV i).2 i h (hp i)
  exact hW c (fun i j hij => by_contra fun hne => disjoint_left.1 (hA hne) (hcA i) (hij ▸ hcA j))
    hcP p (fun i => (hcV i).1) f f' hf hf' hff hpf.symm

end FurtherProofs.ContactClass
