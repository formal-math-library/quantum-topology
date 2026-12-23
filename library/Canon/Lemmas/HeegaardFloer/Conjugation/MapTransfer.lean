/-
The differential of a map read through two diffeomorphisms, and the maps of a trivialisation
read on conjugate symmetric products.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer

/-!
# Maps read through diffeomorphisms

If `f'` is `f` read through diffeomorphisms `Φ` and `Ψ`, the differential of `f'` is that of `f`
read through their differentials, whether or not `f` is differentiable.  If `f` carries a field
`G` to a field `G'`, the map between conjugate symmetric products carries the conjugate of `G` to
that of `G'`.

## Main results

* `HeegaardFloer.Conjugation.mfderiv_conjugate`: the differential of a map read through
  diffeomorphisms.
* `HeegaardFloer.Conjugation.intertwines_conjField`: conjugate fields correspond.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer
namespace Conjugation

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M M' : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M']
  [ChartedSpace E M'] {N N' : Type*} [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace N']
  [ChartedSpace F N']

/-- **The differential of a map read through two diffeomorphisms.** -/
theorem mfderiv_conjugate (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M')
    (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N') {f : M → N} {f' : M' → N'}
    (hf : ∀ x, f' (Φ x) = Ψ (f x)) (x : M) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f' (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) : F) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x ↔
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f' (Φ x) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := ((Ψ.mdifferentiable (by simp)) (f x)).comp x h
      have h2 := (show MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (Ψ ∘ f) (Φ.symm (Φ x)) by
        rwa [Φ.symm_apply_apply]).comp (Φ x) (Φ.symm.mdifferentiable (by simp) (Φ x))
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      exact (congrArg f' (Φ.apply_symm_apply y).symm).trans (hf _)
    · have h2 := ((Ψ.symm.mdifferentiable (by simp)) (f' (Φ x))).comp x
        (h.comp x (Φ.mdifferentiable (by simp) x))
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      exact ((congrArg Ψ.symm (hf y)).trans (Ψ.symm_apply_apply _)).symm
  by_cases h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  · have e1 := mfderiv_comp_apply (g := f') (f := Φ) x (hfd.1 h) (Φ.mdifferentiable (by simp) x) v
    rw [show f' ∘ Φ = Ψ ∘ f from funext hf,
      mfderiv_comp_apply x (Ψ.mdifferentiable (by simp) (f x)) h v] at e1
    exact e1.symm
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt fun h' => h (hfd.2 h')]
    exact (map_zero _).symm

/-- The differential of a diffeomorphism is bijective. -/
theorem bijective_mfderiv_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M') (x : M) :
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x) :=
  ⟨ModuliTransport.mfderiv_injective Φ x, ModuliTransport.mfderiv_surjective Φ x⟩

end General

variable {S T S' T' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] [TopologicalSpace T']
  [ChartedSpace ℂ T'] [RiemannSurface T'] [Nonempty T'] {a : S ≃ₜ S'} {b : T ≃ₜ T'} {d e : ℕ}

/-- If a map carries a field to another at a point, the map between conjugate symmetric products
carries the conjugate field to the conjugate of the other there. -/
theorem intertwines_conjField (ha : IsAntiBiholomorphic a) (hb : IsAntiBiholomorphic b)
    {F : SymmetricProductSpace S d → SymmetricProductSpace T e}
    {F' : SymmetricProductSpace S' d → SymmetricProductSpace T' e}
    (hF : ∀ x, F' (symHomeomorph a d x) = symHomeomorph b e (F x))
    {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {G' : EndomorphismField 𝓘(ℝ, Fin e → ℂ) (SymmetricProductSpace T e)}
    (hG : ∀ x v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F x (G x v) =
      G' (F x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F x v))
    (y : SymmetricProductSpace S' d) (w : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F' y (conjField ha G y w) =
      conjField hb G' (F' y) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F' y w) := by
  obtain ⟨x, rfl⟩ := (symHomeomorph a d).surjective y
  obtain ⟨v, rfl⟩ := surjective_symDeriv ha x w
  have hD : ∀ u : Fin d → ℂ,
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F' (symHomeomorph a d x) (symDeriv a x u) :
        Fin e → ℂ) =
        symDeriv b (F x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) F x u) :=
    mfderiv_conjugate (symDiffeomorph ha d) (symDiffeomorph hb e) hF x
  have key : ∀ (z : SymmetricProductSpace T' e) (_ : z = symHomeomorph b e (F x)) (u : Fin e → ℂ),
      conjField hb G' z (symDeriv b (F x) u) = -symDeriv b (F x) (G' (F x) u) := by
    rintro z rfl u
    exact conjPath_symDeriv hb (fun _ => G') 0 (F x) u
  refine Eq.trans ?_ ((congrArg (conjField hb G' _) (hD v)).trans (key _ (hF x) _)).symm
  refine (congrArg _ (conjPath_symDeriv ha (fun _ => G) 0 x v)).trans ?_
  refine (map_neg _ _).trans (congrArg Neg.neg ((hD (G x v)).trans ?_))
  exact congrArg (symDeriv b (F x)) (hG x v)

end Conjugation
end HeegaardFloer
