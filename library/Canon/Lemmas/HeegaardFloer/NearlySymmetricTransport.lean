/-
Nearly symmetric paths carried from one model of the symmetric product to another.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Nearly symmetric paths under a diffeomorphism of models

Let `q : S^d → X` and `q' : S^d → X'` be models of the symmetric product and `Φ` a
diffeomorphism with `Φ ∘ q = q'` whose derivative commutes with multiplication by `i`.  It
carries a path of nearly symmetric structures for an open set `W` to one for `q'(q⁻¹ W)`.

## Main results

* `HeegaardFloer.NearlySymmetricTransport.isNearlySymmetricPathFor_transport`: the carried path is nearly
  symmetric.
* `HeegaardFloer.NearlySymmetricTransport.exists_transport_apply_ne`: it differs from the complex
  structure where the given path does.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer
namespace NearlySymmetricTransport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X']
  [ChartedSpace (Fin d → ℂ) X'] (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The family `J` carried by the derivative of the diffeomorphism `Φ`. -/
noncomputable def transport (s : ℝ) (x : X') :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (Φ.symm x) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
    ((J s (Φ.symm x) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ.symm x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))

/-- A diffeomorphism carries a family to its transport. -/
theorem intertwines_transport : ModuliTransport.Intertwines Φ J (transport Φ J) := by
  intro s p v
  have h : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ.symm (Φ p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p v) = v :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p => L v)
      ((Φ.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := p)
        (Set.mem_univ _))
  have key : ∀ (a : X) (_ : a = p) (w : Fin d → ℂ),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ a (J s a w) =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p (J s p w) := by
    rintro a rfl w
    rfl
  refine (key _ (Φ.symm_apply_apply p) v).symm.trans ?_
  exact (congrArg (fun u => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ
    (Φ.symm (Φ p)) (J s (Φ.symm (Φ p)) u)) h).symm

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}
  (hq : ∀ p, Φ (q p) = q' p)

include hq in
omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The derivative of the second quotient map is that of the first followed by that of `Φ`. -/
theorem mfderiv_comp_model (p : Fin d → S) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (q p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q p v) =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q' p v := by
  obtain rfl : q' = Φ ∘ q := funext fun p => (hq p).symm
  by_cases hf : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d → ℂ) q p
  · rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) hf]
    rfl
  · have hf' : ¬ MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin d → ℂ) (Φ ∘ q) p := by
      intro h
      have h1 := ((Φ.symm.mdifferentiable (by simp)) _).comp p h
      rw [show (Φ.symm ∘ (Φ ∘ q)) = q from funext fun m => Φ.symm_apply_apply (q m)] at h1
      exact hf h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    exact map_zero _

variable {Φ J}
  (hI : ModuliTransport.Intertwines Φ
    (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
    (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))

include hq hI in
/-- **A nearly symmetric path is carried to a nearly symmetric path**, for the image of the open
set. -/
theorem isNearlySymmetricPathFor_transport {W : Set X}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsNearlySymmetricPathFor q W g J) :
    IsNearlySymmetricPathFor q' (q' '' (q ⁻¹' W)) g (transport Φ J) := by
  refine ⟨ModuliTransport.isAlmostComplexPath_of_intertwines (intertwines_transport Φ J) h.1,
    ?_, fun s hs p hp v w hv hw => ?_⟩
  · rintro s hs x ⟨p, hp, rfl⟩
    rw [← hq p]
    intro v'
    obtain ⟨v, rfl⟩ := ModuliTransport.mfderiv_surjective Φ (q p) v'
    refine ((intertwines_transport Φ J) s (q p) v).symm.trans ?_
    rw [h.2.1 s hs (q p) hp v]
    exact hI s (q p) v
  · refine h.2.2 s hs p (fun hW => hp ⟨p, hW, rfl⟩) v w hv
      (ModuliTransport.mfderiv_injective Φ (q p) ?_)
    have key : ∀ (a : X') (_ : a = q' p) (u : Fin d → ℂ),
        transport Φ J s a u = transport Φ J s (q' p) u := by
      rintro a rfl u
      rfl
    refine (mfderiv_comp_model Φ hq p w).trans (hw.trans ?_)
    refine Eq.trans ?_ (intertwines_transport Φ J s (q p) _).symm
    exact ((congrArg _ (mfderiv_comp_model Φ hq p v)).trans rfl).symm.trans
      (key _ (hq p) _).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
include hI in
/-- Where a family is not multiplication by `i`, neither is its transport. -/
theorem exists_transport_apply_ne {s : ℝ} {x : X} {v : Fin d → ℂ}
    (h : J s x v ≠ Complex.I • v) :
    ∃ u : Fin d → ℂ, transport Φ J s (Φ x) u ≠ Complex.I • u := by
  refine ⟨mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v, fun he => h ?_⟩
  refine ModuliTransport.mfderiv_injective Φ x ?_
  exact ((intertwines_transport Φ J) s x v).trans (he.trans (hI s x v).symm)

end NearlySymmetricTransport
end HeegaardFloer
