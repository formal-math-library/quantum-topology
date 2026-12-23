/-
Pullbacks of the two-form of Atiyah, Bott and Goldman.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.QuotientMap
import Canon.StatementNotions.PairingForm

/-!
# Pullbacks of the form of Atiyah, Bott and Goldman

The form on a smooth quotient of representations of a surface group is determined by its values on
the tangent vectors of curves.  So a map of quotients pulls the form back to a multiple of the form
if the map of representations multiplies the cup products of velocities.

## Main results

* `FurtherTheorems.GoldmanNaturality.eq_of_isPairingForm`: there is at most one form.
* `FurtherTheorems.GoldmanNaturality.pullbackTwoForm_eq_zsmul`: its pullback.
-/

open Goldman StatementNotions
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [T2Space M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G' : Type u} [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
  {B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E') G')} {d' : ℕ} {M' : Type u}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M'] [IsManifold (𝓡 d') ∞ M']
  [T2Space M'] {U' : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G')} {p' : U' → M'}
  {w' : (y : M') → TangentSpace (𝓡 d') y [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The pullback of the form of Atiyah, Bott and Goldman.**  Let a map of representations carry
smooth curves to smooth curves and multiply the cup products of their velocities by an integer.
The map of quotients that it induces pulls the form back to this multiple of the form. -/
theorem pullbackTwoForm_eq_zsmul (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w)
    (hw' : IsPairingForm 𝓘(ℝ, E') (𝓡 d') oS B' p' w') {F : U → U'} {f : M → M'}
    (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f) (hfp : ∀ φ, f (p φ) = p' (F φ)) (s : ℤ)
    (hF : ∀ a : ℝ → U, IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) →
      IsSmoothCurve 𝓘(ℝ, E') fun t => (F (a t)).1)
    (hs : ∀ c, IsFundamentalGroupCycle oS x c → ∀ a b : ℝ → U, a 0 = b 0 →
      IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) → IsSmoothCurve 𝓘(ℝ, E) (fun t => (b t).1) →
        cupPairing 𝓘(ℝ, E') B' (F (a 0)).1 c (velocity 𝓘(ℝ, E') fun t => (F (a t)).1)
            (velocity 𝓘(ℝ, E') fun t => (F (b t)).1) =
          s • cupPairing 𝓘(ℝ, E) B (a 0).1 c (velocity 𝓘(ℝ, E) fun t => (a t).1)
            (velocity 𝓘(ℝ, E) fun t => (b t).1)) :
    Manifold.pullbackTwoForm (𝓡 d) (𝓡 d') f w' = s • w := by
  obtain ⟨g, hS⟩ := hw.isClosedSurface
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  funext m
  obtain ⟨φ, rfl⟩ := hw.isSmoothQuotient.surjective m
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨a, ha0, ha, had, hav⟩ := exists_isSmoothCurve_mfderiv_eq hw.isSmoothQuotient φ (v 0)
  obtain ⟨b, hb0, hb, hbd, hbv⟩ := exists_isSmoothCurve_mfderiv_eq hw.isSmoothQuotient φ (v 1)
  subst ha0
  have hd : ∀ (a : ℝ → U) (φ : U), a 0 = φ → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 →
      ∀ v : EuclideanSpace ℝ (Fin d),
        @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) = v →
        @id (EuclideanSpace ℝ (Fin d')) (mfderiv (𝓡 d) (𝓡 d') f (p φ) v) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 d') (p' ∘ fun t => F (a t)) 0 (1 : ℝ) := by
    rintro a _ rfl ha _ rfl
    rw [show (p' ∘ fun t => F (a t)) = f ∘ (p ∘ a) from funext fun t => (hfp (a t)).symm]
    exact (mfderiv_comp_apply (0 : ℝ) ((hf _).mdifferentiableAt (by simp)) ha (1 : ℝ)).symm
  have key : ∀ {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
      (α : (y : N) → TangentSpace (𝓡 k) y [⋀^Fin 2]→L[ℝ] ℝ) (y z : N), y = z →
      ∀ v v' : Fin 2 → EuclideanSpace ℝ (Fin k), v 0 = v' 0 → v 1 = v' 1 → α y v = α z v' := by
    rintro k N _ _ α y _ rfl v v' h0 h1
    exact congrArg (α y) (funext fun i => by fin_cases i <;> assumption)
  refine (key w' _ _ (hfp (a 0)) _ ![mfderiv 𝓘(ℝ, ℝ) (𝓡 d') (p' ∘ fun t => F (a t)) 0 (1 : ℝ),
    mfderiv 𝓘(ℝ, ℝ) (𝓡 d') (p' ∘ fun t => F (b t)) 0 (1 : ℝ)] ?_ ?_).trans ?_
  · exact hd a _ rfl had _ hav
  · exact hd b _ hb0 hbd _ hbv
  · refine (hw'.apply_eq c hc (F (a 0)) (fun t => F (a t)) (fun t => F (b t)) rfl (congrArg F hb0)
      (hF a ha) (hF b hb)).trans ((hs c hc a b hb0.symm ha hb).trans ?_)
    refine congrArg (s • ·) ((hw.apply_eq c hc (a 0) a b rfl hb0 ha hb).symm.trans ?_)
    exact key w _ _ rfl _ _ hav hbv

/-- A smooth quotient carries at most one form of Atiyah, Bott and Goldman. -/
theorem eq_of_isPairingForm (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w)
    {w₁ : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}
    (hw₁ : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w₁) : w₁ = w := by
  have h := pullbackTwoForm_eq_zsmul hw hw₁ (F := id) (f := id) contMDiff_id (fun _ => rfl) 1
    (fun _ h => h) fun _ _ _ _ _ _ _ => (one_zsmul _).symm
  rw [one_zsmul] at h
  rw [← h]
  funext m
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [Manifold.pullbackTwoForm, mfderiv_id]

end FurtherTheorems.GoldmanNaturality
