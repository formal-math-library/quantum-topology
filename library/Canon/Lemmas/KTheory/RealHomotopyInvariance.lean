import Canon.Lemmas.FreeFermion.RealBundlePhases
import Canon.Lemmas.FreeFermion.Square

/-!
# Homotopy invariance of `KR`

Maps of compact Hausdorff Real spaces that are homotopic through equivariant maps pull back the
classes of `KR` in the same way. `KR` is the group of phases of class AI, naturally in the space,
and phases are classes up to homotopy.

## Main results

* `KTheory.KR.pullback_eq_of_homotopy`: the pullbacks agree.
-/

namespace KTheory

open FreeFermion FreeFermion.RealPhases
open scoped unitInterval

/-- **Homotopy invariance of `KR`.** If two maps of compact Hausdorff Real spaces are the ends of a
homotopy through equivariant maps, they induce the same homomorphism on `KR`. -/
theorem KR.pullback_eq_of_homotopy {X W : RealSpace} [CompactSpace X.carrier] [T2Space X.carrier]
    [CompactSpace W.carrier] [T2Space W.carrier] (F : C(W.carrier × I, X.carrier))
    (hF : ∀ w t, F (W.conj w, t) = X.conj (F (w, t))) {f₀ f₁ : C(W.carrier, X.carrier)}
    (h₀ : ∀ w, f₀ (W.conj w) = X.conj (f₀ w)) (h₁ : ∀ w, f₁ (W.conj w) = X.conj (f₁ w))
    (e₀ : ∀ w, F (w, 0) = f₀ w) (e₁ : ∀ w, F (w, 1) = f₁ w) :
    KR.pullback f₀ h₀ = KR.pullback f₁ h₁ := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨z, rfl⟩ := (phasesEquiv X).surjective a
  rw [phasesEquiv_map, phasesEquiv_map]
  exact congrArg (phasesEquiv W) (DFunLike.congr_fun (Phases.map_homotopy F
    ⟨fun _ p => hF p.1 p.2, fun _ h => h.1⟩ e₀ e₁ (isMap_act f₀ h₀) (isMap_act f₁ h₁)) z)

end KTheory
