import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors

/-!
# The regular module as a bimodule category

A finite tensor category `Φ` acts on itself from the right, and vector spaces act on it from the
left by tensoring.

## Main results

* `HigherFusion.isRegularModule_iff_exists_isEquivalence`: the bimodule categories that are regular
  modules are those with an equivalence of bimodule categories to `Φ`.
-/

open CategoryTheory HigherFusion TensorCat FusionFieldTheory

universe w

namespace HigherFusion

variable {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, w + 1} k}

/-- **The regular module.** A bimodule category from `Vect` to `Φ` is `Φ` as a module over itself
exactly when it is equivalent, as a bimodule category, to `Φ` with the multiplication from the right
and the tensoring with vector spaces from the left. -/
theorem isRegularModule_iff_exists_isEquivalence (M : FinBimodCat k (FinTensorCat.vect k) Φ) :
    IsRegularModule M ↔ ∃ f : M ⟶ vectRegular Φ, f.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨e, _, he, hr⟩
    let F : M.carrier ⥤ (vectRegular Φ).carrier := e
    let _ : F.RightLinear Φ.carrier := ‹e.RightLinear Φ.carrier›
    obtain ⟨f, hf⟩ := Dualizable.exists_hom_vect_left F hr
    exact ⟨f, hf ▸ he⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.toFunctor, f.rightLinear, hf, f.isRightExactLinear⟩

end HigherFusion
