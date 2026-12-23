import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Lemmas.Links3.Proofs.HigherCat.GammaSpaces
import Canon.Published3.SegalSpace.GammaObject

/-!
# The pointed maps of a simplex and of a pair

The proofs record a pointed map between the sets `⟨m⟩` by its values away from the base point. In
this form Segal's functor from the opposite simplex category is the official one, and the first
component and the product of a pair in a diagram on `Γ × (Δ^op)^n` are the first entry and the
multiplication of the Γ-object that the diagram is.

## Main results

* `Published3.Links.GammaMaps.ofSimplex_comp_toCanonGamma`: the two forms of Segal's functor.
* `Published3.Links.GammaMaps.pairFst_eq_entry`: the first component of a pair.
* `Published3.Links.GammaMaps.pairMul_eq_mul`: the product of a pair.
-/

universe u

open CategoryTheory HigherCat.Bridge

namespace Published3.Links.GammaMaps

/-- The pointed map induced by a monotone map is the value of Segal's functor. -/
theorem homEquiv_ofSimplexHom {a b : SimplexCategory} (θ : a ⟶ b) :
    GammaSpaces.homEquiv _ _ (Canon.SegalGamma.ofSimplexHom θ) = GammaObject.ofSimplex.map θ.op :=
  ((Equiv.symm_apply_eq (GammaSpaces.homEquiv _ _)).1 (toCanonGamma_map_ofSimplex θ.op)).symm

/-- **Segal's functor.** The two functors from the opposite simplex category to `Γ` agree. -/
theorem ofSimplex_comp_toCanonGamma :
    GammaObject.ofSimplex ⋙ toCanonGamma = Canon.SegalGamma.ofSimplex :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ θ =>
    (toCanonGamma_map_ofSimplex θ).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {n : ℕ} (A : Canon.GammaSpace.{u} (n + 1))

/-- The first component of a pair is its entry number `0`. -/
theorem pairFst_eq_entry : A.pairFst = GammaObject.entry (ofGammaSpace A) 2 0 :=
  congrArg A.levels.map (toCanonGamma_map_segalMorphism 2 0).symm

/-- The second component of a pair is its entry number `1`. -/
theorem pairSnd_eq_entry : A.pairSnd = GammaObject.entry (ofGammaSpace A) 2 1 :=
  congrArg A.levels.map (toCanonGamma_map_segalMorphism 2 1).symm

/-- The product of a pair is the second leg of the multiplication. -/
theorem pairMul_eq_mul :
    A.pairMul = (GammaObject.mul (ofGammaSpace A)).map Limits.WalkingSpan.Hom.snd := by
  refine congrArg A.levels.map (Canon.SegalGamma.Hom.ext (funext fun i => ?_))
  fin_cases i <;> rfl

end Published3.Links.GammaMaps
