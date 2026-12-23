/-
The linear maps from a representation of the second factor of a product of group functors.
-/
import Canon.Lemmas.Links2.GroupFunctor.CommutingPoints
import Canon.Lemmas.Links2.GroupFunctor.HomEval
import Canon.Lemmas.Links2.GroupFunctor.Product
import Canon.Published2.GroupFunctor.Restrict

/-!
# Linear maps that commute with the second factor

Let `X` be a representation of a product `G₁ × G₂` of group functors over a field and `b` a
representation of `G₂`.

* `Published2.GroupFunctor.homSnd b X`: the linear maps from `b` to `X` that commute with `G₂`.
* `Published2.GroupFunctor.act_comp_homSnd_mem`: the points of `G₁` keep these maps.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The linear maps from `b` to `X` that commute with the points of `G₂`. -/
abbrev homSnd (b : Rep G₂) (X : Rep (G₁ ⊗ G₂)) : Submodule k (b →ₗ[k] X) :=
  Rep.homSubmodule b ((Rep.restrict (inr G₁ G₂)).obj X)

/-- The maps in `R ⊗ Hom(b, X)` commute with the points of `G₂`. -/
theorem act_comp_homEval {b : Rep G₂} {X : Rep (G₁ ⊗ G₂)} (R : CommAlgCat.{u} k) (h : G₂.obj R)
    (t : R ⊗[k] homSnd b X) : X.act R (((inr G₁ G₂).app R).hom h) ∘ₗ homEval (homSnd b X) R t =
      homEval (homSnd b X) R t ∘ₗ b.act R h := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add x y hx hy => rw [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul r f =>
    rw [homEval_tmul, LinearMap.comp_smul, LinearMap.smul_comp]
    exact congrArg (r • ·) (f.2 R h)

/-- Acting with a point of `G₁` keeps the maps that commute with `G₂`. -/
theorem act_comp_homSnd_mem (b : Rep G₂) [Module.Finite k b] (X : Rep (G₁ ⊗ G₂))
    (R : CommAlgCat.{u} k) (g : G₁.obj R) (x : R ⊗[k] homSnd b X) :
    X.act R (((inl G₁ G₂).app R).hom g) ∘ₗ homEval (homSnd b X) R x ∈
      LinearMap.range (homEval (homSnd b X) R) := by
  refine act_comp_homEval_mem X (homSnd b X) R _ (fun l f hf S h => ?_) x
  have e₁ := ConcreteCategory.congr_hom ((inl G₁ G₂).naturality (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S))) g
  have e₂ := ConcreteCategory.congr_hom ((inr G₁ G₂).naturality (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S))) h
  have hc := dualAction_comm X (((inl G₁ G₂).app R).hom g) (((inr G₁ G₂).app S).hom h)
    (e₁ ▸ e₂ ▸ commute_inl_inr G₁ G₂ _ _ _) l
  have hf' : X.act S (((inr G₁ G₂).app S).hom h) ∘ₗ f.baseChange S = f.baseChange S ∘ₗ b.act S h :=
    hf S h
  change X.act S (((inr G₁ G₂).app S).hom h) ∘ₗ (X.dualAction _ l ∘ₗ f).baseChange S =
    (X.dualAction _ l ∘ₗ f).baseChange S ∘ₗ b.act S h
  rw [LinearMap.baseChange_comp, ← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hf',
    LinearMap.comp_assoc]

end Published2.GroupFunctor
