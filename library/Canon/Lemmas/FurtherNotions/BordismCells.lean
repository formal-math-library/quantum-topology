/-
A bicategory of all bordisms has the generators and relations of the bordism bicategory.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.CellBiequivalence
import Canon.Lemmas.FurtherNotions.BordismCells.ForgetModel

/-!
# Bicategories of all bordisms

Let the cells of a symmetric monoidal bicategory `M` be bordisms (`BordismB.MonoidalCells`).  When
every manifold and every bordism occurs, and every class of bordisms exactly once, `M` and the
bordism bicategory `BordismB.BordismBicat m` have one presentation: the presentation of `M` by all
its cells has a model in either that satisfies the criterion for a biequivalence.

## Main results

* `FurtherNotions.BordismCells.isBiequivalence_forgetModel`: the model in the bordism bicategory.
* `FurtherNotions.BordismCells.exists_presentation`: the common presentation.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

namespace FurtherNotions.BordismCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂)

include K in
/-- Every bordism between the manifolds of two objects is the bordism of a 1-cell, if every bordism
occurs. -/
theorem exists_bord_eq (h₁ : ∀ a b : M.carrier, Function.Surjective fun f : a ⟶ b => hom f)
    {a b : M.carrier} {X Y : (BordismBicat m).carrier} (hx : obj a = X) (hy : obj b = Y)
    (W : X ⟶ Y) : ∃ f : a ⟶ b, K.bord hx hy f = W := by
  subst hx hy
  exact h₁ a b W

/-- Every class of bordisms between the bordisms of two 1-cells is the class of exactly one
2-cell, if this holds for the readings of `M`. -/
theorem forget_bijective
    (h₂ : ∀ {a b : M.carrier} (f g : a ⟶ b), Function.Bijective fun η : f ⟶ g => hom₂ η)
    {a b : M.carrier} {X Y : (BordismBicat m).carrier} (hx : obj a = X) (hy : obj b = Y)
    (f g : a ⟶ b) : Function.Bijective fun η : f ⟶ g => K.forget hx hy η := by
  subst hx hy
  exact h₂ f g

variable (h₀ : Function.Surjective obj)
  (h₁ : ∀ a b : M.carrier, Function.Surjective fun f : a ⟶ b => hom f)
  (h₂ : ∀ {a b : M.carrier} (f g : a ⟶ b), Function.Bijective fun η : f ⟶ g => hom₂ η)

include h₀ h₁ h₂

/-- When every manifold and every bordism occurs, and every class of bordisms exactly once, the
cells of `M`, read as manifolds, bordisms and classes, are a presentation of the bordism
bicategory. -/
theorem isBiequivalence_forgetModel : (forgetModel K (M.fullModel id)).IsBiequivalence := by
  refine ⟨fun X => ?_, fun a b W => ?_, fun {a b} f g θ => ?_, fun {a b f g} p q => ⟨fun h => ?_,
    fun h => h _ (forgetModel K (M.fullModel id))⟩⟩
  · obtain ⟨c, rfl⟩ := h₀ X
    exact ⟨.of c, ⟨Bicategory.Equivalence.id _⟩⟩
  · obtain ⟨f, rfl⟩ := exists_bord_eq K h₁ (obj_evalWord K id a) (obj_evalWord K id b) W
    exact ⟨.word (.gen f), ⟨Iso.refl _⟩⟩
  · let i := (sentenceCmp K id (fun h => h) f).homCongr (sentenceCmp K id (fun h => h) g)
    obtain ⟨η, hη⟩ := (forget_bijective K h₂ (obj_evalWord K id a) (obj_evalWord K id b) _ _).2
      (i.symm θ)
    exact ⟨.single (.word (.gen η)), (congrArg i hη).trans (i.apply_symm_apply θ)⟩
  · refine (M.cellModel_paragraph_eq_iff _ _ _ p q).1
      ((forget_bijective K h₂ (obj_evalWord K id a) (obj_evalWord K id b) _ _).1 ?_)
    exact (forwards_paragraph K (M.fullModel id) p).forget_eq
      (h ▸ forwards_paragraph K (M.fullModel id) q)

include K in
/-- When every manifold and every bordism occurs, and every class of bordisms exactly once, `M` and
the bordism bicategory have one presentation. -/
theorem exists_presentation :
    ∃ (Q : SymmetricMonoidalPresentation.{1}) (φ : Q.Model M) (ψ : Q.Model (BordismBicat m)),
      φ.IsBiequivalence ∧ ψ.IsBiequivalence ∧ ∀ x, ψ.obj x = obj (φ.obj x) :=
  ⟨_, _, _, M.fullModel_isBiequivalence, isBiequivalence_forgetModel K h₀ h₁ h₂, fun _ => rfl⟩

end FurtherNotions.BordismCells
