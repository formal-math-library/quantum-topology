import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Logic.Equiv.Prod

/-!
# The two components of base change along a double cover

Let `Q : A ⥤ C` be pullback along a double cover `P ⟶ B`, let `W` be that of `P ×_B P`, with the
pullbacks `J₁`, `J₂` along the two projections and `Φ₁`, `Φ₂` along the two sheets over the first.
If base change sends `ε : Q b ⟶ M` to a terminal arrow and maps in `W` are pairs of maps on the
sheets, then maps into `Q b` are pairs of maps into `M`, by `ε` and `ε` twisted by the sheet
exchange.

## Main results

* `CategoryTheory.bijective_pair_of_baseChange`: the statement.
-/

namespace CategoryTheory

open Category

variable {A C W : Type*} [Category* A] [Category* C] [Category* W]
  {Q : A ⥤ C} {J₁ J₂ : C ⥤ W} {Φ₁ Φ₂ : W ⥤ C} {U : C ⥤ C}

/-- **Maps into the pullback of a pushforward along a double cover are pairs of maps.** -/
theorem bijective_pair_of_baseChange (h₁₁ : J₁ ⋙ Φ₁ = 𝟭 C) (h₁₂ : J₁ ⋙ Φ₂ = 𝟭 C)
    (h₂₁ : J₂ ⋙ Φ₁ = 𝟭 C) (h₂₂ : J₂ ⋙ Φ₂ = U) (hQ : Q ⋙ J₁ = Q ⋙ J₂)
    (hΦ : ∀ x y : W, Function.Bijective fun f : x ⟶ y => (Φ₁.map f, Φ₂.map f))
    (ν : 𝟭 C ≅ U) {b : A} {M : C} (t : b ⟶ b) (htt : t ≫ t = 𝟙 b) {p : Q.obj b = U.obj (Q.obj b)}
    (hν : ν.hom.app (Q.obj b) = Q.map t ≫ eqToHom p) {ε : Q.obj b ⟶ M} {N : C}
    (hbc : Function.Bijective fun h : N ⟶ Q.obj b =>
      J₁.map h ≫ eqToHom (Functor.congr_obj hQ b) ≫ J₂.map ε) :
    Function.Bijective fun h : N ⟶ Q.obj b => (h ≫ ε, h ≫ Q.map t ≫ ε) := by
  have hU : eqToHom p ≫ U.map ε = Q.map t ≫ ε ≫ ν.hom.app M := by
    have hn : ε ≫ ν.hom.app M = ν.hom.app (Q.obj b) ≫ U.map ε := ν.hom.naturality ε
    rw [hn, hν, assoc, ← Q.map_comp_assoc, htt, Q.map_id, id_comp]
  let e₁ : (Φ₁.obj (J₁.obj N) ⟶ Φ₁.obj (J₂.obj M)) ≃ (N ⟶ M) :=
    (eqToIso (Functor.congr_obj h₁₁ N)).homCongr (eqToIso (Functor.congr_obj h₂₁ M))
  let e₂ : (Φ₂.obj (J₁.obj N) ⟶ Φ₂.obj (J₂.obj M)) ≃ (N ⟶ M) :=
    (eqToIso (Functor.congr_obj h₁₂ N)).homCongr
      (eqToIso (Functor.congr_obj h₂₂ M) ≪≫ (ν.app M).symm)
  refine Eq.mp (congrArg Function.Bijective ?_)
    (((e₁.prodCongr e₂).bijective.comp (hΦ (J₁.obj N) (J₂.obj M))).comp hbc)
  have c₁₁ : ∀ {x y : C} (f : x ⟶ y), Φ₁.map (J₁.map f) =
      eqToHom (Functor.congr_obj h₁₁ x) ≫ f ≫ eqToHom (Functor.congr_obj h₁₁ y).symm :=
    fun f => Functor.congr_hom h₁₁ f
  have c₁₂ : ∀ {x y : C} (f : x ⟶ y), Φ₂.map (J₁.map f) =
      eqToHom (Functor.congr_obj h₁₂ x) ≫ f ≫ eqToHom (Functor.congr_obj h₁₂ y).symm :=
    fun f => Functor.congr_hom h₁₂ f
  have c₂₁ : ∀ {x y : C} (f : x ⟶ y), Φ₁.map (J₂.map f) =
      eqToHom (Functor.congr_obj h₂₁ x) ≫ f ≫ eqToHom (Functor.congr_obj h₂₁ y).symm :=
    fun f => Functor.congr_hom h₂₁ f
  have c₂₂ : ∀ {x y : C} (f : x ⟶ y), Φ₂.map (J₂.map f) =
      eqToHom (Functor.congr_obj h₂₂ x) ≫ U.map f ≫ eqToHom (Functor.congr_obj h₂₂ y).symm :=
    fun f => Functor.congr_hom h₂₂ f
  funext h
  refine Prod.ext ?_ ?_
  · simp [e₁, c₁₁, c₂₁, eqToHom_map]
  · simp [e₂, c₁₂, c₂₂, eqToHom_map, reassoc_of% hU]

end CategoryTheory
