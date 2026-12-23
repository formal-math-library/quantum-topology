/-
A retract of a two-sided unit is its own square.
-/
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of a two-sided unit

If `I` is a unit on both sides for a functor of two variables `T`, its endomorphisms commute, so a
retract `e` of `I` has `T (e, e) ≅ e`. No coherence between the two unit isomorphisms is assumed.

* `CategoryTheory.Retract.nonempty_obj_self_iso`: the statement.
-/

namespace CategoryTheory

variable {𝒞 : Type*} [Category 𝒞] (T : 𝒞 × 𝒞 ⥤ 𝒞) {I : 𝒞}

/-- The square of a retract of a two-sided unit is the retract. -/
theorem Retract.nonempty_obj_self_iso (lu : Prod.sectR I 𝒞 ⋙ T ≅ 𝟭 𝒞)
    (ru : Prod.sectL 𝒞 I ⋙ T ≅ 𝟭 𝒞) {e : 𝒞} (R : Retract e I) :
    Nonempty (T.obj (e, e) ≅ e) := by
  let l : T.obj (I, I) ≅ I := lu.app I
  let r : T.obj (I, I) ≅ I := ru.app I
  have hl : ∀ f : I ⟶ I, T.map (Prod.mkHom (𝟙 I) f) = l.hom ≫ f ≫ l.inv := fun f => by
    exact ((Iso.eq_comp_inv l).2 (lu.hom.naturality f)).trans (Category.assoc _ _ _)
  have hr : ∀ f : I ⟶ I, T.map (Prod.mkHom f (𝟙 I)) = r.hom ≫ f ≫ r.inv := fun f => by
    exact ((Iso.eq_comp_inv r).2 (ru.hom.naturality f)).trans (Category.assoc _ _ _)
  let α : I ≅ I := l.symm ≪≫ r
  have hα : ∀ f g : I ⟶ I, (α.hom ≫ f ≫ α.inv) ≫ g = g ≫ α.hom ≫ f ≫ α.inv := fun f g => by
    have e₁ : Prod.mkHom f (𝟙 I) ≫ Prod.mkHom (𝟙 I) g =
        Prod.mkHom (𝟙 I) g ≫ Prod.mkHom f (𝟙 I) := by
      simp
    have h := congrArg T.map e₁
    rw [T.map_comp, T.map_comp, hl, hr] at h
    have h' := congrArg (fun t => l.inv ≫ t ≫ l.hom) h
    simpa [α] using h'
  let p : I ⟶ I := R.r ≫ R.i
  have hp : p ≫ p = p := by simp [p]
  have hc : ∀ f g : I ⟶ I, f ≫ g = g ≫ f := fun f g => by
    simpa using hα (α.inv ≫ f ≫ α.hom) g
  have hp' : α.hom ≫ p ≫ α.inv = p := by
    rw [← Category.assoc, hc α.hom p, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have key : T.map (Prod.mkHom p p) = l.hom ≫ p ≫ l.inv := by
    have e₁ : Prod.mkHom p p = Prod.mkHom p (𝟙 I) ≫ Prod.mkHom (𝟙 I) p := by simp
    have h : r.hom ≫ p ≫ r.inv = l.hom ≫ p ≫ l.inv := by
      calc r.hom ≫ p ≫ r.inv = l.hom ≫ (α.hom ≫ p ≫ α.inv) ≫ l.inv := by simp [α]
        _ = l.hom ≫ p ≫ l.inv := by rw [hp']
    rw [e₁, T.map_comp, hl, hr, h]
    simp [reassoc_of% hp]
  let ii : T.obj (e, e) ⟶ T.obj (I, I) := T.map (Prod.mkHom R.i R.i)
  let rr : T.obj (I, I) ⟶ T.obj (e, e) := T.map (Prod.mkHom R.r R.r)
  have hir : ii ≫ rr = 𝟙 _ := by
    rw [← T.map_comp]
    exact (congrArg T.map (Prod.ext R.retract R.retract)).trans (T.map_id (e, e))
  have hri : rr ≫ ii = l.hom ≫ p ≫ l.inv := by
    rw [← key, ← T.map_comp]
    exact congrArg T.map (by simp [p])
  refine ⟨⟨ii ≫ l.hom ≫ R.r, R.i ≫ l.inv ≫ rr, ?_, ?_⟩⟩
  · calc (ii ≫ l.hom ≫ R.r) ≫ R.i ≫ l.inv ≫ rr = ii ≫ (l.hom ≫ p ≫ l.inv) ≫ rr := by simp [p]
      _ = (ii ≫ rr) ≫ (ii ≫ rr) := by rw [← hri]; simp
      _ = 𝟙 _ := by rw [hir, Category.id_comp]
  · calc (R.i ≫ l.inv ≫ rr) ≫ ii ≫ l.hom ≫ R.r = R.i ≫ l.inv ≫ (rr ≫ ii) ≫ l.hom ≫ R.r := by simp
      _ = R.i ≫ p ≫ R.r := by rw [hri]; simp
      _ = 𝟙 _ := by simp [p]

end CategoryTheory
