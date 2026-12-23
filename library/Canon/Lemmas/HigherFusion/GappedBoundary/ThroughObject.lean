/-
Objects that are cut out of finite sums of copies of one object, seen as modules over its
endomorphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleRightExact
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Objects through a generator, as modules

Let `Y` be an object of a preadditive category `L`. An object `q` passes through `Y` when its
identity is a finite sum of composites `q ⟶ Y ⟶ q`; these are the retracts of finite direct
sums of copies of `Y`, and they form the full subcategory `Through Y`. The functor
`Hom(Y, -)` to modules over `(End Y)ᵐᵒᵖ` is fully faithful on it, and when idempotents of `L`
split its essential image is closed under retracts. This embeds the part of a linear category
with finite colimits that a linear functor out of a finite semisimple category reaches into an
abelian category, so that universal properties stated for abelian targets extend to all
finitely cocomplete targets.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits

universe v u

variable {L : Type u} [Category.{v} L] [Preadditive L]

/-- The objects that pass through `Y`: the identity is a finite sum of composites through
`Y`. -/
def through (Y : L) : ObjectProperty L := fun q =>
  ∃ (n : ℕ) (a : Fin n → (q ⟶ Y)) (b : Fin n → (Y ⟶ q)), ∑ t, a t ≫ b t = 𝟙 q

/-- The full subcategory of the objects that pass through `Y`. -/
abbrev Through (Y : L) : Type u := (through Y).FullSubcategory

/-- A retract of an object that passes through `Y` passes through `Y`. -/
theorem through.of_retract {Y q q' : L} (h : through Y q) (r : Retract q' q) : through Y q' := by
  obtain ⟨n, a, b, hab⟩ := h
  refine ⟨n, fun t => r.i ≫ a t, fun t => b t ≫ r.r, ?_⟩
  calc ∑ t, (r.i ≫ a t) ≫ b t ≫ r.r = r.i ≫ (∑ t, a t ≫ b t) ≫ r.r := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 q' := by simp [hab]

/-- The image under an additive functor of an object that passes through `g` passes through the
image of `g`. -/
theorem through.map {M : Type*} [Category M] [Preadditive M] {g q : M}
    (h : ∃ (n : ℕ) (a : Fin n → (q ⟶ g)) (b : Fin n → (g ⟶ q)), ∑ t, a t ≫ b t = 𝟙 q)
    (F : M ⥤ L) [F.Additive] : through (F.obj g) (F.obj q) := by
  obtain ⟨n, a, b, hab⟩ := h
  refine ⟨n, fun t => F.map (a t), fun t => F.map (b t), ?_⟩
  simp only [← F.map_comp, ← F.map_sum, hab, F.map_id]

/-- Passing through an object is transitive. -/
theorem through.trans {X Y q : L} (h : through Y q) (h' : through X Y) : through X q := by
  classical
  obtain ⟨n, a, b, hab⟩ := h
  obtain ⟨m, c, d, hcd⟩ := h'
  refine ⟨n * m, fun s => a (finProdFinEquiv.symm s).1 ≫ c (finProdFinEquiv.symm s).2,
    fun s => d (finProdFinEquiv.symm s).2 ≫ b (finProdFinEquiv.symm s).1, ?_⟩
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin n × Fin m => (a p.1 ≫ c p.2) ≫ d p.2 ≫ b p.1) (fun _ => rfl),
    Fintype.sum_prod_type]
  calc ∑ t, ∑ s, (a t ≫ c s) ≫ d s ≫ b t = ∑ t, a t ≫ (∑ s, c s ≫ d s) ≫ b t := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 q := by simp [hcd, hab]

/-- An object passes through every object that it is a retract of. -/
theorem through.of_retract_self {Y q : L} (r : Retract q Y) : through Y q :=
  ⟨1, fun _ => r.i, fun _ => r.r, by simp⟩

/-- The functor `Hom(Y, -)` on the objects that pass through `Y`, with values in modules over
`(End Y)ᵐᵒᵖ`. -/
def throughHom (Y : L) : Through Y ⥤ ModuleCat.{v} (End Y)ᵐᵒᵖ :=
  (through Y).ι ⋙ preadditiveCoyonedaObj Y

instance throughHom_additive (Y : L) : (throughHom Y).Additive := by
  unfold throughHom; infer_instance

instance throughHom_faithful (Y : L) : (throughHom Y).Faithful where
  map_injective {q q'} f g hfg := by
    apply ObjectProperty.hom_ext
    obtain ⟨n, a, b, hab⟩ := q.2
    have h : ∀ y : Y ⟶ q.obj, y ≫ f.hom = y ≫ g.hom := fun y =>
      congrArg (fun φ => φ.hom y) hfg
    calc f.hom = (∑ t, a t ≫ b t) ≫ f.hom := by rw [hab, Category.id_comp]
      _ = (∑ t, a t ≫ b t) ≫ g.hom := by
        simp only [Preadditive.sum_comp, Category.assoc, h]
      _ = g.hom := by rw [hab, Category.id_comp]

instance throughHom_full (Y : L) : (throughHom Y).Full where
  map_surjective {q q'} φ := by
    obtain ⟨n, a, b, hab⟩ := q.2
    let ψ : (Y ⟶ q.obj) →ₗ[(End Y)ᵐᵒᵖ] (Y ⟶ q'.obj) := φ.hom
    refine ⟨ObjectProperty.homMk (∑ t, a t ≫ ψ (b t)), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun y : Y ⟶ q.obj => ?_)
    change y ≫ (∑ t, a t ≫ ψ (b t)) = ψ y
    have hsmul : ∀ (e : End Y) (y : Y ⟶ q.obj), ψ (e ≫ y) = e ≫ ψ y := fun e y =>
      ψ.map_smul (MulOpposite.op e) y
    calc y ≫ (∑ t, a t ≫ ψ (b t)) = ∑ t, (y ≫ a t) ≫ ψ (b t) := by
          simp [Preadditive.comp_sum]
      _ = ∑ t, ψ ((y ≫ a t) ≫ b t) := by simp only [hsmul]
      _ = ψ (∑ t, (y ≫ a t) ≫ b t) := (map_sum ψ _ _).symm
      _ = ψ y := by
          congr 1
          simp only [Category.assoc, ← Preadditive.comp_sum, hab, Category.comp_id]

/-- When idempotents split, the essential image of `Hom(Y, -)` on the objects that pass through
`Y` is closed under retracts. -/
theorem throughHom_essImage_of_retract [HasCoequalizers L] {Y : L}
    {Z Z' : ModuleCat.{v} (End Y)ᵐᵒᵖ} (h : (throughHom Y).essImage Z) (r : Retract Z' Z) :
    (throughHom Y).essImage Z' := by
  obtain ⟨q, ⟨φ⟩⟩ := h
  obtain ⟨p, hp⟩ := (throughHom Y).map_surjective (φ.hom ≫ r.r ≫ r.i ≫ φ.inv)
  have hpp : p ≫ p = p := (throughHom Y).map_injective (by simp [hp])
  obtain ⟨x, i, e, hie, hei⟩ := exists_split_of_idempotent p.hom (congrArg (·.hom) hpp)
  let x' : Through Y := ⟨x, q.2.of_retract ⟨i, e, hie⟩⟩
  let i' : x' ⟶ q := ObjectProperty.homMk i
  let e' : q ⟶ x' := ObjectProperty.homMk e
  have h₁ : i' ≫ e' = 𝟙 x' := ObjectProperty.hom_ext _ hie
  have h₂ : e' ≫ i' = p := ObjectProperty.hom_ext _ hei
  refine ⟨x', ⟨{ hom := (throughHom Y).map i' ≫ φ.hom ≫ r.r
                 inv := r.i ≫ φ.inv ≫ (throughHom Y).map e'
                 hom_inv_id := ?_
                 inv_hom_id := ?_ }⟩⟩
  · have hk : φ.hom ≫ r.r ≫ r.i ≫ φ.inv = (throughHom Y).map p := hp.symm
    simp only [Category.assoc, reassoc_of% hk, ← Functor.map_comp]
    rw [← h₂]; simp [h₁]
  · have hk : (throughHom Y).map e' ≫ (throughHom Y).map i' =
        φ.hom ≫ r.r ≫ r.i ≫ φ.inv := by rw [← Functor.map_comp, h₂, hp]
    simp only [Category.assoc, reassoc_of% hk]
    simp

section Linear

universe w

variable {k : Type w} [Field k] [Linear k L]

attribute [local instance] ModuleCat.Algebra.instLinear

instance through_ι_linear (Y : L) : (through Y).ι.Linear k where

/-- `Hom(Y, -)` is `k`-linear, `k` acting on modules through `(End Y)ᵐᵒᵖ`. -/
theorem throughHom_linear (Y : L) : (throughHom Y).Linear k where
  map_smul {q q'} f c := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y : Y ⟶ q.obj => ?_)
    change y ≫ (c • f.hom) = algebraMap k (End Y) c ≫ (y ≫ f.hom)
    simp [Algebra.algebraMap_eq_smul_one, End.one_def]
    exact ((Linear.smul_comp Y Y q'.obj c (𝟙 Y) (y ≫ f.hom)).trans (by rw [Category.id_comp])).symm

end Linear

end HigherFusion
