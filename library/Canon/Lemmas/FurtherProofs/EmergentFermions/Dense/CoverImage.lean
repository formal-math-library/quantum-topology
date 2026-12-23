/-
Images of covers, and 2-morphisms into covered objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover

/-!
# Images of covers

A pseudofunctor takes covers to covers, and a cover by given objects is one by equivalent objects.
2-morphisms into a covered object are determined after the 1-morphisms back of the cover.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectCover.map`,
  `FurtherProofs.EmergentFermions.ObjectCover.replace`: these covers.
* `FurtherProofs.EmergentFermions.ObjectCover.hom_ext_back`: 2-morphisms into a covered object.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions.ObjectCover

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N] {ι ι' : Type*}
  {R : ι → M} {X : M} (c : ObjectCover R X)

/-- The image of a cover. -/
def map (F : M ⥤ᵖ N) : ObjectCover (fun i => F.obj (R i)) (F.obj X) where
  index := c.index
  obj := c.obj
  point i := F.map (c.point i)
  back i := F.map (c.back i)
  sec i := (F.mapId X).inv ≫ F.map₂ (c.sec i) ≫ (F.mapComp _ _).hom
  ret i := (F.mapComp _ _).inv ≫ F.map₂ (c.ret i) ≫ (F.mapId X).hom

/-- If a cover splits after a pseudofunctor, then its image splits. -/
theorem sum_map_part [∀ a b : N, Preadditive (a ⟶ b)] {F : M ⥤ᵖ N} (hc : c.Splits F) :
    ∑ i, (c.map F).part i = 𝟙 (𝟙 (F.obj X)) := by
  have h (i : c.index) : (c.map F).part i =
      (F.mapId X).inv ≫ F.map₂ (c.part i) ≫ (F.mapId X).hom := by
    simp [part, map]
  change ∑ i : c.index, (c.map F).part i = _
  simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  rw [show ∑ i, F.map₂ (c.part i) = 𝟙 _ from hc]
  simp

section Replace

/-- A composite, through an equivalence and back. -/
def throughEquivalence {a b b' d : M} {e : b ⟶ b'} (he : Bicategory.IsEquivalence e) (f : a ⟶ b)
    (g : b ⟶ d) : f ≫ g ≅ (f ≫ e) ≫ he.choose ≫ g :=
  whiskerLeftIso f ((λ_ g).symm ≪≫ whiskerRightIso he.choose_spec.1.some g ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

variable {R' : ι' → M} (φ : ι → ι') {f : ∀ i, R i ⟶ R' (φ i)}
  (hf : ∀ i, Bicategory.IsEquivalence (f i))

/-- A cover by given objects, as one by equivalent objects. -/
def replace : ObjectCover R' X where
  index := c.index
  obj i := φ (c.obj i)
  point i := (hf (c.obj i)).choose ≫ c.point i
  back i := c.back i ≫ f (c.obj i)
  sec i := c.sec i ≫ (throughEquivalence (hf (c.obj i)) _ _).hom
  ret i := (throughEquivalence (hf (c.obj i)) _ _).inv ≫ c.ret i

theorem replace_part (i : c.index) : (c.replace φ hf).part i = c.part i := by
  simp [part, replace]

end Replace

variable [∀ a b : M, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M]

include k in
/-- 2-morphisms into a covered object agree if they agree after the 1-morphisms back. -/
theorem hom_ext_back (hc : ∑ i, c.part i = 𝟙 (𝟙 X)) {T : M} {g h : T ⟶ X} {u v : g ⟶ h}
    (huv : ∀ i, u ▷ c.back i = v ▷ c.back i) : u = v := by
  have e (t : g ⟶ h) : t = (ρ_ g).inv ≫ (∑ i, g ◁ c.sec i ≫ (α_ _ _ _).inv ≫
      t ▷ c.back i ▷ c.point i ≫ (α_ _ _ _).hom ≫ h ◁ c.ret i) ≫ (ρ_ h).hom := by
    have h' (i : c.index) : g ◁ c.sec i ≫ (α_ _ _ _).inv ≫
        t ▷ c.back i ▷ c.point i ≫ (α_ _ _ _).hom ≫ h ◁ c.ret i = g ◁ c.part i ≫ t ▷ 𝟙 X := by
      rw [Bicategory.whiskerLeft_comp, Category.assoc, whisker_exchange]
      simp
    simp only [h', ← Preadditive.sum_comp, ← whiskerLeft_sum (k := k), hc]
    simp
  rw [e u, e v]
  simp only [huv]

end FurtherProofs.EmergentFermions.ObjectCover

end
