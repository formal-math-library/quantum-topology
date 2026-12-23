import Canon.Lemmas.HigherCat.IsoChain
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Maps

/-!
# The category of constructible bundles over the simplex

The families of constructible bundles over the `n`-simplex, with a space of parameters, form a
category, whose morphisms are the compatible framed maps of the unzips.  The chains of isomorphisms
of such families are the chains of isomorphisms of this category.

## Main definitions

* `HigherFusion.ConstructibleBundle.Hom`: the morphisms.
* `HigherFusion.ConstructibleBundle.isoMk`: isomorphisms, given by isomorphisms of the unzips.
* `HigherFusion.ConstructibleBundle.chainEquiv`: the chains of isomorphisms.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {a n : ℕ}

namespace ConstructibleBundle

/-- A morphism of families of constructible bundles: framed maps of the unzips, over the cubes, that
are compatible with the link maps. -/
@[ext]
structure Hom (X Y : ConstructibleBundle P n) where
  /-- The maps of the unzips. -/
  map : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → Fin (Y.unzip j).dim → ℝ
  /-- Their homotopies of frames. -/
  mapFrame : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : ∀ j, (X.unzip j).IsFramedMap (Y.unzip j) id (overCube P j) (map j) (mapFrame j)
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j →
    Y.link i j h (map j w, w.2) = map i (X.link i j h w, w.2.1, lower h w.2.2) ∧
      ∀ t, Y.frame i j h (map j w, w.2) t * mapFrame j w t =
        mapFrame i (X.link i j h w, w.2.1, lower h w.2.2) t * X.frame i j h w t

variable {X Y Z : ConstructibleBundle P n} {j : Fin (n + 1)}
  {w : (P.prod (cube j)).Points (X.unzip j).dim}

/-- The link maps lead to the unzips. -/
theorem link_mem {i : Fin (n + 1)} (h : i ≤ j) (hw : w ∈ (X.unzip j).space)
    (hi : w.2.2 ∈ face i j) :
    ((X.link i j h w, w.2.1, lower h w.2.2) : (P.prod (cube i)).Points (X.unzip i).dim) ∈
      (X.unzip i).space :=
  (X.isFramedMap i j h).mapsTo w hw hi

/-- Morphisms lead to the unzips. -/
theorem Hom.map_mem (f : Hom X Y) (hw : w ∈ (X.unzip j).space) :
    ((f.map j w, w.2) : (P.prod (cube j)).Points (Y.unzip j).dim) ∈ (Y.unzip j).space :=
  (f.isFramedMap j).mapsTo w hw (mem_overCube hw)

/-- Two morphisms are equal if they agree on the unzips. -/
theorem Hom.ext_of_mem {f g : Hom X Y} (h : ∀ j, ∀ w ∈ (X.unzip j).space, f.map j w = g.map j w ∧
    ∀ t, f.mapFrame j w t = g.mapFrame j w t) : f = g := by
  have hz : ∀ (e : Hom X Y) (j) (w), w ∉ (X.unzip j).space → e.map j w = 0 ∧ e.mapFrame j w = 0 :=
    fun e j w hw => (e.isFramedMap j).eq_zero w fun h => hw h.1
  refine Hom.ext (funext fun j => funext fun w => ?_) (funext fun j => funext fun w => ?_) <;>
    by_cases hw : w ∈ (X.unzip j).space
  · exact (h j w hw).1
  · exact (hz f j w hw).1.trans (hz g j w hw).1.symm
  · exact funext (h j w hw).2
  · exact (hz f j w hw).2.trans (hz g j w hw).2.symm

/-- The values on the unzips of functions that are zero elsewhere. -/
theorem indicator_unzip {E : Type*} [Zero E] (f : (P.prod (cube j)).Points (X.unzip j).dim → E)
    (hw : w ∈ (X.unzip j).space) :
    {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}.indicator f w = f w :=
  indicator_of_mem (s := {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}) ⟨hw, mem_overCube hw⟩ f

/-- The identity. -/
def Hom.id (X : ConstructibleBundle P n) : Hom X X where
  map j := {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}.indicator Prod.fst
  mapFrame j := {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}.indicator 1
  isFramedMap j := .id _ _ (X.isManifold j).subset
  link i j h w hw hi := by
    rw [indicator_unzip _ hw, indicator_unzip _ hw, indicator_unzip _ (link_mem h hw hi),
      indicator_unzip _ (link_mem h hw hi)]
    exact ⟨rfl, fun t => (mul_one _).trans (one_mul _).symm⟩

/-- The composite. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  map j := {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}.indicator fun w =>
    g.map j (f.map j w, w.2)
  mapFrame j := {w ∈ (X.unzip j).space | w.2 ∈ overCube P j}.indicator fun w t =>
    g.mapFrame j (f.map j w, w.2) t * f.mapFrame j w t
  isFramedMap j := (f.isFramedMap j).comp (g.isFramedMap j)
    (ParameterSpace.contDiff_vec_retract _) (mapsTo_id _) (X.isManifold j).subset
  link i j h w hw hi := by
    rw [indicator_unzip _ hw, indicator_unzip _ hw, indicator_unzip _ (link_mem h hw hi),
      indicator_unzip _ (link_mem h hw hi)]
    have hf := f.link i j h w hw hi
    have hg := g.link i j h _ (f.map_mem hw) hi
    dsimp only at hg ⊢
    rw [hf.1] at hg
    refine ⟨hg.1, fun t => ?_⟩
    rw [← mul_assoc, hg.2, mul_assoc, hf.2, mul_assoc]

/-- A morphism is the identity if it is the identity on the unzips. -/
theorem Hom.eq_id_iff {f : Hom X X} : f = Hom.id X ↔ ∀ j, ∀ w ∈ (X.unzip j).space,
    f.map j w = w.1 ∧ ∀ t, f.mapFrame j w t = 1 := by
  have h : ∀ j, ∀ w ∈ (X.unzip j).space, (Hom.id X).map j w = w.1 ∧
      ∀ t, (Hom.id X).mapFrame j w t = 1 := fun j w hw =>
    ⟨indicator_unzip Prod.fst hw, congrFun (indicator_unzip 1 hw)⟩
  refine ⟨fun e => e ▸ h, fun hf => Hom.ext_of_mem fun j w hw => ?_⟩
  exact ⟨(hf j w hw).1.trans (h j w hw).1.symm, fun t => ((hf j w hw).2 t).trans
    ((h j w hw).2 t).symm⟩

/-- A morphism is a composite if it is the composite on the unzips. -/
theorem Hom.comp_eq_iff {f : Hom X Y} {g : Hom Y Z} {e : Hom X Z} :
    f.comp g = e ↔ ∀ j, ∀ w ∈ (X.unzip j).space, g.map j (f.map j w, w.2) = e.map j w ∧
      ∀ t, g.mapFrame j (f.map j w, w.2) t * f.mapFrame j w t = e.mapFrame j w t := by
  have h : ∀ j, ∀ w ∈ (X.unzip j).space, g.map j (f.map j w, w.2) = (f.comp g).map j w ∧
      ∀ t, g.mapFrame j (f.map j w, w.2) t * f.mapFrame j w t = (f.comp g).mapFrame j w t :=
    fun j w hw => ⟨(indicator_unzip (fun w => g.map j (f.map j w, w.2)) hw).symm, fun t => (congrFun
      (indicator_unzip (fun w t => g.mapFrame j (f.map j w, w.2) t * f.mapFrame j w t) hw) t).symm⟩
  refine ⟨fun e => e ▸ h, fun he => Hom.ext_of_mem fun j w hw => ?_⟩
  exact ⟨(h j w hw).1.symm.trans (he j w hw).1, fun t => ((h j w hw).2 t).symm.trans
    ((he j w hw).2 t)⟩

/-- The families of constructible bundles over the `n`-simplex form a category. -/
instance : Category (ConstructibleBundle P n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X _} f := Hom.comp_eq_iff.2 fun j w hw => by
    obtain ⟨h, h'⟩ := Hom.eq_id_iff.1 (Eq.refl (Hom.id X)) j w hw
    rw [h]
    exact ⟨rfl, fun t => (congrArg _ (h' t)).trans (mul_one _)⟩
  comp_id {_ Y} f := Hom.comp_eq_iff.2 fun j w hw => by
    obtain ⟨h, h'⟩ := Hom.eq_id_iff.1 (Eq.refl (Hom.id Y)) j _ (f.map_mem hw)
    exact ⟨h, fun t => (congrArg (· * _) (h' t)).trans (one_mul _)⟩
  assoc f g e := Hom.comp_eq_iff.2 fun j w hw => by
    obtain ⟨h₁, h₁'⟩ := Hom.comp_eq_iff.1 (Eq.refl (f.comp g)) j w hw
    obtain ⟨h₂, h₂'⟩ := Hom.comp_eq_iff.1 (Eq.refl (f.comp (g.comp e))) j w hw
    obtain ⟨h₃, h₃'⟩ := Hom.comp_eq_iff.1 (Eq.refl (g.comp e)) j _ (f.map_mem hw)
    rw [← h₁]
    exact ⟨h₃.trans h₂, fun t => by rw [← h₁', ← h₂', ← h₃', mul_assoc]⟩

/-- Isomorphisms of the unzips that are compatible with the link maps give an isomorphism. -/
def isoMk (Φ : ∀ j : Fin (n + 1), (X.unzip j).Iso (Y.unzip j) (overCube P j))
    (h : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j →
      Y.link i j h ((Φ j).hom w, w.2) = (Φ i).hom (X.link i j h w, w.2.1, lower h w.2.2) ∧
        ∀ t, Y.frame i j h ((Φ j).hom w, w.2) t * (Φ j).homFrame w t =
          (Φ i).homFrame (X.link i j h w, w.2.1, lower h w.2.2) t * X.frame i j h w t) : X ≅ Y where
  hom := ⟨fun j => (Φ j).hom, fun j => (Φ j).homFrame, fun j => (Φ j).isFramedMap_hom, h⟩
  inv :=
    { map := fun j => (Φ j).inv
      mapFrame := fun j => (Φ j).invFrame
      isFramedMap := fun j => (Φ j).isFramedMap_inv
      link := fun i j hij w hw hi => by
        have hj := mem_overCube hw
        have hx : ((Φ j).inv w, w.2) ∈ (X.unzip j).space := (Φ j).isFramedMap_inv.mapsTo w hw hj
        obtain ⟨e, e'⟩ := (Φ j).inv_hom w hw hj
        obtain ⟨h₁, h₂⟩ := h i j hij _ hx hi
        have hy := link_mem hij hx hi
        obtain ⟨e₁, e₂⟩ := (Φ i).hom_inv _ hy (mem_overCube hy)
        dsimp only at h₁ h₂ e₁ e₂
        rw [e] at h₁ h₂
        rw [← h₁] at e₁ e₂
        refine ⟨e₁.symm, fun t => ?_⟩
        rw [← one_mul (X.frame i j hij _ t), ← e₂ t, mul_assoc, mul_assoc, ← mul_assoc _ _
          ((Φ j).invFrame w t), ← h₂ t, mul_assoc, e' t, mul_one] }
  hom_inv_id := Hom.comp_eq_iff.2 fun j w hw => by
    obtain ⟨h₁, h₂⟩ := Hom.eq_id_iff.1 (Eq.refl (𝟙 X)) j w hw
    obtain ⟨h₃, h₄⟩ := (Φ j).hom_inv w hw (mem_overCube hw)
    exact ⟨h₃.trans h₁.symm, fun t => (h₄ t).trans (h₂ t).symm⟩
  inv_hom_id := Hom.comp_eq_iff.2 fun j w hw => by
    obtain ⟨h₁, h₂⟩ := Hom.eq_id_iff.1 (Eq.refl (𝟙 Y)) j w hw
    obtain ⟨h₃, h₄⟩ := (Φ j).inv_hom w hw (mem_overCube hw)
    exact ⟨h₃.trans h₁.symm, fun t => (h₄ t).trans (h₂ t).symm⟩

/-- The chains of isomorphisms of families of constructible bundles are those of the category. -/
def chainEquiv (P : ParameterSpace) (a n : ℕ) :
    Chain P a n ≃ HigherCat.IsoChain (ConstructibleBundle P n) a where
  toFun c :=
    { obj := c.bundle
      hom := fun d e => ⟨c.iso d e, c.isoFrame d e, c.isFramedMap d e, c.link d e⟩
      refl := fun d => Hom.eq_id_iff.2 (c.refl d)
      trans := fun d e f => Hom.comp_eq_iff.2 (c.trans d e f) }
  invFun c :=
    { bundle := c.obj
      iso := fun d e => Hom.map (c.hom d e)
      isoFrame := fun d e => Hom.mapFrame (c.hom d e)
      isFramedMap := fun d e => Hom.isFramedMap (c.hom d e)
      refl := fun d => Hom.eq_id_iff.1 (c.refl d)
      trans := fun d e f => Hom.comp_eq_iff.1 (c.trans d e f)
      link := fun d e => Hom.link (c.hom d e) }

end ConstructibleBundle

end HigherFusion

end
