/-
Functors on the category `B` are determined by dots and crossings.
-/
import Canon.KacMoody.Half
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear functors on the category `B`

The arrows of Rouquier's category `B` are the combinations of composites of dots and crossings, so
linear functors on `B`, or on full subcategories such as the quiver Hecke algebras `R(ν)`, agree
when they agree on objects, dots and crossings.

## Main results

* `KacMoody.B.functor_ext`
-/

universe u w v₁ u₁

open CategoryTheory PresentedBicategory Bicategory

namespace KacMoody.B

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {S : ObjectProperty (obj k Q ⟶ obj k Q)} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] {F G : S.FullSubcategory ⥤ C}

/-- Linear functors on a full subcategory of `B` that agree on objects, dots and crossings are
equal. -/
theorem functor_ext [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (hS : ∀ u s t v, S (word k Q v ≫ (E k Q t ≫ E k Q s) ≫ word k Q u) →
      S (word k Q v ≫ (E k Q s ≫ E k Q t) ≫ word k Q u))
    (hobj : ∀ f, F.obj f = G.obj f)
    (hdot : ∀ u s v (h : S (word k Q v ≫ E k Q s ≫ word k Q u)),
      F.map (ObjectProperty.homMk (word k Q v ◁ dot k Q s ▷ word k Q u) :
        (⟨_, h⟩ : S.FullSubcategory) ⟶ ⟨_, h⟩) ≍
      G.map (ObjectProperty.homMk (word k Q v ◁ dot k Q s ▷ word k Q u) :
        (⟨_, h⟩ : S.FullSubcategory) ⟶ ⟨_, h⟩))
    (hcross : ∀ u s t v (h : S (word k Q v ≫ (E k Q t ≫ E k Q s) ≫ word k Q u)),
      F.map (ObjectProperty.homMk (word k Q v ◁ cross k Q s t ▷ word k Q u) :
        (⟨_, h⟩ : S.FullSubcategory) ⟶ ⟨_, hS u s t v h⟩) ≍
      G.map (ObjectProperty.homMk (word k Q v ◁ cross k Q s t ▷ word k Q u) :
        (⟨_, h⟩ : S.FullSubcategory) ⟶ ⟨_, hS u s t v h⟩)) : F = G := by
  have comp {f g h : S.FullSubcategory} {d : f ⟶ g} {e : g ⟶ h}
      (hd : F.map d = eqToHom (hobj f) ≫ G.map d ≫ eqToHom (hobj g).symm)
      (he : F.map e = eqToHom (hobj g) ≫ G.map e ≫ eqToHom (hobj h).symm) :
      F.map (d ≫ e) = eqToHom (hobj f) ≫ G.map (d ≫ e) ≫ eqToHom (hobj h).symm := by
    simp [hd, he]
  have diag (l : List (Layer I (HalfGen I))) (f g : S.FullSubcategory)
      (hl : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        () f.obj.1 g.obj.1 l) :
      F.map (ObjectProperty.homMk (cell f.obj g.obj _ (prod_mem_cells hl))) =
        eqToHom (hobj f) ≫ G.map (ObjectProperty.homMk (cell f.obj g.obj _ (prod_mem_cells hl))) ≫
          eqToHom (hobj g).symm := by
    induction l generalizing f with
    | nil =>
      obtain rfl : f = g := ObjectProperty.FullSubcategory.ext (Subtype.ext hl)
      have e : (ObjectProperty.homMk (cell f.obj f.obj _ (prod_mem_cells hl)) : f ⟶ f) = 𝟙 f := rfl
      rw [e]
      simp
    | cons t l ih =>
      obtain ⟨u, ⟨s, _ | t⟩, v⟩ := t
      · obtain ⟨-, -, h3, h4⟩ := id hl
        obtain ⟨h5, rfl⟩ : ∃ h5, f = ⟨word k Q v ≫ E k Q s ≫ word k Q u, h5⟩ :=
          have h5 : f.obj = word k Q v ≫ E k Q s ≫ word k Q u := Subtype.ext h3
          ⟨h5 ▸ f.property, ObjectProperty.FullSubcategory.ext h5⟩
        have h6 : whisk k [] v (whisk k u [] (halfDot k [] s [])) *
            (l.map (FreeAlgebra.ι k)).prod =
              (((u, (s, none), v) :: l).map (FreeAlgebra.ι k)).prod := by
          simp [halfDot, whisk_ι]
        have e : (ObjectProperty.homMk (cell _ g.obj _ (prod_mem_cells hl)) :
              (⟨_, h5⟩ : S.FullSubcategory) ⟶ g) =
            (ObjectProperty.homMk (word k Q v ◁ dot k Q s ▷ word k Q u) :
              (⟨_, h5⟩ : S.FullSubcategory) ⟶ ⟨_, h5⟩) ≫
            (ObjectProperty.homMk (cell (word k Q v ≫ E k Q s ≫ word k Q u) g.obj _
              (prod_mem_cells h4)) : (⟨_, h5⟩ : S.FullSubcategory) ⟶ g) :=
          congrArg ObjectProperty.homMk (cell_congr h6).symm
        rw [e]
        exact comp ((conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).2 (hdot u s v h5)) (ih _ h4)
      · obtain ⟨-, -, h3, h4⟩ := id hl
        obtain ⟨h5, rfl⟩ : ∃ h5, f = ⟨word k Q v ≫ (E k Q t ≫ E k Q s) ≫ word k Q u, h5⟩ :=
          have h5 : f.obj = word k Q v ≫ (E k Q t ≫ E k Q s) ≫ word k Q u := Subtype.ext h3
          ⟨h5 ▸ f.property, ObjectProperty.FullSubcategory.ext h5⟩
        have h6 : whisk k [] v (whisk k u [] (halfCross k [] s t [])) *
            (l.map (FreeAlgebra.ι k)).prod =
              (((u, (s, some t), v) :: l).map (FreeAlgebra.ι k)).prod := by
          simp [halfCross, whisk_ι]
        have e : (ObjectProperty.homMk (cell _ g.obj _ (prod_mem_cells hl)) :
              (⟨_, h5⟩ : S.FullSubcategory) ⟶ g) =
            (ObjectProperty.homMk (word k Q v ◁ cross k Q s t ▷ word k Q u) :
              (⟨_, h5⟩ : S.FullSubcategory) ⟶ ⟨_, hS u s t v h5⟩) ≫
            (ObjectProperty.homMk (cell (word k Q v ≫ (E k Q s ≫ E k Q t) ≫ word k Q u) g.obj _
              (prod_mem_cells h4)) : (⟨_, hS u s t v h5⟩ : S.FullSubcategory) ⟶ g) :=
          congrArg ObjectProperty.homMk (cell_congr h6).symm
        rw [e]
        exact comp ((conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).2 (hcross u s t v h5)) (ih _ h4)
  refine CategoryTheory.Functor.ext hobj fun f g d => ?_
  obtain ⟨m, hm, hd⟩ := exists_cell d.hom
  obtain rfl : d = (ObjectProperty.homMk (cell f.obj g.obj m hm) : f ⟶ g) :=
    ObjectProperty.hom_ext _ hd
  clear hd
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, hl, rfl⟩ := hm
    exact diag l f g hl
  | zero =>
    change F.map (0 : f ⟶ g) = eqToHom (hobj f) ≫ G.map (0 : f ⟶ g) ≫ eqToHom (hobj g).symm
    simp
  | add m n hm hn ihm ihn =>
    let d : f ⟶ g := ObjectProperty.homMk (cell f.obj g.obj m hm)
    let e : f ⟶ g := ObjectProperty.homMk (cell f.obj g.obj n hn)
    change F.map d = eqToHom (hobj f) ≫ G.map d ≫ eqToHom (hobj g).symm at ihm
    change F.map e = eqToHom (hobj f) ≫ G.map e ≫ eqToHom (hobj g).symm at ihn
    change F.map (d + e) = eqToHom (hobj f) ≫ G.map (d + e) ≫ eqToHom (hobj g).symm
    rw [F.map_add, G.map_add, ihm, ihn]
    simp
  | smul r m hm ih =>
    let d : f ⟶ g := ObjectProperty.homMk (cell f.obj g.obj m hm)
    change F.map d = eqToHom (hobj f) ≫ G.map d ≫ eqToHom (hobj g).symm at ih
    change F.map (r • d) = eqToHom (hobj f) ≫ G.map (r • d) ≫ eqToHom (hobj g).symm
    rw [F.map_smul, G.map_smul, ih]
    simp

end KacMoody.B
