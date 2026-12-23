import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Squares

/-!
# Cubes of a linear Gray category

The interchange of a 1-morphism with the sides of a square fills a cube.

## Main results

* `FurtherNotions.PathGray.legsComm_interchange_square`: a square with a 1-morphism on its right.
* `FurtherNotions.PathGray.legsComm_square_interchange`: a square with a 1-morphism on its left.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- The inverse of the interchange with a composite of first 1-morphisms. -/
theorem interchange_comp_left_inv {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') :
    (D.interchange (f ≫ f') g).inv = eqToHom (by rw [(D.right b').map_comp]) ≫ (α_ _ _ _).inv ≫
      ((D.interchange f g).inv ▷ ((D.right b').map a' a'').obj f') ≫ (α_ _ _ _).hom ≫
      (((D.right b).map a a').obj f ◁ (D.interchange f' g).inv) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [(D.right b).map_comp]) := by
  let e : ((D.right b).map a a'').obj (f ≫ f') ≫ ((D.left a'').map b b').obj g ≅
      ((D.left a).map b b').obj g ≫ ((D.right b').map a a'').obj (f ≫ f') :=
    eqToIso (by rw [(D.right b).map_comp]) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (((D.right b).map a a').obj f) (D.interchange f' g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (D.interchange f g) (((D.right b').map a' a'').obj f') ≪≫ α_ _ _ _ ≪≫
      eqToIso (by rw [(D.right b').map_comp])
  have he : D.interchange (f ≫ f') g = e := Iso.ext (D.interchange_comp_left f f' g)
  rw [he]
  simp [e]

/-- The inverse interchange is natural in the second 1-morphism. -/
theorem legsComm_interchange_symm {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') {g g' : b ⟶ b'}
    (θ : g ⟶ g') : LegsComm (D.interchange f g).symm (D.interchange f g').symm
      (((D.left a).map b b').map θ) (((D.left a').map b b').map θ) := by
  change _ ≫ (D.interchange f g').inv = (D.interchange f g).inv ≫ _
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (D.interchange_natural_right f θ).symm

/-- The interchange of a square with a 1-morphism on its right. -/
theorem legsComm_interchange_square {a a' c c' : D.hom i j} {u : a ⟶ a'} {v : c ⟶ c'} {x : a ⟶ c}
    {x' : a' ⟶ c'} (n : u ≫ x' ≅ x ≫ v) {b b' : D.hom j l} (g : b ⟶ b') :
    LegsComm (sqVPaste (mapSquare (D.right b) n) (D.interchange x' g).symm)
      (sqVPaste (D.interchange x g).symm (mapSquare (D.right b') n)) (D.interchange u g).hom
      (D.interchange v g).hom := by
  refine LegsComm.inv (D.interchange u g).symm (D.interchange v g).symm ?_
  apply eq_of_cell
  have h : ((D.left a).map b b').obj g ◁ ((D.right b').map a c').map n.hom ≫
      (D.interchange (x ≫ v) g).inv =
      (D.interchange (u ≫ x') g).inv ≫
        ((D.right b).map a c').map n.hom ▷ ((D.left c').map b b').obj g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (D.interchange_natural_left n.hom g).symm
  rw [interchange_comp_left_inv, interchange_comp_left_inv] at h
  replace h := congrArg cell h
  simp only [Category.assoc] at h
  simpa [sqVPaste] using h.symm

/-- The interchange of a 1-morphism with a square on its right. -/
theorem legsComm_square_interchange {a a' : D.hom i j} (f : a ⟶ a') {b b' c c' : D.hom j l}
    {u : b ⟶ b'} {v : c ⟶ c'} {y : b ⟶ c} {y' : b' ⟶ c'} (n : u ≫ y' ≅ y ≫ v) :
    LegsComm (sqVPaste (D.interchange f y) (mapSquare (D.left a') n))
      (sqVPaste (mapSquare (D.left a) n) (D.interchange f y')) (D.interchange f u).hom
      (D.interchange f v).hom := by
  apply eq_of_cell
  have h := D.interchange_natural_right f n.hom
  rw [D.interchange_comp_right, D.interchange_comp_right] at h
  replace h := congrArg cell h
  simp only [Category.assoc] at h
  simpa [sqVPaste] using h.symm

end FurtherNotions.PathGray
