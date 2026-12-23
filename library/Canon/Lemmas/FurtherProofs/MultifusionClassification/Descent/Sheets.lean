import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Invertible
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Matrices

/-!
# Splittings of matrices of 2-morphisms between the sheets of coherent sections

The sheets of two coherent sections are finite families of 1-morphisms between their values which
are permuted by the comparisons.  A compatible matrix of 2-morphisms between the sheets that splits
at every object splits in the coherent sections.

## Main definitions

* `TwoDiagram.Sheets x y`: families of 1-morphisms that are permuted by the comparisons;
* `TwoDiagram.Sheets.hom`: the 1-morphism of splittings of a matrix.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

/-- Families of 1-morphisms between the values of two coherent sections that are permuted by the
comparisons. -/
structure Sheets (x y : D.Section) where
  /-- The index sets. -/
  index (p : P) : Type v
  /-- The permutations. -/
  perm {p q : P} (u : p ⟶ q) : index p ≃ index q
  /-- The permutations compose. -/
  perm_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (s : index p) : perm (u ≫ v) s = perm v (perm u s)
  /-- The 1-morphisms. -/
  app {p : P} (s : index p) : x.obj p ⟶ y.obj p
  /-- They commute with the comparisons. -/
  naturality {p q : P} (u : p ⟶ q) (s : index p) :
    D.act u (app s) ≫ y.map u ≅ x.map u ≫ app (perm u s)
  /-- The squares compose. -/
  comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (s : index p) :
    left (D.act v (D.act u (app s))) (cell (y.comp u v).hom) * cell (naturality (u ≫ v) s).hom =
      right (y.map v) (cell (D.act₂ v (naturality u s).hom)) *
        left (D.act v (x.map u)) (cell (naturality v (perm u s)).hom) *
          right (app (perm v (perm u s))) (cell (x.comp u v).hom)

/-- The action of a diagram on 1-morphisms, followed by composition with a 1-morphism. -/
def actFunctor (D : TwoDiagram.{w, u} k P) {p q : P} (u : p ⟶ q) (a : D.cat p) {b : D.cat p}
    {c : D.cat q} (f : D.onObj u b ⟶ c) : (a ⟶ b) ⥤ (D.onObj u a ⟶ c) :=
  (D.fn u).map a b ⋙ postcomp _ f

instance {p q : P} (u : p ⟶ q) (a : D.cat p) {b : D.cat p} {c : D.cat q} (f : D.onObj u b ⟶ c) :
    (D.actFunctor u a f).Additive where
  map_add {_ _ η θ} := (congrArg (· ▷ f) (D.act₂_add u η θ)).trans
    (LocallyLinear.add_whiskerRight (k := k) _ _ _)

theorem additive_precomp {B : LinearTwoCat.{w, u} k} {a b : B} (f : a ⟶ b) (c : B) :
    (precomp c f).Additive where
  map_add := LocallyLinear.whiskerLeft_add (k := k) _ _ _

namespace Sheets

variable {x y : D.Section} (S : Sheets.{w, v} x y) [∀ p, Fintype (S.index p)]
  {m : ∀ {p} (s t : S.index p), S.app s ⟶ S.app t}
  (T : ∀ p, MatrixSplitting fun s t : S.index p => m s t)
  (h : ∀ {p q : P} (u : p ⟶ q) (s t : S.index p),
    D.act₂ u (m s t) ▷ y.map u ≫ (S.naturality u t).hom =
      (S.naturality u s).hom ≫ x.map u ◁ m (S.perm u s) (S.perm u t))

/-- The splittings of a matrix with squares. -/
def preHom : PreHom x y where
  app p := (T p).obj
  naturality {p q} u :=
    have := additive_precomp (x.map u) (y.obj q)
    (T p).iso (T q) (D.actFunctor u (x.obj p) (y.map u)) (precomp (y.obj q) (x.map u)) (S.perm u)
      (n := S.naturality u) (h u)

theorem ι_preHom {p q : P} (u : p ⟶ q) (s : S.index p) :
    D.act₂ u ((T p).ι s) ▷ y.map u ≫ ((S.preHom T h).naturality u).hom =
      (S.naturality u s).hom ≫ x.map u ◁ (T q).ι (S.perm u s) :=
  have := additive_precomp (x.map u) (y.obj q)
  (T p).map_ι_hom (T q) (D.actFunctor u (x.obj p) (y.map u)) (precomp (y.obj q) (x.map u))
    (S.perm u) (n := S.naturality u) (h u) s

theorem preHom_π {p q : P} (u : p ⟶ q) (s : S.index p) :
    D.act₂ u ((T p).π s) ▷ y.map u ≫ (S.naturality u s).hom =
      ((S.preHom T h).naturality u).hom ≫ x.map u ◁ (T q).π (S.perm u s) :=
  ((T p).hom_map_π (T q) (D.actFunctor u (x.obj p) (y.map u)) (precomp (y.obj q) (x.map u))
    (S.perm u) (n := S.naturality u) (h u) s).symm

theorem cell_ι_preHom {p q : P} (u : p ⟶ q) (s : S.index p) :
    right (y.map u) (cell (D.act₂ u ((T p).ι s))) * cell ((S.preHom T h).naturality u).hom =
      cell (S.naturality u s).hom * left (x.map u) (cell ((T q).ι (S.perm u s))) := by
  rw [right_cell, left_cell, ← cell_comp, ← S.ι_preHom T h u s]
  exact (cell_comp _ _).symm

theorem ι_coherence {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (s : S.index p) :
    right (D.act v (y.map u) ≫ y.map v) (cell (D.act₂ v (D.act₂ u ((T p).ι s)))) *
        (left (D.act v (D.act u ((S.preHom T h).app p))) (cell (y.comp u v).hom) *
          cell ((S.preHom T h).naturality (u ≫ v)).hom) =
      right (D.act v (y.map u) ≫ y.map v) (cell (D.act₂ v (D.act₂ u ((T p).ι s)))) *
        (right (y.map v) (cell (D.act₂ v ((S.preHom T h).naturality u).hom)) *
          left (D.act v (x.map u)) (cell ((S.preHom T h).naturality v).hom) *
            right ((S.preHom T h).app r) (cell (x.comp u v).hom)) := by
  have e₁ := exchange (D.act₂ v (D.act₂ u ((T p).ι s))) (y.comp u v).hom
  have e₂ := exchange (x.comp u v).hom ((T r).ι (S.perm v (S.perm u s)))
  have n₁ := S.cell_ι_preHom T h (u ≫ v) s
  have n₂ := congrArg (mapFun (D.fn v)) (S.cell_ι_preHom T h u s)
  have n₃ := S.cell_ι_preHom T h v (S.perm u s)
  have c := S.comp u v s
  rw [map_mul, map_mul, mapFun_fn_left, mapFun_fn_right, mapFun_fn_cell, mapFun_fn_cell] at n₂
  rw [right_eqToHom_comp, right_comp_apply] at e₁
  rw [left_eqToHom_comp, left_comp_apply] at e₂
  have e₃ : cell ((T r).ι (S.perm (u ≫ v) s)) = cell ((T r).ι (S.perm v (S.perm u s))) := by
    rw [S.perm_comp]
  rw [cell_act₂, e₃] at n₁
  change _ * (left (D.act v (D.act u (T p).obj)) _ * _) = _ * (_ * right (T r).obj _)
  rw [right_comp_apply, mul_mul_eq e₁.symm, n₁, ← mul_assoc (left _ _), c]
  simp only [mul_assoc]
  rw [← e₂, ← mul_assoc (left (D.act v (x.map u)) _), ← map_mul (left (D.act v (x.map u))), ← n₃,
    map_mul (left (D.act v (x.map u))), left_right_apply]
  simp only [← mul_assoc, ← map_mul]
  rw [n₂]

theorem isCoherent_preHom : (S.preHom T h).IsCoherent := by
  intro p q r u v
  obtain ⟨α, hα⟩ := ((S.preHom T h).isCell_left u v).exists_hom
  obtain ⟨β, hβ⟩ := ((S.preHom T h).isCell_right u v).exists_hom
  have := ((D.fn u).linear (x.obj p) (y.obj p)).1
  refine hα.symm.trans ((congrArg cell ((T p).map_ι_ext ((D.fn u).map _ _ ⋙
    D.actFunctor v (D.onObj u (x.obj p)) (D.act v (y.map u) ≫ y.map v)) fun s => ?_)).trans hβ)
  refine cell_injective ((cell_comp _ _).trans (Eq.trans ?_ (cell_comp _ _).symm))
  exact (congrArg₂ (fun a b => a * b) (right_cell _ _).symm hα).trans
    ((S.ι_coherence T h u v s).trans (congrArg₂ (fun a b => a * b) (right_cell _ _) hβ.symm))

/-- The 1-morphism of coherent sections of splittings of a matrix. -/
def hom : x ⟶ y := (S.preHom T h).toHom (S.isCoherent_preHom T h)

end Sheets

end TwoDiagram

end FurtherProofs.CoherentSections
