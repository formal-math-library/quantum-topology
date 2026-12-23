/-
The relation between objects and their constant matrices respects central functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Diagonal
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Hom

/-!
# Objects and their constant matrices over a braided category

## Main definitions

* `Diagonal.related S R`: the relation between the objects of a linear Gray monoid with a central
  functor and their constant matrices over a part `R` of it.
* `Diagonal.relatedMap`: morphisms that respect the parts respect these relations.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification.Diagonal

open GrayCategories GrayCategories.Monomial
open Cells (compatIso partCat partHom)

variable {k : Type w} [Field k] {ι : Type} [Finite ι]

section

variable {C : LinearGrayCat.{w, u} k (Fin 1)} {R : GrayPart C fun _ : ι => (0 : Fin 1)}
  {S : Submonoid (Function.End ι)}

/-- Identifications of the endomorphisms of equal constant matrices. -/
theorem castEnd_ofHom {σ τ : S} (hσ : σ = τ) {x y : C.hom 0 0} (hxy : x = y)
    {hx : ∀ l, R.obj (i := l) (j := σ.1 l) x} {hy : ∀ l, R.obj (i := l) (j := τ.1 l) y}
    (h : constant σ x hx = constant τ y hy) (f : x ⟶ x) :
    (LinearTwoCat.castEnd h).obj (ofHom (hx := hx) (hx' := hx) f).snd =
      (ofHom (hx := hy) (hx' := hy) ((LinearTwoCat.castEnd hxy).obj f)).snd := by
  subst hσ hxy
  rfl

/-- Whether a 2-morphism belongs to a matrix depends only on the underlying element of the
matrix. -/
theorem twoHomRel_of_cell {i j : Fin 1} {x x' : C.hom i j} {f f' : x ⟶ x'} {θ : f ⟶ f'}
    {m m' : matrices S R.toGrayCat} {F F' G G' : m ⟶ m'} (hF : F = G) (hF' : F' = G') {Θ : F ⟶ F'}
    {Θ' : G ⟶ G'} (h : Cells.cell Θ = Cells.cell Θ') (H : TwoHomRel R θ Θ') :
    TwoHomRel R θ Θ := by
  subst hF hF'
  exact Cells.cell_injective h ▸ H

end

variable (S : Submonoid (Function.End ι)) {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The relation between the objects of a linear Gray monoid with a central functor and their
constant matrices. -/
def related {X : CentralCat.{w, u} k (Fin 1) E}
    (R : GrayPart X.toGrayCat fun _ : ι => (0 : Fin 1)) : Related.{w, u} k (Fin 1) E where
  left := X
  right := monomialCat S (partCat R)
  rel := relation R
  one_fn i e := by
    obtain rfl := Subsingleton.elim i 0
    exact fun _ => HEq.rfl
  two_fn i {e e'} a := by
    obtain rfl := Subsingleton.elim i 0
    exact (two_ofHom R (hx := R.unit) (hx' := R.unit)).2 rfl
  two_unit i := by
    obtain rfl := Subsingleton.elim i 0
    exact (two_ofHom R (hx := R.unit) (hx' := R.unit)).2 rfl
  two_mul i e e' := by
    obtain rfl := Subsingleton.elim i 0
    exact (two_ofHom R (hx := R.unit) (hx' := R.unit)).2 rfl
  two_half e i j a := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    refine twoHomRel_of_cell (castEnd_ofHom (mul_one σ) (X.toGrayCat.unit_tensor x) _
        (((X.toGrayCat.right x).map _ _).obj ((X.central.fn 0).obj e)))
      (castEnd_ofHom (one_mul σ) (X.toGrayCat.tensor_unit x) _
        (((X.toGrayCat.left x).map _ _).obj ((X.central.fn 0).obj e)))
      (Θ' := fun l => (R.ideal l (σ.1 l)).cls (x := ⟨x, hx l⟩) (y := ⟨x, hx l⟩)
        (X.central.halfBraiding e x).hom) ?_ fun _ => ⟨_, HEq.rfl, rfl⟩
    exact (cell_monomialHalf S (partCat R) e (constant σ x hx)).trans
      (Cells.cell_of_cell (cell_twoHom fun l =>
        (GrayCategories.cell_eqToHom_comp (Cells.actRight_of R ⟨x, hx l⟩ _) _).trans
          (GrayCategories.cell_comp_eqToHom _ (Cells.actLeft_of R ⟨x, hx l⟩ _).symm)))

section

variable [DecidableEq ι] {X Y : CentralCat.{w, u} k (Fin 1) E}
  (R : GrayPart X.toGrayCat fun _ : ι => (0 : Fin 1))
  (R' : GrayPart Y.toGrayCat fun _ : ι => (0 : Fin 1)) (Ψ : X ⟶ Y)
  (hobj : ∀ {i j : ι} (x : X.toGrayCat.hom 0 0), R.obj (i := i) (j := j) x →
    R'.obj (i := i) (j := j) (Ψ.functor.obj _ _ x))
  (hideal : ∀ {i j : ι} {x y : X.toGrayCat.hom 0 0} {f g : x ⟶ y} {θ : f ⟶ g},
    R.obj (i := i) (j := j) x → R.obj (i := i) (j := j) y → θ ∈ (R.ideal i j).mem f g →
      ((Ψ.functor.fn _ _).map x y).map θ ∈ (R'.ideal i j).mem _ _)

/-- Morphisms that respect the parts respect the relations. -/
def relatedMap : related S R ⟶ related S R' where
  left := Ψ
  right := ((monomial S).map (partHom R R' Ψ hobj hideal)).1
  obj {i j} a := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    exact fun _ => HEq.rfl
  one {i j a b} f := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => exact isZero_map (Ψ.functor.fn 0 0) hf
    | of y hy f => exact fun _ => HEq.rfl
  two {i j a b f g θ κ} h := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction g using hom_cases' with
      | zero g hg => trivial
      | of g =>
        obtain rfl := (two_ofHom R).1 h
        exact (two_ofHom R').2 rfl
  iso i e := by
    obtain rfl := Subsingleton.elim i 0
    refine twoHomRel_of_cell (castEnd_ofHom (R := R') (σ := (1 : S)) rfl (Ψ.functor.obj_unit 0)
        (hx := fun l => hobj _ (R.unit l)) (hy := R'.unit)
        ((monomialMap (partHom R R' Ψ hobj hideal).functor).obj_unit 0)
        (((Ψ.functor.fn 0 0).map _ _).obj ((X.central.fn 0).obj e))) rfl
      (Θ' := fun l => (R'.ideal l l).cls (x := R'.toGrayCat.unit l) (y := R'.toGrayCat.unit l)
        (compatIso Ψ 0 e).hom) ?_ fun _ => ⟨_, HEq.rfl, rfl⟩
    exact (cell_compatIso_monomial S (partHom R R' Ψ hobj hideal) e).trans
      (Cells.cell_of_cell (cell_twoHom fun l => GrayCategories.cell_eqToHom_comp
        (Cells.castEnd_of (R'.ideal l l) R'.obj
          ((partHom R R' Ψ hobj hideal).functor.obj_unit l) _) _))

end

end FurtherProofs.MultifusionClassification.Diagonal
