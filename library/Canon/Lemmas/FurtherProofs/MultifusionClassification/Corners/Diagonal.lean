/-
Objects of a linear Gray monoid with their constant matrices.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Quotient
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Gray

/-!
# Objects and their constant matrices

Let `R` be a part of a linear Gray monoid `C` with objects `ι`: the 2-category of morphisms from `i`
to `j` consists of some objects of `C`.  An object `x` of `C` that lies in it for all `i` and
`j = σ i` gives the monomial matrix over `R` of shape `σ` with all entries `x`.  Likewise a
1-morphism or a 2-morphism of `C` gives a constant matrix.  This is a relation between `C` and the
linear Gray monoid of monomial matrices over `R`; zero 1-morphisms belong to the zero matrices too.

## Main definitions

* `Diagonal.relation R`: the relation.
* `Diagonal.diag σ x hx`, `Diagonal.ofHom f`, `Diagonal.zeroHom f hf`: its objects and 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories GrayCategories.Monomial PairPredicates

variable {k : Type w} [Field k] {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
  {C : LinearGrayCat.{w, u} k (Fin 1)} (R : GrayPart C fun _ : ι => (0 : Fin 1))

/-- The value of a zero 1-morphism is zero. -/
theorem isZero_map {B B' : LinearTwoCat.{w, u} k} {φ : B → B'} (Φ : LinearTwoFun B B' φ) {x y : B}
    {f : x ⟶ y} (hf : IsZero f) : IsZero ((Φ.map x y).obj f) := by
  have := (Φ.linear x y).1
  exact (Φ.map x y).map_isZero hf

namespace Diagonal

/-- A 1-morphism and the matrices that have it as entries; if it is zero, also the zero matrix. -/
def HomRel {i j : Fin 1} {x x' : C.hom i j} (f : x ⟶ x') :
    ∀ {m m' : matrices S R.toGrayCat}, (m ⟶ m') → Prop
  | _, _, .zero _ _ => IsZero f
  | _, _, .of F => ∀ l, (F l : (_ : C.hom 0 0) ⟶ _) ≍ f

/-- A 2-morphism and the matrices that have its classes as entries; every 2-morphism belongs to
those from or to zero 1-morphisms. -/
def TwoHomRel {i j : Fin 1} {x x' : C.hom i j} {f f' : x ⟶ x'} (θ : f ⟶ f') :
    ∀ {m m' : matrices S R.toGrayCat} {F F' : m ⟶ m'}, (F ⟶ F') → Prop
  | ⟨σ, m⟩, ⟨_, m'⟩, .of F, .of F', Θ => ∀ l, ∃ θ' : (show (m l).1 ⟶ (m' l).1 from F l) ⟶ F' l,
      θ' ≍ θ ∧ Θ l = (R.ideal l (σ.1 l)).cls (x := m l) (y := m' l) θ'
  | _, _, .zero _ _, _, _ => True
  | _, _, .of _, .zero _ _, _ => True

/-- Objects and 1-morphisms with the matrices that have them as entries. -/
def pairs : PairPredicates C (monomialMatrices S R.toGrayCat) where
  obj x m := ∀ l, (m.2 l).1 ≍ x
  one f F := HomRel R f F
  two θ Θ := TwoHomRel R θ Θ

section

variable {R} (σ : S) (x : C.hom 0 0) (hx : ∀ l, R.obj (i := l) (j := σ.1 l) x)

/-- The matrix with equal entries. -/
def constant : matrices S R.toGrayCat := ⟨σ, fun _ => ⟨x, hx _⟩⟩

/-- An object with its constant matrix. -/
def diag : (pairs (S := S) R).Obj 0 0 := ⟨x, constant σ x hx, fun _ => HEq.rfl⟩

/-- These are all pairs of objects. -/
theorem exists_diag (a : (pairs (S := S) R).Obj 0 0) : ∃ σ x hx, a = diag σ x hx := by
  obtain ⟨x, ⟨σ, m⟩, h⟩ := a
  have hx (l) : R.obj (i := l) (j := σ.1 l) x := eq_of_heq (h l) ▸ (m l).2
  obtain rfl : m = fun l => ⟨x, hx l⟩ := funext fun l => Subtype.ext (eq_of_heq (h l))
  exact ⟨σ, x, hx, rfl⟩

variable {σ x hx} {x' : C.hom 0 0} {hx' : ∀ l, R.obj (i := l) (j := σ.1 l) x'}

/-- A 1-morphism with its constant matrix. -/
def ofHom (f : x ⟶ x') : Hom (diag σ x hx) (diag σ x' hx') := ⟨f, .of fun _ => f, fun _ => HEq.rfl⟩

/-- A zero 1-morphism with the zero matrix. -/
def zeroHom {a b : (pairs (S := S) R).Obj 0 0} (f : a.fst ⟶ b.fst) (hf : IsZero f) : Hom a b :=
  ⟨f, .zero _ _, hf⟩

/-- These are all pairs of 1-morphisms. -/
theorem hom_cases {motive : ∀ b, Hom (diag σ x hx) b → Prop}
    (of : ∀ x' hx' (f : x ⟶ x'), motive (diag σ x' hx') (ofHom f))
    (zero : ∀ b f (hf : IsZero f), motive b (zeroHom f hf)) {b} (f : Hom (diag σ x hx) b) :
    motive b f := by
  obtain ⟨x', ⟨τ, m'⟩, h'⟩ := b
  obtain ⟨f, F, hF⟩ := f
  cases F with
  | zero => exact zero _ f hF
  | @of _ _ m' F =>
    have hx' (l) : R.obj (i := l) (j := σ.1 l) x' := eq_of_heq (h' l) ▸ (m' l).2
    obtain rfl : m' = fun l => ⟨x', hx' l⟩ := funext fun l => Subtype.ext (eq_of_heq (h' l))
    obtain rfl : F = fun l => f := funext fun l => eq_of_heq (hF l)
    exact of x' hx' f

/-- These are all pairs of 1-morphisms between two given objects of the same shape. -/
theorem hom_cases' {motive : Hom (diag σ x hx) (diag σ x' hx') → Prop}
    (of : ∀ f, motive (ofHom f)) (zero : ∀ f (hf : IsZero f), motive (zeroHom f hf))
    (f : Hom (diag σ x hx) (diag σ x' hx')) : motive f := by
  obtain ⟨f, F, hF⟩ := f
  cases F with
  | zero => exact zero f hF
  | of F =>
    obtain rfl : F = fun l => f := funext fun l => eq_of_heq (hF l)
    exact of f

end

/-- The pairs of 2-morphisms between 1-morphisms with their constant matrices. -/
theorem two_ofHom {σ : S} {x x' : C.hom 0 0} {hx : ∀ l, R.obj (i := l) (j := σ.1 l) x}
    {hx' : ∀ l, R.obj (i := l) (j := σ.1 l) x'} {f f' : x ⟶ x'} {θ : f ⟶ f'}
    {Θ : (ofHom (hx := hx) (hx' := hx') f).snd ⟶ (ofHom f').snd} : (pairs (S := S) R).two θ Θ ↔
      Θ = fun l => (R.ideal l (σ.1 l)).cls (x := ⟨x, hx l⟩) (y := ⟨x', hx' l⟩) θ :=
  ⟨fun h => funext fun l => by
    obtain ⟨θ', h', e⟩ := h l
    obtain rfl := eq_of_heq h'
    exact e, fun h l => ⟨θ, HEq.rfl, congrFun h l⟩⟩

private theorem eq_zero₂ (i j : Fin 1) : i = 0 ∧ j = 0 :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem eq_zero₃ (i j l : Fin 1) : i = 0 ∧ j = 0 ∧ l = 0 :=
  ⟨Subsingleton.elim _ _, eq_zero₂ j l⟩

/-- The relation between objects and their constant matrices. -/
def relation : GrayRelation C (monomialMatrices S R.toGrayCat) where
  P := pairs R
  unit i := by
    obtain rfl := Subsingleton.elim i 0
    exact fun _ => HEq.rfl
  tensor {i j l} a b := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    exact fun _ => HEq.rfl
  one_id {i j} a := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    exact fun _ => HEq.rfl
  one_comp {i j a b c} f g := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => exact LinearTwoCat.isZero_comp_right _ hf
    | of y hy f =>
      induction g using hom_cases with
      | zero b g hg => exact LinearTwoCat.isZero_comp_left f hg
      | of z hz g => exact fun _ => HEq.rfl
  one_left {i j l} a b c f := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    induction f using hom_cases with
    | zero b f hf => exact isZero_map (C.left x) hf
    | of y hy f => exact fun _ => HEq.rfl
  one_right {i j l} a b c f := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    induction f using hom_cases with
    | zero b f hf => exact isZero_map (C.right x) hf
    | of y hy f => exact fun _ => HEq.rfl
  exists_two {i j a b} f g θ := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => exact ⟨PUnit.unit, trivial⟩
    | of y hy f =>
      induction g using hom_cases' with
      | zero g hg => exact ⟨PUnit.unit, trivial⟩
      | of g => exact ⟨_, (two_ofHom R).2 rfl⟩
  eq_of_two {i j a b f g θ κ κ'} h h' := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => rfl
    | of y hy f =>
      induction g using hom_cases' with
      | zero g hg => rfl
      | of g => exact ((two_ofHom R).1 h).trans ((two_ofHom R).1 h').symm
  two_add {i j a b f g θ θ' κ κ'} h h' := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction g using hom_cases' with
      | zero g hg => trivial
      | of g =>
        obtain rfl := (two_ofHom R).1 h
        obtain rfl := (two_ofHom R).1 h'
        exact (two_ofHom R).2 rfl
  two_smul {i j a b f g} c θ κ h := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction g using hom_cases' with
      | zero g hg => trivial
      | of g =>
        obtain rfl := (two_ofHom R).1 h
        exact (two_ofHom R).2 rfl
  two_id {i j a b} f := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f => exact (two_ofHom R).2 rfl
  two_comp {i j a b f g h θ κ θ' κ'} e e' := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction h using hom_cases' with
      | zero h hh => trivial
      | of h =>
        induction g using hom_cases' with
        | zero g hg =>
          have h₀ : θ ≫ θ' = 0 := (congrArg (θ ≫ ·) (hg.eq_of_src θ' 0)).trans comp_zero
          exact (two_ofHom R).2 (Eq.trans rfl (congrArg (fun t l => (R.ideal l (σ.1 l)).cls
            (x := ⟨x, hx l⟩) (y := ⟨y, hy l⟩) t) h₀.symm))
        | of g =>
          obtain rfl := (two_ofHom R).1 e
          obtain rfl := (two_ofHom R).1 e'
          exact (two_ofHom R).2 rfl
  two_whiskerLeft {i j a b c} f g g' θ κ h := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction g using hom_cases with
      | zero c g hg => trivial
      | of z hz g =>
        induction g' using hom_cases' with
        | zero g' hg' => trivial
        | of g' =>
          obtain rfl := (two_ofHom R).1 h
          exact (two_ofHom R).2 rfl
  two_whiskerRight {i j a b c f f' θ κ} h g := by
    obtain ⟨rfl, rfl⟩ := eq_zero₂ i j
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    induction f using hom_cases with
    | zero b f hf => trivial
    | of y hy f =>
      induction f' using hom_cases' with
      | zero f' hf' => induction g using hom_cases <;> trivial
      | of f' =>
        induction g using hom_cases with
        | zero c g hg => trivial
        | of z hz g =>
          obtain rfl := (two_ofHom R).1 h
          exact (two_ofHom R).2 rfl
  two_left {i j l} a b c f g θ κ h := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    induction f using hom_cases with
    | zero b f hf => trivial
    | of z hz f =>
      induction g using hom_cases' with
      | zero g hg => trivial
      | of g =>
        obtain rfl := (two_ofHom R).1 h
        exact (two_ofHom R).2 rfl
  two_right {i j l} a b c f g θ κ h := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    induction f using hom_cases with
    | zero b f hf => trivial
    | of z hz f =>
      induction g using hom_cases' with
      | zero g hg => trivial
      | of g =>
        obtain rfl := (two_ofHom R).1 h
        exact (two_ofHom R).2 rfl
  two_interchange {i j l a a' b b'} f g := by
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero₃ i j l
    obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    induction f using hom_cases with
    | zero a' f hf => induction g using hom_cases <;> trivial
    | of x' hx' f =>
      induction g using hom_cases with
      | zero b' g hg => trivial
      | of y' hy' g => exact (two_ofHom R).2 rfl

end Diagonal

end FurtherProofs.MultifusionClassification
