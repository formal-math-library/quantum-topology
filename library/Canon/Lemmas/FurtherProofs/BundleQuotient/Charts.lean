/-
Charts of a stack by affine schemes modulo an affine group.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Charts modulo a group

A stack over a field is given by its category of families and the functor to their bases. Charts
modulo an affine group are families over affine schemes with an action of the group, such that
every family maps locally to one of them and two maps of one family to the same chart differ by a
point of the group. The spectra of invariant functions on the charts are then glued to a scheme
with a map from the stack.

## Main definitions

* `RightComodule.IsAlgebraCoaction.translate`: translates of points of a scheme with an action.
* `AlgebraicGeometry.QuotientCharts`, `AlgebraicGeometry.QuotientCharts.IsAtlas`: charts modulo a
  group that cover a stack.
* `AlgebraicGeometry.QuotientCharts.Quotient`: a scheme glued from their quotients.
-/

noncomputable section

universe u v w

open TensorProduct CategoryTheory

namespace RightComodule.IsAlgebraCoaction

variable {k H B R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] {P : RightComodule k H B}

/-- The translate of a point `b` of `Spec B` by a point `g` of the group `Spec H`. -/
abbrev translate (hP : P.IsAlgebraCoaction) (b : B →ₐ[k] R) (g : H →ₐ[k] R) : B →ₐ[k] R :=
  (Algebra.TensorProduct.lift b g fun _ _ ↦ Commute.all _ _).comp hP.algHom

end RightComodule.IsAlgebraCoaction

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- Families of a stack over affine schemes with an action of the group `Spec H`, and functions on
them that cut out where they meet. -/
structure QuotientCharts (H : Type u) [CommRing H] [HopfAlgebra k H] {Y : Type w} [Category.{v} Y]
    (π : Y ⥤ Over (Spec (CommRingCat.of k))) (ι : Type u) where
  /-- The functions on the base of a chart. -/
  B : ι → Type u
  [commRing : ∀ i, CommRing (B i)]
  [algebra : ∀ i, Algebra k (B i)]
  /-- The action of the group. -/
  coaction : ∀ i, RightComodule k H (B i)
  isAlgebraCoaction : ∀ i, (coaction i).IsAlgebraCoaction
  /-- The family over the chart. -/
  obj : ι → Y
  /-- Its base is the chart. -/
  base : ∀ i, π.obj (obj i) ≅ (Spec (.of (B i))).asOver (Spec (.of k))
  /-- On the chart `i` the chart `j` is where `ratio i j` is not zero. -/
  ratio : ∀ i, ι → B i

namespace QuotientCharts

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u} (A : QuotientCharts H π ι)

instance (i : ι) : CommRing (A.B i) := A.commRing i

instance (i : ι) : Algebra k (A.B i) := A.algebra i

/-- The map `f` from a family over `Spec R` to that of a chart lies over the algebra map `b`. -/
def LiesOver {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) {i : ι} (f : z ⟶ A.obj i)
    (b : A.B i →ₐ[k] R) : Prop :=
  π.map f ≫ (A.base i).hom = e.hom ≫ algHomEquivSpec b

/-- The charts form an **atlas modulo the group**: they cover the stack, the maps from one family
to a chart differ by points of the group, and the ratios are a cocycle that vanishes exactly where
two charts do not meet. -/
structure IsAtlas : Prop where
  /-- Every family has local maps to the charts. -/
  exists_hom (y : Y) (s : (π.obj y).left) : ∃ (i : ι) (z : Y) (g : z ⟶ y) (_ : z ⟶ A.obj i),
    IsOpenImmersion (π.map g).left ∧ s ∈ Set.range (π.map g).left
  /-- Two maps from one family to a chart differ by a point of the group. -/
  exists_eq_translate {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) {i : ι} {f f' : z ⟶ A.obj i}
    {b b' : A.B i →ₐ[k] R} (hf : A.LiesOver e f b) (hf' : A.LiesOver e f' b') :
    ∃ g : H →ₐ[k] R, b' = (A.isAlgebraCoaction i).translate b g
  /-- A point of a chart and its translate are given by one family. -/
  exists_hom_translate {R : Type u} [CommRing R] [Algebra k R] {i : ι} (b : A.B i →ₐ[k] R)
    (g : H →ₐ[k] R) : ∃ (z : Y) (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k)))
      (f f' : z ⟶ A.obj i), A.LiesOver e f b ∧
        A.LiesOver e f' ((A.isAlgebraCoaction i).translate b g)
  /-- The ratio of a function and itself is one. -/
  ratio_self (i : ι) : A.ratio i i = 1
  /-- The ratios are multiplicative. -/
  ratio_mul {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) {i j : ι} {f : z ⟶ A.obj i}
    {f' : z ⟶ A.obj j} {b : A.B i →ₐ[k] R} {b' : A.B j →ₐ[k] R} (hf : A.LiesOver e f b)
    (hf' : A.LiesOver e f' b') (l : ι) : b (A.ratio i l) = b (A.ratio i j) * b' (A.ratio j l)
  /-- Where the ratio is not zero the family of one chart has local maps to the other. -/
  exists_hom_of_ratio {i j : ι} (s : PrimeSpectrum (A.B i)) (hs : A.ratio i j ∉ s.asIdeal) :
    ∃ (z : Y) (g : z ⟶ A.obj i) (_ : z ⟶ A.obj j), IsOpenImmersion (π.map g).left ∧
      s ∈ Set.range (π.map g ≫ (A.base i).hom).left

/-- The functions on the quotient of a chart. -/
abbrev invariants (i : ι) : Subalgebra k (A.B i) :=
  (A.isAlgebraCoaction i).invariantSubalgebra

/-- A scheme glued from the quotients of the charts, with the map from the stack to it. -/
structure Quotient where
  /-- The scheme. -/
  pt : Over (Spec (CommRingCat.of k))
  /-- The map from the stack. -/
  q : π ⟶ (Functor.const Y).obj pt
  /-- The quotients of the charts. -/
  chart : ∀ i, (Spec (.of (A.invariants i))).asOver (Spec (.of k)) ⟶ pt
  isOpenImmersion : ∀ i, IsOpenImmersion (chart i).left
  q_obj : ∀ i, q.app (A.obj i) =
    (A.base i).hom ≫ algHomEquivSpec (A.invariants i).val ≫ chart i
  exists_mem_range : ∀ m : pt.left, ∃ i, m ∈ Set.range (chart i).left
  mem_range_iff : ∀ i j (s : PrimeSpectrum (A.B i)),
    (algHomEquivSpec (A.invariants i).val ≫ chart i).left s ∈ Set.range (chart j).left ↔
      A.ratio i j ∉ s.asIdeal

end QuotientCharts

end AlgebraicGeometry
