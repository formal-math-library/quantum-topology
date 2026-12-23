import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Canon.Lemmas.LanglandsTheory.DetRatio.DetEval
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.RatioScalar

/-!
# Ratios of a line along modifications on a disc square

For two sides of a disc square with a common lattice of a third side, a map of the top exterior
powers of the classes is the ratio of a map of the values of a line at the bundles of the two
sides when on every open of the base it is the quotient of the scalars of the twists times that of
the values.

## Main definitions

* `LanglandsTheory.classRes`: restriction of classes to a smaller open of the base.
* `LanglandsTheory.IsClassReading`: a module read in the classes over every open.
* `LanglandsTheory.sideObj`: the bundle of a side as a point of the stack.
* `LanglandsTheory.IsSquareRatio`: the condition.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- The spectrum of an algebra is affine. -/
instance isAffine_testScheme (R : CommAlgCat.{u} k) : IsAffine (testScheme R).left :=
  inferInstanceAs (IsAffine (Spec _))

variable [IsSeparated X.hom]

/-- A separated curve times an affine base is separated. -/
instance isSeparated_curve_prod (R : CommAlgCat.{u} k) : (X ⊗ testScheme R).left.IsSeparated :=
  isSeparated_pullback (X := X) (S := testScheme R)

variable {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}

/-- The bundle of a side as a point. -/
abbrev sidePoint (F : c.Side) : BunPoint X (hopfGroup k H) :=
  ⟨R, F.P⟩

variable (E F G : c.Side) (M : ℕ)

omit [IsSeparated X.hom] [Algebra.FiniteType k H] in
/-- An open of the disc over a smaller open of the base is smaller. -/
theorem discBase_mono {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) :
    (discBase c W').1 ≤ (discBase c W).1 :=
  fun _ hx => h hx

/-- **Restriction of classes** to a smaller open of the base. -/
def classRes {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) :
    ClassModule c E F (adjointComodule k H) M W →+
      ClassModule c E F (adjointComodule k H) M W' :=
  QuotientAddGroup.lift (E.image F (adjointComodule k H) M (discBase c W)).toAddSubgroup
    ((classMk c E F (adjointComodule k H) M W').comp
      ((F.Q.associatedBundle (adjointComodule k H)).presheaf.map
        (homOfLE (discBase_mono (c := c) h)).op).hom)
    fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, classMk_eq_zero]
      exact res_mem_discImage (A := discBase c W) (B := discBase c W')
        (discBase_mono (c := c) h) hx

omit [IsSeparated X.hom] in
/-- The restriction is that of sections on the disc. -/
theorem classRes_classMk {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (x : Γ(F.Q.associatedBundle (adjointComodule k H), (discBase c W).1)) :
    classRes E F M h (classMk c E F (adjointComodule k H) M W x) =
      classMk c E F (adjointComodule k H) M W'
        ((F.Q.associatedBundle (adjointComodule k H)).res (discBase_mono (c := c) h) x) :=
  rfl

variable {E F G M}

/-- A module over the algebra read in the classes over every open of the base: identified with
those over the whole base, and compatibly with restriction. -/
structure IsClassReading {T : Type u} [AddCommGroup T] [Module R T]
    (q : ∀ W : (testScheme R).left.affineOpens,
      T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W) : Prop where
  bijective : Function.Bijective (q ⟨⊤, isAffineOpen_top _⟩)
  classRes_apply {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) (t : T) :
    classRes E F M h (q W t) = q W' t

/-- The bundle of a side as a point of the stack. -/
abbrev sideObj (F : c.Side) : (bunStack X (hopfGroup k H)).obj :=
  sidePoint F

variable {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁) {M₁ M₂ : ℕ}
  (hF : E.IsLattice F (adjointComodule k H) M M₁) (hG : E.IsLattice G (adjointComodule k H) M M₂)
  {T T' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  (q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W)
  (q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W)

/-- A map of top exterior powers of two modules read in the classes is the ratio of a map of the
values of a line: on every open, at resolutions and bases, it is the quotient of the scalars of the
twists times that of the values. -/
def IsSquareRatio (n : ℕ) (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G))
    (φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T') : Prop :=
  ∀ (W : (testScheme R).left.affineOpens)
    (β : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W))
    (β' : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E G (adjointComodule k H) M W))
    (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (x : L.module (sideObj F)) (z : ⋀[R]^n T),
    (ev.eval (sidePoint F) W x).1 b •
        semilinearMap (openParam R W) n (q' W) (φ z) =
      (ev.eval (sidePoint G) W (a x)).1 b' •
        ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' β β'
          (semilinearMap (openParam R W) n (q W) z)

end LanglandsTheory

end
