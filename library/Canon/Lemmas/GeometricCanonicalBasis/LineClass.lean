import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.LineIdempotent

/-!
# Classes of lines

The first Chern class of a line bundle on a scheme is a class of degree two in the cohomology of the
scheme. We only need it for lines in trivial bundles that have a complement, so for idempotent
matrices of rank one.

## Main definitions

* `AdicComplex.pullbackClass`: the inverse image of a cohomology class.
* `LineClass`: classes of lines, compatible with inverse images.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {m : ℤ}

/-- The inverse image of a cohomology class. -/
noncomputable def pullbackClass (f : Y ⟶ X) (c : ShiftedHom (constant ℓ X) (constant ℓ X) m) :
    ShiftedHom (constant ℓ Y) (constant ℓ Y) m :=
  (pullbackConstantIso ℓ f).inv ≫ c.map (pullback ℓ f) ≫ (pullbackConstantIso ℓ f).hom⟦m⟧'

end AdicComplex

open AdicComplex

/-- A class of degree two in the cohomology of a scheme over `k` for every line of functions on this
scheme, compatible with inverse images. -/
structure LineClass (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] (ι : Type) [Fintype ι] where
  /-- The class of a line. -/
  cls {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (f : Matrix ι ι Γ(T, ⊤)) :
    ShiftedHom (constant ℓ T) (constant ℓ T) (2 : ℤ)
  pullbackClass_cls {T T' : Scheme.{u}} (g : T' ⟶ T) (t : T ⟶ Spec (.of k))
    {f : Matrix ι ι Γ(T, ⊤)} (hf : IsLine f) :
    pullbackClass g (cls t f) = cls (g ≫ t) (f.map g.appTop.hom)

namespace LineClass

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {ι : Type} [Fintype ι]

/-- The class does not vanish on the lines in a constant plane. -/
def IsNontrivial (c : LineClass ℓ k ι) : Prop :=
  ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (g : Matrix (Fin 2) (Fin 2) Γ(T, ⊤))
    (v : Matrix ι (Fin 2) k) (w : Matrix (Fin 2) ι k), IsLine g ∧ w * v = 1 ∧
      c.cls t (v.map ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom * g *
        w.map ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom) ≠ 0

/-- Isomorphic lines have the same class. -/
def IsInvariant (c : LineClass ℓ k ι) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (.of k)) (f g h : Matrix ι ι Γ(T, ⊤)), IsLine f →
    f * h * g = f → c.cls t (g * f * h) = c.cls t f

end LineClass

end ComparisonTheorems.GeometricCanonicalBasis
