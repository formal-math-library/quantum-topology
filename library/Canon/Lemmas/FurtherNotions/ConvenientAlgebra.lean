/-
Prefactorization algebras with values of finite dimension.
-/
import Canon.FieldTheory.Prefactorization
import Canon.Lemmas.FurtherNotions.ConvenientFinite

/-!
# Prefactorization algebras with values of finite dimension

On values of finite dimension any linear forms that separate the points give convenient vector
spaces, and all linear maps and products are bounded.
-/

open CategoryTheory TopologicalSpace

namespace FurtherNotions.ConvenientAlgebra

variable {X : Type*} [TopologicalSpace X] {F : PrefactorizationAlgebra.{0} ℝ X}
  {P : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}
  [∀ U p, FiniteDimensional ℝ ((F.obj U).X p)]

/-- The values are convenient vector spaces. -/
theorem isConvenientOn (hs : ∀ U p a b, (∀ φ ∈ P U p, φ a = φ b) → a = b)
    (hl : ∀ U p, ∀ φ ∈ P U p, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) (U : Opens X) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun φ : P U p => φ.1) Set.univ := by
  convert ConvenientFinite.isConvenientOn (hs U p) (hl U p)

/-- Linear maps between values are bounded. -/
theorem isScalarlyBoundedMap (hs : ∀ U p a b, (∀ φ ∈ P U p, φ a = φ b) → a = b)
    (hl : ∀ U p, ∀ φ ∈ P U p, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) {U V : Opens X}
    {p q : ℤ} (f : (F.obj U).X p →ₗ[ℝ] (F.obj V).X q) :
    IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P V q => φ.1) Set.univ f :=
  ConvenientFinite.isScalarlyBoundedMap (hs U p) (hl U p) (hl V q) f

/-- The products are bounded. -/
theorem isScalarlyBounded_mul (hs : ∀ U p a b, (∀ φ ∈ P U p, φ a = φ b) → a = b)
    (hl : ∀ U p, ∀ φ ∈ P U p, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) {U V W : Opens X}
    (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r)
    (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q))
    (hA : IsScalarlyBounded (fun φ : P U p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : P V q => φ.1) B) :
    IsScalarlyBounded (fun φ : P W r => φ.1)
      (Set.image2 (fun a b => F.mul hU hV hd hr a b) A B) :=
  ConvenientFinite.isScalarlyBounded_image2 (hs U p) (hl U p) (hs V q) (hl V q) (hl W r)
    (F.mul hU hV hd hr) hA hB

end FurtherNotions.ConvenientAlgebra
