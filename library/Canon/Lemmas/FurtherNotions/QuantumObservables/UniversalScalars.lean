/-
The universal property of the extension of scalars of prefactorization algebras.
-/
import Canon.Lemmas.FurtherNotions.QuantumObservables.ScalarExtensionIso

/-!
# The universal property of extension of scalars

Let `φ : R → S` be a ring homomorphism and `F` a prefactorization algebra over `R`.  Every map from
`F` to a prefactorization algebra over `S` that is linear over `φ` factors uniquely through the
canonical map from `F` to `S ⊗ F`.
-/

universe v s u w

open CategoryTheory TopologicalSpace TensorProduct ModuleCat FurtherNotions.QuantumObservables
open scoped ChangeOfRings

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {S : Type s} [CommRing S] {φ : R →+* S}
  {X : Type w} [TopologicalSpace X] {F : PrefactorizationAlgebra.{v} R X}
  {G : PrefactorizationAlgebra.{max v s} S X}

/-- **Extension of scalars is universal.**  Let maps from the values of `F` to those of a
prefactorization algebra `G` over `S` be linear over `φ : R → S` and respect differentials, products
and units.  Then there are unique `S`-linear chain maps from the values of `S ⊗ F` that give them on
the elements `1 ⊗ a`, and these respect products and units. -/
theorem existsUnique_scalarExtension_hom (f : ∀ U p, (F.obj U).X p →ₛₗ[φ] (G.obj U).X p)
    (hd : ∀ U p a, f U (p + 1) ((F.obj U).d p (p + 1) a) = (G.obj U).d p (p + 1) (f U p a))
    (hmul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) a b, f W r (F.mul hU hV h hr a b) = G.mul hU hV h hr (f U p a) (f V q b))
    (hone : f ⊥ 0 F.one = G.one) :
    ∃! g : ∀ U, (scalarExtension φ F).obj U ⟶ G.obj U,
      (∀ U p a, (g U).f p (toScalarExtension φ F U p a) = f U p a) ∧
      (∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
        (hr : p + q = r) a b, (g W).f r ((scalarExtension φ F).mul hU hV h hr a b) =
          G.mul hU hV h hr ((g U).f p a) ((g V).f q b)) ∧
      (g ⊥).f 0 (scalarExtension φ F).one = G.one := by
  have h1 : ∀ U p a, liftScalars (f U p) (toScalarExtension φ F U p a) = f U p a :=
    fun U p a => one_smul S _
  refine ⟨fun U =>
      { f := fun p => ModuleCat.ofHom (X := (extendScalars φ).obj ((F.obj U).X p))
          (liftScalars (f U p)), comm' := ?_ },
    ⟨h1, ?_, (h1 ⊥ 0 F.one).trans hone⟩, fun g hg => ?_⟩
  · rintro i _ rfl
    refine ModuleCat.hom_ext (extendScalars_ext fun a => ?_)
    exact (congrArg ((G.obj U).d i (i + 1)) (h1 U i a)).trans
      ((hd U i a).symm.trans (h1 U (i + 1) _).symm)
  · intro U V W hU hV h p q r hr x y
    refine LinearMap.congr_fun₂
      (f := ((scalarExtension φ F).mul hU hV h hr).compr₂ (liftScalars (f W r)))
      (g := (G.mul hU hV h hr).compl₁₂ (liftScalars (f U p)) (liftScalars (f V q)))
      (extendScalars_ext fun a => extendScalars_ext fun b => ?_) x y
    refine (congrArg (· • f W r (F.mul hU hV h hr a b)) (mul_one (1 : S))).trans
      ((one_smul S _).trans ((hmul hU hV h hr a b).trans ?_))
    exact (congrArg₂ (fun a b => G.mul hU hV h hr a b) (h1 U p a) (h1 V q b)).symm
  · funext U
    ext p : 1
    exact ModuleCat.hom_ext (extendScalars_ext fun a => (hg.1 U p a).trans (h1 U p a).symm)

end FurtherNotions.PrefactorizationAlgebra
