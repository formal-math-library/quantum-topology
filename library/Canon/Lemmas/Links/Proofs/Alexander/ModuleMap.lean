import Canon.Lemmas.Alexander.Module
import Canon.Published.Alexander.ModuleMap

/-!
# Classes in the Alexander module and linear maps out of it

The Alexander module of a surjective homomorphism `φ : G → ℤ` is the abelianised kernel of `φ`. The
class of an element of the kernel, the universal property of the module, the maps that homomorphisms
of groups over the integers induce and the equivalences that isomorphisms induce are each defined
twice, with the kernel written multiplicatively and additively. They are equal.

## Main results

* `Published.Links.AlexanderModule.mk_eq`: the classes of the elements of the kernel.
* `Published.Links.AlexanderModule.liftLinear_eq_lift`: the universal property.
* `Published.Links.AlexanderModule.map_eq`: the induced linear maps.
* `Published.Links.AlexanderModule.congr_eq`: the induced linear equivalences.
-/

open LaurentPolynomial

namespace Published.Links.AlexanderModule

variable {G H : Type*} [Group G] [Group H] {φ : G →* Multiplicative ℤ}
  (hφ : Function.Surjective φ) {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ)

/-- **Classes.** The class `Alexander.Module.mk` of an element of the kernel of `φ` is its class
`Published.Alexander.Module.mk`. -/
theorem mk_eq (k : φ.ker) :
    _root_.Alexander.Module.mk φ hφ k = Published.Alexander.Module.mk φ hφ (.ofMul k) :=
  rfl

/-- **The universal property.** A homomorphism `f` from the kernel of `φ` to a module over the
Laurent polynomials that turns conjugation by `g` into multiplication by `T ^ φ g` gives the same
linear map out of the Alexander module through `Alexander.Module.liftLinear` and, written
additively, through `Published.Alexander.Module.lift`. -/
theorem liftLinear_eq_lift {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    (f : φ.ker →* Multiplicative A)
    (hf : ∀ (g : G) (k : φ.ker), (f (MulAut.conjNormal g k)).toAdd =
      (T (φ g).toAdd : ℤ[T;T⁻¹]) • (f k).toAdd) :
    _root_.Alexander.Module.liftLinear φ hφ f hf =
      Published.Alexander.Module.lift φ hφ ⟨MonoidHom.toAdditiveLeft f, hf⟩ :=
  rfl

/-- **Induced maps.** A homomorphism `f` with `ψ ∘ f = φ` induces the same linear map of Alexander
modules through `Alexander.Module.map` and through `Published.Alexander.Module.map`. -/
theorem map_eq (f : G →* H) (hf : ψ.comp f = φ) :
    _root_.Alexander.Module.map φ hφ ψ hψ f hf = Published.Alexander.Module.map hφ hψ f hf :=
  rfl

/-- **Induced equivalences.** An isomorphism `e` with `ψ ∘ e = φ` induces the same linear
equivalence of Alexander modules through `Alexander.Module.congr` and through
`Published.Alexander.Module.congr`. -/
theorem congr_eq (e : G ≃* H) (he : ψ.comp e.toMonoidHom = φ) :
    _root_.Alexander.Module.congr φ hφ ψ hψ e he = Published.Alexander.Module.congr hφ hψ e he :=
  rfl

end Published.Links.AlexanderModule
