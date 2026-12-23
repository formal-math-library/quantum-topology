/-
The smash product of a spectrum with the sphere of dimension zero, in the proofs and officially.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange
import Canon.Lemmas.Links2.SphereSmash
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.LoopTransport
import Canon.Published2.Spectrum.SmashUnit

/-!
# The smash product with the sphere of dimension zero

The official unit isomorphism goes from a spectrum `E` to its smash product with two points.  The
proofs take the cube of dimension zero, whose boundary is empty, in place of the two points, and
begin at the shift of `E` by zero.  Under these two identifications their isomorphism and its
inverse are the official one and its inverse.

## Main results

* `Published2.Links.Spectrum.zeroHom_eq`: the isomorphism of the proofs.
* `Published2.Links.Spectrum.zeroInv_eq`: its inverse.
-/

open CategoryTheory CobordismProgram SequentialSpectrum
open CobordismProgram.interchange (zeroHom zeroInv isIso_zeroHom)
open Published2.Spectrum (smashUnit)
open Published2.SphereSmash (eq_base_of_isCollapsed)
open StableMappingClass (castSpace_cast shiftZeroIso)

noncomputable section

namespace Published2.Links.Spectrum

variable (E : SequentialSpectrum.{0})

/-- The smash products of `E` with the two models of the sphere of dimension zero, which are the
cube of dimension zero, with its empty boundary collapsed to a new point, and two points.  The
class `[x, v]` goes to the class `[x, true]`. -/
def zeroSphereIso : CobordismProgram.sphereSmash E 0 ≅ E.smash Bool false where
  hom :=
    { app := fun n => ⟨Quot.map (fun p => (p.1, true)) fun _ _ h =>
          ⟨Or.inl (eq_base_of_isCollapsed E h.1), Or.inl (eq_base_of_isCollapsed E h.2)⟩,
        continuous_quot_lift _ (by fun_prop)⟩
      app_base := fun _ => E.smashSpace_eq_base false (Or.inl rfl)
      app_structMap := fun _ _ => Quot.ind fun _ => rfl }
  inv :=
    { app := fun n => ⟨Quot.map (fun p => (bif p.2 then p.1 else E.base n, 0)) fun p q h => by
          have key (r : E.space n × Bool) (hr : E.IsCollapsed Bool {false} n r) :
              (bif r.2 then r.1 else E.base n) = E.base n := by
            obtain ⟨x, s⟩ := r
            cases s
            · rfl
            · exact hr.resolve_right Bool.noConfusion
          exact ⟨Or.inl (key p h.1), Or.inl (key q h.2)⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.prodMk
          (continuous_prod_of_discrete_right.2 fun s => by
            cases s
            · exact continuous_const
            · exact continuous_id) continuous_const))⟩
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun ⟨x, s⟩ => by
        cases s
        · exact congrArg (fun x => sphereMk E 0 (n + 1) x 0) (E.structMap_base n t).symm
        · rfl }
  hom_inv_id := hom_ext fun n => Quot.ind fun p =>
    congrArg (sphereMk E 0 n p.1) (Subsingleton.elim 0 p.2)
  inv_hom_id := hom_ext fun n => Quot.ind fun ⟨x, s⟩ => by
    cases s
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    · rfl

/-- **The isomorphisms agree.**  The isomorphism of the proofs from the shift of `E` by zero to the
smash product with the cube of dimension zero is the official unit isomorphism of `E`. -/
theorem zeroHom_eq :
    zeroHom E = (shiftZeroIso E).hom ≫ smashUnit E ≫ (zeroSphereIso E).inv :=
  rfl

/-- The official map is an isomorphism. -/
theorem isIso_smashUnit : IsIso (smashUnit E) := by
  have := isIso_zeroHom E
  have h : smashUnit E = (shiftZeroIso E).inv ≫ zeroHom E ≫ (zeroSphereIso E).hom := by
    simp [zeroHom_eq]
  rw [h]
  infer_instance

attribute [local instance] isIso_smashUnit

/-- **The inverses agree.** -/
theorem zeroInv_eq :
    zeroInv E = (zeroSphereIso E).hom ≫ inv (smashUnit E) ≫ (shiftZeroIso E).inv := by
  have h : zeroInv E ≫ (shiftZeroIso E).hom ≫ smashUnit E = (zeroSphereIso E).hom :=
    hom_ext fun n => Quot.ind fun p => congrArg (fun x => E.smashMk Bool false n (x, true))
      (castSpace_cast E (Nat.zero_add n).symm p.1)
  simp [← h]

end Published2.Links.Spectrum
