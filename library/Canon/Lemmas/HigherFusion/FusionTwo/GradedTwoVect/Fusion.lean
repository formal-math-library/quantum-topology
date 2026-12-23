/-
Twisted graded 2-vector spaces form a fusion 2-category.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.MonadSplitting

/-!
# The fusion 2-category of twisted graded 2-vector spaces

Over an algebraically closed field and for a finite group `G`, the 2-category `2Vect_G^ω` is a
fusion 2-category: the dual of an object has the same summands in the inverse degrees.

## Main results

* `HigherFusion.GradedTwoVect.isFiniteSemisimpleTwoCategory`: graded 2-vector spaces over finitely
  many degrees form a finite semisimple 2-category.
* `HigherFusion.GradedTwoVect.isFusionTwoCategory`: `2Vect_G^ω` is a fusion 2-category.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable (k : Type u) [Field k]

/-- Graded 2-vector spaces over finitely many degrees and an algebraically closed field form a
finite semisimple 2-category. -/
theorem isFiniteSemisimpleTwoCategory [IsAlgClosed k] (G : Type v) [Finite G] :
    IsFiniteSemisimpleTwoCategory (GradedTwoVect k G) k where
  isFiniteSemisimple := isFiniteSemisimple_hom
  hasAdjoints f := hasAdjoints f
  hasFiniteDirectSums := hasFiniteDirectSums
  separableMonadsSplit := separableMonadsSplit k G
  finite_equivalenceClasses := finite_equivalenceClasses k G

variable {k} {G : Type v} [Group G]

/-- The dual object: the same summands in the inverse degrees. -/
@[implicit_reducible]
def dualObj (X : GradedTwoVect k G) : GradedTwoVect k G :=
  ⟨X.ι, fun x => (X.deg x)⁻¹⟩

omit [Group G] in
/-- A functor with one basis vector at each summand, ending where it starts, is the identity. -/
theorem nonempty_iso_id {X : GradedTwoVect k G} (f : X ⟶ X) (hb : Function.Bijective f.src)
    (ht : ∀ b, f.tgt b = f.src b) : Nonempty (f ≅ 𝟙 X) :=
  ⟨relabel (Equiv.ofBijective f.src hb) (fun _ => rfl) (fun b => (ht b).symm)⟩

variable (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω)

/-- An object with the object of inverse degrees, in either order, is a dual pair. -/
theorem exists_dualPair (X Y : GradedTwoVect k G) (e : X.ι ≃ Y.ι)
    (he : ∀ x, Y.deg (e x) = (X.deg x)⁻¹) :
    ∃ P : (monoidal ω hω).DualPair, P.left = X ∧ P.right = Y := by
  let ev : (monoidal ω hω).tensorObj X Y ⟶ (monoidal ω hω).tensorUnit.unit :=
    ⟨X.ι, fun x => (x, e x), fun _ => (), fun x => by
      change (1 : G) = X.deg x * Y.deg (e x)
      rw [he, mul_inv_cancel]⟩
  let coev : (monoidal ω hω).tensorUnit.unit ⟶ (monoidal ω hω).tensorObj Y X :=
    ⟨X.ι, fun _ => (), fun x => (e x, x), fun x => by
      change Y.deg (e x) * X.deg x = 1
      rw [he, inv_mul_cancel]⟩
  obtain ⟨α⟩ : Nonempty ((monoidal ω hω).leftCuspPath ev coev ≅ 𝟙 X) := by
    let z : X.ι → ((monoidal ω hω).leftCuspPath ev coev).basis := fun x =>
      Meet.mk x (Meet.mk (x, x) (Meet.mk (x, (e x, x)) (Meet.mk (x, x) ((), x) rfl) rfl) rfl) rfl
    have key : ∀ p, ∃ x, p = z x := by
      rintro ⟨⟨a, ⟨⟨⟨b, i⟩, ⟨⟨c, ⟨⟨⟨d, i'⟩, u⟩, hd⟩⟩, hc⟩⟩, hb⟩⟩, ha⟩
      change ((a : X.ι), ()) = ((b : X.ι), ()) at ha
      change ((b : X.ι), (e i, (i : X.ι))) = (c : X.ι × Y.ι × X.ι) at hb
      subst hb
      change (((b : X.ι), e i), (i : X.ι)) = (((d : X.ι), e d), (i' : X.ι)) at hc
      change (((), (i' : X.ι)) : Unit × X.ι) = u at hd
      subst hd
      obtain rfl : a = b := congrArg Prod.fst ha
      obtain rfl : a = d := congrArg (fun t => t.1.1) hc
      obtain rfl : i = a := e.injective (congrArg (fun t => t.1.2) hc)
      obtain rfl : i = i' := congrArg Prod.snd hc
      exact ⟨i, rfl⟩
    refine nonempty_iso_id _ ⟨fun p q h => ?_, fun x => ⟨z x, rfl⟩⟩ fun p => ?_
    · obtain ⟨x, rfl⟩ := key p
      obtain ⟨y, rfl⟩ := key q
      exact congrArg z h
    · obtain ⟨x, rfl⟩ := key p
      rfl
  obtain ⟨β⟩ : Nonempty ((monoidal ω hω).rightCuspPath ev coev ≅ 𝟙 Y) := by
    let z : X.ι → ((monoidal ω hω).rightCuspPath ev coev).basis := fun x =>
      Meet.mk (e x) (Meet.mk (x, e x) (Meet.mk ((e x, x), e x) (Meet.mk (e x, x) (e x, ())
        rfl) rfl) rfl) rfl
    have key : ∀ p, ∃ x, p = z x := by
      rintro ⟨⟨a, ⟨⟨⟨i, b⟩, ⟨⟨c, ⟨⟨⟨i', d⟩, u⟩, hd⟩⟩, hc⟩⟩, hb⟩⟩, ha⟩
      change ((), (a : Y.ι)) = ((), (b : Y.ι)) at ha
      change ((e i, (i : X.ι)), (b : Y.ι)) = (c : (Y.ι × X.ι) × Y.ι) at hb
      subst hb
      change (e i, ((i : X.ι), (b : Y.ι))) = ((i' : Y.ι), ((d : X.ι), e d)) at hc
      change (((i' : Y.ι), ()) : Y.ι × Unit) = u at hd
      subst hd
      obtain rfl : a = b := congrArg Prod.snd ha
      obtain rfl : i = d := congrArg (fun t => t.2.1) hc
      obtain rfl : a = e i := congrArg (fun t => t.2.2) hc
      obtain rfl : e i = i' := congrArg Prod.fst hc
      exact ⟨i, rfl⟩
    refine nonempty_iso_id _ ⟨fun p q h => ?_, fun y => ?_⟩ fun p => ?_
    · obtain ⟨x, rfl⟩ := key p
      obtain ⟨y, rfl⟩ := key q
      exact congrArg z (e.injective h)
    · exact ⟨z (e.symm y), e.apply_symm_apply y⟩
    · obtain ⟨x, rfl⟩ := key p
      rfl
  exact ⟨⟨X, Y, ev, coev, α, β⟩, rfl, rfl⟩

/-- Over an algebraically closed field and a finite group `2Vect_G^ω` is a fusion 2-category. -/
theorem isFusionTwoCategory [IsAlgClosed k] [Finite G] :
    IsFusionTwoCategory k (monoidal ω hω) where
  isLinear := monoidal_isLinear ω hω
  isFiniteSemisimpleTwoCategory := isFiniteSemisimpleTwoCategory k G
  exists_rightDual A :=
    (exists_dualPair ω hω A (dualObj A) (Equiv.refl _) fun _ => rfl).imp fun _ h => h.1
  exists_leftDual A :=
    (exists_dualPair ω hω (dualObj A) A (Equiv.refl _) fun _ => (inv_inv _).symm).imp fun _ h => h.2
  simple_unit := @simple_id_of_unique k _ G (unitObj k G) (inferInstanceAs (Unique Unit))

end HigherFusion.GradedTwoVect

end
