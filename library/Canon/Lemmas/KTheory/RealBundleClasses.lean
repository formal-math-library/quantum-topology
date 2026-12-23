import Canon.KTheory.RealK

/-!
# Classes of Real and complex bundles

The universal property of the group `KR`, equality of the classes of isomorphic bundles, classes
of complex bundles generating `K`, and the involutions of balls in coordinates.

## Main definitions

* `KTheory.KR.liftHom`: additive invariants of Real bundles factor through `KR`.

## Main results

* `KTheory.KR.of_congr`, `KTheory.KR.of_add`: classes of isomorphic bundles and of sums.
-/

namespace KTheory

open Bundle
open Algebra (GrothendieckAddGroup)

variable {X : RealSpace} {ξ η ζ : RealBundle X}

/-- An isomorphism of Real bundles can be reversed. -/
theorem RealBundle.Isomorphic.inverse (h : ξ.Isomorphic η) : η.Isomorphic ξ := by
  obtain ⟨k, k₁, k₂, k₃⟩ := h
  refine ⟨fun x => (k x).symm, k₂, by simpa using k₁, fun {x y} e w => ?_⟩
  rw [LinearEquiv.symm_apply_eq, k₃, LinearEquiv.apply_symm_apply]

/-- The class of a bundle isomorphic to a sum. -/
theorem KR.of_add (h : ζ.Isomorphic (ξ.whitneySum η)) : KR.of ζ = KR.of ξ + KR.of η := by
  have hm : (FreeAbelianGroup.of ζ - .of ξ - .of η) ∈ realKRelations X :=
    AddSubgroup.subset_closure ⟨ζ, ξ, η, h, rfl⟩
  have hz := (QuotientAddGroup.eq_zero_iff _).2 hm
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub] at hz
  exact sub_eq_zero.1 hz

/-- Isomorphic bundles have the same class. -/
theorem KR.of_congr (h : ξ.Isomorphic η) : KR.of ξ = KR.of η := by
  obtain ⟨k, k₁, k₂, k₃⟩ := h
  have hs := (RealBundle.sum_isInducing ξ.bundle ξ.bundle).continuous
  have hs' := (RealBundle.sum_isInducing η.bundle ξ.bundle).continuous
  have h₂ : (ξ.whitneySum ξ).Isomorphic (η.whitneySum ξ) :=
    ⟨fun x => (k x).prodCongr (LinearEquiv.refl ℂ _),
      (RealBundle.sum_isInducing η.bundle ξ.bundle).continuous_iff.2
        ((k₁.comp (continuous_fst.comp hs)).prodMk (continuous_snd.comp hs)),
      (RealBundle.sum_isInducing ξ.bundle ξ.bundle).continuous_iff.2
        ((k₂.comp (continuous_fst.comp hs')).prodMk (continuous_snd.comp hs')),
      fun e v => Prod.ext (k₃ e v.1) rfl⟩
  have h₁ : (ξ.whitneySum ξ).Isomorphic (ξ.whitneySum ξ) :=
    ⟨fun _ => LinearEquiv.refl ℂ _, continuous_id, continuous_id, fun _ _ => rfl⟩
  exact add_right_cancel ((KR.of_add h₁).symm.trans (KR.of_add h₂))

/-- An additive invariant of Real bundles as a homomorphism on `KR`. -/
noncomputable def KR.liftHom {A : Type*} [AddCommGroup A] (d : RealBundle X → A)
    (hd : ∀ ζ ξ η : RealBundle X, ζ.Isomorphic (ξ.whitneySum η) → d ζ = d ξ + d η) : KR X →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift d) <| by
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨ζ, ξ, η, h, rfl⟩
    simp [hd ζ ξ η h]

/-- The lifted invariant on a class. -/
theorem KR.liftHom_of {A : Type*} [AddCommGroup A] (d : RealBundle X → A)
    (hd : ∀ ζ ξ η : RealBundle X, ζ.Isomorphic (ξ.whitneySum η) → d ζ = d ξ + d η)
    (ξ : RealBundle X) : KR.liftHom d hd (KR.of ξ) = d ξ :=
  FreeAbelianGroup.lift_apply_of d ξ

/-- The classes of bundles generate complex K-theory. -/
theorem complexKTheory_mem_closure {B : Type} [TopologicalSpace B] (a : ComplexKTheory B) :
    a ∈ AddSubgroup.closure
      (Set.range fun ξ : ComplexVectorBundle B => GrothendieckAddGroup.of (Vect.mk ξ)) := by
  set S := AddSubgroup.closure
    (Set.range fun ξ : ComplexVectorBundle B => GrothendieckAddGroup.of (Vect.mk ξ))
  have h : QuotientAddGroup.mk' S = 0 := by
    refine GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext fun v => ?_)
    induction v using Quotient.inductionOn with
    | _ ξ => exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨ξ, rfl⟩)
  exact (QuotientAddGroup.eq_zero_iff a).1 (DFunLike.congr_fun h a)

/-- The involution of a ball changes the sign of a reversed coordinate. -/
theorem RealSpace.ball_conj_inl (p r : ℕ) (v : (RealSpace.ball p r).carrier) (j : Fin p) :
    WithLp.ofLp ((RealSpace.ball p r).conj v).1 (.inl j) = -WithLp.ofLp v.1 (.inl j) :=
  rfl

/-- The involution of a ball keeps a fixed coordinate. -/
theorem RealSpace.ball_conj_inr (p r : ℕ) (v : (RealSpace.ball p r).carrier) (j : Fin r) :
    WithLp.ofLp ((RealSpace.ball p r).conj v).1 (.inr j) = WithLp.ofLp v.1 (.inr j) :=
  rfl

end KTheory
