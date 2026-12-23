import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Simplicial sets are left proper

Weak homotopy equivalences are detected by restriction between function complexes into Kan
complexes.  This turns a pushout along a monomorphism into a pullback along a Kan fibration, so weak
homotopy equivalences are stable under such pushouts.

## Main results

* `HigherCat.isWeakEquivalence_of_pre_app`: the detection.
* `HigherCat.IsWeakEquivalence.of_isPushout_of_mono`: the pushouts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits

namespace HigherCat

variable {X Y : SSet.{u}}

/-- A map whose restrictions between the function complexes into all Kan complexes are weak
homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_pre_app {f : X ⟶ Y}
    (h : ∀ (W : SSet.{u}) [SSet.KanComplex W],
      IsWeakEquivalence ((MonoidalClosed.pre f).app W)) : IsWeakEquivalence f := by
  refine IsWeakEquivalence.of_comp_left (f := (ρ_ X).hom) (isWeakEquivalence_of_isIso _) ?_
  rw [← rightUnitor_naturality]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  intro W _
  obtain ⟨k, hk, hk'⟩ := (h W).exists_homotopyInverse
  let p := HomotopyClass.postcomp (𝟙_ SSet.{u}) ((MonoidalClosed.pre f).app W)
  have hp : Function.Bijective p := by
    refine Function.bijective_iff_has_inverse.2
      ⟨HomotopyClass.postcomp _ k, fun c => ?_, fun c => ?_⟩
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      simpa [p] using HomotopyClass.mk_comp_congr_right g hk
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      simpa [p] using HomotopyClass.mk_comp_congr_right g hk'
  have e : homotopyClassCurry X (𝟙_ SSet.{u}) W ∘ HomotopyClass.precomp (f ▷ 𝟙_ SSet.{u}) W =
      p ∘ homotopyClassCurry Y (𝟙_ SSet.{u}) W := by
    funext c
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    refine congrArg HomotopyClass.mk ?_
    rw [eq_comm, eq_curry_iff, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      ← uncurry_eq, uncurry_curry]
  rw [← Function.Bijective.of_comp_iff' (homotopyClassCurry X (𝟙_ SSet.{u}) W).bijective, e]
  exact hp.comp (homotopyClassCurry Y (𝟙_ SSet.{u}) W).bijective

/-- Simplicial sets are left proper: the pushout of a weak homotopy equivalence along a monomorphism
is a weak homotopy equivalence. -/
theorem IsWeakEquivalence.of_isPushout_of_mono {A B C P : SSet.{u}} {i : A ⟶ C} [Mono i] {f : A ⟶ B}
    {a : C ⟶ P} {b : B ⟶ P} (hf : IsWeakEquivalence f) (sq : IsPushout i f a b) :
    IsWeakEquivalence a :=
  isWeakEquivalence_of_pre_app fun W _ =>
    have := fibration_pre_app i W
    have ⟨g, h₁, h₂⟩ := (hf.pre_app W).exists_homotopyInverse
    isWeakEquivalence_of_isPullback_of_homotopyInverse (p := (MonoidalClosed.pre i).app W) g h₁ h₂
      (sq.flip.op.map (internalHom.flip.obj W))

end HigherCat
