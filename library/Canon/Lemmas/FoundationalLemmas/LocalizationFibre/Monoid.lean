import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Detection
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.NatLoop

/-!
# A localization over a category that is not thin

The monoid of natural numbers is a category with one object, here placed over `⟨1⟩`. For the
class `W` of its identity morphism, an edge of `W^⊗` has its component in `W` as a morphism and
not only up to end points, so it is the identity, and no localization inverts the generator.

## Main results

* `FoundationalLemmas.LocalizationFibre.not_isInvertibleEdge_loc_generator`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- A coCartesian edge of the monoid over `N(Fin∗)` is the identity. -/
theorem eq_one_of_isCocartesianEdge {k : Multiplicative ℕ}
    (hk : IsCocartesianEdge natLoopProj (loopEdge k)) : k = 1 := by
  obtain ⟨h, hh, -⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap natLoopIndex
    (loopHom k) hk (z := loopPt) (𝟙 loopPt) (𝟙 _) (Category.comp_id _)
  have hh' : @HMul.hMul (Multiplicative ℕ) (Multiplicative ℕ) _ _ h k = 1 := hh
  exact (mul_eq_one.1 hh').2

/-- Every edge is the edge of a natural number, and determines it. -/
theorem exists_eq_loopEdge (e : (SSet.uliftFunctor.{0}.obj (nerve NatLoop)) _⦋1⦌) :
    ∃ k, e = loopEdge k := by
  obtain ⟨e⟩ := e
  obtain ⟨⟨⟩, ⟨⟩, k, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨k, rfl⟩

/-- An edge determines its natural number. -/
theorem loopEdge_injective {k l : Multiplicative ℕ} (h : loopEdge k = loopEdge l) : k = l := by
  obtain ⟨_, _, h'⟩ :=
    (InfinityCat.mk₁_eq_mk₁_iff (loopHom k) (loopHom l)).1 (congrArg ULift.down h)
  simpa using h'

/-- The edges of `W^⊗` are identities. -/
theorem eq_one_of_isTensorWeakEquivalence {k : Multiplicative ℕ}
    (he : IsTensorWeakEquivalence natLoopProj IdentityClass (loopEdge k)) : k = 1 := by
  obtain ⟨n, hn, hall⟩ := he
  obtain rfl : 1 = n :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ)) hn
  obtain ⟨c, c', w, σ, σ', hc, hc', -, -, hw, hσ2, hσ0, hσ2', hσ0', hσ1⟩ := hall 0
  obtain ⟨l, rfl⟩ := exists_eq_loopEdge c
  obtain ⟨l', rfl⟩ := exists_eq_loopEdge c'
  obtain rfl := eq_one_of_isCocartesianEdge hc
  obtain rfl := eq_one_of_isCocartesianEdge hc'
  obtain ⟨s⟩ := σ
  obtain ⟨s'⟩ := σ'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, f', g', rfl⟩ := ComposableArrows.mk₂_surjective s'
  have e₁ : f = k := loopEdge_injective
    ((congrArg ULift.up (nerve.δ₂_mk₂_eq f g).symm).trans hσ2)
  have e₂ : g = (1 : Multiplicative ℕ) := loopEdge_injective
    ((congrArg ULift.up (nerve.δ₀_mk₂_eq f g).symm).trans hσ0)
  have e₃ : f' = (1 : Multiplicative ℕ) := loopEdge_injective
    ((congrArg ULift.up (nerve.δ₂_mk₂_eq f' g').symm).trans hσ2')
  have e₄ : g' = (1 : Multiplicative ℕ) := loopEdge_injective
    ((congrArg ULift.up (nerve.δ₀_mk₂_eq f' g').symm).trans (hσ0'.trans hw))
  have e₅ : @HMul.hMul (Multiplicative ℕ) (Multiplicative ℕ) _ _ g f =
      @HMul.hMul (Multiplicative ℕ) (Multiplicative ℕ) _ _ g' f' := loopEdge_injective
    (((congrArg ULift.up (nerve.δ₁_mk₂_eq f g).symm).trans hσ1).trans
      (congrArg ULift.up (nerve.δ₁_mk₂_eq f' g')))
  rwa [e₁, e₂, e₃, e₄, one_mul, one_mul] at e₅

/-- No localization at `W^⊗` inverts the generator. -/
theorem not_isInvertibleEdge_loc_generator
    (L : SymmetricMonoidalLocalization natLoopProj IdentityClass) :
    ¬ L.total.IsInvertibleEdge (L.loc.app _ (loopEdge (Multiplicative.ofAdd 1))) := by
  intro hinv
  let g : SSet.uliftFunctor.{0}.obj (nerve NatLoop) ⟶ nerve NatLoop :=
    { app := fun _ => ↾ULift.down }
  have hg : ∀ k : Multiplicative ℕ, g.app _ (loopEdge k) =
      ComposableArrows.mk₁ (X₀ := loopPt) (X₁ := loopPt) (loopHom k) :=
    fun _ => rfl
  have := quasicategory_of_innerFibrations_finPointedNerve _ innerFibrations_natLoopProj
  have h := isInvertibleEdge_app_of_loc L g (fun e he => by
    obtain ⟨k, rfl⟩ := exists_eq_loopEdge e
    rw [hg, eq_one_of_isTensorWeakEquivalence he]
    have : IsIso (loopHom 1) := inferInstanceAs (IsIso (𝟙 loopPt))
    exact isInvertibleEdge_nerve_mk₁ _) hinv
  rw [hg] at h
  have hiso := isIso_of_isInvertibleEdge_nerve_mk₁ _ h
  obtain ⟨m, -, hm⟩ := hiso.out
  exact absurd (mul_eq_one.1
    (show Multiplicative.ofAdd 1 * (m : Multiplicative ℕ) = 1 from hm)).1 (by decide)

end FoundationalLemmas.LocalizationFibre
