/-
The universal construction of an invariant of closed 3-manifolds with framed links.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.BHMV.TheoryTransport
import Canon.Export.TQFT.ClosedInvariant
import Canon.Published2.LinkedBordism

/-!
# The universal construction of an invariant of closed 3-manifolds

The proofs take the invariant `θ_p` and the universal construction of an invariant on linked
bordisms from the empty surface and to it.  The official notions take them on extended bordisms
between surfaces without points, with a framed link.  They agree.

## Main definitions and results

* `Published2.Links.BHMV.isThetaValue_iff`: the values of `θ_p`.
* `Published2.Links.BHMV.isEquivalent_join`: two fillings side by side are their disjoint union.
* `Published2.Links.BHMV.closedFunction`: the function of official closed 3-manifolds given by one
  of the proofs; `exists_closedFunction_eq`: it can be any invariant.
* `Published2.Links.BHMV.isInvariantGluedValue_iff`: an invariant has one value on a gluing.
* `Published2.Links.BHMV.invariantSpaceEquiv`: the spaces of the universal construction, with
  `invariantSpaceEquiv_vector`.
-/

open scoped Manifold ContDiff
open BordismB WRT

noncomputable section

namespace Published2.Links.BHMV

section Value

variable {p : ℕ} {A : ℂˣ}

/-- Every closed linked bordism of the proofs is equivalent to that of an official closed extended
3-manifold with a framed link. -/
theorem exists_closedLinked_isEquivalent
    (W : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty) :
    ∃ X : Published2.LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      (closedLinked X.toExtendedBordismB X.link).IsEquivalent W := by
  obtain ⟨y, hy⟩ := Canon.LinkedBordism.exists_withEmptyTarget_isEquivalent
    ExtendedSurface.toOther_empty W
  obtain ⟨x, hx⟩ := Canon.LinkedBordism.exists_withEmptySource_isEquivalent
    ExtendedSurface.toOther_empty y
  obtain ⟨X, K, h⟩ := ExtendedBordismB.exists_toLinked_isEquivalent x
  exact ⟨⟨X, K⟩, (h.symm.withEmptySource.trans hx).withEmptyTarget.trans hy⟩

/-- **The values of `θ_p` agree**: for `p ≥ 3` and a primitive root of unity `A` of order `2 p`, a
number is a value of `θ_p` on a closed linked bordism of the proofs exactly when it is one on the
official closed extended 3-manifold with a framed link. -/
theorem isThetaValue_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (X : Published2.LinkedBordism E E')
    {W : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty}
    (h : (closedLinked X.toExtendedBordismB X.link).IsEquivalent W) {z : ℂ} :
    W.IsThetaValue p A z ↔ IsExtendedValue p A X.toExtendedBordismB X.link z := by
  obtain ⟨v, hv, -⟩ := existsUnique_isExtendedValue hp hA X.toExtendedBordismB X.link
  have hW : W.IsThetaValue p A v := (hv.isThetaValue_closedLinked hp hA).of_isEquivalent h
  refine ⟨fun hz => ?_, fun hz => (hz.isThetaValue_closedLinked hp hA).of_isEquivalent h⟩
  rwa [((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).unique hz hW]

end Value

/-- **Two fillings side by side** in the proofs are the official disjoint union of the two, a
bordism from the disjoint union of two surfaces without points. -/
theorem isEquivalent_join {E E' S S' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (X : Published2.LinkedBordism E S)
    (X' : Published2.LinkedBordism E' S') :
    (cast (congrArg (Canon.LinkedBordism .empty) (ExtendedSurface.toOther_sum S S'))
      (fillingLinked (X.sum X').toExtendedBordismB (X.sum X').link)).IsEquivalent
      ((fillingLinked X.toExtendedBordismB X.link).join
        (fillingLinked X'.toExtendedBordismB X'.link)) := by
  have : IsEmpty (E.sum E').surface.carrier := inferInstance
  have h := (ExtendedBordismB.toLinked_sum_isEquivalent X.toExtendedBordismB X'.toExtendedBordismB
    (K := X.link) (K' := X'.link) (K'' := (X.sum X').link) rfl).withEmptySource
  rw [Canon.LinkedBordism.cast_withEmptySource (ExtendedSurface.toOther_sum E E')
    (ExtendedSurface.toOther_sum S S')] at h
  exact h.trans (Canon.LinkedBordism.sum_withEmptySource_isEquivalent_join _ _)

section Space

variable (θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ)

/-- The function of the official closed 3-manifolds with framed links given by a function of the
closed linked bordisms of the proofs. -/
def closedFunction : Export.LinkedClosedManifold → ℂ := fun W =>
  haveI := W.1.2
  haveI := W.2.1.2
  θ (closedLinked W.2.2.1 W.2.2.2)

/-- Every official function that does not tell equivalent closed 3-manifolds with framed links apart
comes from an invariant of the proofs. -/
theorem exists_closedFunction_eq {θ' : Export.LinkedClosedManifold → ℂ}
    (h : ∀ W W' : Export.LinkedClosedManifold,
      (haveI := W.1.2; haveI := W.2.1.2; closedLinked W.2.2.1 W.2.2.2).IsEquivalent
        (haveI := W'.1.2; haveI := W'.2.1.2; closedLinked W'.2.2.1 W'.2.2.2) → θ' W = θ' W') :
    ∃ θ, (∀ {W W'}, Canon.LinkedBordism.IsEquivalent W W' → θ W = θ W') ∧
      closedFunction θ = θ' := by
  choose X hX using exists_closedLinked_isEquivalent
  refine ⟨fun W => θ' (.of (X W).toExtendedBordismB (X W).link), fun {W W'} hW => ?_,
    funext fun W => ?_⟩
  · exact h (.of _ _) (.of _ _) ((hX W).trans (hW.trans (hX W').symm))
  · exact h (.of _ _) W (hX _)

variable {θ} (hθ : ∀ {W W'}, Canon.LinkedBordism.IsEquivalent W W' → θ W = θ W')
include hθ

/-- **An invariant has one value on a filling glued to a bordism**, that of the composite. -/
theorem isInvariantGluedValue_iff {S : ExtendedSurface} (M : Filling S)
    {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (N : ExtendedBordismB S E'.1)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : ℂ) :
    Export.IsInvariantGluedValue (closedFunction θ) M N K z ↔
      haveI := M.1.2
      haveI := E'.2
      θ ((fillingLinked M.2.1 M.2.2).comp (N.toLinked K).withEmptyTarget) = z := by
  have := M.1.2
  have := E'.2
  have key : ∀ {X : ExtendedBordismB M.1.1 E'.1} {LX : Skein.FramedLink _ X.toBordismB.carrier}
      {j₁ j₂}, M.2.1.IsGluing N X j₁ j₂ → (LX : Set X.toBordismB.carrier) =
        j₁ '' (M.2.2 : Set M.2.1.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) →
      θ ((fillingLinked M.2.1 M.2.2).comp (N.toLinked K).withEmptyTarget) =
        θ (closedLinked X LX) := fun hg hLX =>
    hθ ((Canon.LinkedBordism.comp_withEmptyTarget _ _).trans
      (fillingLinked_comp_isEquivalent hg hLX).withEmptyTarget)
  constructor
  · rintro ⟨X, LX, j₁, j₂, hg, hLX, rfl⟩
    exact key hg hLX
  · rintro rfl
    obtain ⟨X, LX, j₁, j₂, hg, hLX⟩ := M.2.1.exists_gluing_links N M.2.2 K
    exact ⟨X, LX, j₁, j₂, hg, hLX, (key hg hLX).symm⟩

/-- The combinations of fillings that an invariant sends to zero. -/
theorem ker_fillingVector (S : ExtendedSurface) :
    LinearMap.ker (fillingVector θ S) = Export.invariantKernel (closedFunction θ) S := by
  ext f
  simp only [LinearMap.mem_ker, Export.invariantKernel, Submodule.mem_iInf]
  constructor
  · rintro hf E' N K ⟨z, hz⟩
    have := E'.2
    have hzZ : z = fun F : Filling S => haveI := F.1.2
        θ ((fillingLinked F.2.1 F.2.2).comp (N.toLinked K).withEmptyTarget) := funext fun F => by
      have := F.1.2
      rcases hz F with h | ⟨h, -⟩
      · exact ((isInvariantGluedValue_iff hθ F N K _).1 h).symm
      · exact absurd ⟨_, (isInvariantGluedValue_iff hθ F N K _).2 rfl⟩ h
    show Finsupp.linearCombination ℂ z f = 0
    rw [hzZ, ← testValue_fillingVector, hf, map_zero]
  · intro hf
    refine Canon.universalSpace.ext_evaluate fun y => Eq.trans (b := (0 : ℂ)) ?_
      (map_zero (Canon.universalSpace.evaluate y)).symm
    show testValue y (fillingVector θ S f) = 0
    obtain ⟨E', hE', N, K, hy⟩ := exists_test_isEquivalent y
    refine (testValue_fillingVector y f).trans ?_
    have h : (fun F : Filling S => haveI := F.1.2; θ ((fillingLinked F.2.1 F.2.2).comp y)) =
        fun F : Filling S => haveI := F.1.2
          θ ((fillingLinked F.2.1 F.2.2).comp (N.toLinked K).withEmptyTarget) :=
      funext fun F => have := F.1.2; hθ ((Canon.LinkedBordism.IsEquivalent.refl _).comp hy.symm)
    rw [h]
    exact hf ⟨E', hE'⟩ N K ⟨_, fun F =>
      Or.inl ((isInvariantGluedValue_iff hθ F (E' := ⟨E', hE'⟩) N K _).2 rfl)⟩

/-- Every vector of the proofs comes from fillings. -/
theorem fillingVector_surjective (S : ExtendedSurface) :
    Function.Surjective (fillingVector θ S) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  refine le_of_eq_of_le Canon.universalSpace.span_vector.symm (Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨F, hF⟩ := exists_fillingLinked_isEquivalent x
  refine ⟨Finsupp.single F 1, ?_⟩
  exact ((Finsupp.linearCombination_single ℂ (1 : ℂ) F).trans (one_smul _ _)).trans
    (Canon.bhmvSpace.vector_congr hθ hF)

/-- **The spaces of the universal construction agree**, for every invariant `θ` of closed linked
bordisms and every surface. -/
def invariantSpaceEquiv (S : ExtendedSurface) :
    Export.invariantSpace (closedFunction θ) S ≃ₗ[ℂ] Canon.bhmvSpace θ S.toOther :=
  (Submodule.quotEquivOfEq _ _ (ker_fillingVector hθ S).symm).trans
    ((fillingVector θ S).quotKerEquivOfSurjective (fillingVector_surjective hθ S))

/-- The vectors of a 3-manifold with a framed link correspond. -/
theorem invariantSpaceEquiv_vector {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (X : Published2.LinkedBordism E S) :
    invariantSpaceEquiv hθ S (Export.invariantVector _ X.toExtendedBordismB X.link) =
      Canon.bhmvSpace.vector θ (fillingLinked X.toExtendedBordismB X.link) :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul _ _)

end Space

end Published2.Links.BHMV
