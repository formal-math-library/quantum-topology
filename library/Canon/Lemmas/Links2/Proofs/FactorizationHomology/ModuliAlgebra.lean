/-
The moduli algebra of the surface of a gluing pattern, in the proofs and officially.
-/
import Canon.Lemmas.FactorizationHomology.IntervalModuleAdjoint
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.BoundaryAction
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.Evaluation
import Canon.Published2.ModuliAlgebra

/-!
# Moduli algebras agree

The official moduli algebra of a surface with a marked interval is the algebra of internal
endomorphisms of the distinguished object of its factorization homology. The proofs describe it by
an evaluation, for a cocone of values at families of discs with an action at the marked interval.
For the surface of a gluing pattern they are the same algebras.

## Main results

* `Published2.Links.FactorizationHomology.isModuliAlgebra_iff_internalEnd`: a moduli algebra of the
  proofs is an algebra of internal endomorphisms.
* `Published2.Links.FactorizationHomology.isModuliAlgebra_iff`: the moduli algebras of the proofs
  are the official ones.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat PrTensor
  FactorizationHomology FactorizationHomology.Bridge Published2.ModuliAlgebra
open Canon (BalancedBraided DiscCocone MarkedInterval PresentableLinearCategory SurfaceOrientation)

noncomputable section

namespace Published2.Links.FactorizationHomology

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  (hθ : TensorCat.IsTwist θ)

/-- Acting on an object is a left adjoint, for the actions of the proofs. -/
theorem isLeftAdjoint_act [BalancedBraided A.carrier] {S : Type*} [TopologicalSpace S]
    {o : SurfaceOrientation S} {I : MarkedInterval o}
    {D : PresentableLinearCategory.{w, w, w + 1} k}
    {σ : DiscCocone k A.carrier D.carrier o} (T : I.BoundaryAction σ) (d : D.carrier) :
    (T.act.flip.obj d).IsLeftAdjoint := by
  have := (T.colinear.cocontinuousLinear_right d).preservesColimits
  have := D.isLocallyPresentable
  exact FactorizationHomology.Bridge.isLeftAdjoint_of_preservesColimits (T.act.flip.obj d)

/-- An algebra is a moduli algebra in the sense of the proofs exactly when it is isomorphic to the
official algebra of internal endomorphisms of the distinguished object. -/
theorem isModuliAlgebra_iff_internalEnd [BalancedBraided A.carrier] {S : Type*} [TopologicalSpace S]
    {o : SurfaceOrientation S} {I : MarkedInterval o}
    {D : PresentableLinearCategory.{w, w, w + 1} k}
    {σ : DiscCocone k A.carrier D.carrier o} (T : I.BoundaryAction σ) (X : Mon A.carrier) :
    letI := T.monoidal
    letI := actionOfMonoidalFunctorToEndofunctor T.act
    ∀ [(actionLeft A.carrier σ.distinguished).IsLeftAdjoint],
      T.IsModuliAlgebra X ↔ Nonempty (X ≅ internalEnd (A := A.carrier) σ.distinguished) := by
  let := T.monoidal
  let := actionOfMonoidalFunctorToEndofunctor T.act
  intro _
  constructor
  · rintro ⟨ev, hev⟩
    obtain ⟨φ, -⟩ := (isEvaluation_iff T X ev).1 hev
    exact ⟨φ⟩
  · rintro ⟨φ⟩
    exact ⟨_, (isEvaluation_iff T X _).2 ⟨φ, rfl⟩⟩

/-- **Moduli algebras agree.** Let `M` be the official factorization homology of the surface of a
gluing pattern, with the action at the marked interval and the distinguished object `O`. For every
universal cocone of the proofs on this surface, with an action at the marked interval, an algebra
is the moduli algebra in the sense of the proofs exactly when it is the official one. -/
theorem isModuliAlgebra_iff {n : ℕ} (P : Surface.GluingPattern n) {O : M.carrier}
    (hM : MarkedInterval.IsPointedModule (GluingPattern.markedInterval.{w + 1} P).2 A θ M O) :
    letI := balancedBraided hθ
    ∀ {D : PresentableLinearCategory.{w, w, w + 1} k}
      {σ : DiscCocone k A.carrier D.carrier (ofPattern P).orientation}
      (_ : σ.IsFactorizationHomology) (T : (ofPattern P).markedInterval.BoundaryAction σ)
      (X : Mon A.carrier),
      T.IsModuliAlgebra X ↔
        IsModuliAlgebraOf (GluingPattern.markedInterval.{w + 1} P).2 A θ M O X := by
  let := balancedBraided hθ
  intro D σ hσ T X
  obtain ⟨𝔽, h, hO'⟩ := id hM
  have hO := h.isLeftAdjoint_actionLeft O
  obtain ⟨⟨hA, ⟨h𝔽, -⟩, hK⟩, hS, -⟩ := h
  have := locallyCompactSpace_surface P
  obtain ⟨K, eB, Q, η₁, η₂, hQ, ⟨he, hl⟩, hmul⟩ :=
    exists_isBalanced_readingMul hS hA (fun _ => rfl)
  obtain ⟨hc, τ, hτ, ⟨ω⟩, J, Γ, T₀, γ, hΓ, hγ, R₁, R₂, hR⟩ :=
    jointReading_of_labels hθ h𝔽 hA.1 hK hS hO'.2 Q hQ eB he hl η₁ η₂ hmul
  obtain ⟨T', -, hT'⟩ := exists_joinCoconeIso_of_isTidy Γ hΓ T₀ γ hγ
  have key : ∀ {B : Mon A.carrier}, T.IsModuliAlgebra B →
      Nonempty (internalEnd (A := A.carrier) O ≅ B) := fun hB =>
    (exists_internalEnd_iso_of_isFactorizationHomology hσ T hB hτ hc T' ω
      ⟨R₁, R₂, fun x y => by rw [hT']; exact hR x y⟩).1
  constructor
  · exact fun hX => ⟨hM, hO, (key hX).map Iso.symm⟩
  · rintro ⟨-, hO'', ⟨e⟩⟩
    let := T.monoidal
    let := actionOfMonoidalFunctorToEndofunctor T.act
    have : (actionLeft A.carrier σ.distinguished).IsLeftAdjoint := isLeftAdjoint_act T _
    obtain ⟨j⟩ := key ((isModuliAlgebra_iff_internalEnd T _).2 ⟨Iso.refl _⟩)
    exact (isModuliAlgebra_iff_internalEnd T X).2 ⟨e ≪≫ j⟩

end Published2.Links.FactorizationHomology

end
