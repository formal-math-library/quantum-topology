/-
The action of the coefficients at a marked interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Equivalence
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Tidy
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CollarReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureReadingOf
import Canon.Lemmas.FactorizationHomology.AttachmentUnique
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Canon.Lemmas.FactorizationHomology.PunctureMonodromy

/-!
# The action at a marked interval

Attaching discs at an interval marked in the boundary of a surface makes factorization homology a
module category over the coefficients. The official notion is the relation
`FactorizationHomology.IsIntervalModuleOf` with a functor on the ∞-category of surfaces. The proofs
work with cocones of values at families of discs: `Canon.MarkedInterval.JoinCoconeIso` says that a
functor puts the marked disc next to a family pushed away from it, and
`Canon.MarkedInterval.BoundaryAction` is an action that does so. The proofs use them for the surface
of a gluing pattern and for a punctured surface, and there they are the official action.

## Main definitions and results

* `Published2.Links.FactorizationHomology.IsJoining`: a module category is factorization homology,
  and acting on it is joining the marked disc.
* `Published2.Links.FactorizationHomology.isJoining_gluingPattern`, `isJoining_puncture`: the
  official module categories are of this kind.
* `Published2.Links.FactorizationHomology.IsJoining.exists_equivalence`: the actions of the proofs
  are equivalent to them.
-/

universe w uS

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat PrTensor
  FactorizationHomology FactorizationHomology.Bridge
open Canon (DiscCocone MarkedInterval PresentableLinearCategory SurfaceOrientation)

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}

/-- The module category of a marked interval has a distinguished object. -/
theorem exists_isDistinguishedObject {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} (hM : IsIntervalModuleOf 𝔽 c A θ M) :
    ∃ O : M.carrier, IsDistinguishedObject 𝔽 S M O := by
  obtain ⟨N, O, hO⟩ := exists_sendsEmptyTo hM.1.2.1.1 S
  obtain ⟨hc, act, h, -⟩ := hM.2.1.app_edges
  have h₁ := congrArg ((PrOp.{w} k).δ 0) h
  rw [PrOp.δ_zero_edge, δ_zero_app_edge] at h₁
  obtain rfl : N = M := PrOp.pt_injective <| hO.app_pt.symm.trans <|
    (congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _)).trans (h₁.trans (PrOp.pt_eq_vertex M).symm)
  exact ⟨O, ⟨hM.1.1.1, hM.1.2⟩, hO⟩

/-- The category `M` is the factorization homology of the proofs, with a cocone of values at
families of discs in a surface. Acting by an object of `A` puts the disc at the marked interval `I`,
with this label, next to a family pushed away from it. -/
def IsJoining (hθ : TensorCat.IsTwist θ) {S : Type uS} [TopologicalSpace S]
    {o : SurfaceOrientation S} (I : MarkedInterval o) (M : CategoryTheory.Pr.{w, w, w + 1} k)
    [MonoidalRightAction A.carrier M.carrier] : Prop :=
  letI := balancedBraided hθ
  Canon.IsCocontinuousBilinear k (curriedAction A.carrier M.carrier) ∧
    ∃ σ : DiscCocone k A.carrier (ofPr M).carrier o, σ.IsFactorizationHomology ∧
      Nonempty (MarkedInterval.JoinCoconeIso I σ (curriedAction A.carrier M.carrier))

variable (hθ : TensorCat.IsTwist θ)

/-- **The official action at the marked interval of a gluing pattern joins the marked disc.** -/
theorem isJoining_gluingPattern {n : ℕ} (P : Surface.GluingPattern n)
    (hM : IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M) :
    IsJoining hθ (ofPattern P).markedInterval M := by
  obtain ⟨O, hO⟩ := exists_isDistinguishedObject hM
  obtain ⟨⟨hA, ⟨h𝔽, -⟩, hK⟩, hS, -⟩ := hM
  have := locallyCompactSpace_surface P
  let := balancedBraided hθ
  obtain ⟨K, eB, Q, η₁, η₂, hQ, ⟨he, hl⟩, hmul⟩ :=
    exists_isBalanced_readingMul hS hA (fun _ => rfl)
  obtain ⟨hc, σ, hσ, -, J, Γ, T, γ, hΓ, hγ, -⟩ :=
    jointReading_of_labels hθ h𝔽 hA.1 hK hS hO.2 Q hQ eB he hl η₁ η₂ hmul
  obtain ⟨T', -⟩ := exists_joinCoconeIso_of_isTidy Γ hΓ T γ hγ
  exact ⟨hc, σ, hσ, ⟨T'⟩⟩

/-- **The official action at a puncture joins the marked disc.** -/
theorem isJoining_puncture {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
    [ConnectedSpace S] [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀]
    [T2Space M₀] (h : S ≃ₜ M₀) {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
    {c : Surface.plane.{w + 1} false ⟶ S'} (hc : Surface.IsPlaneBesidePuncture e j c)
    (hM : IsIntervalModuleOf 𝔽 c A θ M) :
    IsJoining hθ (chartDisc h e).punctureInterval M := by
  obtain ⟨O, hO⟩ := exists_isDistinguishedObject hM
  obtain ⟨Γ, hΓ⟩ := exists_isPunctureMonodromyOf hM hc
  have := Puncture.locallyCompactSpace_copy h hc
  let := balancedBraided hθ
  obtain ⟨hc', σ, hσ, -, T, -⟩ :=
    Puncture.punctureReading_of_isPunctureMonodromyOf hθ h hc hM.2.1.choose hM hO hΓ
  obtain ⟨T', -⟩ := Puncture.exists_joinCoconeIso_collar h hc hM.2.1.choose T
  exact ⟨hc', σ, hσ, ⟨T'⟩⟩

/-- **The actions at a marked interval in the proofs are equivalent to the official one.** For every
universal cocone with such an action there is an equivalence of its category with the module
category `M`, cocontinuous and linear, that commutes with the two actions, naturally in the acting
object. -/
theorem IsJoining.exists_equivalence {hθ : TensorCat.IsTwist θ} {S : Type uS} [TopologicalSpace S]
    {o : SurfaceOrientation S} {I : MarkedInterval o} (hM : IsJoining hθ I M) :
    letI := balancedBraided hθ
    ∀ {D : PresentableLinearCategory.{w, w, w + 1} k} {τ : DiscCocone k A.carrier D.carrier o}
      (_ : τ.IsUniversal) (T : I.BoundaryAction τ),
      ∃ Φ : D ⟶ ofPr M, Φ.functor.IsEquivalence ∧
        Nonempty (T.act ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
          curriedAction A.carrier M.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor) := by
  let := balancedBraided hθ
  intro D τ hτ T
  obtain ⟨hc, σ, hσ, ⟨T'⟩⟩ := hM
  obtain ⟨Φ, -, ψ, hΦ, -⟩ :=
    exists_equivalence_of_joinCoconeIso T' T.insertion hτ hσ hc T.colinear
  exact ⟨Φ, hΦ, ⟨ψ⟩⟩

end Published2.Links.FactorizationHomology
