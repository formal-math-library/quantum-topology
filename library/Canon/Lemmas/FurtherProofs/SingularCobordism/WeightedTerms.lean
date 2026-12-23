/-
The perturbation over a cobordism without secondary perturbations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Perturbation
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Cobordisms without secondary perturbations

Along the ends of a cobordism the perturbations of the two links are switched on.  If there are no
secondary perturbations in the collars, then the terms of the slices have the same weight on all
ends.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.isPathTermOf_of_hasTerms`
-/

open scoped Manifold Quaternion
open SingularInstanton
open FurtherProofs.InstantonKnot (headForm)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {f₁ f₀ : Form → ℝ} {P : Perturbation F}

/-- **Terms of the slices with the same weight on both ends** are the perturbation over a cobordism
without secondary perturbations. -/
theorem isPathTermOf_of_hasTerms (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ 1)
    (hm₁ : ∀ t < 0, ∀ x ∈ V₁, ∀ i, (A₀ t).2 i x = M₁ i x)
    (hm₀ : ∀ t > 1, ∀ x ∈ V₀, ∀ i, (A₀ t).2 i x = M₀ i x)
    (hf₁ : IsTermOf V₁ R₁ r₁ G₁ M₁ f₁ N₁.term) (hf₀ : IsTermOf V₀ R₀ r₀ G₀ M₀ f₀ N₀.term)
    (hP : W.HasTerms endCutoff
      (fun k => (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).term) P) :
    IsPathTermOf F V R A₀ r (endPerturbation V₁ V₀ G₁ G₀ f₁ 0 f₀ 0) P.toFun := by
  have h2 {N : SliceDatum (𝓡 3)} (α β : ℝ) (a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (y : N.Slice) : α • liftForm (N.term.toFun a y) =
        liftForm (α • N.term.toFun a y + β • (0 : SliceTerm N.bundle).toFun a y) := by
    refine (map_smul (headForm 3 ℍ[ℝ]) α _).symm.trans (congrArg liftForm ?_)
    exact (add_zero _).symm.trans (congrArg (_ + ·) (smul_zero β).symm)
  refine h.isPathTermOf h₁ h₀ hk₁ hk₀ hm₁ hm₀ hf₁ hf₀ (h₁.isTermOf (S := 0) fun _ _ => rfl)
    (h₀.isTermOf (S := 0) fun _ _ => rfl) (fun a ha x => hP.toFun_eq_zero ha) (fun a ha p hp => ?_)
    fun a ha p hp => ?_
  · have hp' : 0 < -1 * p.1 := mul_pos_of_neg_of_neg neg_one_lt_zero hp
    refine (hP.isWeightedTerm (.inl 0) a ha p.1 hp' p.2).trans
      ((congrArg (· • _) ?_).trans (h2 _ _ _ _))
    simp
  · refine (hP.isWeightedTerm (.inr 0) a ha p.1 (mul_pos one_pos hp) p.2).trans
      ((congrArg (· • _) ?_).trans (h2 _ _ _ _))
    simp

end FurtherProofs.Orbifold.IsCobordism
