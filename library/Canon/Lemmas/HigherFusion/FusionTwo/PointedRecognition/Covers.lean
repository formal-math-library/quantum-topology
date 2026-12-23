/-
Natural transformations on covers by functors with one basis vector.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal

/-!
# Natural transformations on covers

Functors with one basis vector into `A` whose targets run once through the summands of `A` detect
natural transformations out of `A` and assemble families of them. Tensor products of the
projections to the lines of basis vectors give such sums on tensor products.

## Main results

* `HigherFusion.GradedTwoVect.eq_of_whiskerLeft_cover`: detection.
* `HigherFusion.GradedTwoVect.exists_whiskerLeft_cover`: assembly.
* `HigherFusion.GradedTwoVect.tensorMap₂_sum_sum`: additivity of the Kronecker product.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {A B : GradedTwoVect k G} {I : Type*}
  {S : I → GradedTwoVect k G} (u : ∀ i, S i ⟶ A) [∀ i, Unique (u i).basis]

/-- The basis vector of a composite with a member of a cover. -/
@[implicit_reducible]
def coverVector {i : I} {φ : A ⟶ B} (b : φ.basis) (h : (u i).tgt default = φ.src b) :
    (u i ≫ φ).basis :=
  Meet.mk (f := u i) (g := φ) default b h

/-- Functors with one basis vector whose targets meet every summand detect natural
transformations. -/
theorem eq_of_whiskerLeft_cover (hu : ∀ x, ∃ i, (u i).tgt default = x) {φ ψ : A ⟶ B}
    {η θ : φ ⟶ ψ} (h : ∀ i, u i ◁ η = u i ◁ θ) : η = θ := by
  ext b c
  by_cases hs : φ.src b = ψ.src c
  · obtain ⟨i, hi⟩ := hu (φ.src b)
    have h' := congrArg (fun t => t.mat (coverVector u b hi) (coverVector u c (hi.trans hs))) (h i)
    simp only [whiskerLeft_mat] at h'
    simpa [coverVector] using h'
  · rw [η.mat_eq_zero b c (fun e => hs e.1), θ.mat_eq_zero b c (fun e => hs e.1)]

/-- Natural transformations on a cover that meets every summand once assemble to one. -/
theorem exists_whiskerLeft_cover (hu : Function.Bijective fun i => (u i).tgt default)
    {φ ψ : A ⟶ B} (m : ∀ i, u i ≫ φ ⟶ u i ≫ ψ) : ∃ η : φ ⟶ ψ, ∀ i, u i ◁ η = m i := by
  let e := Equiv.ofBijective _ hu
  have he : ∀ x, (u (e.symm x)).tgt default = x := fun x => e.apply_symm_apply x
  refine ⟨⟨fun b c => if h : φ.src b = ψ.src c then
      (m (e.symm (φ.src b))).mat (coverVector u b (he _)) (coverVector u c ((he _).trans h))
      else 0,
    fun b c hne => ?_⟩, fun i => hom₂_ext fun p q => ?_⟩
  · dsimp only
    split_ifs with h
    · exact (m _).mat_eq_zero _ _ fun e' => hne ⟨h, e'.2⟩
    · rfl
  · obtain ⟨⟨v, b⟩, hb⟩ := p
    obtain ⟨⟨v', c⟩, hc⟩ := q
    change (u i).tgt v = φ.src b at hb
    change (u i).tgt v' = ψ.src c at hc
    obtain rfl : v = default := Subsingleton.elim _ _
    obtain rfl : v' = default := Subsingleton.elim _ _
    obtain rfl : i = e.symm (φ.src b) := hu.1 (hb.trans (he _).symm)
    rw [whiskerLeft_mat, if_pos rfl]
    change dite _ _ _ = _
    rw [dif_pos ((he _).symm.trans hc)]
    rfl

variable [Monoid G]

/-- The Kronecker product takes finite sums to double sums. -/
theorem tensorMap₂_sum_sum {X X' Y Y' : GradedTwoVect k G} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (η : ι → (f ⟶ f')) (θ : ι' → (g ⟶ g')) :
    tensorMap₂ (∑ i ∈ s, η i) (∑ j ∈ s', θ j) =
      ∑ i ∈ s, ∑ j ∈ s', tensorMap₂ (η i) (θ j) := by
  ext b c
  change (∑ i ∈ s, η i).mat b.1 c.1 * (∑ j ∈ s', θ j).mat b.2 c.2 = _
  simp only [sum_mat, Finset.sum_mul_sum]
  rfl

end HigherFusion.GradedTwoVect

end
