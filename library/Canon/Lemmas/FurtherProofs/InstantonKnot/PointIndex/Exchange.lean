/-
The index of two operators which an isomorphism off finitely many points turns into one another.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Exchange
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Family
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Exchange of pieces at finitely many points

Let an isomorphism of a bundle off finitely many points turn one operator into another one.  Near
each of the points the isomorphism also lives over a model, and turns there one operator into
another one off the point.  Then the difference of the indices of the two operators is the sum of
the differences for the models.  This file has the part about operators between Banach spaces.

## Main definitions

* `FurtherProofs.InstantonKnot.PointExchange X Z`: the maps which carry the pieces over, with
  their relations.
* `FurtherProofs.InstantonKnot.Carries`: a map of the values of sections carries one operator to
  another one, up to a compact operator.

## Main results

* `FurtherProofs.InstantonKnot.Carries.of_forall`: how to find such maps.
* `FurtherProofs.InstantonKnot.PointExchange.index_add_sum`: the indices.
-/

open ContinuousLinearMap (IsFredholm)
open Filter
open scoped Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

section Carries

variable {X X' P P' R R' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup R'] [NormedSpace ℝ R']

/-- The map `m` of the values of sections is one of sections in the domains of the operators `D` and
`D'`, and together with `m'` it carries `D` to `D'` up to a compact operator. -/
def Carries (v : X →L[ℝ] P) (v' : X' →L[ℝ] P') (m : P →L[ℝ] P') (D : X →L[ℝ] R) (D' : X' →L[ℝ] R')
    (m' : R →L[ℝ] R') : Prop :=
  ∃ Φ : X →L[ℝ] X', (∀ J, v' (Φ J) = m (v J)) ∧ IsCompactOperator (D' ∘L Φ - m' ∘L D)

variable {v : X →L[ℝ] P} {v' : X' →L[ℝ] P'} {m : P →L[ℝ] P'} {D : X →L[ℝ] R} {D' : X' →L[ℝ] R'}
  {m' : R →L[ℝ] R'}

/-- It suffices to find the image of each section. -/
theorem Carries.of_forall [CompleteSpace X] [CompleteSpace X'] (hv' : Function.Injective v')
    {κ : X →L[ℝ] R'} (hκ : IsCompactOperator κ)
    (h : ∀ J, ∃ J', v' J' = m (v J) ∧ D' J' = m' (D J) + κ J) : Carries v v' m D D' m' := by
  choose f hf hD using h
  let g : X →ₗ[ℝ] X' :=
    { toFun := f
      map_add' := fun J K => hv' (by rw [map_add, hf, hf, hf, map_add, map_add])
      map_smul' := fun c J => hv' (by
        rw [RingHom.id_apply, map_smul, hf, hf, map_smul, map_smul]) }
  refine ⟨.ofSeqClosedGraph (g := g) fun u x y hu hy => hv' ?_, hf, ?_⟩
  · refine tendsto_nhds_unique ((v'.continuous.tendsto y).comp hy) ?_
    exact (hf x).symm ▸ ((m ∘L v).continuous.tendsto x |>.comp hu).congr fun n => (hf (u n)).symm
  · refine (congrArg IsCompactOperator (funext fun J => ?_)).mp hκ
    exact (sub_eq_of_eq_add' (hD J)).symm

end Carries

variable {ι : Type*} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : ι → Type*} [∀ p, NormedAddCommGroup (Z p)] [∀ p, NormedSpace ℝ (Z p)]

/-- A map to a finite product with compact components is compact. -/
private theorem isCompactOperator_pi {K : X →L[ℝ] ∀ p, Z p}
    (hK : ∀ p, IsCompactOperator (ContinuousLinearMap.proj p ∘L K)) : IsCompactOperator K := by
  classical
  have h : K = ∑ p, ContinuousLinearMap.single ℝ Z p ∘L .proj p ∘L K := by
    ext x p
    simp
  rw [h]
  exact Submodule.sum_mem (compactOperator (RingHom.id ℝ) X (∀ p, Z p)) fun p _ =>
    (hK p).clm_comp (ContinuousLinearMap.single ℝ Z p)

variable (X Z) in
/-- Sections over a manifold, and for each point `p` of a finite set those over a model of a
neighbourhood of `p`.  The maps `into` and `back` carry sections near `p` over to the model and
back.  An isomorphism of the bundle off the points, and its inverse, give the maps `outer` and
`outer'`, and near `p` they are `turn p` and `turn' p`. -/
structure PointExchange where
  /-- The isomorphism off the points. -/
  outer : X →L[ℝ] X
  /-- Its inverse. -/
  outer' : X →L[ℝ] X
  /-- The part of a section near a point. -/
  into (p : ι) : X →L[ℝ] Z p
  /-- A section over the model of a point, near this point. -/
  back (p : ι) : Z p →L[ℝ] X
  /-- The isomorphism off the point in the model. -/
  turn (p : ι) : Z p →L[ℝ] Z p
  /-- Its inverse. -/
  turn' (p : ι) : Z p →L[ℝ] Z p
  outer'_outer (x : X) : outer' (outer x) + ∑ p, back p (into p x) = x
  outer_outer' (x : X) : outer (outer' x) + ∑ p, back p (into p x) = x
  turn'_turn (p : ι) (z : Z p) : turn' p (turn p z) + into p (back p z) = z
  turn_turn' (p : ι) (z : Z p) : turn p (turn' p z) + into p (back p z) = z
  into_back (p q : ι) (z : Z q) : p ≠ q → into p (back q z) = 0
  into_outer (p : ι) (x : X) : into p (outer x) = turn p (into p x)
  into_outer' (p : ι) (x : X) : into p (outer' x) = turn' p (into p x)
  outer_back (p : ι) (z : Z p) : outer (back p z) = back p (turn p z)
  outer'_back (p : ι) (z : Z p) : outer' (back p z) = back p (turn' p z)

namespace PointExchange

/-- The sections over the models as one space. -/
def toExchange (S : PointExchange X Z) : Exchange ℝ X (∀ p, Z p) X (∀ p, Z p) where
  outer₁₃ := S.outer
  outer₃₁ := S.outer'
  outer₂₄ := .piMap S.turn'
  outer₄₂ := .piMap S.turn
  inner₁₄ := .pi S.into
  inner₄₁ := ∑ p, S.back p ∘L .proj p
  inner₂₃ := ∑ p, S.back p ∘L .proj p
  inner₃₂ := .pi S.into
  add₁ x := by simpa using S.outer'_outer x
  add₂ x := funext fun p => by
    have h : S.into p (∑ q, S.back q (x q)) = S.into p (S.back p (x p)) := by
      rw [map_sum]
      exact Finset.sum_eq_single p (fun q _ hq => S.into_back p q _ hq.symm) (by simp)
    exact (congrArg (S.turn p (S.turn' p (x p)) + ·) (by simpa using h)).trans
      (S.turn_turn' p (x p))
  add₃ x := by simpa using S.outer_outer' x
  add₄ x := funext fun p => by
    have h : S.into p (∑ q, S.back q (x q)) = S.into p (S.back p (x p)) := by
      rw [map_sum]
      exact Finset.sum_eq_single p (fun q _ hq => S.into_back p q _ hq.symm) (by simp)
    exact (congrArg (S.turn' p (S.turn p (x p)) + ·) (by simpa using h)).trans
      (S.turn'_turn p (x p))
  comm₁₂ x := funext fun p => S.into_outer p x
  comm₂₁ x := by simp [S.outer'_back]
  comm₃₄ x := funext fun p => S.into_outer' p x
  comm₄₃ x := by simp [S.outer_back]

variable {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R] {Q U : ι → Type*}
  [∀ p, NormedAddCommGroup (Q p)] [∀ p, NormedSpace ℝ (Q p)]
  [∀ p, NormedAddCommGroup (U p)] [∀ p, NormedSpace ℝ (U p)]
  [CompleteSpace X] [∀ p, CompleteSpace (Z p)] [CompleteSpace R] [∀ p, CompleteSpace (U p)]

/-- **The indices of two operators which are isomorphic off finitely many points.** -/
theorem index_add_sum (S : PointExchange P Q) (S' : PointExchange R U) {v : X →L[ℝ] P}
    {w : ∀ p, Z p →L[ℝ] Q p} (hv : Function.Injective v) (hw : ∀ p, Function.Injective (w p))
    {D₁ D₃ : X →L[ℝ] R} {D₂ D₄ : ∀ p, Z p →L[ℝ] U p} (h₁ : IsFredholm D₁)
    (h₂ : ∀ p, IsFredholm (D₂ p)) (h₃ : IsFredholm D₃) (h₄ : ∀ p, IsFredholm (D₄ p))
    (ho : Carries v v S.outer D₁ D₃ S'.outer)
    (ho' : ∃ o' : X →L[ℝ] X, ∀ J, v (o' J) = S.outer' (v J))
    (hi : ∀ p, Carries v (w p) (S.into p) D₁ (D₄ p) (S'.into p))
    (hb : ∀ p, Carries (w p) v (S.back p) (D₂ p) D₃ (S'.back p))
    (ht : ∀ p, Carries (w p) (w p) (S.turn p) (D₄ p) (D₂ p) (S'.turn p))
    (ht' : ∀ p, Carries (w p) (w p) (S.turn' p) (D₂ p) (D₄ p) (S'.turn' p)) :
    D₁.toLinearMap.index + ∑ p, (D₂ p).toLinearMap.index =
      D₃.toLinearMap.index + ∑ p, (D₄ p).toLinearMap.index := by
  obtain ⟨o, ho, hoc⟩ := ho
  obtain ⟨o', ho'⟩ := ho'
  choose i hi hic using hi
  choose b hb hbc using hb
  choose t ht htc using ht
  choose t' ht' htc' using ht'
  let T : PointExchange X Z :=
    { outer := o
      outer' := o'
      into := i
      back := b
      turn := t
      turn' := t'
      outer'_outer := fun x => hv (by
        simpa only [map_add, map_sum, ho', ho, hb, hi] using S.outer'_outer (v x))
      outer_outer' := fun x => hv (by
        simpa only [map_add, map_sum, ho', ho, hb, hi] using S.outer_outer' (v x))
      turn'_turn := fun p z => hw p (by
        simpa only [map_add, ht', ht, hb, hi] using S.turn'_turn p (w p z))
      turn_turn' := fun p z => hw p (by
        simpa only [map_add, ht', ht, hb, hi] using S.turn_turn' p (w p z))
      into_back := fun p q z hpq => hw p (by
        rw [hi, hb, S.into_back p q _ hpq, map_zero])
      into_outer := fun p x => hw p (by rw [hi, ho, S.into_outer, ht, hi])
      into_outer' := fun p x => hw p (by rw [hi, ho', S.into_outer', ht', hi])
      outer_back := fun p z => hv (by rw [ho, hb, S.outer_back, hb, ht])
      outer'_back := fun p z => hv (by rw [ho', hb, S.outer'_back, hb, ht']) }
  obtain ⟨hF₂, hI₂⟩ := isFredholm_piMap h₂
  obtain ⟨hF₄, hI₄⟩ := isFredholm_piMap h₄
  rw [← hI₂, ← hI₄]
  refine T.toExchange.index_add_index S'.toExchange h₁ hF₂ h₃ hF₄ hoc (isCompactOperator_pi hic) ?_
    (isCompactOperator_pi fun p => (htc' p).comp_clm (.proj p))
  have h : D₃ ∘L T.toExchange.inner₂₃ - S'.toExchange.inner₂₃ ∘L .piMap D₂ =
      ∑ p, (D₃ ∘L b p - S'.back p ∘L D₂ p) ∘L .proj p := by
    ext x
    simp [toExchange, T]
  rw [h]
  exact Submodule.sum_mem (compactOperator (RingHom.id ℝ) (∀ p, Z p) R) fun p _ =>
    (hbc p).comp_clm (.proj p)

end PointExchange

end FurtherProofs.InstantonKnot
