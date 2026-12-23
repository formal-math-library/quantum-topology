/-
The vectors at the two ends of a singular edge, and the values at the vertices.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameNodes

/-!
# Vectors at the ends of an edge

A frame lists the three triangles at a singular edge once for each of its two ends.  When the second
end has the opposite order, or that order turned by one, the vector at the second end is the given
one, or its turn.  The values at the vertices do not see how equal legs are written.

## Main results

* `FurtherTheory.ShadowFrames.recast_germVectorOf_second`,
  `FurtherTheory.ShadowFrames.recast_germVectorOf_second_turn`: the vector at the second end.
* `FurtherTheory.ShadowFrames.quadValueOf_eq`, `FurtherTheory.ShadowFrames.pairValueOf_eq`: the
  values for legs given up to equality.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} {ε : T.RegionOrientation} {F : T.GermFrame}
  {col : Finset E → ι} (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e)

/-- The vector at the first end of an edge. -/
theorem germVectorOf_first (e : FirstEnds F) :
    germVectorOf k V r ε F col u u' e.1.1 e.1.2 = u e :=
  dif_pos e.2

/-- The vector at the second end of an edge. -/
theorem germVectorOf_second (e : FirstEnds F) :
    germVectorOf k V r ε F col u u' e.1.2 e.1.1 =
      relist k V r (germLeg ε col e.1.2 e.1.1)
        ![F.side e.1.1 e.1.2 2, F.side e.1.1 e.1.2 1, F.side e.1.1 e.1.2 0]
        (F.side e.1.2 e.1.1) (recast V (u' e)) := by
  rw [germVectorOf, dif_neg fun h => (F.isFirst_spec _ _ e.2.1).1 e.2.2 h.2, dif_pos e.2]

/-- The legs at the second end of an edge. -/
theorem germLeg_second (e : FirstEnds F) (l : Fin 3) :
    germLeg ε col e.1.2 e.1.1 (F.side e.1.1 e.1.2 l) =
      negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 l)) :=
  germLeg_swap _ _ (isOrderedFace_side F e.2.1 l)

/-- The vector at the second end of an edge, listed there in the opposite order. -/
theorem recast_germVectorOf_second (e : FirstEnds F) (he : F.side e.1.2 e.1.1 =
    ![F.side e.1.1 e.1.2 2, F.side e.1.1 e.1.2 1, F.side e.1.1 e.1.2 0]) {x y z : ι × Bool} :
    (recast V (germVectorOf k V r ε F col u u' e.1.2 e.1.1) : multiplicitySpace V x y z) =
      recast V (u' e) := by
  rw [germVectorOf_second, relist, if_pos he, recast_recast (by rw [he]) (by rw [he]) (by rw [he]),
    recast_recast]
  exacts [(germLeg_second e 2).symm, (germLeg_second e 1).symm, (germLeg_second e 0).symm]

/-- The vector at the second end of an edge, listed there in the opposite order and turned. -/
theorem recast_germVectorOf_second_turn (e : FirstEnds F) (he : F.side e.1.2 e.1.1 =
    ![F.side e.1.1 e.1.2 0, F.side e.1.1 e.1.2 2, F.side e.1.1 e.1.2 1]) {x y z : ι × Bool} :
    (recast V (germVectorOf k V r ε F col u u' e.1.2 e.1.1) : multiplicitySpace V x y z) =
      recast V (swapFirst k V r (swapLast k V r (u' e))) := by
  have hi := (F.side_spec _ _ e.2.1).1
  have h₁ : ∀ i j : Fin 3, i ≠ j → F.side e.1.1 e.1.2 i ≠ F.side e.1.1 e.1.2 j :=
    fun i j => hi.ne
  have e₂ := germLeg_second (ε := ε) (col := col) e
  rw [germVectorOf_second, relist, if_neg, if_neg, if_neg, if_neg, if_pos]
  · rw [recast_recast]
    · refine (congrArg (fun f => recast V (swapFirst k V r f)) (swapLast_recast (e₂ 2).symm
        (e₂ 1).symm (e₂ 0).symm _)).trans ?_
      refine (congrArg (recast V) (swapFirst_recast (e₂ 2).symm (e₂ 0).symm (e₂ 1).symm _)).trans ?_
      exact recast_recast (e₂ 0).symm (e₂ 2).symm (e₂ 1).symm _
    all_goals rw [he]; rfl
  all_goals rw [he]; simp [funext_iff, Fin.forall_fin_succ, hi.eq_iff]

/-- The value at a true vertex for legs given up to equality. -/
theorem quadValueOf_eq (vec : ∀ w x, germSpace V ε F col w x) {v : E} {b : Fin 4 → E}
    (hb : F.quadNumbering v = b) {x₀ x₁ x₂ x₃ x₄ x₅ : ι × Bool}
    (h₀ : germLeg ε col v (b 0) (F.side v (b 0) 0) = x₀)
    (h₁ : germLeg ε col v (b 0) (F.side v (b 0) 1) = x₁)
    (h₂ : germLeg ε col v (b 0) (F.side v (b 0) 2) = x₂)
    (h₃ : germLeg ε col v (b 1) (F.side v (b 1) 1) = x₃)
    (h₄ : germLeg ε col v (b 1) (F.side v (b 1) 2) = x₄)
    (h₅ : germLeg ε col v (b 2) (F.side v (b 2) 1) = x₅) :
    quadValueOf k θ V ε F col vec v =
      normalisedSixJ k θ V (a := x₀) (b := x₁) (c := x₂) (d := x₃) (e := x₄) (f := x₅)
        (recast V (vec v (b 0))) (recast V (vec v (b 1))) (recast V (vec v (b 2)))
        (recast V (vec v (b 3))) := by
  subst hb h₀ h₁ h₂ h₃ h₄ h₅
  rw [recast_self]
  rfl

/-- The value at a vertex of valence two for legs given up to equality. -/
theorem pairValueOf_eq (vec : ∀ w x, germSpace V ε F col w x) {v : E} {b : Fin 2 → E}
    (hb : F.pairNumbering v = b) {x : Fin 3 → ι × Bool}
    (hx : ∀ i, germLeg ε col v (b 0) (F.side v (b 0) i) = x i) :
    pairValueOf k θ V ε F col vec v =
      multiplicityPairing k θ V (recast V (vec v (b 0)) : multiplicitySpace V (x 0) (x 1) (x 2))
        (recast V (vec v (b 1))) := by
  subst hb
  obtain rfl := funext hx
  rw [recast_self]
  rfl

end FurtherTheory.ShadowFrames

end
