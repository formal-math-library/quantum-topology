/-
The pair of a coloured system is linear in the morphism at each tetrahedron.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapLinear
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.OnePair
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.StrandLinear

/-!
# The pairs of a coloured system are linear

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.sum_smul_isStrandPair`: the pair is linear in each coupon.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

theorem strandData_withCoupon {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    (d : T.DualData D.CrossingObject) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) (t : Fin T.card)
    (f : d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
      d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)) :
    strandData (d.withCoupon t f) w =
      (strandData d w).withCoupon t (strandPoint f (T.positive t) fun x y => w t x y) := by
  refine congrArg (DualData.mk _ _) (funext fun t' => ?_)
  by_cases h : t' = t
  · subst h
    exact (congrArg (fun f => strandPoint f _ _) (DualData.coupon_withCoupon_self ..)).trans
      (DualData.coupon_withCoupon_self (strandData d w) t' _).symm
  · exact (congrArg (fun f => strandPoint f _ _) (DualData.coupon_withCoupon_ne _ _ _ h)).trans
      (DualData.coupon_withCoupon_ne (strandData d w) t _ h).symm

variable {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **The pair of a coloured system is linear** in the morphism at each tetrahedron. -/
theorem sum_smul_isStrandPair [IsAlgClosed k] (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hglue : T.IsGlued) {ι : Type w} [Fintype ι] {c : ι → k} {d : T.DualData D.CrossingObject}
    {t : Fin T.card} {f : ι → (d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
      d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1))} (hf : ∑ i, c i • f i = 0)
    {p : ι → (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : ∀ i, IsStrandPair Z Z' n (d.withCoupon t (f i)) (p i)) : ∑ i, c i • p i = 0 := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨w, hw⟩ := exists_isCentreWeighting T
  choose w' hw' _ h₂ g hg h₁ using hp
  refine Prod.ext ?_ ?_
  · have key := DualData.sum_smul_eq_zero (S := strandSurface D S) (S' := strandSurface D S')
      (V := V) Z (d := strandData d w) (t := t)
      (sum_smul_strandPoint hf (T.positive t) fun x y => w t x y) (a := g) (n := n) fun i =>
        strandData_withCoupon d w t (f i) ▸ isGraphMap_strandData hθ hr Z hglue (hw' i) hw (hg i)
    simp only [Prod.fst_sum, Prod.smul_fst, h₁, smul_comm _ (systemFactor D T), ← Finset.smul_sum,
      key, smul_zero, Prod.fst_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd]
    exact DualData.sum_smul_eq_zero Z' hf h₂

end FurtherTheorems.GeneralisedOrbifolds

end
