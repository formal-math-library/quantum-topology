/-
All pairs of bordisms out of a surface have one first factor.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Columns
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Floors
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Walls

/-!
# The collar of a coloured surface

Every bordism is glued from the cylinder over its in-end and itself.  In the glued triangulation the
cylinder stands in columns over the triangles of the in-end.  The colours can be changed, with the
same pair of linear maps, so that the tetrahedra of the columns are straight.  So the pair of the
straight cylinder is a first factor of all pairs with this in-end.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_firstFactor`: the first factor of all pairs.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')

/-- A bordism is glued from a cylinder and itself. -/
theorem exists_isGluing_cylinder {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    (V : BordismB M N) : ∃ j₁ j₂, BordismB.IsGluing (BordismB.cylinder M) V V j₁ j₂ := by
  obtain ⟨W, j₁, j₂, hj⟩ := BordismB.exists_isGluing (BordismB.cylinder M) V
  have h : BordismB.Hom.mk W = BordismB.Hom.mk V :=
    (BordismB.Hom.comp_eq_of_isComp ⟨_, V, W, j₁, j₂, rfl, rfl, rfl, hj⟩).symm.trans
      (BordismB.Hom.id_comp (BordismB.Hom.mk V))
  obtain ⟨ψ, hψ, hin, hout⟩ := Quotient.exact h
  exact ⟨_, _, hj.of_equiv_target ψ hψ hin hout⟩

include hθ hr hD hθ' hr'

/-- **All pairs of bordisms out of a coloured surface have one first factor**, a pair of the
cylinder. -/
theorem exists_firstFactor {M : BordismB.ClosedOrientedManifold 2}
    (a : ColouredSurface D.CrossingObject M) :
    ∃ e ∈ bordismPairs Z Z' (𝟙 M) a a, ∀ {N : BordismB.ClosedOrientedManifold 2} (f : M ⟶ N)
      (b : ColouredSurface D.CrossingObject N), ∀ p ∈ bordismPairs Z Z' f a b,
        ∃ q ∈ bordismPairs Z Z' f a b, (e.1 ≫ q.1, e.2 ≫ q.2) = p := by
  obtain ⟨K, π, hK⟩ := exists_isColumnar a.triangulation
  obtain ⟨d₀, hd₀, hs₀⟩ := hK.exists_isStraight (S := a.surface) a.colour
  obtain ⟨e, he⟩ := exists_isStrandPair (S := a.marked) (S' := a.marked)
    (V := BordismB.cylinder M) Z Z' (isOriented_orbifoldSystem K) hd₀ 0
  refine ⟨e, ⟨BordismB.cylinder M, K, 0, rfl, hK.isFull, d₀, he⟩, ?_⟩
  rintro N _ b p ⟨V, t', n, rfl, ht', hp⟩
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_cylinder V
  obtain ⟨t, g₁, g₂, h⟩ := exists_isGluedTriangulation hj hK.isFull ht'
  obtain ⟨d, hp⟩ := (strandPairs_orbifoldSystem_eq hθ hr hD hθ' hr' Z Z' (S := a.marked)
    (S' := b.marked) (V := V) t' t n).subset hp
  obtain ⟨d, hp, hwall⟩ := hK.exists_emptyWalls (S := a.marked) (S' := b.marked) hθ hr hD hθ' hr' h
    hp
  obtain ⟨d, hp, hstraight⟩ := exists_forall_isStraight (S := a.marked) (S' := b.marked) (V := V)
    hθ hr hθ' hr' (Finset.univ.image fun x => h.tetEquiv (.inl x))
    (fun c => Sum.elim (fun x => ((orbifoldTet K x).vertex 3 : ℕ)) (fun _ => 0)
      (h.tetEquiv.symm c)) (by
    simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
    intro x
    obtain ⟨b, hb, hne, hy⟩ := hK.exists_over h x
    refine ⟨b, hb, hne, fun hb => ?_⟩
    obtain ⟨y, -, hb⟩ := Finset.mem_image.1 hb
    simpa [← hb] using hy y hb.symm) (Finset.forall_mem_image.2 fun x _ => hwall x) hp
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies] at hstraight
  have hends := obj_eq_of_hasSmoothEnds (S := a.surface) (S' := b.surface) (M₀ := a.colour)
    (M₁ := b.colour) hp.choose_spec.2.1
  -- the pieces
  obtain ⟨d₁, d₂, hd⟩ := exists_isGluedData_restrict h d
  replace hstraight : ∀ x, ∃ Y, IsStraight d (h.tetEquiv (.inl x)) Y ∧ IsStraight d₀ x Y :=
    fun x => by
      have h₁ := @hstraight x
      rw [hK.obj_eq_of_isStraight (S := a.surface) (S' := b.surface) h hp.choose_spec.2.1
        (fun x => @hstraight x) x (r := ⟨_, hK.image_mem _, hK.card_image _⟩) rfl] at h₁
      exact ⟨_, h₁, hs₀ x ⟨_, hK.image_mem _, hK.card_image _⟩ rfl⟩
  replace hd : IsGluedData h d₀ d₂ d := ⟨fun c => by
    obtain ⟨Y, h₁, h₂⟩ := hstraight c.1
    exact (congrFun h₁.1 c.2).trans (congrFun h₂.1 c.2).symm, hd.obj_right, fun x => by
    obtain ⟨Y, h₁, h₂⟩ := hstraight x
    exact h₁.2.trans h₂.2.symm, hd.coupon_right⟩
  have e₂ : HasSmoothEnds (S := a.marked) (S' := b.marked) (V := V) d₂ := by
    refine hasSmoothEnds_halfMarked (S := a.surface) (S' := b.surface) t' (fun c r hr => ?_)
      fun c r hr => ?_
    · obtain ⟨x, -, hx⟩ := exists_free_face K (q := r.1.image K.outVertex)
        (Or.inr ⟨r.1, r.2.1, rfl⟩)
        ((Finset.card_image_of_injective _ K.strictMono_outVertex.injective).trans r.2.2)
      refine (hd.obj_right c).symm.trans (Eq.trans (obj_eq_of_face_eq ?_) ((hd.obj_left x).trans
        ((obj_eq_of_hasSmoothEnds hd₀).2 x r hx)))
      exact Subtype.ext ((face_tetEquiv_inr h _ _).trans ((congrArg (Finset.image g₂) hr).trans
        ((h.image_image_eq r.1).symm.trans ((congrArg (Finset.image g₁) hx).symm.trans
          (face_tetEquiv_inl h _ _).symm))))
    · refine (hd.obj_right c).symm.trans (hends.2 _ r ?_)
      rw [h.outVertex_eq, ← Finset.image_image, ← hr]
      exact face_tetEquiv_inr h _ _
  obtain ⟨β, hβ, -⟩ := a.isLagrangian
  let W₁ : BordismB.ExtendedBordismB a.surface a.surface := ⟨BordismB.cylinder M, 0⟩
  let W₂ : BordismB.ExtendedBordismB a.surface b.surface :=
    ⟨V, n + β.maslovIndexB ((BordismB.cylinder M).pushLagrangian a.lagrangian) a.lagrangian
      (V.pullLagrangian b.lagrangian)⟩
  let W : BordismB.ExtendedBordismB a.surface b.surface := ⟨V, n⟩
  obtain ⟨q, hq⟩ := exists_isStrandPair (S := a.marked) (S' := b.marked) (V := V) Z Z'
    (isOriented_orbifoldSystem t') e₂ W₂.weight
  have hpq := hd.isStrandPair (W₁ := W₁) (W₂ := W₂) (W := W)
    ⟨hj, β, hβ, show n = 0 + (n + _) - _ by ring⟩ he hq
  exact ⟨q, ⟨V, t', _, rfl, ht', d₂, hq⟩, IsStrandPair.eq (S := a.marked) (S' := b.marked) (V := V)
    hθ hr (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _) hpq hp⟩

end FurtherTheorems.GeneralisedOrbifolds

end
