/-
The states of a sphere with two walls are the maps of bimodules.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.Walls.SphereStates
import Canon.Lemmas.Supplements.CollarDrawings.Closing
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.SphereTorus
import Canon.Lemmas.FurtherNotions.WallStates.Proofs.SphereSpace
import Canon.Lemmas.TensorCat.Dual.BilinearLifting

/-!
# The states of a sphere with two walls in a Reshetikhin–Turaev theory

In a Reshetikhin–Turaev theory the solid balls with a coupon from the line `X` to the line `Y` are
the states of the sphere with the two lines as punctures.  No coupon other than zero gives zero,
because a cylinder in which both punctures end at a coupon takes the ball to one without a drawing,
and the space of the sphere is no bigger.  The cylinder with the walls projects the coupons onto the
maps of bimodules.

## Main results

* `Supplements.bijective_fillingVector`: **the states of a sphere with two punctures.**
* `FurtherNotions.WallStates.coe_sphereStates`: **the states of a sphere with two walls.**
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DefectTQFT Set Function
open FurtherTheorems.GeneralisedOrbifolds

noncomputable section

universe v u

namespace FurtherNotions.WallStates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a fusion category a morphism from the unit other than zero has a retraction. -/
theorem exists_comp_eq_id {k : Type v} [Field k] [Preadditive C] [Linear k C]
    (hC : TensorCat.IsFusion k C) {X : C} {g : 𝟙_ C ⟶ X} (hg : g ≠ 0) :
    ∃ f : X ⟶ 𝟙_ C, g ≫ f = 𝟙 (𝟙_ C) := by
  have h1 : Simple (𝟙_ C) := TensorCat.IsFusion.simple_unit k C
  obtain ⟨_, ha⟩ := (inferInstance : TensorCat.IsLocallyFinite k C).abelian
  subst ha
  have : Mono g := mono_of_nonzero_from_simple hg
  have := TensorCat.IsSemisimple.isSplitMono_of_mono g
  exact ⟨retraction g, IsSplitMono.id g⟩

variable [RightRigidCategory C]

/-- A morphism is determined by the one from the unit that it gives by duality. -/
theorem eq_of_coevaluation_comp {M N : C} {f g : M ⟶ N}
    (h : η_ M Mᘁ ≫ f ▷ Mᘁ = η_ M Mᘁ ≫ g ▷ Mᘁ) : f = g := by
  have key := (tensorRightHomEquiv (𝟙_ C) M Mᘁ N).injective (a₁ := (λ_ M).hom ≫ f)
    (a₂ := (λ_ M).hom ≫ g) ?_
  · exact (cancel_epi _).1 key
  · have hl : ∀ e : M ⟶ N, (tensorRightHomEquiv (𝟙_ C) M Mᘁ N) ((λ_ M).hom ≫ e) =
        η_ M Mᘁ ≫ e ▷ Mᘁ := fun e => by
      simp [tensorRightHomEquiv, unitors_equal]
    rw [hl, hl, h]

end FurtherNotions.WallStates

namespace Supplements

open FurtherNotions.WallStates

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r)

/-- The vector of the solid ball is not zero. -/
theorem fillingVector_ball_ne_zero
    {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : IsStandardBall W ι) :
    let B := BallModel.ofStandardBall h
    DefectTQFT.fillingVector Z.map Z.unit
      (.plain (S := .empty) rfl B.marks_plainSurface B.ball 0) ≠ 0 := by
  intro B h0
  obtain ⟨j₁, j₂, hj⟩ := Hom.mk_comp_mk_eq_mk_iff.1 h.comp_reverse
  obtain ⟨β, hβ, -⟩ := B.sphere.isLagrangian
  let S : DecoratedSurface C := B.plainSurface
  let O : DecoratedSurface C := DecoratedSurface.empty
  let M : DecoratedCobordism O S := .plain rfl B.marks_plainSurface W 0
  let N : DecoratedCobordism S O := .plain B.marks_plainSurface rfl W.reverse 0
  let X : DecoratedCobordism O O := .plain rfl rfl (BordismB.sphere 2)
    (0 + 0 - β.maslovIndexB (W.pushLagrangian O.lagrangian) S.lagrangian
      (W.reverse.pullLagrangian O.lagrangian))
  have hX : M.IsGluing N X := SkeinStructure.GraphBasis.isGluing_plain (A := O) (B := S) (T := O)
    rfl B.marks_plainSurface rfl (W₁ := ⟨W, 0⟩) (W₂ := ⟨W.reverse, 0⟩)
    (X := ⟨BordismB.sphere 2, X.weight⟩) ⟨hj, β, hβ, rfl⟩
  refine closedValue_sphere_ne_zero Z.isModular Z.sq_eq_premodularDim Z X.weight ?_
  show Z.unit.inv.hom ((Z.unit.hom ≫ Z.map X).hom (1 : k)) = 0
  rw [show Z.map X = Z.map M ≫ Z.map N from Z.isGraphTQFT.1.map_comp M N X hX, ← Category.assoc]
  show Z.unit.inv.hom ((Z.map N).hom (DefectTQFT.fillingVector Z.map Z.unit M)) = 0
  rw [show DefectTQFT.fillingVector Z.map Z.unit M = 0 from h0, map_zero, map_zero]

/-- The maps of bordisms that agree outside a cube satisfy the relations of graphical calculus. -/
theorem sum_smul_map_eq_zero {S T : DecoratedSurface C} (W : BordismB S.surface T.surface) {n : ℕ}
    (c : Fin n → k) (R : Fin n → CobordismGraph W) (h : IsSkeinRelation θ c R) :
    ∑ i, c i • Z.map (⟨W, R i, 0⟩ : DecoratedCobordism S T) = 0 := by
  have : TensorCat.IsFusion k C := Z.isModular.1.1
  exact h.sum_smul_eq_zero (Z.isLocalFunction_map Z.isModular
    (fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2) Z.sq_eq_premodularDim) 0

/-- **The states of a sphere with two punctures** are the fillings by a solid ball with a coupon. -/
theorem bijective_fillingVector
    {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : IsStandardBall W ι) (X Y : C) :
    Bijective fun f : X ⟶ Y => DefectTQFT.fillingVector Z.map Z.unit
      ((BallModel.ofStandardBall h).filling (.coupon (.of (X, true)) (.of (Y, true)) f)
        (.id _)) := by
  let B := BallModel.ofStandardBall h
  have hF : TensorCat.IsFusion k C := Z.isModular.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  let v (f : X ⟶ Y) : Z.obj (B.surface X Y) := DefectTQFT.fillingVector Z.map Z.unit
    (B.filling (.coupon (.of (X, true)) (.of (Y, true)) f) (.id _))
  have hlin {n : ℕ} (c : Fin n → k) (f : Fin n → (X ⟶ Y)) (hc : ∑ i, c i • f i = 0) :
      ∑ i, c i • v (f i) = 0 := by
    have key := sum_smul_map_eq_zero Z (S := .empty) (T := B.surface X Y) B.ball c
      (fun i => (B.filling (.coupon (.of (X, true)) (.of (Y, true)) (f i)) (.id _)).graph)
      (B.isSkeinRelation_filling (θ := θ) c _ (.id _) hc)
    refine Eq.trans ?_ (congrArg (fun g => (Z.unit.hom ≫ g).hom (1 : k)) key)
    simp [v, DefectTQFT.fillingVector]
    rfl
  let L : (X ⟶ Y) →ₗ[k] Z.obj (B.surface X Y) :=
    { toFun := v
      map_add' := fun f g => by
        have := hlin ![1, -1, -1] ![f + g, f, g] (by simp [Fin.sum_univ_three])
        rw [Fin.sum_univ_three] at this
        refine sub_eq_zero.1 (Eq.trans ?_ this)
        show v (f + g) - (v f + v g) = (1 : k) • v (f + g) + (-1 : k) • v f + (-1 : k) • v g
        module
      map_smul' := fun c f => by
        have := hlin ![1, -c] ![c • f, f] (by simp)
        rw [Fin.sum_univ_two] at this
        refine sub_eq_zero.1 (Eq.trans ?_ this)
        show v (c • f) - c • v f = (1 : k) • v (c • f) + -c • v f
        module }
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun f hf => by_contra fun hne => ?_
    obtain ⟨b, hb⟩ := exists_comp_eq_id hF (g := η_ X Xᘁ ≫ f ▷ Xᘁ) fun h0 => hne
      (eq_of_coevaluation_comp (h0.trans (by simp)))
    have key := B.map_closing Z.map Z.unit (θ := θ)
      (fun M N P h => Z.isGraphTQFT.1.map_comp M N P h) (sum_smul_map_eq_zero Z)
      (D := .coupon (.of (X, true)) (.of (Y, true)) f) (N := .id _) (b := b) (a := 1)
      ((congrArg (η_ X Xᘁ ≫ f ▷ Xᘁ ≫ ·) (Category.id_comp b)).trans
        ((Category.assoc _ _ _).symm.trans (hb.trans (one_smul k _).symm)))
    rw [show DefectTQFT.fillingVector Z.map Z.unit (B.filling _ _) = 0 from hf, map_zero,
      one_smul] at key
    exact fillingVector_ball_ne_zero Z h key.symm
  have : Module.Finite k (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom X Y
  have : Module.Finite k (Z.obj (B.surface X Y)) :=
    RT.finite_obj_of_isModular Z.isModular Z.sq_eq_premodularDim Z _
  have : ConnectedSpace (B.surface X Y).surface.carrier := Manifold.connectedSpace_sphere 2
  have hb : Spanning.betti (B.surface X Y) = 0 := by
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (B.surface X Y).surface.carrier ℝ 1) :=
      AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨p, q, hpq, hp, hpX, hq, hqY⟩ := B.exists_marks X Y
  have hle := finrank_obj_twoPoints_le Z.isModular Z.sq_eq_premodularDim Z _ hb hpq hp hq
  rw [hpX, hqY] at hle
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hle)).1 hinj⟩

end Supplements

namespace FurtherNotions.WallStates

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) [PivotalCategoryB C] {A B : C} [MonObj A] [MonObj B]
  {F G : WallLabel A B}

/-- **The states of a sphere with two walls are the maps of bimodules.** -/
theorem coe_sphereStates (X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)) :
    (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X)) = range Bimod.Hom.hom := by
  have hF : TensorCat.IsFusion k C := Z.isModular.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨W, ι, h⟩ := HandleCalculus.exists_standardBall one_le_two
  rw [WallLabel.sphereStates, WallLabel.cylinderImage_eq_range (θ := θ)
    (fun M N P => Z.isGraphTQFT.1.map_comp M N P) (fun S M => Z.isGraphTQFT.1.map_id S M)
    (fun _ _ => Z.map_eq_of_isEqualInCalculus Z.isModular Z.sq_eq_premodularDim)
    (.ofStandardBall h) (Supplements.bijective_fillingVector Z h X.X Y.X)]
  exact WallLabel.span_range_hom k

end FurtherNotions.WallStates

end
