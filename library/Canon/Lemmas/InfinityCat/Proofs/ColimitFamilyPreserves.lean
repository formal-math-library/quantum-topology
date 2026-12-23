/-
Colimits of families of diagrams commute with colimits in the parameter.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.Proofs.ConeProductColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.IteratedColimit

/-!
# Colimits commute with colimits

Iterated colimits, computed in both orders, show that the colimit of a family of diagrams
preserves each colimit in the parameter that the members of the family preserve.

See more: Lurie, *Higher topos theory*, Lemma 5.5.2.3.

## Main results

* `InfinityCat.isColimitCocone_comp_colimitFamily`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat

open SSet

variable {J K X E : SSet.{u}} [SSet.Quasicategory E]

/-- **Colimits commute with colimits.**  Let `G` be a family of colimit cocones with cone points
`a : X ⟶ E`.  A cocone in `X` that every member of the family of diagrams carries to a colimit
cocone is carried to a colimit cocone by `a`. -/
theorem isColimitCocone_comp_colimitFamily (G : (K ⊗ X) ⊗ Δ[1] ⟶ E) (a : X ⟶ E)
    (hG₁ : ι₁ ≫ G = snd K X ≫ a)
    (hG : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x))
    (h : J ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ k : K _⦋0⦌, IsColimitCocone (h ≫ lift (SSet.const k) (𝟙 X) ≫ ι₀ ≫ G)
      ((ι₀ ≫ G).app _ (k, x))) :
    IsColimitCocone (h ≫ a) (a.app _ x) := by
  let s : X ⊗ (K ⊗ Δ[1]) ⟶ (K ⊗ X) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  let φ : K ⊗ Δ[1] ⟶ (ihom X).obj E := MonoidalClosed.curry (s ≫ G)
  let A : ((ihom X).obj E) _⦋0⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry (fst X Δ[0] ≫ a))
  have hA : ∀ T : SSet.{u}, MonoidalClosed.uncurry (SSet.const A : T ⟶ (ihom X).obj E) =
      fst X T ≫ a := by
    intro T
    have e : (SSet.const A : T ⟶ (ihom X).obj E) =
        (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫
          MonoidalClosed.curry (fst X Δ[0] ≫ a) := by
      rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [e, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst]
  have hφ : ι₁ ≫ φ = SSet.const A := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [hA, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨z, k⟩
    exact congrArg (fun ψ : K ⊗ X ⟶ E => ψ.app d (k, z)) hG₁
  let μ : X ⊗ cone K ⟶ E := MonoidalClosed.uncurry (cone.desc φ A hφ)
  have hbody : X ◁ cone.body K ≫ μ = s ≫ G := by
    rw [← MonoidalClosed.uncurry_natural_left, cone.body_desc, MonoidalClosed.uncurry_curry]
  have hμG : ∀ d (z : X.obj d) (k : K.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      μ.app d (z, (cone.body K).app d (k, t)) = G.app d ((k, z), t) := fun d z k t =>
    congrArg (fun ψ : X ⊗ (K ⊗ Δ[1]) ⟶ E => ψ.app d (z, (k, t))) hbody
  have htip : lift (𝟙 X) (SSet.const (cone.tip K)) ≫ μ = a := by
    rw [← CartesianMonoidalCategory.lift_whiskerLeft (𝟙 X) (𝟙 X) (SSet.const (cone.tip K)) |>.trans
      (congrArg (lift (𝟙 X)) (Category.id_comp _)), Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, SSet.const_comp, cone.desc_tip, hA,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hμtip : ∀ z : X _⦋0⦌, μ.app _ (z, cone.tip K) = a.app _ z := fun z => by
    conv_rhs => rw [← htip]
    exact congrArg (fun t => μ.app (op ⦋0⦌) (z, t))
      (show cone.tip K = (SSet.const (cone.tip K) : X ⟶ cone K).app _ z from
        ((cone K).map_id_apply _ (cone.tip K)).symm.trans
          (congrArg (fun ψ => (cone K).map ψ (cone.tip K))
            (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
  -- the colimit in the second variable
  have hsecond : ∀ j : J _⦋0⦌, IsColimitCylinder
      (cone.body K ≫ lift (SSet.const ((ι₀ ≫ h).app _ j)) (𝟙 _) ≫ μ)
      (μ.app _ ((ι₀ ≫ h).app _ j, cone.tip K)) := fun j => by
    rw [hμtip]
    refine isColimitCocone_iff_isColimitCylinder.1 ?_
    have e : cone.body K ≫ lift (SSet.const ((ι₀ ≫ h).app _ j)) (𝟙 _) ≫ μ =
        lift (𝟙 K) (SSet.const ((ι₀ ≫ h).app _ j)) ▷ Δ[1] ≫ G := by
      ext d ⟨k, t⟩
      exact hμG d _ k t
    rw [e]
    exact hG _
  let σ : cone K ⊗ X ⟶ E := lift (snd _ _) (fst _ _) ≫ μ
  have hpair : IsColimitCylinder (pairCylinder (cone.body K) h ≫ σ)
      (σ.app _ (cone.tip K, x)) := by
    refine isColimitCylinder_pairCylinder σ (cone.ι₁_body K) hx ?_ fun k => ?_
    · have e : cone.body K ≫ lift (𝟙 _) (SSet.const x) ≫ σ =
          lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G := by
        ext d ⟨k, t⟩
        exact hμG d _ k t
      rw [e, show σ.app _ (cone.tip K, x) = a.app _ x from hμtip x]
      exact isColimitCocone_iff_isColimitCylinder.1 (hG x)
    · have hbase : (ι₀ ≫ cone.body K) ▷ X ≫ σ = ι₀ ≫ G := by
        ext d ⟨k, z⟩
        exact hμG d z k ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d k)
      have e : h ≫ lift (SSet.const ((ι₀ ≫ cone.body K).app _ k)) (𝟙 _) ≫ σ =
          h ≫ lift (SSet.const k) (𝟙 X) ≫ ι₀ ≫ G := by
        rw [← hbase, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      rw [e, show σ.app _ ((ι₀ ≫ cone.body K).app _ k, x) = (ι₀ ≫ G).app _ (k, x) from
        congrArg (fun ψ : K ⊗ X ⟶ E => ψ.app (op ⦋0⦌) (k, x)) hbase]
      exact isColimitCocone_iff_isColimitCylinder.1 (hk k)
  let β : K ⊗ J ⟶ J ⊗ K := lift (snd _ _) (fst _ _)
  have : IsIso β := ⟨lift (snd _ _) (fst _ _), by ext d ⟨k, j⟩ <;> rfl, by ext d ⟨j, k⟩ <;> rfl⟩
  have hβ : β ▷ Δ[1] ≫ pairCylinder h (cone.body K) ≫ μ = pairCylinder (cone.body K) h ≫ σ := by
    ext d ⟨⟨k, j⟩, t⟩
    rfl
  have hend : ι₁ ≫ pairCylinder h (cone.body K) ≫ μ = SSet.const (μ.app _ (x, cone.tip K)) := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, hx,
      cone.ι₁_body, comp_const, comp_const]
    ext d z
    exact NatTrans.naturality_apply μ _ ((x, cone.tip K) : (X ⊗ cone K) _⦋0⦌)
  let ξ : (J ⊗ cone K) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ▷ Δ[1] ≫ h) (snd _ _ ▷ Δ[1] ≫ cone.push K) ≫ μ
  have hξ₁ : ι₁ ≫ ξ = SSet.const (μ.app _ (x, cone.tip K)) := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, hx,
      show ι₁ ≫ cone.push K = SSet.const (cone.tip K) from
        (cone.pushHomotopy (𝟙 (cone K))).h₁,
      comp_const, comp_const]
    ext d z
    exact NatTrans.naturality_apply μ _ ((x, cone.tip K) : (X ⊗ cone K) _⦋0⦌)
  have hξ₀ : ι₀ ≫ ξ = lift (fst J (cone K) ≫ ι₀ ≫ h) (snd J (cone K)) ≫ μ := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, ι₀_comp_assoc,
      cone.ι₀_push, Category.comp_id]
  have hbase : (J ◁ cone.base K) ▷ Δ[1] ≫ ξ = pairCylinder h (cone.body K) ≫ μ := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_snd, comp_whiskerRight_assoc, cone.base_push]
  have htop : lift (𝟙 J) (SSet.const (cone.tip K)) ▷ Δ[1] ≫ ξ = h ≫ a := by
    rw [← htip, ← Category.assoc h, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      comp_const, ← Category.assoc]
    refine congrArg (fun ψ => ψ ≫ μ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← comp_whiskerRight_assoc, CartesianMonoidalCategory.lift_fst, id_whiskerRight,
        Category.id_comp]
    · ext d ⟨j, e⟩
      exact (cone.eq_tip_of_mem (fun i ↦ top_sup_eq _)).trans rfl
  rw [isColimitCocone_iff_isColimitCylinder, ← hμtip, ← htop]
  refine (cone.isColimitCylinder_base_iff_tip _ ξ _ hξ₀ hξ₁ fun j => ?_).1 ?_
  · have e : lift (SSet.const j) (𝟙 (cone K)) ≫ lift (fst J (cone K) ≫ ι₀ ≫ h)
        (snd J (cone K)) ≫ μ = lift (SSet.const ((ι₀ ≫ h).app _ j)) (𝟙 _) ≫ μ := by
      rw [CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd,
        SSet.const_comp]
    rw [e, show (lift (SSet.const ((ι₀ ≫ h).app _ j)) (𝟙 (cone K)) ≫ μ).app _ (cone.tip K) =
      μ.app _ ((ι₀ ≫ h).app _ j, cone.tip K) from congrArg (fun y => μ.app _ (y, cone.tip K))
        (SSet.const_app_vertex_o ((ι₀ ≫ h).app _ j) (cone.tip K))]
    exact hsecond j
  rw [hbase]
  refine (IsColimitCylinder.precomp_iff_rightAnodyne hend β (rightAnodyne.of_isIso β)).1 ?_
  rw [hβ]
  exact hpair

end InfinityCat
