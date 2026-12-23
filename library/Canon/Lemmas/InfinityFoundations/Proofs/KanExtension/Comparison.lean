import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.FullyFaithful
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityFoundations.Proofs.KanExtension.CollageFamily
import Canon.Lemmas.Links2.Proofs.KanExtension.FullPart

/-!
# Transformations out of a pointwise left Kan extension

Let `Ψ` be a pointwise left Kan extension of `Φ : C ⟶ E` along `f : C ⟶ D`.  To every family of maps
`Ψ' : D ⟶ E` with transformations from `Φ` to the restrictions of `Ψ'` there is a family of
transformations from `Ψ` that carries the unit to the given ones, and it is invertible where `Ψ'` is
another pointwise left Kan extension of `Φ`.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main result

* `InfinityFoundations.IsPointwiseLeftKanExtension.exists_transformation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat InfinityCat.KanExtensions
open SSet.mapCollage (IsSource inclSource inclBase toBase)

universe u

noncomputable section

namespace InfinityFoundations

variable {C D E Y : SSet.{u}} {f : C ⟶ D} [Quasicategory D] [Quasicategory E]

/-- A transformation homotopic to that of a pointwise left Kan extension is one too. -/
theorem IsPointwiseLeftKanExtension.of_cls_eq {Φ : C ⟶ E} {Ψ : D ⟶ E} {η η' : C ⊗ Δ[1] ⟶ E}
    (hη : IsPointwiseLeftKanExtension f Φ Ψ η) (h₀ : ι₀ ≫ η' = Φ) (h₁ : ι₁ ≫ η' = f ≫ Ψ)
    (e : MapEdge.cls η hη.1 hη.2.1 = MapEdge.cls η' h₀ h₁) :
    IsPointwiseLeftKanExtension f Φ Ψ η' := by
  refine isPointwiseLeftKanExtension_of_isInvertibleTransformation hη (fst D Δ[1] ≫ Ψ)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (fun k => isInvertibleEdge_of_edge_eq
      (f := Edge.id (Ψ.app _ k)) (component_fst_comp Ψ k).symm (isInvertibleEdge_id _)) h₀ h₁ ?_
  rw [← e]
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  exact (MapEdge.cls_congr (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _)).trans
    (MapEdge.cls_fst (f ≫ Ψ) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))

/-- A family of maps out of the collage is left extended where the transformations that it gives are
pointwise left Kan extensions. -/
theorem isExtendedAt_of_isPointwiseLeftKanExtension {K : mapCollage f ⊗ Y ⟶ E} {Φ : C ⟶ E}
    {Ψ : D ⊗ Y ⟶ E} {h : (C ⊗ Y) ⊗ Δ[1] ⟶ E} {k₀ k₁}
    (h₀ : ι₀ ≫ h = fst C Y ≫ Φ) (h₁ : ι₁ ≫ h = f ▷ Y ≫ Ψ) (k : inclBase f ▷ Y ≫ K = Ψ)
    (e : MapEdge.cls (unitFamily f Y ≫ K) k₀ k₁ = MapEdge.cls h h₀ h₁) {y : Y _⦋0⦌}
    (hy : IsPointwiseLeftKanExtension f Φ (fibreIncl y ≫ Ψ) (fibreIncl y ▷ Δ[1] ≫ h)) (d : D _⦋0⦌) :
    IsExtendedAt (IsSource f) (fibreIncl y ≫ K) ((inclBase f).app _ d) := by
  refine (Published2.Links.KanExtension.forall_isExtendedAt_inclBase_iff f _).2 ?_ d
  have hb : inclBase f ≫ fibreIncl y ≫ K = fibreIncl y ≫ Ψ := by
    rw [← k, ← Category.assoc, ← Category.assoc]
    rfl
  have hu : inclSource f ▷ Δ[1] ≫ toBase f ≫ fibreIncl y ≫ K =
      fibreIncl y ▷ Δ[1] ≫ unitFamily f Y ≫ K := rfl
  have u₀ : ι₀ ≫ fibreIncl y ▷ Δ[1] ≫ unitFamily f Y ≫ K = Φ := by
    rw [ι₀_comp_assoc, k₀]
    rfl
  have hs : inclSource f ≫ fibreIncl y ≫ K = Φ := by
    rw [← u₀, ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_unitFamily]
    rfl
  rw [hb, hs, hu]
  exact hy.of_cls_eq u₀ (by rw [ι₁_comp_assoc, k₁]; rfl)
    (ComplementaryLemmas.cls_eq_transport (ComplementaryLemmas.cls_restrict_eq (fibreIncl y) e) rfl rfl).symm

variable [Quasicategory C] [Quasicategory Y]

/-- **Transformations out of a pointwise left Kan extension.** Transformations from `Φ` to the
restrictions of a family of maps on `D` come, up to homotopy, from transformations from the left Kan
extension of `Φ`; these are invertible at the left Kan extensions of `Φ`. -/
theorem IsPointwiseLeftKanExtension.exists_transformation {Φ : C ⟶ E} {Ψ : D ⟶ E}
    {η : C ⊗ Δ[1] ⟶ E} (hη : IsPointwiseLeftKanExtension f Φ Ψ η) {Ψ' : D ⊗ Y ⟶ E}
    {h : (C ⊗ Y) ⊗ Δ[1] ⟶ E} (h₀ : ι₀ ≫ h = fst C Y ≫ Φ) (h₁ : ι₁ ≫ h = f ▷ Y ≫ Ψ') :
    ∃ (w : (D ⊗ Y) ⊗ Δ[1] ⟶ E) (w₀ : ι₀ ≫ w = fst D Y ≫ Ψ) (w₁ : ι₁ ≫ w = Ψ'),
      MapEdge.cls (f := fst C Y ≫ Φ) (g := f ▷ Y ≫ fst D Y ≫ Ψ) (fst C Y ▷ Δ[1] ≫ η)
            (by rw [ι₀_comp_assoc, hη.1])
            (by rw [ι₁_comp_assoc, hη.2.1, CartesianMonoidalCategory.whiskerRight_fst_assoc]) ≫
          MapEdge.cls (f := f ▷ Y ≫ fst D Y ≫ Ψ) (g := f ▷ Y ≫ Ψ') (f ▷ Y ▷ Δ[1] ≫ w)
            (by rw [ι₀_comp_assoc, w₀]) (by rw [ι₁_comp_assoc, w₁]) =
        MapEdge.cls h h₀ h₁ ∧
      ∀ y : Y _⦋0⦌, IsPointwiseLeftKanExtension f Φ (fibreIncl y ≫ Ψ') (fibreIncl y ▷ Δ[1] ≫ h) →
        IsInvertibleTransformation (fibreIncl y ▷ Δ[1] ≫ w) := by
  have e₀ : ι₀ ≫ fst C Y ▷ Δ[1] ≫ η = fst C Y ≫ Φ := by rw [ι₀_comp_assoc, hη.1]
  have e₁ : ι₁ ≫ fst C Y ▷ Δ[1] ≫ η = f ▷ Y ≫ fst D Y ≫ Ψ := by
    rw [ι₁_comp_assoc, hη.2.1, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  obtain ⟨H, H₀, H₁, hH⟩ := exists_collageFamily e₀ e₁
  obtain ⟨K, K₀, K₁, hK⟩ := exists_collageFamily h₀ h₁
  have hs : ∀ y : Y _⦋0⦌, inclSource f ≫ fibreIncl y ≫ K = Φ := fun y =>
    (congrArg (fibreIncl y ≫ ·) K₀ :)
  obtain ⟨G, a, b, hG, a₀, a₁, b₀, b₁, ha, hb⟩ := exists_isLeftExtended_span (f := f) (G := K)
    (H := H) (K₀.trans H₀.symm) fun y => by
      rw [hs]
      exact (Published2.Links.KanExtension.hasColimitsAlong_iff f Φ).2 ⟨Ψ, η, hη⟩
  have hHe : IsLeftExtended f H := fun d y =>
    isExtendedAt_of_isPointwiseLeftKanExtension e₀ e₁ H₁ hH hη d
  have ib := isInvertibleTransformation_of_isLeftExtended b hb (b₀ ▸ hG) (b₁ ▸ hHe)
  let j : D ⊗ Y ⟶ mapCollage f ⊗ Y := inclBase f ▷ Y
  have jb₀ : ι₀ ≫ j ▷ Δ[1] ≫ b = j ≫ G := by rw [ι₀_comp_assoc, b₀]
  have jb₁ : ι₁ ≫ j ▷ Δ[1] ≫ b = fst D Y ≫ Ψ := by rw [ι₁_comp_assoc, b₁, H₁]
  have ja₀ : ι₀ ≫ j ▷ Δ[1] ≫ a = j ≫ G := by rw [ι₀_comp_assoc, a₀]
  have ja₁ : ι₁ ≫ j ▷ Δ[1] ≫ a = Ψ' := by rw [ι₁_comp_assoc, a₁, K₁]
  have := MapEdge.isIso_cls (j ▷ Δ[1] ≫ b) jb₀ jb₁ (ib.restrict j)
  obtain ⟨w, w₀, w₁, hw⟩ := MapEdge.exists_cls_eq
    (inv (MapEdge.cls (j ▷ Δ[1] ≫ b) jb₀ jb₁) ≫ MapEdge.cls (j ▷ Δ[1] ≫ a) ja₀ ja₁)
  have hbw : MapEdge.cls (j ▷ Δ[1] ≫ b) jb₀ jb₁ ≫ MapEdge.cls w w₀ w₁ =
      MapEdge.cls (j ▷ Δ[1] ≫ a) ja₀ ja₁ := by rw [hw, IsIso.hom_inv_id_assoc]
  refine ⟨w, w₀, w₁, ?_, fun y hy => ?_⟩
  · have hr := MapEdge.cls_comp_precomp (f ▷ Y) hbw
    have hG₀ : inclSource f ▷ Y ≫ G = fst C Y ≫ Φ := by
      rw [← a₀, ← ι₀_comp_assoc, ha, ι₀_fst_assoc, K₀]
    have g₀ : ι₀ ≫ unitFamily f Y ≫ G = fst C Y ≫ Φ := by
      rw [← Category.assoc, ι₀_unitFamily, hG₀]
    have g₁ : ι₁ ≫ unitFamily f Y ≫ G = f ▷ Y ≫ j ≫ G := by
      rw [← Category.assoc, ι₁_unitFamily, Category.assoc]
    refine (congrArg (· ≫ _) (hH.symm.trans (cls_unitFamily_comp b₀ b₁
      (hb.trans (congrArg (fst _ _ ≫ ·) K₀)) rfl (g₀ := g₀) (g₁ := g₁)).symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans ((cls_unitFamily_comp a₀ a₁
        (ha.trans (congrArg (fst _ _ ≫ ·) K₀)) rfl).trans hK)))
  · have ia : IsInvertibleTransformation (fibreIncl y ▷ Δ[1] ≫ j ▷ Δ[1] ≫ a) := by
      let c : (Δ[0] : SSet.{u}) ⟶ Y := const y
      have hc : ∀ x : (Δ[0] : SSet.{u}) _⦋0⦌, c.app _ x = y := SSet.const_app_vertex y
      have := HomInitial.quasicategory_point.{u}
      have i₀ := isInvertibleTransformation_of_isLeftExtended (f := f)
        ((mapCollage f ◁ c) ▷ Δ[1] ≫ a) (F := C ◁ c ≫ fst C Y ≫ Φ) (by
          rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc, ha, K₀,
            CartesianMonoidalCategory.whiskerRight_fst_assoc]) (by
          rw [ι₀_comp_assoc, a₀]
          exact hG.comp c) fun d x => by
          rw [ι₁_comp_assoc, a₁, ← Category.assoc, fibreIncl_whiskerLeft, hc]
          exact isExtendedAt_of_isPointwiseLeftKanExtension h₀ h₁ K₁ hK hy d
      exact (i₀.restrict (fibreIncl (stdSimplex.obj₀Equiv.symm 0))).restrict (inclBase f)
    have hv {h : (D ⊗ Y) ⊗ Δ[1] ⟶ E} (d : D _⦋0⦌) :
        lift (const d) (𝟙 Δ[1]) ≫ fibreIncl y ▷ Δ[1] ≫ h =
          lift (const ((fibreIncl y).app _ d)) (𝟙 Δ[1]) ≫ h := by
      rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, const_comp]
    refine fun d => isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (congrArg SSet.yonedaEquiv (hv d).symm)
      ((MapEdge.isInvertibleTransformation_iff_at w w₀ w₁ _).2 ?_)
    have := (MapEdge.isInvertibleTransformation_iff _ jb₀ jb₁).1 (ib.restrict j)
      ((fibreIncl y).app _ d)
    have := (MapEdge.isInvertibleTransformation_iff_at _ ja₀ ja₁ ((fibreIncl y).app _ d)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv (hv d)) (ia d))
    exact IsIso.of_isIso_fac_left (homMk_component_of_cls_comp hbw _)

end InfinityFoundations
