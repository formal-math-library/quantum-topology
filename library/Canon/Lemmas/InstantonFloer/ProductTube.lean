/-
Closed tubular neighbourhoods with a global product structure.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle

/-!
# Tubular neighbourhoods that are products

Let `Φ : V × ℂ → Y` be an open embedding with the subset `K` of `Y` as the image of `V × 0`.  When
the image of the product of `V` with the closed unit disc is closed, it is a closed tubular
neighbourhood of `K`, retracted to `K` along the discs, and a disc bundle over `K`.

## Main definitions and results

* `InstantonFloer.TubularNbhd.ofProduct`: the tubular neighbourhood.
* `InstantonFloer.TubularNbhd.exists_trivialization_ofProduct`: it is a trivial disc bundle.
-/

open Topology Metric Set

noncomputable section

namespace InstantonFloer.TubularNbhd

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] {K : Set Y} {Φ : V × ℂ → Y}

/-- The coordinates of a point in the image of the product. -/
def productCoord (hΦ : IsOpenEmbedding Φ) : range Φ ≃ₜ V × ℂ :=
  hΦ.toIsEmbedding.toHomeomorph.symm

/-- The point with the coordinates of a point is the point. -/
theorem apply_productCoord (hΦ : IsOpenEmbedding Φ) (y : range Φ) : Φ (productCoord hΦ y) = y :=
  congrArg Subtype.val (hΦ.toIsEmbedding.toHomeomorph.apply_symm_apply y)

/-- The coordinates of the image of a point of the product. -/
@[simp] theorem productCoord_apply (hΦ : IsOpenEmbedding Φ) (q : V × ℂ) (h : Φ q ∈ range Φ) :
    productCoord hΦ ⟨Φ q, h⟩ = q :=
  hΦ.injective (apply_productCoord hΦ _)

/-- The retraction of the discs of radius one to their centres. -/
def productRetract (hΦ : IsOpenEmbedding Φ) (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0)
    (y : Φ '' (univ ×ˢ closedBall 0 1)) : K :=
  ⟨Φ ((productCoord hΦ ⟨y, image_subset_range _ _ y.2⟩).1, 0), (h0 _).2 rfl⟩

/-- The retraction to the centres is continuous. -/
theorem continuous_productRetract (hΦ : IsOpenEmbedding Φ) (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0) :
    Continuous (productRetract hΦ h0) :=
  (hΦ.continuous.comp ((continuous_fst.comp ((productCoord hΦ).continuous.comp
    (continuous_subtype_val.subtype_mk _))).prodMk continuous_const)).subtype_mk _

/-- The discs of radius one are a trivial disc bundle. -/
theorem exists_trivialization_productRetract (hΦ : IsOpenEmbedding Φ)
    (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0) (hK : K ⊆ range Φ) :
    ∃ e : Bundle.Trivialization (closedBall (0 : ℂ) 1) (productRetract hΦ h0),
      e.baseSet = univ ∧ ∀ y ∈ e.source, ((y : Y) ∈ K ↔ ((e y).2 : ℂ) = 0) ∧
        ((y : Y) ∈ interior (Φ '' (univ ×ˢ closedBall 0 1)) ↔ ‖((e y).2 : ℂ)‖ < 1) := by
  have hn : ∀ y : Φ '' (univ ×ˢ closedBall 0 1),
      (productCoord hΦ ⟨y, image_subset_range _ _ y.2⟩).2 ∈ closedBall (0 : ℂ) 1 := by
    rintro ⟨_, q, hq, rfl⟩
    rw [productCoord_apply]
    exact hq.2
  have hc0 : Continuous fun y : Φ '' (univ ×ˢ closedBall 0 1) =>
      productCoord hΦ ⟨y, image_subset_range _ _ y.2⟩ :=
    (productCoord hΦ).continuous.comp (continuous_subtype_val.subtype_mk _)
  let h : Φ '' (univ ×ˢ closedBall 0 1) ≃ₜ K × closedBall (0 : ℂ) 1 :=
    { toFun := fun y => (productRetract hΦ h0 y, ⟨_, hn y⟩)
      invFun := fun q => ⟨Φ ((productCoord hΦ ⟨q.1, hK q.1.2⟩).1, q.2), _, ⟨mem_univ _, q.2.2⟩, rfl⟩
      left_inv := by
        rintro ⟨_, q, hq, rfl⟩
        simp [productRetract]
      right_inv := by
        rintro ⟨⟨x, hx⟩, z⟩
        obtain ⟨v, rfl⟩ := hK hx
        have hv : (v.1, 0) = v := Prod.ext rfl ((h0 v).1 hx).symm
        simp [productRetract, hv]
      continuous_toFun :=
        (continuous_productRetract hΦ h0).prodMk ((continuous_snd.comp hc0).subtype_mk _)
      continuous_invFun := by
        refine Continuous.subtype_mk (hΦ.continuous.comp ((continuous_fst.comp
          ((productCoord hΦ).continuous.comp (Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_fst) _))).prodMk
              (continuous_subtype_val.comp continuous_snd))) _ }
  refine ⟨⟨h.toOpenPartialHomeomorph, univ, isOpen_univ, rfl, univ_prod_univ.symm,
    fun _ _ => rfl⟩, rfl, ?_⟩
  rintro ⟨_, q, hq, rfl⟩ -
  have h1 : ((h ⟨Φ q, q, hq, rfl⟩).2 : ℂ) = q.2 := congrArg Prod.snd (productCoord_apply hΦ q _)
  refine ⟨(h0 q).trans (by rw [← h1]; rfl), Iff.trans ?_ (iff_of_eq (congrArg (‖·‖ < 1) h1.symm))⟩
  change q ∈ Φ ⁻¹' interior (Φ '' (univ ×ˢ closedBall 0 1)) ↔ _
  rw [hΦ.isOpenMap.preimage_interior_eq_interior_preimage hΦ.continuous,
    preimage_image_eq _ hΦ.injective, interior_prod_eq, interior_univ,
    interior_closedBall _ one_ne_zero]
  simp

/-- The projection of the whole planes to their centres. -/
def planeProj (hΦ : IsOpenEmbedding Φ) (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0) (y : range Φ) : K :=
  ⟨Φ ((productCoord hΦ y).1, 0), (h0 _).2 rfl⟩

/-- The whole planes are a trivial plane bundle, in which the discs of radius one are those at
distance at most one from the centres. -/
theorem exists_trivialization_planeProj (hΦ : IsOpenEmbedding Φ)
    (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0) (hK : K ⊆ range Φ) :
    ∃ e : Bundle.Trivialization ℂ (planeProj hΦ h0),
      e.baseSet = univ ∧ ∀ y ∈ e.source, ((y : Y) ∈ K ↔ (e y).2 = 0) ∧
        ((y : Y) ∈ Φ '' (univ ×ˢ closedBall 0 1) ↔ ‖(e y).2‖ ≤ 1) := by
  let h : range Φ ≃ₜ K × ℂ :=
    { toFun := fun y => (planeProj hΦ h0 y, (productCoord hΦ y).2)
      invFun := fun q => ⟨Φ ((productCoord hΦ ⟨q.1, hK q.1.2⟩).1, q.2), mem_range_self _⟩
      left_inv := fun y => by
        have h2 : productCoord hΦ ⟨Φ ((productCoord hΦ y).1, 0), mem_range_self _⟩ =
            ((productCoord hΦ y).1, 0) := productCoord_apply hΦ _ _
        apply Subtype.ext
        change Φ ((productCoord hΦ ⟨Φ ((productCoord hΦ y).1, 0), _⟩).1, (productCoord hΦ y).2) = y
        rw [h2]
        exact apply_productCoord hΦ y
      right_inv := by
        rintro ⟨⟨x, hx⟩, z⟩
        obtain ⟨v, rfl⟩ := hK hx
        have hv : (v.1, 0) = v := Prod.ext rfl ((h0 v).1 hx).symm
        simp [planeProj, hv]
      continuous_toFun := ((hΦ.continuous.comp ((continuous_fst.comp
        (productCoord hΦ).continuous).prodMk continuous_const)).subtype_mk _).prodMk
          (continuous_snd.comp (productCoord hΦ).continuous)
      continuous_invFun := (hΦ.continuous.comp ((continuous_fst.comp
        ((productCoord hΦ).continuous.comp ((continuous_subtype_val.comp
          continuous_fst).subtype_mk _))).prodMk continuous_snd)).subtype_mk _ }
  refine ⟨⟨h.toOpenPartialHomeomorph, univ, isOpen_univ, rfl, univ_prod_univ.symm,
    fun _ _ => rfl⟩, rfl, ?_⟩
  rintro ⟨_, q, rfl⟩ -
  have h1 : (h ⟨Φ q, q, rfl⟩).2 = q.2 := congrArg Prod.snd (productCoord_apply hΦ q _)
  refine ⟨(h0 q).trans (by rw [← h1]; rfl), Iff.trans ?_ (iff_of_eq (congrArg (‖·‖ ≤ 1) h1.symm))⟩
  change Φ q ∈ Φ '' _ ↔ _
  rw [hΦ.injective.mem_set_image]
  simp

/-- The closed tubular neighbourhood of the discs of radius one. -/
def ofProduct (hΦ : IsOpenEmbedding Φ) (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0) (hK : K ⊆ range Φ)
    (hc : IsClosed (Φ '' (univ ×ˢ closedBall 0 1))) : TubularNbhd K where
  carrier := Φ '' (univ ×ˢ closedBall 0 1)
  isClosed_carrier := hc
  subset_interior := fun x hx => by
    obtain ⟨v, rfl⟩ := hK hx
    exact mem_interior.2 ⟨Φ '' (univ ×ˢ ball 0 1),
      image_mono (prod_mono_right ball_subset_closedBall),
      hΦ.isOpenMap _ (isOpen_univ.prod isOpen_ball), v, by simp [(h0 v).1 hx], rfl⟩
  retract := productRetract hΦ h0
  continuous_retract := continuous_productRetract hΦ h0
  retract_coe := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := hK hx
    refine Subtype.ext (congrArg Φ ?_)
    rw [productCoord_apply]
    exact Prod.ext rfl ((h0 v).1 hx).symm
  isDiscBundle x := by
    obtain ⟨e, he, h⟩ := exists_trivialization_productRetract hΦ h0 hK
    exact ⟨e, he ▸ mem_univ x, h⟩
  exists_planeBundle := by
    refine ⟨range Φ, planeProj hΦ h0, image_subset_range _ _, hΦ.isOpen_range, fun _ => rfl,
      fun x => ?_⟩
    obtain ⟨e, he, h⟩ := exists_trivialization_planeProj hΦ h0 hK
    exact ⟨e, he ▸ mem_univ x, h⟩

/-- The neighbourhood has a global trivialisation. -/
theorem exists_trivialization_ofProduct (hΦ : IsOpenEmbedding Φ) (h0 : ∀ q, Φ q ∈ K ↔ q.2 = 0)
    (hK : K ⊆ range Φ) (hc : IsClosed (Φ '' (univ ×ˢ closedBall 0 1))) :
    ∃ e : Bundle.Trivialization (closedBall (0 : ℂ) 1) (ofProduct hΦ h0 hK hc).retract,
      e.baseSet = univ ∧ ∀ y ∈ e.source, ((y : Y) ∈ K ↔ ((e y).2 : ℂ) = 0) ∧
        ((y : Y) ∈ interior (ofProduct hΦ h0 hK hc).carrier ↔ ‖((e y).2 : ℂ)‖ < 1) :=
  exists_trivialization_productRetract hΦ h0 hK

end InstantonFloer.TubularNbhd
