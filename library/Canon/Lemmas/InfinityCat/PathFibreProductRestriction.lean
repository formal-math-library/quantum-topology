import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Restriction of maps into fibre products by paths

Restriction along a map `j` over the base is a trivial fibration for maps into a fibre product by
paths when it is one for maps into the two factors and into the target: extend the two points and
then the path between their images, whose ends are then given.

## Main result

* `InfinityCat.LeftLocalization.Restricts.pathFibreProduct`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B : SSet.{u}} {X U V K L : Over B} (f : X ⟶ V) (g : U ⟶ V) {j : K ⟶ L}

/-- The map out of two copies with the given values at the ends. -/
private def endsMap {M T : SSet.{u}} (a b : M ⟶ T) : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ T :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    Eventual.endsDesc (Z := Δ[0]) (CartesianMonoidalCategory.fst M _ ≫ a)
      (CartesianMonoidalCategory.fst M _ ≫ b)

private theorem endIncl_endsMap {M T : SSet.{u}} (a b : M ⟶ T) :
    Eventual.endIncl M 0 ≫ endsMap a b = a ∧ Eventual.endIncl M 1 ≫ endsMap a b = b := by
  have hend : ∀ ε, Eventual.endIncl M ε ≫
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      CartesianMonoidalCategory.lift (𝟙 M)
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        Eventual.endIncl M ε ▷ Δ[0] := fun ε ↦ rfl
  constructor
  · rw [endsMap, ← Category.assoc, hend, Category.assoc, Eventual.endIncl_zero_endsDesc,
      lift_fst_assoc, Category.id_comp]
  · rw [endsMap, ← Category.assoc, hend, Category.assoc, Eventual.endIncl_one_endsDesc,
      lift_fst_assoc, Category.id_comp]

private theorem endIncl_whiskerRight {M N : SSet.{u}} (a : N ⟶ M) (ε : Fin 2) :
    Eventual.endIncl N ε ≫ a ▷ (∂Δ[1] : SSet.{u}) = a ≫ Eventual.endIncl M ε :=
  rfl

open InfinityCat.pathFibreProduct in
/-- **Fibre products by paths.** If restriction along `j` is a trivial fibration on maps into `X`,
`U` and `V`, so is restriction on maps into the fibre product by paths of `X` and `U` over `V`. -/
theorem Restricts.pathFibreProduct (hX : Restricts j X) (hU : Restricts j U)
    (hV : Restricts j V) : Restricts j (InfinityCat.pathFibreProduct f g) := by
  refine restricts_of_boundary fun m ↦ hasLiftingProperty_restr _ _ _
    fun u v hu hv huv ↦ ?_
  let p := (fst f g).left
  let q := (snd f g).left
  let H := homotopy f g
  let sn : (∂Δ[m] : SSet.{u}) ⟶ Δ[m] := ∂Δ[m].ι
  let s₁ : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  obtain ⟨x, hx, hxu, hxv⟩ := exists_extension (hX sn (.infer_property _)) (u ≫ p) (v ≫ p)
    (by rw [Category.assoc, Over.w]; exact hu) (by rw [Category.assoc, Over.w]; exact hv)
    (by rw [← Category.assoc, huv, Category.assoc])
  obtain ⟨y, hy, hyu, hyv⟩ := exists_extension (hU sn (.infer_property _)) (u ≫ q) (v ≫ q)
    (by rw [Category.assoc, Over.w]; exact hu) (by rw [Category.assoc, Over.w]; exact hv)
    (by rw [← Category.assoc, huv, Category.assoc])
  let a := x ≫ f.left
  let b := y ≫ g.left
  have ha : a ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ L.hom := by
    rw [Category.assoc, Over.w f, hx]
  have hb : b ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ L.hom := by
    rw [Category.assoc, Over.w g, hy]
  have hH₀ : ι₀ ≫ H = p ≫ f.left := ι₀_homotopy f g
  have hH₁ : ι₁ ≫ H = q ≫ g.left := ι₁_homotopy f g
  have hH : H ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫
      (InfinityCat.pathFibreProduct f g).hom := homotopy_hom f g
  let e := endsMap a b
  obtain ⟨he₀, he₁⟩ := endIncl_endsMap a b
  let C : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[m] ∂Δ[1]
  let i₁ : Δ[m] ⊗ (∂Δ[1] : SSet.{u}) ⟶ (C : SSet.{u}) := Subcomplex.unionProd.ι₁ _ _
  let i₂ : (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ (C : SSet.{u}) := Subcomplex.unionProd.ι₂ _ _
  have hi₁ : i₁ ≫ C.ι = Δ[m] ◁ s₁ := Subcomplex.unionProd.ι₁_ι _ _
  have hi₂ : i₂ ≫ C.ι = sn ▷ Δ[1] := Subcomplex.unionProd.ι₂_ι _ _
  have hC (Z : SSet.{u}) := (Subcomplex.unionProd.isPushout
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).map
      (tensorLeft Z)
  let c₁ : L.left ⊗ (Δ[m] ⊗ (∂Δ[1] : SSet.{u})) ⟶ V.left := (α_ _ _ _).inv ≫ e
  let c₂ : L.left ⊗ ((∂Δ[m] : SSet.{u}) ⊗ Δ[1]) ⟶ V.left := (α_ _ _ _).inv ≫ (u ▷ Δ[1]) ≫ H
  have hc : (L.left ◁ (sn ▷ (∂Δ[1] : SSet.{u}))) ≫ c₁ =
      (L.left ◁ ((∂Δ[m] : SSet.{u}) ◁ s₁)) ≫ c₂ := by
    simp only [c₁, c₂]
    rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc]
    refine congrArg ((α_ _ _ _).inv ≫ ·) (Eventual.ends_hom_ext' fun ε ↦ ?_)
    fin_cases ε
    · change Eventual.endIncl _ 0 ≫ _ = Eventual.endIncl _ 0 ≫ _
      rw [← Category.assoc, endIncl_whiskerRight, Category.assoc, he₀, ← Category.assoc _ (_ ◁ s₁),
        (Eventual.endIncl_whiskerLeft _).1, ← Category.assoc ι₀, ι₀_comp, Category.assoc, hH₀,
        ← Category.assoc, ← Category.assoc, hxu]
    · change Eventual.endIncl _ 1 ≫ _ = Eventual.endIncl _ 1 ≫ _
      rw [← Category.assoc, endIncl_whiskerRight, Category.assoc, he₁, ← Category.assoc _ (_ ◁ s₁),
        (Eventual.endIncl_whiskerLeft _).2, ← Category.assoc ι₁, ι₁_comp, Category.assoc, hH₁,
        ← Category.assoc, ← Category.assoc, hyu]
  let u' : L.left ⊗ (C : SSet.{u}) ⟶ V.left := (hC L.left).desc c₁ c₂ hc
  have hu₁ : (L.left ◁ i₁) ≫ u' = c₁ := (hC L.left).inl_desc _ _ _
  have hu₂ : (L.left ◁ i₂) ≫ u' = c₂ := (hC L.left).inr_desc _ _ _
  let v' : K.left ⊗ (Δ[m] ⊗ Δ[1]) ⟶ V.left := (α_ _ _ _).inv ≫ (v ▷ Δ[1]) ≫ H
  have he : e ≫ V.hom =
      CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫ L.hom := by
    refine Eventual.ends_hom_ext' fun ε ↦ ?_
    rw [Eventual.endIncl, lift_fst_assoc, Category.id_comp]
    fin_cases ε
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.hom) he₀)).trans ha
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.hom) he₁)).trans hb
  have hu' : u' ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ L.hom := by
    apply (hC L.left).hom_ext
    · change (L.left ◁ i₁) ≫ u' ≫ V.hom = (L.left ◁ i₁) ≫ _ ≫ _
      rw [reassoc_of% hu₁, whiskerLeft_fst_assoc]
      change ((α_ _ _ _).inv ≫ e) ≫ V.hom = _
      rw [Category.assoc, he, associator_inv_fst_fst_assoc]
    · change (L.left ◁ i₂) ≫ u' ≫ V.hom = (L.left ◁ i₂) ≫ _ ≫ _
      rw [reassoc_of% hu₂, whiskerLeft_fst_assoc]
      change ((α_ _ _ _).inv ≫ _ ≫ H) ≫ V.hom = _
      rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc, hu,
        associator_inv_fst_fst_assoc]
  have hv' : v' ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ K.hom := by
    rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc, hv,
      associator_inv_fst_fst_assoc]
  have huv' : (j.left ▷ (C : SSet.{u})) ≫ u' = (K.left ◁ C.ι) ≫ v' := by
    apply (hC K.left).hom_ext
    · change (K.left ◁ i₁) ≫ _ ≫ u' = (K.left ◁ i₁) ≫ _ ≫ v'
      rw [whisker_exchange_assoc, hu₁, ← MonoidalCategory.whiskerLeft_comp_assoc, hi₁]
      simp only [c₁, v']
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_right_assoc]
      refine congrArg ((α_ _ _ _).inv ≫ ·) (Eventual.ends_hom_ext' fun ε ↦ ?_)
      fin_cases ε
      · change Eventual.endIncl _ 0 ≫ _ = Eventual.endIncl _ 0 ≫ _
        rw [← Category.assoc, endIncl_whiskerRight, Category.assoc, he₀,
          ← Category.assoc _ (_ ◁ s₁), (Eventual.endIncl_whiskerLeft _).1, ← Category.assoc ι₀,
          ι₀_comp, Category.assoc, hH₀, ← Category.assoc, ← Category.assoc, hxv]
      · change Eventual.endIncl _ 1 ≫ _ = Eventual.endIncl _ 1 ≫ _
        rw [← Category.assoc, endIncl_whiskerRight, Category.assoc, he₁,
          ← Category.assoc _ (_ ◁ s₁), (Eventual.endIncl_whiskerLeft _).2, ← Category.assoc ι₁,
          ι₁_comp, Category.assoc, hH₁, ← Category.assoc, ← Category.assoc, hyv]
    · change (K.left ◁ i₂) ≫ _ ≫ u' = (K.left ◁ i₂) ≫ _ ≫ v'
      rw [whisker_exchange_assoc, hu₂, ← MonoidalCategory.whiskerLeft_comp_assoc, hi₂]
      simp only [c₂, v']
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, huv]
  obtain ⟨h, hh, hhu, hhv⟩ := exists_extension (hV C.ι (.infer_property _)) u' v' hu' hv' huv'
  let G : (L.left ⊗ Δ[m]) ⊗ Δ[1] ⟶ V.left := (α_ _ _ _).hom ≫ h
  have hG : G ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫
      CartesianMonoidalCategory.fst _ _ ≫ L.hom := by
    rw [Category.assoc, hh, associator_hom_fst_assoc]
  have hGe : (_ ◁ s₁) ≫ G = e := by
    rw [associator_naturality_right_assoc, ← hi₁, MonoidalCategory.whiskerLeft_comp_assoc, hhu,
      hu₁, Iso.hom_inv_id_assoc]
  have hG₀ : ι₀ ≫ G = a := by
    rw [← (Eventual.endIncl_whiskerLeft _).1, Category.assoc, hGe, he₀]
  have hG₁ : ι₁ ≫ G = b := by
    rw [← (Eventual.endIncl_whiskerLeft _).2, Category.assoc, hGe, he₁]
  have hGu : ((L.left ◁ sn) ▷ Δ[1]) ≫ G = (u ▷ Δ[1]) ≫ H := by
    rw [associator_naturality_middle_assoc, ← hi₂, MonoidalCategory.whiskerLeft_comp_assoc, hhu,
      hu₂, Iso.hom_inv_id_assoc]
  have hGv : ((j.left ▷ Δ[m]) ▷ Δ[1]) ≫ G = (v ▷ Δ[1]) ≫ H := by
    rw [associator_naturality_left_assoc, hhv, Iso.hom_inv_id_assoc]
  let z : L.left ⊗ Δ[m] ⟶ (InfinityCat.pathFibreProduct f g).left :=
    pullback.lift (pullback.lift x y (hx.trans hy.symm)) (VerticalPath.curry V.hom G hG) (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst,
          pullback.lift_fst_assoc,
          VerticalPath.ends_fst, VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
        exact hG₀.symm
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd,
          pullback.lift_snd_assoc,
          VerticalPath.ends_snd, VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
        exact hG₁.symm)
  have hzp : z ≫ p = x := (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have hzq : z ≫ q = y := (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hzH : (z ▷ Δ[1]) ≫ H = G :=
    ((comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg (· ▷ Δ[1] ≫ VerticalPath.ev V.hom)
      (pullback.lift_snd _ _ _))).trans (VerticalPath.whiskerRight_curry_ev _ _ _)
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [← Over.w (fst f g), ← Category.assoc, hzp, hx]
  · refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hzp, hxu]
    · rw [Category.assoc, hzq, hyu]
    · rw [comp_whiskerRight_assoc, hzH, hGu]
  · refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hzp, hxv]
    · rw [Category.assoc, hzq, hyv]
    · rw [comp_whiskerRight_assoc, hzH, hGv]

end InfinityCat.LeftLocalization
