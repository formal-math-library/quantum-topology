/-
Pillows with different free faces.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Multiple
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Pillow

/-!
# Two pillows on one tetrahedron

The free face of a pillow can have another colour than the face that it covers.  Then the drawing of
the pillow is the partial trace of the product of its coupons, from the lower colour to the upper
one.  So two pillows with the same partial trace can replace each other.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_picture_pillowPair`: the pictures of two pillows.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open DefectTQFT DefectTQFT.Pillow
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **The pictures of two pillows** with the same partial trace, on one tetrahedron with the colours
`X`.  Their free faces have the colour `Y`. -/
theorem exists_picture_pillowPair (σ : Bool) {X : Fin 4 → C} {g : Arrow C} (hg : HasEnds σ X g)
    {Y : C} {a b c : Bool → C} {n : ∀ i, b i ⊗ (bif !σ then Y else X 1) ⟶ c i ⊗ a i}
    {p : ∀ i, c i ⊗ a i ⟶ b i ⊗ (bif σ then Y else X 1)}
    (hrel : @Pivotal.leftPartialTrace C _ _ (b true) ((b true)ᘁ : C) _ (twistedPairing θ _) _ _
        (n true ≫ p true) =
      @Pivotal.leftPartialTrace C _ _ (b false) ((b false)ᘁ : C) _ (twistedPairing θ _) _ _
        (n false ≫ p false)) :
    ∃ D : ((pillowBall σ).comap fun _ : Bool => true).Picture C,
      (∀ i (t : Fin 3) j, (D.data i).obj (t, j) = pillowColours X Y (a i) (b i) (c i) t j) ∧
      (∀ i (t : Fin 3), Arrow.mk ((D.data i).coupon t) =
        pillowCoupons σ g (Arrow.mk (n i)) (Arrow.mk (p i)) t) ∧ D.HasRatio hθ (1 : k) 1 := by
  have hdata : ∀ i, ∃ d : (onBall (!σ) split).DualData C,
      (∀ (t : Fin 3) j, d.obj (t, j) = pillowColours X Y (a i) (b i) (c i) t j) ∧
      ∀ t : Fin 3, Arrow.mk (d.coupon t) =
        pillowCoupons σ g (Arrow.mk (n i)) (Arrow.mk (p i)) t := fun i => by
    obtain ⟨d, hd, hg'⟩ := exists_dualData (onBall (!σ) split)
      (fun x => pillowColours X Y (a i) (b i) (c i) x.1 x.2)
      (by
        show ∀ x y, splitMate x = some y → _
        rintro ⟨t, j⟩ y h
        fin_cases t <;> fin_cases j <;> simp [splitMate] at h <;> subst h <;> rfl)
      (pillowCoupons σ g (Arrow.mk (n i)) (Arrow.mk (p i)))
      (fun t => by cases σ <;> fin_cases t <;> first | exact hg.1 | rfl)
      fun t => by cases σ <;> fin_cases t <;> first | exact hg.2 | rfl
    exact ⟨d, fun t j => congrFun hd _, hg'⟩
  choose d hd hc using hdata
  let E : Bool → C := fun up => bif up then Y else X 1
  have hE : ∀ i up, (d i).obj (layer up, 3) = E up := fun i up => by
    rw [hd]
    cases up <;> rfl
  have h₀ : ∀ i, (pillowColouring (!σ) (d i)).ribbon (0 : Fin 5) = E !σ := fun i => hE i _
  have h₄ : ∀ i, (pillowColouring (!σ) (d i)).ribbon (4 : Fin 5) = E !!σ := fun i => hE i _
  choose D hD using fun i => Pillow.exists_diagram (h₀ i) (h₄ i)
  refine ⟨{
    data := d
    obj_outer := fun i i' k => by
      refine (hd i _ _).trans (Eq.trans ?_ (hd i' _ _).symm)
      fin_cases k <;> rfl
    bottom := _
    top := _
    isCentred_bottom := isCentred_axisBoundary _
    isCentred_top := isCentred_axisBoundary _
    drawing := D
    drawing_upright := fun i => upright_of_shape (D i) (hD i)
    chart := chartOn !σ
    domain := columnDomain
    isSpaceChart := isSpaceChart_chartOn _
    column_subset := column_subset_columnDomain
    mapsTo_chart := mapsTo_chartOn _
    rest := Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (restFigure (!σ) X E g)
    rest_strands := (notMem_chartOn_of_mem_image _ _ _ _).1
    rest_coupons := (notMem_chartOn_of_mem_image _ _ _ _).2
    figure_eq := fun i => by
      refine (figure_image_eq (!σ) (spaceFigure_split (!σ) (d i) (pillowColouring (!σ) (d i)) (hE i)
        (obj_layer (!σ) (d i)) (coupon_pillowColouring (!σ) (d i)) (D i) (hD i))).trans ?_
      rw [show (fun j => (d i).obj ((0 : Fin 3), j)) = X from funext fun j => hd i 0 j,
        show Arrow.mk ((d i).coupon (0 : Fin 3)) = g from hc i 0] }, hd, hc, ?_⟩
  show (1 : k) • (D true).presentedVal hθ (isCentred_axisBoundary _) (isCentred_axisBoundary _) =
    (1 : k) • (D false).presentedVal hθ (isCentred_axisBoundary _) (isCentred_axisBoundary _)
  have key : ∀ {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ F F' : C} (L : A₁ ⊗ A₀ ⟶ A₂ ⊗ A₃)
      (U : A₂ ⊗ A₃ ⟶ A₁ ⊗ A₄) (L' : B₁ ⊗ B₀ ⟶ B₂ ⊗ B₃) (U' : B₂ ⊗ B₃ ⟶ B₁ ⊗ B₄),
      A₀ = B₀ → A₁ = B₁ → A₂ = B₂ → A₃ = B₃ → A₄ = B₄ → Arrow.mk L = Arrow.mk L' →
      Arrow.mk U = Arrow.mk U' → ∀ (q : F = A₀) (q' : A₄ = F'), ∃ (s : F = B₀) (s' : B₄ = F'),
        eqToHom q ≫ @Pivotal.leftPartialTrace C _ _ A₁ (A₁ᘁ : C) _ (twistedPairing θ A₁) A₀ A₄
          (L ≫ U) ≫ eqToHom q' = eqToHom s ≫ @Pivotal.leftPartialTrace C _ _ B₁ (B₁ᘁ : C) _
            (twistedPairing θ B₁) B₀ B₄ (L' ≫ U') ≫ eqToHom s' := by
    rintro A₀ A₁ A₂ A₃ A₄ _ _ _ _ _ F F' L U L' U' rfl rfl rfl rfl rfl hL hU q q'
    exact ⟨q, q', by rw [(Arrow.mk_inj _ _).1 hL, (Arrow.mk_inj _ _).1 hU]⟩
  have hval : ∀ i, ∃ (s : _ = bif !σ then Y else X 1) (s' : (bif σ then Y else X 1) = _),
      (D i).presentedVal hθ (isCentred_axisBoundary _) (isCentred_axisBoundary _) = eqToHom s ≫
        @Pivotal.leftPartialTrace C _ _ (b i) ((b i)ᘁ : C) _ (twistedPairing θ _) _ _ (n i ≫ p i) ≫
          eqToHom s' := fun i => by
    have hcol : ∀ j, arcColour (!σ) (d i) j =
        ![bif !σ then Y else X 1, b i, c i, a i, bif σ then Y else X 1] j := fun j => by
      cases σ <;> fin_cases j <;> exact hd i _ _
    rw [presentedVal_pillow hθ (h₀ _) (h₄ _) (hD _)]
    refine key _ _ (n i) (p i) (hcol 0) (hcol 1) (hcol 2) (hcol 3) (hcol 4) ?_ ?_ _ _
    · refine (coupon_pillowColouring (!σ) (d i) false).symm.trans ((hc i _).trans ?_)
      cases σ <;> rfl
    · refine (coupon_pillowColouring (!σ) (d i) true).symm.trans ((hc i _).trans ?_)
      cases σ <;> rfl
  obtain ⟨_, _, e₀⟩ := hval false
  obtain ⟨_, _, e₁⟩ := hval true
  rw [e₀, e₁, hrel]

end FurtherTheorems.GeneralisedOrbifolds

end
