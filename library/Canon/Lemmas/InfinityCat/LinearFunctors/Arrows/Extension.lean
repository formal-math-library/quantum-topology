import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Levels

/-!
# Families on the arrows that lead to the end, given on the coCartesian arrows

A map from the points of the arrows that lead to the end of a cylinder to a family over the nerve of
a category, given at the end of the cylinder, is determined by its values on the arrows of the level
`0`, up to a homotopy that is constant there, and exists for any such values.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_extension_of_level_zero`: existence.
* `InfinityCat.coCartesianArrowsOver.exists_homotopy_of_level_zero`: uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

variable {Z : SSet.{u}}

/-- Maps on two disjoint simplicial subsets glue. -/
theorem exists_desc_of_disjoint {U : SSet.{u}} {A B : Z.Subcomplex} (h : Disjoint A B)
    (a : (A : SSet.{u}) ⟶ U) (b : (B : SSet.{u}) ⟶ U) :
    ∃ c : ((A ⊔ B : Z.Subcomplex) : SSet.{u}) ⟶ U,
      Subcomplex.homOfLE le_sup_left ≫ c = a ∧ Subcomplex.homOfLE le_sup_right ≫ c = b := by
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have hw : Subcomplex.homOfLE sq.le₁₂ ≫ a = Subcomplex.homOfLE sq.le₁₃ ≫ b := by
    ext d ⟨x, hx⟩
    exact (h.le_bot _ hx).elim
  exact ⟨sq.isPushout.desc a b hw, sq.isPushout.inl_desc _ _ _, sq.isPushout.inr_desc _ _ _⟩

/-- The value of a map on a fibre. -/
theorem app_of_mem_fibre {S : SSet.{u}} {q : Z ⟶ S} {s : S _⦋0⦌} {d : SimplexCategoryᵒᵖ}
    {x : Z.obj d} (hx : x ∈ (fibre q s).obj d) :
    q.app d x = (SSet.const s : (fibre q s : SSet.{u}) ⟶ S).app d ⟨x, hx⟩ :=
  congrArg (fun φ => φ.app d (⟨x, hx⟩ : (fibre q s : SSet.{u}).obj d)) (fibre_ι_comp q s)

/-- The parts over the two ends of the interval are disjoint. -/
theorem disjoint_fibre (q : Z ⟶ Δ[1]) : Disjoint (fibre q (stdSimplex.obj₀Equiv.symm 0))
    (fibre q (stdSimplex.obj₀Equiv.symm 1)) :=
  disjoint_iff_inf_le.2 fun d x hx => by
    have h := (app_of_mem_fibre hx.1).symm.trans (app_of_mem_fibre hx.2)
    have h' := congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0) h
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)

/-- The part over the boundary of the interval consists of the parts over the ends. -/
theorem preimage_boundary_le (q : Z ⟶ Δ[1]) : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage q ≤
    fibre q (stdSimplex.obj₀Equiv.symm 0) ⊔ fibre q (stdSimplex.obj₀Equiv.symm 1) := by
  intro d x hx
  let f : d.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  rcases subsetCube.mem_boundary_one_iff.1 hx with h | h
  · exact Or.inl (mem_fibre_of_app_eq f (Straightening.eq_ι₀_snd x h))
  · exact Or.inr (mem_fibre_of_app_eq f (Straightening.eq_ι₁_snd x h))

namespace coCartesianArrowsOver

section

variable {X Y S W : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- A family of points of the end is given there. -/
theorem extendsLast_comp {φ : last p g ⟶ Y} (hφ : φ ≫ p' = pullback.fst _ _ ≫ p)
    (l : Z ⟶ last p g) : ExtendsLast p' φ (l ≫ lastInclusion p g) (l ≫ φ) where
  comp_eq := by
    rw [Category.assoc, hφ, Category.assoc, lastInclusion, pullback.lift_fst_assoc]
  app_eq {d} x l' h :=
    congrArg (φ.app d) (CategoryTheory.injective_of_mono ((lastInclusion p g).app d) h)

/-- Arrows that start at the end stay there. -/
theorem exists_last_of_level_one (z : Z ⟶ toEnd p g) :
    ∃ l, l ≫ lastInclusion p g = Δ[1] ◁ (fibre (z ≫ toEndLevel p g)
      (stdSimplex.obj₀Equiv.symm 1)).ι ≫ Δ[1] ◁ z ≫ toEndPoint p g :=
  exists_last _ (by
    simp only [Category.assoc]
    rw [toEndPoint_level, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, fibre_ι_comp]
    exact lift_const_one_supSquare (fst _ _))

end

variable {D : Type u} [Category.{0} D] {X Y W : SSet.{u}} {p : X ⟶ nerve D}
  {p' : Y ⟶ nerve D} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {φ : last p g ⟶ Y}

/-- **Extension from the level `0`.** -/
theorem exists_extension_of_level_zero [InnerFibration p'] (hp : IsCoCartesianFibration p)
    (hφ : φ ≫ p' = pullback.fst _ _ ≫ p) (z : Z ⟶ toEnd p g)
    (H : Δ[1] ⊗ (fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ⟶ Y)
    (hH : ExtendsLast p' φ (Δ[1] ◁ (fibre _ _).ι ≫ Δ[1] ◁ z ≫ toEndPoint p g) H) :
    ∃ F : Δ[1] ⊗ Z ⟶ Y, ExtendsLast p' φ (Δ[1] ◁ z ≫ toEndPoint p g) F ∧
      Δ[1] ◁ (fibre _ _).ι ≫ F = H := by
  let Z₀ := fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0)
  let Z₁ := fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨l, hl⟩ := exists_last_of_level_one z
  obtain ⟨u, hu₀, hu₁⟩ := exists_desc_of_disjoint (disjoint_fibre (z ≫ toEndLevel p g)) (curry H)
    (curry (l ≫ φ))
  have h₀ : Δ[1] ◁ Subcomplex.homOfLE (le_sup_left : Z₀ ≤ Z₀ ⊔ Z₁) ≫ uncurry u = H := by
    rw [← MonoidalClosed.uncurry_natural_left, hu₀, MonoidalClosed.uncurry_curry]
  have h₁ : Δ[1] ◁ Subcomplex.homOfLE (le_sup_right : Z₁ ≤ Z₀ ⊔ Z₁) ≫ uncurry u = l ≫ φ := by
    rw [← MonoidalClosed.uncurry_natural_left, hu₁, MonoidalClosed.uncurry_curry]
  have hl' : ExtendsLast p' φ (Δ[1] ◁ Z₁.ι ≫ Δ[1] ◁ z ≫ toEndPoint p g) (l ≫ φ) := by
    rw [← hl]
    exact extendsLast_comp hφ l
  obtain ⟨F, hF, hF'⟩ := exists_extension_of_levels hp hφ z (Z₀ ⊔ Z₁) (preimage_boundary_le _)
    (uncurry u) ⟨by
      ext d ⟨s, x, hx⟩
      rcases hx with hx | hx
      · exact congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (Z₀ : SSet.{u}).obj d)))
          ((congrArg (· ≫ p') h₀).trans hH.comp_eq)
      · exact congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (Z₁ : SSet.{u}).obj d)))
          ((congrArg (· ≫ p') h₁).trans hl'.comp_eq), fun {d} ⟨s, x, hx⟩ l' h => by
      rcases hx with hx | hx
      · exact (congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (Z₀ : SSet.{u}).obj d))) h₀).trans
          (hH.app_eq (s, (⟨x, hx⟩ : (Z₀ : SSet.{u}).obj d)) l' h)
      · exact (congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (Z₁ : SSet.{u}).obj d))) h₁).trans
          (hl'.app_eq (s, (⟨x, hx⟩ : (Z₁ : SSet.{u}).obj d)) l' h)⟩
  refine ⟨F, hF, ?_⟩
  rw [← h₀, ← hF']
  rfl

open Straightening in
/-- **Extensions from the level `0` are unique** up to a homotopy that is constant there. -/
theorem exists_homotopy_of_level_zero [InnerFibration p'] (hp : IsCoCartesianFibration p)
    (hφ : φ ≫ p' = pullback.fst _ _ ≫ p) (z : Z ⟶ toEnd p g) {F₀ F₁ : Δ[1] ⊗ Z ⟶ Y}
    (h₀ : ExtendsLast p' φ (Δ[1] ◁ z ≫ toEndPoint p g) F₀)
    (h₁ : ExtendsLast p' φ (Δ[1] ◁ z ≫ toEndPoint p g) F₁)
    (h : Δ[1] ◁ (fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0)).ι ≫ F₀ =
      Δ[1] ◁ (fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0)).ι ≫ F₁) :
    ∃ N : Δ[1] ⊗ (Z ⊗ Δ[1]) ⟶ Y,
      ExtendsLast p' φ (Δ[1] ◁ (fst _ _ ≫ z) ≫ toEndPoint p g) N ∧
        Δ[1] ◁ ι₀ ≫ N = F₀ ∧ Δ[1] ◁ ι₁ ≫ N = F₁ ∧
          Δ[1] ◁ (fibre (z ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0)).ι ▷ Δ[1] ≫ N =
            Δ[1] ◁ (fst _ _ ≫ (fibre _ _).ι) ≫ F₀ := by
  let A := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (z ≫ toEndLevel p g)
  have hA : Δ[1] ◁ A.ι ≫ F₀ = Δ[1] ◁ A.ι ≫ F₁ := by
    obtain ⟨l, hl⟩ := exists_last_of_level_one z
    ext d ⟨s, x, hx⟩
    rcases preimage_boundary_le _ _ hx with hx | hx
    · exact congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (fibre (z ≫ toEndLevel p g)
        (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}).obj d))) h
    · exact congrArg (fun φ => φ.app d (s, (⟨x, hx⟩ : (fibre (z ≫ toEndLevel p g)
        (stdSimplex.obj₀Equiv.symm 1) : SSet.{u}).obj d)))
          ((h₀.comp_eq_of_last hl.symm).trans (h₁.comp_eq_of_last hl.symm).symm)
  let f : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := lift (snd _ _) (fst _ _ ≫ fst _ _ ≫ A.ι) ≫ F₀
  have e₀ : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ f = A.ι ▷ Δ[1] ≫ (β_ _ _).hom ≫ F₀ := rfl
  have e₁ : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ f = A.ι ▷ Δ[1] ≫ (β_ _ _).hom ≫ F₁ :=
    congrArg ((β_ _ _).hom ≫ ·) hA
  let A' := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let H : Δ[1] ⊗ (A' : SSet.{u}) ⟶ Y := (β_ _ _).hom ≫ endsDesc e₀ e₁
  -- the values are those of one of the two extensions
  have hH : ∀ {d} (s : (Δ[1] : SSet.{u}).obj d) (x : (A' : SSet.{u}).obj d),
      H.app d (s, x) = F₀.app d (s, x.1.1) ∨ H.app d (s, x) = F₁.app d (s, x.1.1) := by
    rintro d s ⟨⟨x, t⟩, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hx'
    · rcases subsetCube.mem_boundary_one_iff.1 ht with ht | ht
      · exact Or.inl (endsValue_zero e₀ x ht s)
      · exact Or.inr (endsValue_one e₁ x ht s)
    · exact Or.inl (endsValue_of_mem hx' t s)
  obtain ⟨N, hN, hN'⟩ := exists_extension_of_levels hp hφ (fst Z Δ[1] ≫ z) A'
    (fun d x hx => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)) H ⟨by
      ext d ⟨s, x⟩
      rcases hH s x with h | h
      · exact (congrArg (p'.app d) h).trans (congrArg (fun φ => φ.app d (s, x.1.1)) h₀.comp_eq)
      · exact (congrArg (p'.app d) h).trans (congrArg (fun φ => φ.app d (s, x.1.1)) h₁.comp_eq),
      fun {d} ⟨s, x⟩ l hl => by
      rcases hH s x with h | h
      · exact h.trans (h₀.app_eq (s, x.1.1) l hl)
      · exact h.trans (h₁.app_eq (s, x.1.1) l hl)⟩
  have key : ∀ {d} (s : (Δ[1] : SSet.{u}).obj d) (x : (A' : SSet.{u}).obj d),
      N.app d (s, x.1) = H.app d (s, x) := fun {d} s x => congrArg (fun φ => φ.app d (s, x)) hN'
  refine ⟨N, hN, ?_, ?_, ?_⟩
  · ext d ⟨s, x⟩
    exact (key s ⟨_, range_ι₀_le_unionProd A _ ⟨x, rfl⟩⟩).trans
      (endsValue_zero e₀ x (ι₀_app_snd_apply x _) s)
  · ext d ⟨s, x⟩
    exact (key s ⟨_, range_ι₁_le_unionProd A _ ⟨x, rfl⟩⟩).trans
      (endsValue_one e₁ x (ι₁_app_snd_apply x _) s)
  · ext d ⟨s, x, t⟩
    have hx : x.1 ∈ A.obj d := subsetCube.mem_boundary_one_iff.2 (Or.inl (congrArg
      (fun t => (stdSimplex.objEquiv t).toOrderHom (Fin.last _)) (app_of_mem_fibre x.2)))
    exact (key s ⟨(x.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩).trans
      (endsValue_of_mem hx t s)

end coCartesianArrowsOver

end InfinityCat
