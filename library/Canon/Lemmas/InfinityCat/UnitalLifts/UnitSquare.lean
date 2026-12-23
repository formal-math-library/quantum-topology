import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# Extensions of paths over `{*}` and of squares with coCartesian sides

The two extension problems that remain, after that of families of sections, in the classification
of algebras with a given unit: a path of objects over `{*}` from a given object, and a square
whose sides are coCartesian, both given on a part of the parameters.

## Main results

* `InfinityCat.HasUnitalLifts.exists_path`: paths over `{*}`.
* `InfinityCat.exists_square_extension`: squares with coCartesian sides.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A homotopy between two ends given on `T ⊗ Δ[1]`, with a homotopy between them on a part `A`,
and coCartesian components, extends over a homotopy of the base from a given start. -/
theorem exists_square_extension {X S T : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    (A : T.Subcomplex) (g : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (a₀ a₁ : T ⊗ Δ[1] ⟶ X)
    (start : T ⊗ Δ[1] ⟶ X) (v : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ S)
    (hg₀ : ι₀ ▷ Δ[1] ≫ g = A.ι ▷ Δ[1] ≫ a₀) (hg₁ : ι₁ ▷ Δ[1] ≫ g = A.ι ▷ Δ[1] ≫ a₁)
    (hgs : ι₀ ≫ g = A.ι ▷ Δ[1] ≫ start)
    (ha₀s : ι₀ ≫ a₀ = ι₀ ≫ start) (ha₁s : ι₀ ≫ a₁ = ι₁ ≫ start)
    (hgv : g ≫ p = A.ι ▷ Δ[1] ▷ Δ[1] ≫ v) (ha₀v : a₀ ≫ p = ι₀ ▷ Δ[1] ≫ v)
    (ha₁v : a₁ ≫ p = ι₁ ▷ Δ[1] ≫ v) (hsv : start ≫ p = ι₀ ≫ v)
    (ha₀ : ∀ t : T _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ a₀)))
    (ha₁ : ∀ t : T _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ a₁))) :
    ∃ H : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, A.ι ▷ Δ[1] ▷ Δ[1] ≫ H = g ∧ ι₀ ▷ Δ[1] ≫ H = a₀ ∧
      ι₁ ▷ Δ[1] ≫ H = a₁ ∧ ι₀ ≫ H = start ∧ H ≫ p = v ∧
      ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) := by
  let U : (T ⊗ Δ[1] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[1]
  -- the parts are glued along the last factor
  let G : (A : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry ((β_ _ _).hom ≫ g)
  let b₀ : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry ((β_ _ _).hom ≫ a₀)
  let b₁ : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry ((β_ _ _).hom ≫ a₁)
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_glueEnds A G b₀ b₁
    (by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      congr 1
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hg₀])
    (by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      congr 1
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hg₁])
  let gU : (U : SSet.{u}) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ uncurry f
  have happ : ∀ {W : SSet.{u}} (b : W ⊗ Δ[1] ⟶ X) (Δ : SimplexCategoryᵒᵖ) (w : W.obj Δ)
      (e : (Δ[1] : SSet.{u}).obj Δ), ((ihom.ev (Δ[1] : SSet.{u})).app X).app Δ
        ((e, (curry ((β_ (Δ[1] : SSet.{u}) W).hom ≫ b)).app Δ w) :
          ((Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj X).obj Δ) =
      b.app Δ ((w, e) : (W ⊗ Δ[1]).obj Δ) := fun {W} b Δ w e =>
    ConcreteCategory.congr_hom (NatTrans.congr_app ((MonoidalClosed.uncurry_eq _).symm.trans
      (MonoidalClosed.uncurry_curry ((β_ (Δ[1] : SSet.{u}) W).hom ≫ b))) Δ)
      ((e, w) : ((Δ[1] : SSet.{u}) ⊗ W).obj Δ)
  have hgU : ∀ Δ (y : (U : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ),
      gU.app Δ ((y, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ) =
        ((ihom.ev (Δ[1] : SSet.{u})).app X).app Δ
          ((e, f.app Δ y) : ((Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj X).obj Δ) :=
    fun Δ y e => ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg ((β_ (U : SSet.{u}) Δ[1]).hom ≫ ·) (MonoidalClosed.uncurry_eq f)) Δ)
      ((y, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ)
  have hU₀ : ∀ Δ (y : (U : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ),
      y.1.2 = endSimplex Δ 0 → gU.app Δ ((y, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ) =
        a₀.app Δ ((y.1.1, e) : (T ⊗ Δ[1]).obj Δ) := fun Δ y e hy => by
    rw [hgU, hf₀ Δ y hy]
    exact happ a₀ Δ y.1.1 e
  have hU₁ : ∀ Δ (y : (U : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ),
      y.1.2 = endSimplex Δ 1 → gU.app Δ ((y, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ) =
        a₁.app Δ ((y.1.1, e) : (T ⊗ Δ[1]).obj Δ) := fun Δ y e hy => by
    rw [hgU, hf₁ Δ y hy]
    exact happ a₁ Δ y.1.1 e
  have hUA : ∀ Δ (y : (U : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ) (hy : y.1.1 ∈ A.obj Δ),
      gU.app Δ ((y, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ) =
        g.app Δ (((⟨y.1.1, hy⟩, y.1.2), e) : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj Δ) :=
    fun Δ y e hy => by
      rw [hgU, hf Δ y hy]
      exact happ g Δ ((⟨y.1.1, hy⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ) e
  have hcases : ∀ Δ (y : (U : SSet.{u}).obj Δ),
      y.1.2 = endSimplex Δ 0 ∨ y.1.2 = endSimplex Δ 1 ∨ y.1.1 ∈ A.obj Δ := fun Δ y =>
    ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).elim
      (fun h => by
        obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases i
        exacts [Or.inl hi, Or.inr (Or.inl hi)])
      fun h => Or.inr (Or.inr h)
  have hV : ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z => by
    refine (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inl ?_)
    rw [boundary_obj_eq_univ 0 1]
    trivial
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄⟩ := exists_coCartesian_homotopy_extension (p := p) U gU start v
    (by
      ext Δ y
      change gU.app Δ ((y, endSimplex Δ 0) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ) = start.app Δ y.1
      rcases hcases Δ y with h | h | h
      · rw [hU₀ Δ y _ h]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀s Δ) y.1.1).trans
          (congrArg (start.app Δ) ?_)
        exact Prod.ext rfl h.symm
      · rw [hU₁ Δ y _ h]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁s Δ) y.1.1).trans
          (congrArg (start.app Δ) ?_)
        exact Prod.ext rfl h.symm
      · rw [hUA Δ y _ h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hgs Δ)
          ((⟨y.1.1, h⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ))
    (by
      ext Δ ⟨y, e⟩
      change p.app Δ (gU.app Δ (y, e)) = v.app Δ (y.1, e)
      rcases hcases Δ y with h | h | h
      · rw [hU₀ Δ y e h]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀v Δ)
          ((y.1.1, e) : (T ⊗ Δ[1]).obj Δ)).trans
            (congrArg (fun w : (T ⊗ Δ[1]).obj Δ => v.app Δ ((w, e) : ((T ⊗ Δ[1]) ⊗ Δ[1]).obj Δ))
              (show ((y.1.1, endSimplex Δ 0) : (T ⊗ Δ[1]).obj Δ) = y.1 from Prod.ext rfl h.symm))
      · rw [hU₁ Δ y e h]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁v Δ)
          ((y.1.1, e) : (T ⊗ Δ[1]).obj Δ)).trans
            (congrArg (fun w : (T ⊗ Δ[1]).obj Δ => v.app Δ ((w, e) : ((T ⊗ Δ[1]) ⊗ Δ[1]).obj Δ))
              (show ((y.1.1, endSimplex Δ 1) : (T ⊗ Δ[1]).obj Δ) = y.1 from Prod.ext rfl h.symm))
      · rw [hUA Δ y e h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hgv Δ)
          (((⟨y.1.1, h⟩, y.1.2), e) : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj Δ))
    hsv
    (fun k => by
      obtain ⟨⟨t, c⟩, hk⟩ := k
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
      fin_cases i
      · refine (congrArg (IsCoCartesianEdge p) ?_).mp (ha₀ t)
        exact (hU₀ _ ((U : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ⟨_, hk⟩)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) rfl).symm
      · refine (congrArg (IsCoCartesianEdge p) ?_).mp (ha₁ t)
        exact (hU₁ _ ((U : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ⟨_, hk⟩)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) rfl).symm)
    fun z hz => absurd (hV z) hz
  refine ⟨H, ?_, ?_, ?_, hH₂, hH₃, hH₄⟩
  · ext Δ ⟨⟨a, c⟩, e⟩
    have hy : ((a.1, c) : (T ⊗ Δ[1]).obj Δ) ∈ U.obj Δ :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ Δ)
      ((⟨_, hy⟩, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans (hUA Δ ⟨_, hy⟩ e a.2)
  · have hle : Subcomplex.range (ι₀ : T ⟶ T ⊗ Δ[1]) ≤ U := by
      rintro Δ _ ⟨t, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : Δ[1].Subcomplex).map _ (by
        rw [boundary_obj_eq_univ 0 1]
        trivial)))
    have e : (Subcomplex.lift _ hle) ▷ Δ[1] ≫ gU = a₀ := by
      ext Δ ⟨t, e⟩
      exact hU₀ Δ ((Subcomplex.lift _ hle).app Δ t) e rfl
    refine Eq.trans ?_ e
    rw [← hH₁, ← MonoidalCategory.comp_whiskerRight_assoc, Subcomplex.lift_ι]
  · have hle : Subcomplex.range (ι₁ : T ⟶ T ⊗ Δ[1]) ≤ U := by
      rintro Δ _ ⟨t, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : Δ[1].Subcomplex).map _ (by
        rw [boundary_obj_eq_univ 0 1]
        trivial)))
    have e : (Subcomplex.lift _ hle) ▷ Δ[1] ≫ gU = a₁ := by
      ext Δ ⟨t, e⟩
      exact hU₁ Δ ((Subcomplex.lift _ hle).app Δ t) e rfl
    refine Eq.trans ?_ e
    rw [← hH₁, ← MonoidalCategory.comp_whiskerRight_assoc, Subcomplex.lift_ι]

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- A path of objects over `{*}` from a given object, given on a part of the parameters, extends
to all parameters. -/
theorem exists_path (h : HasUnitalLifts q P) {T : SSet.{u}} (A : T.Subcomplex)
    (c : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌)
    (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q (NFin.pt 0) : SSet.{u}))
    (hg : ι₀ ≫ g = SSet.const c) :
    ∃ G : T ⊗ Δ[1] ⟶ (fibre q (NFin.pt 0) : SSet.{u}),
      A.ι ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = SSet.const c := by
  let f₁ := A.ι ▷ (Δ[1] : SSet.{u})
  let f₂ : T ⟶ T ⊗ Δ[1] := ι₀
  have : Mono f₁ := ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono A.ι).1 (by simpa [f₁] using congrArg (· ≫ fst T Δ[1]) e))
    (by simpa [f₁] using congrArg (· ≫ snd T Δ[1]) e)⟩
  have : Mono f₂ := mono_of_mono_fac (ι₀_fst (X := T))
  obtain ⟨w, hw₁, hw₂⟩ := exists_map_on_union f₁ f₂ g (SSet.const c) fun Δ a b e => by
    have e₂ : a.2 = endSimplex Δ 0 := congrArg Prod.snd e
    have ha : a = (ι₀ : (A : SSet.{u}) ⟶ _).app Δ a.1 := Prod.ext rfl e₂
    rw [ha]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ) a.1
  obtain ⟨G, hG⟩ := h.zero_extension (Subcomplex.range f₁ ⊔ Subcomplex.range f₂).ι inferInstance w
  refine ⟨G, ?_, ?_⟩
  · ext Δ a
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG Δ) ⟨_, Or.inl ⟨a, rfl⟩⟩).trans
      (hw₁ Δ a _)
  · ext Δ b
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG Δ) ⟨_, Or.inr ⟨b, rfl⟩⟩).trans
      (hw₂ Δ b _)

end HasUnitalLifts

end InfinityCat
