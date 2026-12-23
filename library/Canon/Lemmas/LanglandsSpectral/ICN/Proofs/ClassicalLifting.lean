import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalSquare
import Canon.Lemmas.LanglandsSpectral.LS.LiftingDiscrete
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Lifting deformations along classical dictionaries

Let the points over ordinary algebras of a map of left fibrations be those of a morphism `Φ` of
prestacks in groupoids.  If deformations of the image of a point lift along `Φ` then the map
lifts deformations over `T ⊕ N`.  The affine of a point `a` lifts them when maps out of `a` lift
along surjections with nilpotent kernels.

## Main results

* `LanglandsSpectral.liftsDeformations_zero_of_classical`
* `LanglandsSpectral.liftsDeformations_chartMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {X : DerivedGeometry.Prestack k} {Z : Over (animatedAlgebras k : SSet.{u + 1})}
  {𝒳 𝒱 : ClassicalPrestack k} (Φ : 𝒱.toBasedCategory ⥤ᵇ 𝒳.toBasedCategory)
  (fX : 𝒳.animatedPoints ⟶ X.obj) (fZ : 𝒱.animatedPoints ⟶ Z) (π : Z ⟶ X.obj)

/-- **Lifting along a morphism of prestacks in groupoids lifts deformations.** -/
theorem liftsDeformations_zero_of_classical (hZ : leftFibrations Z.hom)
    (hfX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒳.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) X.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfZ : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Z.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fZ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fZ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (sq : fZ.left ≫ π.left = ClassicalPrestack.pointsMap Φ ≫ fX.left)
    (hlift : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
      (b₀ : 𝒱.obj) (y₁ : 𝒳.obj) (h : y₁ ⟶ Φ.obj b₀),
      𝒳.p.IsHomLift (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)) h →
        ∃ (b₁ : 𝒱.obj) (β : b₁ ⟶ b₀) (g : Φ.obj b₁ ⟶ y₁),
          𝒱.p.IsHomLift (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)) β ∧
          𝒳.p.IsHomLift (𝟙 (CommAlgCat.of k (TrivSqZeroExt T N))) g ∧ g ≫ h = Φ.map β) :
    LiftsDeformations π 0 := by
  refine liftsDeformations_zero_of_discrete hZ X.property π fun T _ _ N _ _ _ _ _ _ x => ?_
  have := animatedAlgebras.quasicategory k
  let φ : CommAlgCat.of k (TrivSqZeroExt T N) ⟶ CommAlgCat.of k T :=
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)
  let R₀ : CommAlgCat.{u} k := CommAlgCat.of k T
  -- the point is, up to an edge of the fibre, the image of a classical one
  obtain ⟨s, hs⟩ := (hfZ R₀).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv x))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  have := kanComplex_fibre_of_leftFibration hZ (discretePoint R₀)
  obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hs
  let x' : Δ[0] ⟶ pullback Z.hom (SSet.const (X := Δ[0]) (discretePoint R₀)) :=
    SSet.yonedaEquiv.symm p ≫ pullback.map 𝒱.pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R₀)) Z.hom (SSet.const (discretePoint R₀))
      fZ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fZ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
  refine (surjective_relFibre_map_iff_of_edge π hZ X.property _
    (SSet.yonedaEquiv.symm d.edge) (x := x') (x' := x) ?_ ?_).1 ?_
  · rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).1]
    exact SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm) |>.trans
        (SSet.yonedaEquiv_symm_comp _ _).symm
  · rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).2]
    exact HigherCat.const_yonedaEquiv x
  -- the classical point
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : 𝒱.obj, nerveEquiv.symm b₀ =
      (pullback.fst 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R₀))).app _ p :=
    ⟨_, nerveEquiv.symm_apply_apply _⟩
  have hR : 𝒳.p.obj (Φ.obj b₀) = R₀ := by
    have h : 𝒱.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm b₀) =
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R₀)).app (op ⦋0⦌) ((pullback.snd
          𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R₀))).app _ p) := by
      rw [hb₀]
      exact congrArg (fun m => m.app (op ⦋0⦌) p) (pullback.condition
        (f := 𝒱.pointsProjection) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm R₀)))
    refine (Φ.w_obj b₀).trans (nerveEquiv.symm.injective ?_)
    refine Eq.trans ?_ (h.trans ?_)
    exacts [ComposableArrows.ext₀ rfl, SSet.const_app_vertex _ _]
  have hx : x' ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm b₀) ≫ fZ.left := by
    refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ fZ.left) ?_))
    rw [SSet.yonedaEquiv_symm_comp, ← hb₀]
    exact (HigherCat.const_yonedaEquiv _).symm.trans (congrArg SSet.const
      (Equiv.apply_symm_apply _ _))
  have hx₁ : (x' ≫ overFibreMap π (discretePoint R₀)) ≫ pullback.fst _ _ =
      SSet.const (nerveEquiv.symm (Φ.obj b₀)) ≫ fX.left := by
    refine (Category.assoc _ _ _).trans ((congrArg (x' ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π.left) hx).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fX.left) ?_)))))))
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  intro t
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
  obtain ⟨y₁, h, hh, he⟩ := exists_imagePoint_eq (r := 𝒳.p) (φ := φ) hR fX.left (Over.w fX)
    (discreteEdge_app_one φ) hx₁ 𝒳.leftFibrations_pointsProjection X.property
    (fun c => by obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c; exact hfX R) z
  obtain ⟨b₁, β, g, hβ, hg, hgh⟩ := hlift T N b₀ y₁ h hh
  refine ⟨SSet.π₀.mk (imagePoint (r := 𝒱.p) (φ := φ) fZ.left (Over.w fZ) (discreteEdge_app_one φ)
    hx β hβ), ?_⟩
  refine ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
    (map_imagePoint (r := 𝒱.p) fZ.left (Over.w fZ) (discreteEdge_app_one φ) hx β hβ π))).trans ?_
  rw [← he]
  have hΦβ : 𝒳.p.IsHomLift φ (Φ.map β) := BasedFunctor.preserves_isHomLift Φ φ β
  refine Eq.trans (congrArg SSet.π₀.mk ?_) ((imagePoint_eq_iff (r := 𝒳.p) hR fX.left (Over.w fX)
    (discreteEdge_app_one φ) hx₁ 𝒳.leftFibrations_pointsProjection X.property
    (fun c => by obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c; exact hfX R)
    hΦβ hh).2 ⟨g, hg, hgh⟩)
  have e : arrowMap β ≫ fZ.left ≫ π.left = arrowMap (Φ.map β) ≫ fX.left := by
    refine (congrArg (arrowMap β ≫ ·) sq).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ fX.left) (arrowMap_nerveMap β Φ.toFunctor)
  simp only [imagePoint, e]
  rfl

/-- **The affine of a point lifts deformations** when maps out of the point lift along surjections
with nilpotent kernels. -/
theorem liftsDeformations_chartMap {P : ClassicalPrestack k}
    {W : DerivedGeometry.Prestack k} (f : P.animatedPoints ⟶ W.obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (a : P.obj)
    (hlift : ∀ (y₁ y₀ : P.obj) (h : y₁ ⟶ y₀), Function.Surjective (P.p.map h).hom →
      IsNilpotent (RingHom.ker (P.p.map h).hom) → ∀ u₀ : a ⟶ y₀, ∃ m : a ⟶ y₁, m ≫ h = u₀) :
    LiftsDeformations (Over.homMk (chartMap W (classicalPoint f a).pt) :
      Over.mk (chartMap W (classicalPoint f a).pt ≫ W.proj) ⟶ W.obj) 0 := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  obtain ⟨θ, hθ, hθw⟩ := exists_underSliceMap f a
  have hσ : leftFibrations (chartMap W (classicalPoint f a).pt) :=
    altSlice.leftFibrations_forget _
  refine liftsDeformations_zero_of_classical (ClassicalPrestack.elementsProj P _) f θ
    (Over.homMk (chartMap W (classicalPoint f a).pt))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ W.property) hf hθw hθ
    fun T _ _ N _ _ _ _ _ _ b₀ y₁ h hh => ?_
  obtain ⟨y₀, u₀⟩ := b₀
  let h' : y₁ ⟶ y₀ := h
  let φ : CommAlgCat.of k (TrivSqZeroExt T N) ⟶ CommAlgCat.of k T :=
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)
  have key : ∀ {R R' : CommAlgCat.{u} k} (e : P.p.obj y₁ = R) (e' : P.p.obj y₀ = R')
      (ψ : R ⟶ R'), P.p.map h' = eqToHom e ≫ ψ ≫ eqToHom e'.symm →
      Function.Surjective ψ.hom → IsNilpotent (RingHom.ker ψ.hom) →
      Function.Surjective (P.p.map h').hom ∧ IsNilpotent (RingHom.ker (P.p.map h').hom) := by
    intro R R' e e' ψ hψ hs hn
    subst e e'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hψ
    exact hψ ▸ ⟨hs, hn⟩
  obtain ⟨hs, hn⟩ := key (@IsHomLift.domain_eq _ _ _ _ P.p _ _ _ _ φ h' hh)
    (@IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ φ h' hh) φ
    (@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ φ h' hh)
    (fun t => ⟨TrivSqZeroExt.inl t, TrivSqZeroExt.fst_inl N t⟩)
    ⟨2, TrivSqZeroExt.kerIdeal_sq T N⟩
  obtain ⟨m, hm⟩ := hlift y₁ y₀ h' hs hn u₀
  refine ⟨⟨y₁, m⟩, CategoryOfElements.homMk _ _ h' hm, 𝟙 y₁, ?_, ?_, Category.id_comp _⟩
  · exact @IsHomLift.of_fac' _ _ _ _ ((pointsUnder a).p) _ _ _ _ φ _
      (@IsHomLift.domain_eq _ _ _ _ P.p _ _ _ _ φ h' hh)
      (@IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ φ h' hh)
      (@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ φ h' hh)
  · exact IsHomLift.id (@IsHomLift.domain_eq _ _ _ _ P.p _ _ _ _ φ h' hh)

end LanglandsSpectral

end
