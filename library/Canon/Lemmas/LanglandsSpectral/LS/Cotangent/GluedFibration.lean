import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreProductComponents

/-!
# Components of a glued left fibration

A square of left fibrations over one base is a gluing when it is a homotopy pullback on every
fibre.  Components of the legs with one image come from a component, which is unique where the
loops of the third fibration are connected, and the loops at compatible sections form a gluing
again.

## Main results

* `LanglandsSpectral.exists_π₀_mk_of_gluing`, `LanglandsSpectral.π₀_mk_eq_of_gluing`.
* `LanglandsSpectral.exists_gluingBoundary_of_gluing`.
* `LanglandsSpectral.isHomotopyPullback_loops`.
* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_of_gluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open HigherCat (IsHomotopyPullback hoPullback)
open SSet (leftFibrations overFibreMap)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {D X U W : Over B} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W}
  {b : B _⦋0⦌}
  (hsq : IsHomotopyPullback (overFibreMap a b) (overFibreMap c b) (overFibreMap f b)
    (overFibreMap g b))
  (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hW : leftFibrations W.hom)

omit hsq in
/-- The values of the fibre maps of a composite. -/
theorem overFibreMap_app_comp {V V' V'' : Over B} (r : V ⟶ V') (r' : V' ⟶ V'') {r'' : V ⟶ V''}
    (e : r ≫ r' = r'') (z : (pullback V.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    (overFibreMap r' b).app _ ((overFibreMap r b).app _ z) = (overFibreMap r'' b).app _ z := by
  subst e
  exact congrArg (fun m : pullback V.hom _ ⟶ pullback V''.hom _ => m.app (op ⦋0⦌) z)
    (pathFibreProduct.fibreMap_comp r r' b).symm

include hsq hX hU hW in
/-- The map to the fibre product by paths is a weak equivalence on the fibre. -/
theorem isWeakEquivalence_lift_of_gluing (h : a ≫ f = c ≫ g) :
    HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) b) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have hl := hsq.isWeakEquivalence_lift
  rw [← pathFibreProduct.toFibreHoPullback_lift a c h] at hl
  exact HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso _) hl

include hsq hX hU hW in
/-- **Components of the legs with one image come from a component.** -/
theorem exists_π₀_mk_of_gluing {x : (pullback X.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    {y : (pullback U.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    (e : SSet.π₀.mk ((overFibreMap f b).app _ x) = SSet.π₀.mk ((overFibreMap g b).app _ y)) :
    ∃ z, SSet.π₀.mk ((overFibreMap a b).app _ z) = SSet.π₀.mk x ∧
      SSet.π₀.mk ((overFibreMap c b).app _ z) = SSet.π₀.mk y := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  obtain ⟨m⟩ := π₀_mk_eq_iff_nonempty_hom.1 e
  obtain ⟨v, hx, hy, -⟩ := HigherCat.exists_pathClass_eq m
  obtain ⟨s, hs⟩ := hsq.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  have h₁ := congrArg (SSet.mapπ₀ (HigherCat.hoPullback.fst _ _)) hs
  have h₂ := congrArg (SSet.mapπ₀ (HigherCat.hoPullback.snd _ _)) hs
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hx] at h₁
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hy] at h₂
  refine ⟨z, ?_, ?_⟩
  · rw [← h₁]
    exact congrArg (fun m : pullback D.hom _ ⟶ pullback X.hom _ => SSet.π₀.mk (m.app (op ⦋0⦌) z))
      (HigherCat.hoPullback.lift_fst hsq.w).symm
  · rw [← h₂]
    exact congrArg (fun m : pullback D.hom _ ⟶ pullback U.hom _ => SSet.π₀.mk (m.app (op ⦋0⦌) z))
      (HigherCat.hoPullback.lift_snd hsq.w).symm

include hsq hX hU hW in
/-- **Over connected loops the legs determine the component.** -/
theorem π₀_mk_eq_of_gluing {z z' : (pullback D.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    (h₁ : SSet.π₀.mk ((overFibreMap a b).app _ z) = SSet.π₀.mk ((overFibreMap a b).app _ z'))
    (h₂ : SSet.π₀.mk ((overFibreMap c b).app _ z) = SSet.π₀.mk ((overFibreMap c b).app _ z'))
    (h : Subsingleton (SSet.π₀ (hoPullback
      ((SSet.const ((overFibreMap a b).app _ z') : Δ[0] ⟶ _) ≫ overFibreMap f b)
      ((SSet.const ((overFibreMap a b).app _ z') : Δ[0] ⟶ _) ≫ overFibreMap f b)))) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  apply hsq.isWeakEquivalence_lift.bijective_mapπ₀.1
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have e₁ : ∀ w, (HigherCat.hoPullback.fst (overFibreMap f b) (overFibreMap g b)).app (op ⦋0⦌)
      ((HigherCat.hoPullback.lift hsq.w).app _ w) = (overFibreMap a b).app _ w := fun w =>
    congrArg (fun m : pullback D.hom _ ⟶ pullback X.hom _ => m.app (op ⦋0⦌) w)
      (HigherCat.hoPullback.lift_fst hsq.w)
  have e₂ : ∀ w, (HigherCat.hoPullback.snd (overFibreMap f b) (overFibreMap g b)).app (op ⦋0⦌)
      ((HigherCat.hoPullback.lift hsq.w).app _ w) = (overFibreMap c b).app _ w := fun w =>
    congrArg (fun m : pullback D.hom _ ⟶ pullback U.hom _ => m.app (op ⦋0⦌) w)
      (HigherCat.hoPullback.lift_snd hsq.w)
  exact HigherCat.π₀_mk_eq_of_legs _ _ ((congrArg SSet.π₀.mk (e₁ z)).trans
    (h₁.trans (congrArg SSet.π₀.mk (e₁ z')).symm))
    ((congrArg SSet.π₀.mk (e₂ z)).trans (h₂.trans (congrArg SSet.π₀.mk (e₂ z')).symm))
    (by rw [e₁]; exact h)

variable (s : Over.mk (𝟙 B) ⟶ D)

include hX hU hW in
omit hsq in
/-- **A point with legs in the components of the sections is a boundary.** -/
theorem exists_gluingBoundary_of_gluing (h : a ≫ f = c ≫ g)
    (z : (pullback D.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌)
    (e₁ : SSet.π₀.mk ((overFibreMap a b).app _ z) = SSet.π₀.mk (sectionValue (s ≫ a) b))
    (e₂ : SSet.π₀.mk ((overFibreMap c b).app _ z) = SSet.π₀.mk (sectionValue (s ≫ c) b)) :
    ∃ l, SSet.π₀.mk ((overFibreMap (gluingBoundary (Category.assoc s a f)
          ((Category.assoc s c g).trans (congrArg (s ≫ ·) h.symm))) b).app _ l) =
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.lift a c h) b).app _ z) := by
  refine exists_gluingBoundary_eq _ _ hW hX hU _ (Eq.trans ?_ e₁) (Eq.trans ?_ e₂)
  · exact congrArg SSet.π₀.mk (overFibreMap_app_comp _ _
      (Over.OverMorphism.ext (pathFibreProduct.lift_projections a c h).1) z)
  · exact congrArg SSet.π₀.mk (overFibreMap_app_comp _ _
      (Over.OverMorphism.ext (pathFibreProduct.lift_projections a c h).2.1) z)

/-- The loops of the map of sections induced by a map of left fibrations. -/
abbrev loopsMap {V V' : Over B} {t : Over.mk (𝟙 B) ⟶ V} {t' : Over.mk (𝟙 B) ⟶ V'} (r : V ⟶ V')
    (e : t ≫ r = t') : pathFibreProduct t t ⟶ pathFibreProduct t' t' :=
  pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r (e.trans (Category.id_comp t').symm)
    (e.trans (Category.id_comp t').symm)

variable (hD : leftFibrations D.hom) {tX : Over.mk (𝟙 B) ⟶ X} {tU : Over.mk (𝟙 B) ⟶ U}
  {tW : Over.mk (𝟙 B) ⟶ W} (ha : s ≫ a = tX) (hc : s ≫ c = tU) (hf : tX ≫ f = tW)
  (hg : tU ≫ g = tW)

include hsq hX hU hW hD in
/-- **The loops of a gluing form a gluing.** -/
theorem isHomotopyPullback_loops :
    IsHomotopyPullback (overFibreMap (loopsMap a ha) b) (overFibreMap (loopsMap c hc) b)
      (overFibreMap (loopsMap f hf) b) (overFibreMap (loopsMap g hg) b) := by
  have hB := leftFibrations_id B
  have := InfinityCat.kanComplex_fibre_of_leftFibration hB b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  let I := SSet.pullbackFibreMap (𝟙 (Over.mk (𝟙 B)) : Over.mk (𝟙 B) ⟶ Over.mk (𝟙 B)).left
    (Over.w _)
    (SSet.const (X := Δ[0]) b)
  have hI : I = 𝟙 _ := pullbackFibreMap_id_left _ b
  have hpoint : IsHomotopyPullback I I I I := by
    rw [hI]
    exact (HigherCat.isHomotopyPullback_iff rfl).2
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
        (IsPullback.of_horiz_isIso
          (f := 𝟙 (pullback (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b))) ⟨rfl⟩))
  have key := IsHomotopyPullback.hoPullback_map hpoint hpoint hsq
    (f := overFibreMap s b) (g := overFibreMap s b) (f₁ := overFibreMap tX b)
    (g₁ := overFibreMap tX b) (f₂ := overFibreMap tU b) (g₂ := overFibreMap tU b)
    (f₀ := overFibreMap tW b) (g₀ := overFibreMap tW b)
    (pathFibreProduct.fibreMap_comm (ha.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hc.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hf.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hg.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (ha.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hc.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hf.trans (Category.id_comp _).symm) b)
    (pathFibreProduct.fibreMap_comm (hg.trans (Category.id_comp _).symm) b)
  have sq : ∀ {V V' : Over B} {t : Over.mk (𝟙 B) ⟶ V} {t' : Over.mk (𝟙 B) ⟶ V'} (r : V ⟶ V')
      (e : t ≫ r = t'),
      HigherCat.hoPullback.map I I (overFibreMap r b)
          (pathFibreProduct.fibreMap_comm (e.trans (Category.id_comp _).symm) b)
          (pathFibreProduct.fibreMap_comm (e.trans (Category.id_comp _).symm) b) ≫
          inv (pathFibreProduct.toFibreHoPullback t' t' b) =
        inv (pathFibreProduct.toFibreHoPullback t t b) ≫ overFibreMap (loopsMap r e) b := by
    intro V V' t t' r e
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst ..)
      (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..)
      (e.trans (Category.id_comp _).symm) (e.trans (Category.id_comp _).symm) b).symm
  exact key.of_isIso (inv (pathFibreProduct.toFibreHoPullback s s b))
    (inv (pathFibreProduct.toFibreHoPullback tX tX b))
    (inv (pathFibreProduct.toFibreHoPullback tU tU b))
    (inv (pathFibreProduct.toFibreHoPullback tW tW b)) (sq a ha) (sq c hc) (sq f hf) (sq g hg)

include hsq hX hU hW hD in
/-- **A gluing of spaces with contractible loops has contractible loops.** -/
theorem isWeakEquivalence_toUnit_loops_of_gluing
    (y : Δ[0] ⟶ pullback D.hom (SSet.const (X := Δ[0]) b))
    (hyX : HigherCat.IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit
        (hoPullback (y ≫ overFibreMap a b) (y ≫ overFibreMap a b))))
    (hyU : HigherCat.IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit
        (hoPullback (y ≫ overFibreMap c b) (y ≫ overFibreMap c b))))
    (hyW : HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit
      (hoPullback (y ≫ overFibreMap a b ≫ overFibreMap f b)
        (y ≫ overFibreMap a b ≫ overFibreMap f b)))) :
    HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit (hoPullback y y)) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have hpoint : IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _) (𝟙 _) :=
    (HigherCat.isHomotopyPullback_iff rfl).2
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
        (IsPullback.of_horiz_isIso (f := 𝟙 (Δ[0] : SSet.{u})) ⟨rfl⟩))
  have key := IsHomotopyPullback.hoPullback_map hpoint hpoint hsq (f := y) (g := y)
    (f₁ := y ≫ overFibreMap a b) (g₁ := y ≫ overFibreMap a b) (f₂ := y ≫ overFibreMap c b)
    (g₂ := y ≫ overFibreMap c b) (f₀ := y ≫ overFibreMap a b ≫ overFibreMap f b)
    (g₀ := y ≫ overFibreMap a b ≫ overFibreMap f b) (Category.id_comp _).symm
    (Category.id_comp _).symm ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
    ((Category.assoc _ _ _).trans (((congrArg (y ≫ ·) hsq.w).symm).trans
      (Category.id_comp _).symm))
    (Category.id_comp _).symm
    (Category.id_comp _).symm ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
    ((Category.assoc _ _ _).trans (((congrArg (y ≫ ·) hsq.w).symm).trans
      (Category.id_comp _).symm))
  have hu : IsHomotopyPullback (𝟙 (𝟙_ SSet.{u})) (𝟙 _) (𝟙 _) (𝟙 _) := by
    have e := HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.{u}
    exact (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence e e e e
      (SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (SemiCartesianMonoidalCategory.toUnit_unique _ _) rfl rfl).1 hpoint
  exact IsHomotopyPullback.isWeakEquivalence_of_map key hu hyX hyU hyW
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)

end LanglandsSpectral

end
