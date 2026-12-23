import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres

/-!
# Components of deformations as squares of paths

A deformation of a point `σ` over a simplicial module `M` is a path of points over the
augmentation `K ⊕ M ⟶ K` that ends at `σ`. Two deformations are in one component exactly when
their paths bound a square over the augmentation.

## Main results

* `LanglandsSpectral.exists_deformationPath_eq`;
* `LanglandsSpectral.π₀_mk_eq_iff_exists_square`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

section Squares

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {M : SimplicialObject (ModuleCat.{u} K)}

/-- The path of points of a deformation. -/
def deformationPath (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ Y.points :=
  lift (𝟙 _) (SSet.const z) ≫ deformationEdges M Y σ

/-- The path lies over the augmentation. -/
theorem deformationPath_proj (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    deformationPath z ≫ Y.proj = augmentationPath M := by
  rw [deformationPath, Category.assoc, deformationEdges_proj, lift_fst_assoc, Category.id_comp]

/-- The path ends at the point. -/
theorem deformationPath_end (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫ deformationPath z =
      SSet.const σ := by
  rw [deformationPath, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have h := congrArg (SSet.const (X := Δ[0]) z ≫ ·) (lift_deformationEdges (Y := Y) (σ := σ) M)
  simpa only [comp_lift_assoc, Category.comp_id, SSet.comp_const] using h

/-- The path of a deformation, as an edge to the point. -/
def deformationEdge (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z))) σ :=
  Edge.mk (SSet.yonedaEquiv (deformationPath z)) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv (deformationPath_end z)).trans
      (SSet.yonedaEquiv_const σ))
    exact congrArg (fun m => SSet.yonedaEquiv (m ≫ deformationPath z))
      (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))

variable (hσ : Y.proj.app _ σ = pointVertex K)
include hσ

/-- A deformation is the point of the relative fibre given by its path. -/
theorem deformationFibreHom_app (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    (deformationFibreHom M hσ).app _ z =
      mapOver.relativePoint (F := Y.obj) (augmentationPath_one M) (deformationPoint hσ)
        (deformationPath z) (deformationPath_proj z)
        ((deformationPath_end z).trans (deformationPoint_fst hσ).symm) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [mapOver.relativePoint, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, deformationFibreHom_fst, mapOver.relativeLift, pullback.lift_fst]
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_curry_ev, deformationPath, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
  refine Eq.trans ?_ (SSet.comp_const (snd (Δ[1] : SSet.{u + 1}) Δ[0]) z)
  refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

/-- **Every path over the augmentation to the point is that of a deformation.** -/
theorem exists_deformationPath_eq (e : (Δ[1] : SSet.{u + 1}) ⟶ Y.points)
    (he : e ≫ Y.proj = augmentationPath M)
    (hend : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫ e = SSet.const σ) :
    ∃ z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌, deformationPath z = e := by
  let w := mapOver.relativePoint (F := Y.obj) (augmentationPath_one M) (deformationPoint hσ) e he
    (hend.trans (deformationPoint_fst hσ).symm)
  refine ⟨(deformationFibreIso M hσ).inv.app _ w, ?_⟩
  have h : mapOver.relativePoint (F := Y.obj) (augmentationPath_one M) (deformationPoint hσ) _ _ _
      = w :=
    (deformationFibreHom_app hσ ((deformationFibreIso M hσ).inv.app _ w)).symm.trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (deformationFibreIso M hσ).inv_hom_id (op ⦋0⦌)) w)
  have h' := congrArg (fun z => lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    ((Δ[1] : SSet.{u + 1}) ◁ (SSet.yonedaEquiv.symm z ≫ pullback.fst _ _)) ≫
      mapOver.ev (augmentationPath M) Y.obj.hom) h
  simp only [w, mapOver.relativePoint, Equiv.symm_apply_apply, mapOver.relativeLift,
    pullback.lift_fst, mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp] at h'
  exact h'

/-- **One component means a square over the augmentation.** -/
theorem π₀_mk_eq_iff_exists_square (z z' : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    π₀.mk z = π₀.mk z' ↔ ∃ H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points,
      H ≫ Y.proj = fst _ _ ≫ augmentationPath M ∧ ι₀ ≫ H = deformationPath z ∧
        ι₁ ≫ H = deformationPath z' ∧
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
            SSet.const σ := by
  have hx : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ deformationPoint hσ ≫
      pullback.fst _ _ = SSet.const σ := by
    rw [deformationPoint_fst, SSet.comp_const]
  have hinj : Function.Injective (SSet.mapπ₀ (deformationFibreHom M hσ)) := by
    refine Function.LeftInverse.injective (g := SSet.mapπ₀ (deformationFibreIso M hσ).inv)
      fun c => ?_
    rw [← SSet.mapπ₀_comp_apply]
    obtain ⟨a, rfl⟩ := π₀.mk_surjective c
    rw [SSet.mapπ₀_mk]
    exact congrArg (fun m : moduleFibre (deformationsOver K Y σ) M ⟶ _ => π₀.mk (m.app _ a))
      (deformationFibreIso M hσ).hom_inv_id
  rw [← hinj.eq_iff, SSet.mapπ₀_mk, SSet.mapπ₀_mk, deformationFibreHom_app,
    deformationFibreHom_app]
  constructor
  · intro h
    obtain ⟨H, hH, h₀, h₁, hend⟩ := mapOver.exists_homotopy_of_relativePoint_eq
      (augmentationPath_one M) (deformationPoint hσ) Y.property h
    exact ⟨H, hH, h₀, h₁, hend.trans hx⟩
  · rintro ⟨H, hH, h₀, h₁, hend⟩
    exact mapOver.relativePoint_eq_of_homotopy (augmentationPath_one M) (deformationPoint hσ) H hH
      h₀ h₁ (hend.trans hx.symm)

end Squares

end LanglandsSpectral

end
