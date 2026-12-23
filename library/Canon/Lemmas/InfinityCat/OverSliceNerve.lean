import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The fat slice of the nerve of a category over an object

The fat slice of the nerve of a category `D` over an object `d` is the nerve of `Over d`.

## Main definitions and results

* `InfinityCat.overToSlice d`: the map `nerve (Over d) ⟶ nerve D // d`.
* `InfinityCat.isIso_overToSlice`: it is an isomorphism.
* `InfinityCat.overToSlice_app_mk`: it sends `f : c ⟶ d` to the vertex of the edge of `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type u} [SmallCategory D] (d : D)

/-- The map from the nerve of `Over d` to the fat slice of the nerve of `D` over `d` given by
the structure morphisms. -/
noncomputable def overToSlice :
    nerve (Over d) ⟶ altSliceOver (SSet.yonedaEquiv.symm (nerveEquiv.symm d) : Δ[0] ⟶ nerve D) :=
  altSliceOver.lift ((fst _ _ ▷ Δ[1]) ≫ nerveCocone (Over.forgetCocone d))
    (nerveMap (Over.forget d))
    (by rw [ι₀_comp_assoc, ι₀_nerveCocone])
    (by
      have h : (SSet.yonedaEquiv.symm (nerveEquiv.symm d) : Δ[0] ⟶ nerve D) =
          const (nerveEquiv.symm d) := ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const _)).symm
      rw [ι₁_comp_assoc, ι₁_nerveCocone, h]
      exact (comp_const _ _).trans (comp_const _ _).symm)

/-- The map to the slice lies over the projection of `Over d`. -/
theorem overToSlice_comp_forget :
    overToSlice d ≫ altSliceOver.forget _ = nerveMap (Over.forget d) :=
  altSliceOver.lift_forget _ _ _ _

/-- The tautological cocone restricts along the map to the slice to the cocone of `Over d`. -/
theorem overToSlice_cocone :
    overToSlice d ▷ Δ[1] ≫ altSliceOver.cocone (W := nerve D) (nerveEquiv.symm d) =
      nerveCocone (Over.forgetCocone d) := by
  have h : overToSlice d ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) =
      lift (𝟙 (nerve (Over d))) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (overToSlice d ▷ Δ[0]) := by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
  unfold altSliceOver.cocone
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc]
  unfold overToSlice
  rw [altSliceOver.lift_eval, ← Category.assoc, ← comp_whiskerRight, lift_fst, id_whiskerRight,
    Category.id_comp]

/-- The map to the slice sends a morphism to `d` to the vertex given by its edge. -/
theorem overToSlice_app_mk {c : D} (f : c ⟶ d) :
    (overToSlice d).app (op ⦋0⦌) (nerveEquiv.symm (Over.mk f)) =
      altSliceOver.coneVertex _ (nerve.edgeMk f).edge (nerve.edgeMk f).tgt_eq := by
  obtain ⟨h, hs⟩ := altSliceOver.exists_eq_coneVertex _
    ((overToSlice d).app (op ⦋0⦌) (nerveEquiv.symm (Over.mk f)))
  refine hs.trans (altSliceOver.coneVertex_congr ?_ _ _)
  refine Eq.trans ?_ ((component_eq_app_σ _ _).symm.trans
    (component_nerveHomotopy (Over.forgetCocone d).ι (Over.mk f)))
  refine Eq.trans ?_ (congrArg (fun φ : nerve (Over d) ⊗ Δ[1] ⟶ nerve D ↦ φ.app _
    (((nerve (Over d)).σ 0 (nerveEquiv.symm (Over.mk f)), SSet.yonedaEquiv (𝟙 Δ[1])) :
      (nerve (Over d) ⊗ Δ[1]) _⦋1⦌)) (overToSlice_cocone d))
  exact congrArg ((altSliceOver.cocone _).app _)
    (Prod.ext (σ_naturality_apply (overToSlice d) (n := 0) 0 _).symm rfl)

/-- A morphism to `d` as an object over `d` only depends on its edge of the nerve. -/
theorem over_mk_eq_of_mk₁_eq {a b : D} {f : a ⟶ d} {g : b ⟶ d}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : Over.mk f = Over.mk g := by
  obtain rfl : a = b := congrArg (fun E : ComposableArrows D 1 ↦ E.obj 0) h
  rw [mk₁_injective h]

/-- Edges of the nerve of `Over d` with the same ends and the same projection are equal. -/
theorem nerveMap_forget_injective {w w' : (nerve (Over d)) _⦋1⦌}
    (h₁ : (nerve (Over d)).δ 1 w = (nerve (Over d)).δ 1 w')
    (h₀ : (nerve (Over d)).δ 0 w = (nerve (Over d)).δ 0 w')
    (h : (nerveMap (Over.forget d)).app _ w = (nerveMap (Over.forget d)).app _ w') : w = w' := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective w
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective w'
  obtain rfl : a = a' := congrArg (fun E : ComposableArrows (Over d) 0 ↦ E.obj 0) h₁
  obtain rfl : b = b' := congrArg (fun E : ComposableArrows (Over d) 0 ↦ E.obj 0) h₀
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁] at h
  rw [Over.OverMorphism.ext (mk₁_injective h)]

/-- The fat slice of the nerve of a category over an object is the nerve of the category of
objects over it. -/
theorem isIso_overToSlice : IsIso (overToSlice d) := by
  let x : (nerve D) _⦋0⦌ := nerveEquiv.symm d
  obtain ⟨a, α, ha, hl, hα⟩ := exists_legs_of_cocone (altSliceOver.cocone x)
    (altSliceOver.ι₀_cocone x) x (altSliceOver.ι₁_cocone x)
  obtain rfl : d = a := nerveEquiv.symm.injective ha
  have hv₁ : ∀ y : (nerve (Over d)) _⦋0⦌, (overToSlice d ≫
      altSlice.overLift (altSliceOver.forget _) d α hα).app (op ⦋0⦌) y = y := fun y ↦ by
    obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective y
    refine ((altSlice.overLift_app_zero _ d α hα _).trans (congrArg nerveEquiv.symm ?_)).trans rfl
    refine (over_mk_eq_of_mk₁_eq d (g := o.hom) ((hl _).symm.trans ?_))
    exact (congrArg (fun k ↦ (altSliceOver.cocone x).app _
      (((altSliceOver (SSet.yonedaEquiv.symm x)).σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (SSet.yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌))
      (overToSlice_app_mk d o.hom)).trans (altSliceOver.cocone_app_coneVertex _ _ _)
  have hv₂ : ∀ y, (altSlice.overLift (altSliceOver.forget _) d α hα ≫
      overToSlice d).app (op ⦋0⦌) y = y := fun y ↦ by
    obtain ⟨h, hy⟩ := altSliceOver.exists_eq_coneVertex x y
    refine ((congrArg ((overToSlice d).app _) (altSlice.overLift_app_zero _ d α hα y)).trans
      ((overToSlice_app_mk d (α y)).trans ?_)).trans hy.symm
    exact altSliceOver.coneVertex_congr (hl y).symm _ _
  refine ⟨altSlice.overLift (altSliceOver.forget _) d α hα, ?_, ?_⟩
  · refine hom_ext_of_app_one fun w ↦ ?_
    have hp : (overToSlice d ≫ altSlice.overLift (altSliceOver.forget _) d α hα) ≫
        nerveMap (Over.forget d) = nerveMap (Over.forget d) := by
      rw [Category.assoc, altSlice.overLift_comp_nerveMap_forget, overToSlice_comp_forget]
    refine nerveMap_forget_injective d ?_ ?_
      (congrArg (fun φ : nerve (Over d) ⟶ nerve D ↦ φ.app (op ⦋1⦌) w) hp)
    · exact (δ_naturality_apply _ 1 w).symm.trans (hv₁ _)
    · exact (δ_naturality_apply _ 0 w).symm.trans (hv₁ _)
  · refine altSliceOver.hom_ext (cylinder_hom_ext ?_ ?_ fun z ↦ ?_) ?_
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_eval, whiskerRight_fst_assoc,
        whiskerRight_fst_assoc, Category.assoc, overToSlice_comp_forget,
        altSlice.overLift_comp_nerveMap_forget, Category.id_comp]
    · rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_eval, whiskerRight_snd_assoc,
        whiskerRight_snd_assoc]
    · obtain ⟨y, p⟩ := z
      change (altSliceOver.eval _).app _ (((altSlice.overLift _ d α hα ≫ overToSlice d).app _
        ((altSliceOver _).σ 0 y), (Δ[0] : SSet.{u}).σ 0 p), SSet.yonedaEquiv (𝟙 Δ[1])) = _
      rw [σ_naturality_apply, hv₂]
      rfl
    · rw [Category.assoc, overToSlice_comp_forget, altSlice.overLift_comp_nerveMap_forget,
        Category.id_comp]

end InfinityCat
