import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The maps of the simplex category that preserve last vertices

The inclusion into `N(Δᵒᵖ)` of the maps that preserve last vertices has the properties of a left
action of the trivial monoidal infinity-category on a point, except that it is not a coCartesian
fibration: the inclusion of the first vertex of `[1]`, over which the action would lie, has no
lift.

## Main results

* `InfinityCat.LastVertexMaps.isIsofibration_incl`: it is an isofibration.
* `InfinityCat.LastVertexMaps.segal`: the Segal condition of a left action.
* `InfinityCat.LastVertexMaps.not_isCoCartesianFibration_incl`: it is no coCartesian fibration.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LastVertexMaps

/-- The morphisms of the opposite of the simplex category that preserve last vertices. -/
def keepsLast : MorphismProperty (DeltaN.{0} 1)ᵒᵖ := fun _ _ f =>
  (f.unop 0).toOrderHom (Fin.last _) = Fin.last _

instance : keepsLast.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f _ hf hg := (congrArg (f.unop 0).toOrderHom hg).trans hf

/-- The inclusion of the morphisms that preserve last vertices. -/
abbrev incl : nerve (WideSubcategory keepsLast) ⟶ NDelta.{0} 1 :=
  nerveMap (wideSubcategoryInclusion keepsLast)

/-- The object `[k]`. -/
abbrev obj (k : ℕ) : WideSubcategory keepsLast := ⟨op (DeltaN.of fun _ => ⦋k⦌)⟩

/-- An isomorphism preserves last vertices. -/
theorem keepsLast_of_isIso {b b' : (DeltaN.{0} 1)ᵒᵖ} (w : b ⟶ b') [IsIso w] : keepsLast w := by
  refine le_antisymm (Fin.le_last _) ?_
  have h : (w.unop 0).toOrderHom (((inv w).unop 0).toOrderHom (Fin.last _)) = Fin.last _ :=
    congrArg (fun f : b.unop.shape 0 ⟶ b.unop.shape 0 => f.toOrderHom (Fin.last _))
      (congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id w)) 0)
  exact h.symm.le.trans ((w.unop 0).toOrderHom.monotone (Fin.le_last _))

/-- The inclusion is an isofibration. -/
theorem isIsofibration_incl : IsIsofibration incl := by
  refine ⟨inferInstance, inferInstanceAs (Quasicategory (nerve (DeltaN.{0} 1)ᵒᵖ)),
    innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : b ⟶ b', f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have hw : IsIso w := (congrArg (fun t : ComposableArrows _ 1 => IsIso t.hom) hfw).mp
    ((nerve.nonempty_invStruct_iff f).1 hf)
  let e : (⟨b⟩ : WideSubcategory keepsLast) ⟶ ⟨b'⟩ := ⟨w, keepsLast_of_isIso w⟩
  have he : IsIso e := ⟨⟨inv w, keepsLast_of_isIso _⟩,
    WideSubcategory.hom_ext _ (IsIso.hom_inv_id w), WideSubcategory.hom_ext _ (IsIso.inv_hom_id w)⟩
  exact ⟨nerveEquiv.symm ⟨b'⟩, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e,
    (nerveMap_app_mk₁ _ _).trans hfw.symm⟩

/-- The inclusion is injective on simplices. -/
theorem incl_injective (Δ : SimplexCategoryᵒᵖ) : Function.Injective (incl.app Δ) := by
  intro x y h
  have h' : x ⋙ wideSubcategoryInclusion keepsLast = y ⋙ wideSubcategoryInclusion keepsLast := h
  refine CategoryTheory.Functor.ext (fun i => congrArg WideSubcategory.mk
    (congrArg (fun F : _ ⥤ (DeltaN.{0} 1)ᵒᵖ => F.obj i) h')) fun i j f =>
      (wideSubcategoryInclusion keepsLast).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h' f

/-- Maps to a fibre of a map that is injective on simplices are equal. -/
theorem hom_fibre_eq {X : SSet.{0}} {p : X ⟶ NDelta.{0} 1}
    (hp : ∀ Δ, Function.Injective (p.app Δ)) {s : (NDelta.{0} 1) _⦋0⦌} {K : SSet.{0}}
    (f g : K ⟶ (fibre p s : SSet.{0})) : f = g := by
  ext Δ x
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (f.app Δ x).2
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (g.app Δ x).2
  refine Subtype.ext (hp Δ (hφ.symm.trans (Eq.trans ?_ hψ)))
  rw [Subsingleton.elim φ ψ]

/-- The Segal condition of a left action on a point. -/
theorem segal (n : ℕ) :
    ∃ F : (fibre (incl ≫ 𝟙 _) (NDelta.pt fun _ => ⦋n⦌) : SSet.{0}) ⟶
        tensoredUnderlying (𝟙 _) incl,
      IsAssociatedFunctor (incl ≫ 𝟙 _)
          (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) F ∧
        IsEquivalence (lift (fibreMap incl rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
  let pt (k : ℕ) : (fibre (incl ≫ 𝟙 _) (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm (obj k), (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩
  let w : obj n ⟶ obj 0 := ⟨Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌)
    (Y := DeltaN.of fun _ => ⦋n⦌) fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n), rfl⟩
  refine ⟨const (pt 0), ⟨snd _ _ ≫ yonedaEquiv.symm (ComposableArrows.mk₁ w), ⟨?_, fun k => ?_⟩,
    ?_, ?_⟩, ?_⟩
  · refine (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) ?_)
    exact (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ _ w))
  · refine (congrArg (IsCoCartesianEdge (incl ≫ 𝟙 _)) (component_snd_yonedaEquiv_symm _ _)).mpr ?_
    rw [Category.comp_id]
    refine (isCoCartesianEdge_nerveMap_mk₁_iff _ w).2 fun z g v hv => ?_
    exact ⟨⟨v, Subsingleton.elim (α := Fin 1) _ _⟩, ⟨rfl, WideSubcategory.hom_ext _ hv⟩,
      fun h hh => WideSubcategory.hom_ext _ hh.1⟩
  · refine (ι₀_snd_yonedaEquiv_symm _).trans (Eq.trans (congrArg const ?_)
      (congrArg (· ≫ (fibre (incl ≫ 𝟙 _) _).ι)
        (hom_fibre_eq incl_injective (const (pt n)) (𝟙 _))))
    exact ComposableArrows.ext₀ rfl
  · exact (ι₁_snd_yonedaEquiv_symm _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  · have := innerFibration_nerveMap (wideSubcategoryInclusion keepsLast)
    have hq : Quasicategory (fibre (incl ≫ 𝟙 _) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{0}) :=
      quasicategory_fibre (nerveMap (wideSubcategoryInclusion keepsLast)) _
    have hi : IsIso (lift (fibreMap incl rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
        (const (pt 0) : _ ⟶ (tensoredUnderlying (𝟙 _) incl : SSet.{0}))) :=
      ⟨const (pt n), hom_fibre_eq incl_injective _ _, CartesianMonoidalCategory.hom_ext _ _
        (hom_fibre_eq (fun _ _ _ h => h) _ _) (hom_fibre_eq incl_injective _ _)⟩
    exact isEquivalence_of_isIso _

/-- The inclusion is no coCartesian fibration: the inclusion of the first vertex of `[1]` has no
lift. -/
theorem not_isCoCartesianFibration_incl : ¬ IsCoCartesianFibration (incl ≫ 𝟙 _) := fun h => by
  let w : (obj 1).obj ⟶ (obj 0).obj := Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌)
    (Y := DeltaN.of fun _ => ⦋1⦌) fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  obtain ⟨e, -, hw, -⟩ := h.2 (nerveEquiv.symm (obj 1)) (ComposableArrows.mk₁ w)
    (ComposableArrows.ext₀ rfl)
  obtain ⟨x, y, v, rfl⟩ := ComposableArrows.mk₁_surjective e
  have key : ∀ {b b' c c' : (DeltaN.{0} 1)ᵒᵖ} (f : b ⟶ b') (g : c ⟶ c'),
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ g → keepsLast f → keepsLast g := by
    intro b b' c c' f g hfg hf
    obtain ⟨rfl, rfl, h⟩ := (mk₁_eq_mk₁_iff f g).1 hfg
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at h
    exact h ▸ hf
  have h0 : (0 : Fin 2) = 1 := key v.hom w ((nerveMap_app_mk₁ _ v).symm.trans hw) v.property
  exact absurd h0 (by decide)

end LastVertexMaps

end InfinityCat
