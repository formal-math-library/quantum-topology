import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# Colimits are left adjoint to constant diagrams

Cocones under a diagram are the same as arrows from it to constant diagrams, so a quasicategory
with colimits of a shape has a colimit functor, left adjoint to the constant diagrams, and the
components of its unit are colimit cocones (Lurie, *Higher topos theory*, Lemma 4.2.4.3).

## Main results

* `InfinityCat.exists_adjunction_constFunctor`: the colimit functor.
* `InfinityCat.Adjunction.isColimitCocone_unit_constFunctor`: its unit consists of colimit
  cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {K : SSet.{u}} {E : SSet.QCat.{u}}

/-- Currying a family of cocones. -/
private theorem ι_curry_associator {Z : SSet.{u}} (F : (K ⊗ Z) ⊗ Δ[1] ⟶ E.obj) :
    ι₀ ≫ MonoidalClosed.curry ((α_ K Z Δ[1]).inv ≫ F) = MonoidalClosed.curry (ι₀ ≫ F) ∧
      ι₁ ≫ MonoidalClosed.curry ((α_ K Z Δ[1]).inv ≫ F) = MonoidalClosed.curry (ι₁ ≫ F) := by
  constructor <;> rw [← MonoidalClosed.curry_natural_left] <;>
    refine congrArg MonoidalClosed.curry ?_ <;> ext d ⟨k, z⟩ <;> rfl

/-- Cocones under a diagram are arrows from it to constant diagrams. -/
theorem exists_iso_altSlice_underObjects (p : K ⟶ E.obj) :
    ∃ e : altSlice p ≅ underObjects (constFunctor K E.obj) (MapEdge.mapVertex p),
      e.hom ≫ underObjects.base _ _ = altSlice.forget p := by
  have := E.property
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  have hT₀ : ι₀ ≫ MonoidalClosed.curry ((α_ K (altSlice p) Δ[1]).inv ≫ G) =
      SSet.const (MapEdge.mapVertex p) := by
    rw [(ι_curry_associator G).1, h₀, curry_fst_eq_const_mapVertex]
  have hT₁ : ι₁ ≫ MonoidalClosed.curry ((α_ K (altSlice p) Δ[1]).inv ≫ G) =
      v ≫ constFunctor K E.obj := by
    rw [(ι_curry_associator G).2, h₁, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  let U := underObjects (constFunctor K E.obj) (MapEdge.mapVertex p)
  let G' : (K ⊗ U) ⊗ Δ[1] ⟶ E.obj :=
    (α_ K U Δ[1]).hom ≫ MonoidalClosed.uncurry (underObjects.homotopy (𝟙 U))
  have hG' : MonoidalClosed.curry ((α_ K U Δ[1]).inv ≫ G') = underObjects.homotopy (𝟙 U) := by
    rw [Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]
  have hS₀ : ι₀ ≫ G' = fst K U ≫ p := by
    refine MonoidalClosed.curry_injective ?_
    exact (ι_curry_associator G').1.symm.trans ((congrArg (ι₀ ≫ ·) hG').trans
      ((underObjects.homotopy_ends _).1.trans (curry_fst_eq_const_mapVertex p).symm))
  have hS₁ : ι₁ ≫ G' = snd K U ≫ underObjects.base _ _ := by
    refine MonoidalClosed.curry_injective ?_
    refine (ι_curry_associator G').2.symm.trans ((congrArg (ι₁ ≫ ·) hG').trans
      ((underObjects.homotopy_ends _).2.trans ?_))
    rw [Category.id_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  let f := underObjects.mk v (MonoidalClosed.curry ((α_ K (altSlice p) Δ[1]).inv ≫ G)) hT₀ hT₁
  let g := altSlice.lift G' (underObjects.base _ _) hS₀ hS₁
  have hfG : ((K ◁ f) ▷ Δ[1]) ≫ G' = G := by
    refine (cancel_epi (α_ K (altSlice p) Δ[1]).inv).1 (MonoidalClosed.curry_injective ?_)
    refine Eq.trans ?_ (underObjects.homotopy_mk v _ hT₀ hT₁)
    refine Eq.trans ?_ ((congrArg underObjects.homotopy (Category.comp_id f)).symm.trans
      (congrArg underObjects.homotopy rfl))
    refine Eq.trans ?_ (underObjects.homotopy_comp f (𝟙 U)).symm
    refine Eq.trans ?_ (congrArg ((f ▷ Δ[1]) ≫ ·) hG')
    refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
    refine congrArg MonoidalClosed.curry ?_
    ext d ⟨k, z⟩
    rfl
  have hfv : f ≫ underObjects.base _ _ = v := underObjects.mk_base _ _ _ _
  have hg : ((K ◁ g) ▷ Δ[1]) ≫ G = G' ∧ g ≫ v = underObjects.base _ _ := by
    have e : g ≫ altSlice.lift G v h₀ h₁ = g := by rw [hid, Category.comp_id]
    rw [altSlice.comp_lift] at e
    exact altSlice.eq_of_lift_eq e
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · refine Eq.trans ?_ hid
    rw [altSlice.comp_lift]
    congr 1
  · refine underObjects.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hfv).trans ?_)
      exact hg.2.trans (Category.id_comp _).symm
    · refine (underObjects.homotopy_comp g f).trans ?_
      refine (congrArg ((g ▷ Δ[1]) ≫ ·) (underObjects.homotopy_mk v _ hT₀ hT₁)).trans ?_
      refine Eq.trans ?_ hG'
      refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
      rw [← hg.1]
      ext d ⟨k, z⟩
      rfl
  · refine hfv.trans ?_
    have := congrArg (· ≫ altSlice.forget p) hid
    rw [Category.id_comp] at this
    exact (altSlice.lift_forget' G v h₀ h₁).symm.trans this

/-- Universality of an arrow depends only on its edge. -/
private theorem isUniversalArrow_of_edge_eq {C D : SSet.{u}} {G : D ⟶ C} {c c' : C _⦋0⦌}
    {d : D _⦋0⦌} {e : SSet.Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    (e' : SSet.Edge c' (G.app _ d)) (hc : c = c') (h : e.edge = e'.edge) :
    IsUniversalArrow G e' := by
  subst hc
  obtain rfl : e = e' := SSet.Edge.ext h
  exact he

/-- A constant diagram is the vertex of a constant map. -/
theorem constFunctor_app {X : SSet.{u}} (x : X _⦋0⦌) :
    (constFunctor K X).app _ x = homVertexEquiv K X (SSet.const x) := by
  refine Eq.trans ?_ ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X =>
    φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (const_comp_constFunctor (K := Δ[0]) (L := K) x)).trans
      (SSet.const_app_vertex _ _))
  exact congrArg ((constFunctor K X).app _) (SSet.const_app_vertex x _).symm

/-- The constant diagrams, as a map of quasicategories. -/
abbrev constQCatMap (K : SSet.{u}) (E : SSet.QCat.{u}) : E ⟶ funQCat K E :=
  ObjectProperty.homMk (constFunctor K E.obj)

/-- **The colimit functor**: a quasicategory with colimits of a shape has a left adjoint of the
constant diagrams. -/
theorem exists_adjunction_constFunctor (hE : HasColimitsOfShape K E.obj) :
    ∃ colim : funQCat K E ⟶ E, Nonempty (Adjunction colim (constQCatMap K E)) := by
  have := E.property
  obtain ⟨colim, h⟩ := exists_isLeftAdjoint_of_underObjects (constQCatMap K E) fun c => by
    obtain ⟨p, rfl⟩ : ∃ p, MapEdge.mapVertex p = c :=
      ⟨(homVertexEquiv K E.obj).symm c, (homVertexEquiv K E.obj).apply_symm_apply c⟩
    obtain ⟨h, x, hd, hh⟩ := hE p
    subst hd
    obtain ⟨hx, hs⟩ := hh
    obtain ⟨e, -⟩ := exists_iso_altSlice_underObjects (ι₀ ≫ h)
    exact ⟨e.hom.app _ (altSlice.coconeVertex h x hx),
      (isStronglyInitial_app_iff_of_isIso e.hom _).2 hs⟩
  exact ⟨colim, h.nonempty_adjunction⟩

/-- The components of the unit of a colimit functor are colimit cocones. -/
theorem Adjunction.isColimitCocone_unit_constFunctor {colim : InfinityCat.funQCat K E ⟶ E}
    (adj : Adjunction colim (constQCatMap K E)) (p : K ⟶ E.obj) :
    IsColimitCocone (MonoidalClosed.uncurry
      (lift (SSet.const (MapEdge.mapVertex p)) (𝟙 Δ[1]) ≫ adj.unit))
      (colim.hom.app _ (MapEdge.mapVertex p)) := by
  have := E.property
  obtain ⟨e, he, hu⟩ := adj.isUnitTransformation.2.2 (MapEdge.mapVertex p)
  let m : (InfinityCat.funQCat K E).obj _⦋0⦌ := MapEdge.mapVertex p
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj E.obj := lift (SSet.const m) (𝟙 Δ[1]) ≫ adj.unit
  have hend : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      MonoidalClosed.uncurry a = (homVertexEquiv K E.obj).symm
        (adj.unit.app _ (m, stdSimplex.obj₀Equiv.symm i)) := fun i =>
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry a (stdSimplex.obj₀Equiv.symm i)).symm.trans
      (congrArg (fun y => (homVertexEquiv K E.obj).symm (adj.unit.app _ y))
        (Prod.ext (SSet.const_app_vertex m (stdSimplex.obj₀Equiv.symm i)) rfl))
  have h₀ : ι₀ ≫ MonoidalClosed.uncurry a = p :=
    (hend 0).trans ((congrArg (homVertexEquiv K E.obj).symm
      ((app_vertex_zero adj.ι₀_unit m).trans rfl)).trans
        ((homVertexEquiv K E.obj).symm_apply_apply p))
  have h₁ : ι₁ ≫ MonoidalClosed.uncurry a = SSet.const (colim.hom.app _ m) :=
    (hend 1).trans ((congrArg (homVertexEquiv K E.obj).symm
      ((app_vertex_one adj.ι₁_unit m).trans (constFunctor_app _))).trans
        ((homVertexEquiv K E.obj).symm_apply_apply _))
  let e' : SSet.Edge (MapEdge.mapVertex (ι₀ ≫ MonoidalClosed.uncurry a))
      ((constFunctor K E.obj).app _ (colim.hom.app _ m)) :=
    SSet.Edge.mk e.edge (e.src_eq.trans (congrArg MapEdge.mapVertex h₀.symm)) e.tgt_eq
  refine isColimitCocone_of_isUniversalArrow_constFunctor (c := MonoidalClosed.uncurry a) h₁
    (e := e') ?_ ?_
  · exact (congrArg SSet.yonedaEquiv.symm he).trans ((Equiv.symm_apply_apply _ _).trans
      (MonoidalClosed.curry_uncurry a).symm)
  · exact isUniversalArrow_of_edge_eq hu e' (congrArg MapEdge.mapVertex h₀.symm) rfl

end InfinityCat
