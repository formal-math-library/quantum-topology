import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.UnitAdjunction

/-!
# Relative left adjoints by their units

Let `p : C ⟶ S` and `q : D ⟶ S` be categorical fibrations and `G : D ⟶ C` a functor over `S`.  The
functor `G` has a left adjoint relative to `S` exactly when it has a left adjoint `F` whose unit is
carried by `p` to equivalences (Lurie, *Higher algebra*, Proposition 7.3.2.1): the equivalence of
`F ≫ q` with `p` lifts to one of `F` with a functor over `S`, and then the unit moves over the
identity transformation of `p`.

## Main results

* `InfinityCat.isRelativeLeftAdjoint_iff_isUnitTransformation`: a relative left adjoint is given by
  a unit transformation over the identity transformation of `p`.
* `InfinityCat.exists_isRelativeLeftAdjoint_iff`: the existence of a relative left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (component cls cls_comp_cls_iff cls_fst exists_cls_comp_eq_id)

variable {C D : SSet.QCat.{u}} {S : SSet.{u}} {p : C.obj ⟶ S} {q : D.obj ⟶ S} {G : D ⟶ C}

/-- **Relative left adjoints by their units.**  A functor `F` is left adjoint to `G` relative to `S`
exactly when both lie over `S` and some unit transformation for the two lies over the identity
transformation of `p`. -/
theorem isRelativeLeftAdjoint_iff_isUnitTransformation {F : C ⟶ D} :
    IsRelativeLeftAdjoint p q G F ↔ G.hom ≫ p = q ∧ F.hom ≫ q = p ∧
      ∃ u : C.obj ⊗ Δ[1] ⟶ C.obj, IsUnitTransformation F.hom G.hom u ∧
        u ≫ p = fst C.obj Δ[1] ≫ p := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨adj, h⟩
    exact ⟨adj.unit, adj.isUnitTransformation, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨adj, rfl⟩ := hu.exists_adjunction
    exact ⟨adj, h⟩

/-- **Existence of relative left adjoints.**  For categorical fibrations `p` and `q` and a functor
`G` over `S`, there is a left adjoint of `G` relative to `S` exactly when `G` has a left adjoint for
which `p` carries the unit, at every object, to an equivalence. -/
theorem exists_isRelativeLeftAdjoint_iff (hp : IsIsofibration p) (hq : IsIsofibration q)
    (hG : G.hom ≫ p = q) :
    (∃ F, IsRelativeLeftAdjoint p q G F) ↔
      ∃ (F : C ⟶ D) (u : C.obj ⊗ Δ[1] ⟶ C.obj), IsUnitTransformation F.hom G.hom u ∧
        IsInvertibleTransformation (u ≫ p) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory S := hp.2.1
  have : InnerFibration p := hp.2.2.1
  constructor
  · rintro ⟨F, h⟩
    obtain ⟨-, -, u, hu, hup⟩ := isRelativeLeftAdjoint_iff_isUnitTransformation.1 h
    refine ⟨F, u, hu, ?_⟩
    rw [hup]
    exact fun x => isInvertibleEdge_of_edge_eq (f := Edge.id (p.app _ x))
      (component_fst_comp p x).symm (isInvertibleEdge_id _)
  · rintro ⟨F, u, hu, hi⟩
    have u₀ : ι₀ ≫ u ≫ p = p := by rw [← Category.assoc, hu.1, Category.id_comp]
    have u₁ : ι₁ ≫ u ≫ p = F.hom ≫ q := by
      rw [← Category.assoc, hu.2.1, Category.assoc, hG]
    -- an inverse of the image of the unit
    obtain ⟨v, v₀, v₁, hv, hvi⟩ := exists_cls_comp_eq_id (u ≫ p) u₀ u₁ hi
    obtain ⟨w, w₀, w₁, hw, -⟩ := exists_cls_comp_eq_id v v₀ v₁ hvi
    have huv : cls (u ≫ p) u₀ u₁ ≫ cls v v₀ v₁ = 𝟙 _ := by
      calc _ = (cls w w₀ w₁ ≫ cls v v₀ v₁) ≫ cls (u ≫ p) u₀ u₁ ≫ cls v v₀ v₁ := by
            rw [hw, Category.id_comp]
        _ = 𝟙 _ := by rw [Category.assoc, reassoc_of% hv, hw]
    obtain ⟨π, π₂, π₀, π₁⟩ := (cls_comp_cls_iff (u ≫ p) v (fst C.obj Δ[1] ≫ p) u₀ u₁ v₀ v₁
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (huv.trans (cls_fst p _ _).symm)
    -- the left adjoint moved over the base
    obtain ⟨H, H₀, Hq, hH⟩ := hq.exists_lift_transformation F.hom v v₀.symm hvi
    obtain ⟨σ, σ₂, σ₀, σp⟩ := exists_prism_over (q := p) u (H ≫ G.hom)
      (by rw [hu.2.1, ← Category.assoc, H₀]) π π₂ (by rw [π₀, Category.assoc, hG, Hq])
    let c : C.obj ⊗ Δ[1] ⟶ C.obj := C.obj ◁ stdSimplex.δ (1 : Fin 3) ≫ σ
    have c₀ : ι₀ ≫ c = 𝟙 C.obj := by
      rw [← hu.1, ← σ₂, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      ext ⟨⟨m⟩⟩ p i
      rfl
    have c₁ : ι₁ ≫ c = (ι₁ ≫ H) ≫ G.hom := by
      rw [Category.assoc, ← σ₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      ext ⟨⟨m⟩⟩ p i
      rfl
    refine ⟨ObjectProperty.homMk (ι₁ ≫ H), isRelativeLeftAdjoint_iff_isUnitTransformation.2
      ⟨hG, ?_, c, ⟨c₀, c₁, fun x => ⟨component c c₀ c₁ x, rfl, ?_⟩⟩, ?_⟩⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) Hq).trans v₁)
    · obtain ⟨e, he, hue⟩ := hu.2.2 x
      obtain rfl : e = component u hu.1 hu.2.1 x := Edge.ext he
      obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := hu.1) (a₁ := hu.2.1)
        (b₀ := (by rw [← Category.assoc, H₀] : ι₀ ≫ H ≫ G.hom = F.hom ≫ G.hom))
        (b₁ := (Category.assoc _ _ _).symm) (c₀ := c₀) (c₁ := c₁) σ₂ σ₀ rfl x
      exact IsUniversalArrow.of_isInvertibleEdge hue (component H H₀ rfl x)
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH x)) (s.ofEq rfl
          ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
            (SSet.yonedaEquiv_comp _ _)) rfl)
    · rw [Category.assoc, σp, π₁]

end InfinityCat
