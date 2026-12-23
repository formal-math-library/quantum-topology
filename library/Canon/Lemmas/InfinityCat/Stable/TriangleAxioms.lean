import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.InfinityCat.Stable.CofibreMaps
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The elementary axioms of triangulated categories for cofibre triangles

In a stable ∞-category every morphism starts a cofibre triangle, a square between the first morphisms of two cofibre triangles completes to a morphism
of triangles, and contractible triangles are cofibre triangles.

## Main results

* `InfinityCat.exists_cofiberTriangle`: every morphism starts a cofibre triangle.
* `InfinityCat.exists_map_cofiberTriangles`: completion of morphisms of triangles.
* `InfinityCat.isCofiberTriangle_contractible`: contractible triangles.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A map followed by the images of two inverse identifications. -/
theorem comp_map_eqToHom_cancel {A B : Type*} [Category A] [Category B] (S : A ⥤ B) {z : B}
    {x x' : A} (m : z ⟶ S.obj x) (p : x = x') (q : x' = x) :
    (m ≫ S.map (eqToHom p)) ≫ S.map (eqToIso q).hom = m := by
  subst p
  simp

/-- Cancellation of identifications around a map. -/
theorem conj_cancel {A : Type*} [Category A] {x x' y y' : A} {p : x ⟶ x'} {q : x' ⟶ x}
    {r : y ⟶ y'} {s : y' ⟶ y} (a : x ⟶ y) (h : p ≫ q = 𝟙 _) (h' : r ≫ s = 𝟙 _) :
    p ≫ (q ≫ a ≫ r) ≫ s = a := by
  simp [h', reassoc_of% h]

/-- Cancellation of inverse identifications in front of a map. -/
theorem conj_id_cancel {A : Type*} [Category A] {x x' y : A} {p : x ⟶ x'} {q : x' ⟶ x}
    (a : x ⟶ y) (h : p ≫ q = 𝟙 _) : p ≫ q ≫ a = a := by
  simp [reassoc_of% h]

/-- A square between first morphisms of triangles, moved along isomorphisms. -/
theorem square_transport {A : Type*} [Category A] [HasShift A ℤ] {T₁ T₂ S₁ S₂ : Triangle A}
    (i : T₁ ≅ S₁) (j : T₂ ≅ S₂) (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (h : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    S₁.mor₁ ≫ i.inv.hom₂ ≫ b ≫ j.hom.hom₂ = (i.inv.hom₁ ≫ a ≫ j.hom.hom₁) ≫ S₂.mor₁ := by
  rw [reassoc_of% i.inv.comm₁, reassoc_of% h, j.hom.comm₁]
  simp

variable {C : SSet.{u}} [Quasicategory C]

variable [HasShift (hoFunctor.obj C) ℤ]

/-- Every morphism starts a cofibre triangle. -/
theorem exists_cofiberTriangle (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {X Y : hoFunctor.obj C} (f : X ⟶ Y) :
    ∃ (Z : hoFunctor.obj C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      IsCofiberTriangle φ (Triangle.mk f g h) := by
  obtain ⟨x, rfl⟩ : ∃ w, X = hoObj w := ⟨X.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ w, Y = hoObj w := ⟨Y.as.as, rfl⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨D, hD, htop⟩ := exists_cofibreDiagram hC (SSet.yonedaEquiv.symm e.edge)
  have he : ((cofiberShapeEdge 0 0 1 0).map D).edge = e.edge := by
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv htop).trans (Equiv.apply_symm_apply _ _))
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have hx : D.app _ (cofiberShapeVertex 0 0) = x :=
    (Edge.src_eq _).symm.trans ((congrArg (C.δ 1) he).trans e.src_eq)
  have hy : D.app _ (cofiberShapeVertex 1 0) = y :=
    (Edge.tgt_eq _).symm.trans ((congrArg (C.δ 0) he).trans e.tgt_eq)
  refine ⟨(hD.triangle φ).obj₃, eqToHom (congrArg hoObj hy).symm ≫ (hD.triangle φ).mor₂,
    (hD.triangle φ).mor₃ ≫
      (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom (congrArg hoObj hx)), D, hD,
    ⟨Triangle.isoMk _ _ (eqToIso (congrArg hoObj hx).symm) (eqToIso (congrArg hoObj hy).symm)
      (Iso.refl _) ?_ ?_ ?_⟩⟩
  · change HomotopyCategory.homMk e.toTruncated ≫ eqToHom (congrArg hoObj hy).symm =
      eqToHom (congrArg hoObj hx).symm ≫ cofiberShapeHom D 0 0 1 0
    rw [homMk_eq_conj_of_edge_eq e ((cofiberShapeEdge 0 0 1 0).map D) he.symm hx.symm hy.symm]
    exact conj_eqToHom_comp _ _ _ _
  · exact Category.comp_id _
  · change ((hD.triangle φ).mor₃ ≫ _) ≫ _ = 𝟙 _ ≫ (hD.triangle φ).mor₃
    exact (comp_map_eqToHom_cancel _ _ _ _).trans (Category.id_comp _).symm

/-- Completion of a morphism between the first morphisms of two cofibre triangles. -/
theorem exists_map_cofiberTriangles (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {T₁ T₂ : Triangle (hoFunctor.obj C)} (h₁ : IsCofiberTriangle φ T₁)
    (h₂ : IsCofiberTriangle φ T₂) (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (h : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃ := by
  obtain ⟨F₁, ⟨i⟩⟩ := (isCofiberTriangle_iff φ T₁).1 h₁
  obtain ⟨F₂, ⟨j⟩⟩ := (isCofiberTriangle_iff φ T₂).1 h₂
  obtain ⟨m, hm₁, hm₂⟩ := exists_map_cofibreDiagrams hC
    (F := F₁) (F' := F₂) (i.inv.hom₁ ≫ a ≫ j.hom.hom₁) (i.inv.hom₂ ≫ b ≫ j.hom.hom₂)
    (square_transport i j a b h)
  let M := i.hom ≫ (cofibreTriangleFunctor φ).map m ≫ j.inv
  have e₁ : M.hom₁ = a := by
    change i.hom.hom₁ ≫ (cornerFunctor C 0 0).map m ≫ j.inv.hom₁ = a
    rw [hm₁]
    exact conj_cancel a (congrArg TriangleMorphism.hom₁ i.hom_inv_id)
      (congrArg TriangleMorphism.hom₁ j.hom_inv_id)
  have e₂ : M.hom₂ = b := by
    change i.hom.hom₂ ≫ (cornerFunctor C 1 0).map m ≫ j.inv.hom₂ = b
    rw [hm₂]
    exact conj_cancel b (congrArg TriangleMorphism.hom₂ i.hom_inv_id)
      (congrArg TriangleMorphism.hom₂ j.hom_inv_id)
  exact ⟨M.hom₃, e₂ ▸ M.comm₂, e₁ ▸ M.comm₃⟩

/-- Contractible triangles are cofibre triangles. -/
theorem isCofiberTriangle_contractible (hC : IsStableCategory C) [HasZeroObject (hoFunctor.obj C)]
    [HasZeroMorphisms (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (X : hoFunctor.obj C) :
    IsCofiberTriangle φ (contractibleTriangle X) := by
  obtain ⟨Z, g, h, D, hD, ⟨i⟩⟩ := exists_cofiberTriangle hC φ (𝟙 X)
  have hv : ∀ k l, (cofiberShapeSquare D 2).app _ (unitSquareVertex k l) =
      D.app _ (cofiberShapeVertex (Fin.succAbove 2 k) l) := fun k l => congrArg (D.app _)
    (Prod.ext (SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl)
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl))
  have htop : IsIso (cofiberShapeHom D 0 0 1 0) := by
    have : IsIso i.inv.hom₁ := inferInstanceAs (IsIso (Triangle.π₁.map i.inv))
    have : IsIso i.hom.hom₂ := inferInstanceAs (IsIso (Triangle.π₂.map i.hom))
    have e : i.inv.hom₁ ≫ i.hom.hom₂ = (hD.triangle φ).mor₁ :=
      (congrArg (i.inv.hom₁ ≫ ·) ((Category.id_comp _).symm.trans i.hom.comm₁)).trans
        (conj_id_cancel _ (congrArg TriangleMorphism.hom₁ i.inv_hom_id))
    change IsIso (hD.triangle φ).mor₁
    rw [← e]
    exact IsIso.comp_isIso' ‹_› ‹_›
  have hZ : IsZero (hD.triangle φ).obj₃ := by
    have hl := isZero_hoObj hD.isZero_lower
    have hbot := isIso_homMk_bottom (cofiberShapeSquare D 2) hD.isPushout_left (by
      rw [homMk_eq_conj_of_edge_eq ((unitSquareEdge 0 0 1 0).map (cofiberShapeSquare D 2))
        ((cofiberShapeEdge 0 0 1 0).map D) ?_ (hv 0 0) (hv 1 0)]
      · exact IsIso.comp_isIso' (eqToIso (congrArg hoObj (hv 0 0))).isIso_hom
          (IsIso.comp_isIso' htop (eqToIso (congrArg hoObj (hv 1 0)).symm).isIso_hom)
      · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
    exact hl.of_iso (eqToIso (congrArg hoObj (hv 1 1)).symm ≪≫ (@asIso _ _ _ _ _ hbot).symm ≪≫
      eqToIso (congrArg hoObj (hv 0 1)))
  have hZ' : IsZero Z := hZ.of_iso (Triangle.π₃.mapIso i)
  have e : contractibleTriangle X ≅ Triangle.mk (𝟙 X) g h :=
    Triangle.isoMk (contractibleTriangle X) (Triangle.mk (𝟙 X) g h) (Iso.refl X) (Iso.refl X)
      ((isZero_zero _).iso hZ') ((Category.comp_id _).trans (Category.id_comp _).symm)
      (hZ'.eq_of_tgt _ _) ((isZero_zero _).eq_of_src _ _)
  exact ⟨D, hD, ⟨e ≪≫ i⟩⟩

end InfinityCat
