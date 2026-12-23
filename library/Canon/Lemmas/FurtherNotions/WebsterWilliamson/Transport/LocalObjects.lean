import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.ClosedDirectImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.OpenRestriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Inverse images and sections supported in a closed subset

The inverse image along the projection of a product with a normed space commutes with the derived
sections supported in a closed subset. The same is true for a map whose source is a retract, over
the target, of an open subset of such a product.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.PreservesLocal`: the inverse image preserves complexes without
  sections supported in a closed subset.
* `FurtherNotions.WebsterWilliamson.PreservesLocal.nonempty_iso`
* `FurtherNotions.WebsterWilliamson.preservesLocal_of_retract`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal Pretriangulated
open StatementNotions.WebsterWilliamson
open scoped unitInterval

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

variable (R) in
/-- The inverse image along `f` preserves complexes without derived sections supported in a closed
subset. -/
def PreservesLocal (f : X ⟶ Y) : Prop :=
  ∀ (C : Closeds Y) (E : DPlus R Y), IsZero ((supportPlus R C).obj E) →
    IsZero ((supportPlus R (C.preimage f.hom.continuous)).obj ((inverseImagePlus R f).obj E))

/-- A composite of maps with the property has it. -/
theorem PreservesLocal.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : PreservesLocal R f)
    (hg : PreservesLocal R g) : PreservesLocal R (f ≫ g) := fun C E h ↦
  (hf _ _ (hg C E h)).of_iso ((supportPlus R (C.preimage (f ≫ g).hom.continuous)).mapIso
    ((inverseImagePlusCompIso f g).app E).symm)

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The derived sections supported in a closed subset vanish for the direct images from its
complement. -/
theorem isZero_supportPlus_directImage (C : Closeds X)
    (E : DPlus R ((Opens.toTopCat X).obj C.compl)) :
    IsZero ((supportPlus R C).obj ((directImagePlus R C.compl.inclusion').obj E)) := by
  rw [IsZero.iff_id_eq_zero]
  have h := hasStalksIn_supportPlus C ((directImagePlus R C.compl.inclusion').obj E)
  exact (bijective_comp_supportPlusMap C h _).1 ((eq_zero_of_hasStalksIn C h _).trans
    (eq_zero_of_hasStalksIn C h _).symm)

/-- A triangulated functor that preserves complexes without derived sections supported in a closed
subset inverts, up to such sections, the maps from these sections. -/
theorem isIso_supportPlus_map (Q : DPlus R Y ⥤ DPlus R X) [Q.CommShift ℤ] [Q.IsTriangulated]
    {C : Closeds Y} {D : Closeds X}
    (hQ : ∀ E, IsZero ((supportPlus R C).obj E) → IsZero ((supportPlus R D).obj (Q.obj E)))
    (E : DPlus R Y) : IsIso ((supportPlus R D).map (Q.map ((supportPlusMap R C).app E))) := by
  let := (closedSections R D).rightDerivedPlusCommShift
  have := (closedSections R D).isTriangulated_rightDerivedFunctorPlus
  obtain ⟨δ, hT⟩ := exists_triangle_supportPlusMap C E
  exact (Triangle.isZero₃_iff_isIso₁ _ ((supportPlus R D).map_distinguished _
    (Q.map_distinguished _ hT))).1 (hQ _ (isZero_supportPlus_directImage C _))

/-- The inverse image commutes with the derived sections supported in a closed subset. -/
theorem PreservesLocal.nonempty_iso {f : X ⟶ Y} (hf : PreservesLocal R f) (C : Closeds Y)
    (E : DPlus R Y) : Nonempty ((inverseImagePlus R f).obj ((supportPlus R C).obj E) ≅
      (supportPlus R (C.preimage f.hom.continuous)).obj ((inverseImagePlus R f).obj E)) := by
  have h₁ := isIso_supportPlusMap (C.preimage f.hom.continuous)
    ((hasStalksIn_supportPlus C E).inverseImage f)
  have h₂ := isIso_supportPlus_map (inverseImagePlus R f) (hf C) E
  exact ⟨(@asIso _ _ _ _ _ h₁).symm ≪≫ @asIso _ _ _ _ _ h₂⟩

/-- An open embedding has the property. -/
theorem preservesLocal_of_isOpenEmbedding {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    PreservesLocal R j := fun C E h ↦
  (Functor.map_isZero (inverseImagePlus R j) h).of_iso ((RespectsClosed.supportIso
    (extendPlusAdjunction R hj) (respectsClosed_extend hj C)).app E).symm

/-- A map has the property if it has it after a map with a section. -/
theorem PreservesLocal.of_comp {i : Y ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} (hi : i ≫ f = 𝟙 Y)
    (h : PreservesLocal R (f ≫ g)) : PreservesLocal R g := fun C E hE ↦ by
  let D := C.preimage g.hom.continuous
  let T := (supportPlus R D).obj ((inverseImagePlus R g).obj E)
  let τ : T ⟶ (inverseImagePlus R g).obj E := (supportPlusMap R D).app _
  have hT : HasStalksInPlus (D : Set Y) T := hasStalksIn_supportPlus D _
  have h₁ : IsZero ((supportPlus R (D.preimage f.hom.continuous)).obj
      ((inverseImagePlus R f).obj ((inverseImagePlus R g).obj E))) :=
    (h C E hE).of_iso ((supportPlus R (D.preimage f.hom.continuous)).mapIso
      ((inverseImagePlusCompIso f g).app E))
  have h₂ : (inverseImagePlus R f).map τ = 0 := by
    obtain ⟨a, ha⟩ := (bijective_comp_supportPlusMap (D.preimage f.hom.continuous)
      (hT.inverseImage f) _).2 ((inverseImagePlus R f).map τ)
    exact ha.symm.trans ((congrArg (· ≫ _) (h₁.eq_of_tgt a 0)).trans zero_comp)
  have := faithful_of_retraction (F := inverseImagePlus R f) (inverseImagePlusSectionIso hi)
  have h₃ : τ = 0 := (inverseImagePlus R f).map_injective (h₂.trans (Functor.map_zero _ _ _).symm)
  rw [IsZero.iff_id_eq_zero]
  exact (bijective_comp_supportPlusMap D hT _).1
    ((Category.id_comp _).trans (h₃.trans zero_comp.symm))

/-- A map has the property if every point has small open neighbourhoods that map to an open subset
of the target so that the unit of inverse and direct image is invertible. -/
theorem preservesLocal_of_forall_exists_opens {p : X ⟶ Y}
    (hp : ∀ (x : X) (N : Opens X), x ∈ N → ∃ W ≤ N, x ∈ W ∧ ∃ (V : Opens Y)
      (r : (Opens.toTopCat X).obj W ⟶ (Opens.toTopCat Y).obj V),
        r ≫ V.inclusion' = W.inclusion' ≫ p ∧ IsIso (directImageAdjunction R r).unit) :
    PreservesLocal R p := fun C E hE ↦ by
  refine isZero_of_forall_exists_opens fun x N hx ↦ ?_
  obtain ⟨W, hWN, hxW, V, r, hr, hr'⟩ := hp x N hx
  refine ⟨W, hWN, hxW, _, r, ?_⟩
  have hW : IsOpenEmbedding W.inclusion' := W.isOpenEmbedding
  let C' := C.preimage V.inclusion'.hom.continuous
  have h₁ := preservesLocal_of_isOpenEmbedding (R := R) (j := V.inclusion') V.isOpenEmbedding C E hE
  have h₂ : (C.preimage p.hom.continuous).preimage W.inclusion'.hom.continuous =
      C'.preimage r.hom.continuous :=
    Closeds.ext (congrArg (fun f : (Opens.toTopCat X).obj W ⟶ Y ↦ f ⁻¹' (C : Set Y)) hr.symm)
  let i₁ := (RespectsClosed.supportIso (extendPlusAdjunction R hW)
    (respectsClosed_extend hW (C.preimage p.hom.continuous))).app ((inverseImagePlus R p).obj E)
  let i₂ := (RespectsClosed.supportIso (directImageAdjunction R r)
    (respectsClosed_inverseImagePlus r C')).app
      ((inverseImagePlus R r).obj ((inverseImagePlus R V.inclusion').obj E))
  rw [h₂] at i₁
  exact h₁.of_iso ((directImagePlus R r).mapIso (i₁ ≪≫ (supportPlus R _).mapIso
    ((inverseImagePlusSquareIso hr.symm).app E)) ≪≫ i₂ ≪≫ (supportPlus R C').mapIso
      ((asIso (directImageAdjunction R r).unit).app _).symm)

section Product

variable (N : Type u) [NormedAddCommGroup N] [NormedSpace ℝ N] [T2Space Y]

/-- The projection of a product with a normed space has the property. -/
theorem preservesLocal_fst :
    PreservesLocal R (TopCat.ofHom (ContinuousMap.fst : C(Y × N, Y))) := by
  refine preservesLocal_of_forall_exists_opens ?_
  rintro ⟨y, n⟩ O hO
  obtain ⟨V, B, hV, hB, hyV, hnB, hVB⟩ := isOpen_prod_iff.1 O.isOpen y n hO
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB n hnB
  let V' : Opens Y := ⟨V, hV⟩
  let W : Opens (TopCat.of (Y × N)) := ⟨V ×ˢ Metric.ball n ε, hV.prod Metric.isOpen_ball⟩
  refine ⟨W, (Set.prod_mono_right hεB).trans hVB, ⟨hyV, Metric.mem_ball_self hε⟩, V',
    TopCat.ofHom ⟨fun z : W ↦ (⟨z.1.1, z.2.1⟩ : V'), by fun_prop⟩, rfl, ?_⟩
  have : T2Space ((Opens.toTopCat (TopCat.of (Y × N))).obj W) := inferInstanceAs (T2Space W)
  refine isIso_unit_of_fibreHomotopy
    (s := TopCat.ofHom ⟨fun v : V' ↦ (⟨(v.1, n), v.2, Metric.mem_ball_self hε⟩ : W), by fun_prop⟩)
    rfl (TopCat.ofHom ⟨fun z : W × I ↦ (⟨(z.1.1.1, AffineMap.lineMap z.1.1.2 n (z.2 : ℝ)), z.1.2.1,
      (convex_ball n ε).lineMap_mem z.1.2.2 (Metric.mem_ball_self hε) z.2.2⟩ : W), ?_⟩) ?_ ?_ rfl
  · have h : Continuous fun z : W × I ↦ AffineMap.lineMap z.1.1.2 n (z.2 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    exact (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk h).subtype_mk _
  · refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ Subtype.ext (Prod.ext rfl ?_))
    exact AffineMap.lineMap_apply_zero _ _
  · refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ Subtype.ext (Prod.ext rfl ?_))
    exact AffineMap.lineMap_apply_one _ _

variable {N}

/-- A map has the property if its source is a retract, over the target, of an open subset of the
product of the target and a normed space. -/
theorem preservesLocal_of_retract (h : X ⟶ Y) (A : Opens (Y × N)) (ι : C(X, N)) (ρ : C(A, X))
    (hA : ∀ x, (h x, ι x) ∈ A) (hρ : ∀ x, ρ ⟨(h x, ι x), hA x⟩ = x) (hh : ∀ a, h (ρ a) = a.1.1) :
    PreservesLocal R h := by
  let j : TopCat.of A ⟶ TopCat.of (Y × N) := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := A.isOpen.isOpenEmbedding_subtypeVal
  have h₁ := (preservesLocal_of_isOpenEmbedding (R := R) hj).comp (preservesLocal_fst N)
  have h₂ : j ≫ TopCat.ofHom ContinuousMap.fst = TopCat.ofHom ρ ≫ h :=
    TopCat.hom_ext (ContinuousMap.ext fun a ↦ (hh a).symm)
  rw [h₂] at h₁
  let i : X ⟶ TopCat.of A := TopCat.ofHom ⟨fun x ↦ ⟨(h x, ι x), hA x⟩, by fun_prop⟩
  have hi : i ≫ TopCat.ofHom ρ = 𝟙 X := TopCat.hom_ext (ContinuousMap.ext hρ)
  exact h₁.of_comp hi

end Product

end FurtherNotions.WebsterWilliamson
