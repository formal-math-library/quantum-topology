import Canon.Lemmas.HigherCat.LabelledRows
import Canon.Lemmas.InfinityCat.NerveConstCocone
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Fintype.Lattice

/-!
# Colimits in the rows with labelled equalities

The degeneracies from the row at `0` keep the colimits of simplicial objects, which are colimits
of constant diagrams of connected shape.  They do not keep coproducts of two copies of a positive
number, although the natural numbers have all binary suprema and addition preserves them: in the
row `[1]` two labels out of the two copies need not agree.

## Main results

* `HigherCat.isCompatibleRows_labelledRows`
* `HigherCat.isCompatibleWithColimitsOfShape_labelledRows_pair`
* `HigherCat.not_preservesColimitsOfShape_labelledRows_pair`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Every map between nerves of linear orders preserves the colimits of a shape with finitely
many vertices, but at least one: the supremum is one of the values. -/
theorem preservesColimitsOfShape_nerve_of_finite {K : SSet.{0}} [Finite (K _⦋0⦌)]
    [Nonempty (K _⦋0⦌)] {P P' : Type} [LinearOrder P] [LinearOrder P'] (G : nerve P ⟶ nerve P') :
    PreservesColimitsOfShape K G := by
  intro h x hx
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨h₁, hlub⟩ := (isColimitCocone_nerve_iff h a).1 hx
  obtain ⟨g, rfl⟩ : ∃ g, nerveMap g = G := ⟨_, nerveMap_functorOfNerveMap G⟩
  rw [show (nerveMap g).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (g.obj a) from
    nerveMap_app_mk₀ g a]
  refine (isColimitCocone_nerve_iff _ (g.obj a)).2 ⟨?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap g) h₁).trans
      ((const_comp _ _).trans (congrArg SSet.const (nerveMap_app_mk₀ g a))))
  · obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k : K _⦋0⦌ =>
      nerveEquiv ((ι₀ ≫ h).app (op ⦋0⦌) k)
    have ha : a = nerveEquiv ((ι₀ ≫ h).app (op ⦋0⦌) k₀) := hlub.unique
      (IsGreatest.isLUB ⟨⟨k₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hk₀ k⟩)
    refine IsGreatest.isLUB ⟨⟨k₀, ?_⟩, ?_⟩
    · rw [ha]
      rfl
    · rintro _ ⟨k, rfl⟩
      rw [ha]
      exact leOfHom (g.map (homOfLE (hk₀ k)))

namespace LabFam

/-- A constant cocone on a diagram of families stays a colimit cocone in the families with
labels: every functor preserves the colimits of simplicial objects in the numbers. -/
theorem preservesColimitsOfShape_fibreNat {C : Type} [Category.{0} C] (g : ℕ ⥤ C) :
    PreservesColimitsOfShape (NDelta.{0} 1) (nerveMap g) := by
  intro h x hx
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  have k₀ : (NDelta.{0} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨h₁, hlub⟩ := (isColimitCocone_nerve_iff h a).1 hx
  have hp := eq_const_nerve_of_joined nonempty_edge_NDelta_one k₀ (ι₀ ≫ h)
  have : Nonempty ((NDelta.{0} 1) _⦋0⦌) := ⟨k₀⟩
  have hval : (fun k : (NDelta.{0} 1) _⦋0⦌ => nerveEquiv ((ι₀ ≫ h).app _ k)) =
      fun _ => nerveEquiv ((ι₀ ≫ h).app _ k₀) := funext fun k => congrArg nerveEquiv
    ((congrArg (fun φ : NDelta.{0} 1 ⟶ nerve ℕ => φ.app (op ⦋0⦌) k) hp).trans
      (const_app_vertex _ k))
  rw [hval, Set.range_const] at hlub
  have h₀ : ι₀ ≫ h = SSet.const (nerveEquiv.symm a) :=
    hp.trans (congrArg SSet.const ((nerveEquiv.symm_apply_apply _).symm.trans
      (congrArg nerveEquiv.symm (isLUB_singleton.unique hlub))))
  have hh : h = SSet.const (nerveEquiv.symm a) := nerve_hom_ext_of_isThin fun w => by
    refine Eq.trans ?_ (const_app_vertex _ w).symm
    obtain hw | hw := prod_stdSimplex_one_vertex w
    · rw [hw]
      exact (congrArg (fun φ : NDelta.{0} 1 ⟶ nerve ℕ => φ.app (op ⦋0⦌) w.1) h₀).trans
        (const_app_vertex _ _)
    · rw [hw]
      exact (congrArg (fun φ : NDelta.{0} 1 ⟶ nerve ℕ => φ.app (op ⦋0⦌) w.1) h₁).trans
        (const_app_vertex _ _)
  rw [hh]
  refine (congrArg (IsColimitCocone · _) (const_comp _ _)).mpr ?_
  exact isColimitCocone_const_nerve _ k₀ fun k => nonempty_edge_NDelta_one _ _

/-- Without labels every map between fibres over `{*, 1}` preserves the colimits of a shape
with finitely many vertices, but at least one. -/
theorem preservesColimitsOfShape_fibre_of_finite {A : Type} [AddCommMonoid A] [Subsingleton A]
    {K : SSet.{0}} [Finite (K _⦋0⦌)] [Nonempty (K _⦋0⦌)] {Z W : NFin.{0} _⦋0⦌}
    (hZ : Z = NFin.pt 1) (hW : W = NFin.pt 1)
    (G : (fibre (proj A) Z : SSet.{0}) ⟶ fibre (proj A) W) : PreservesColimitsOfShape K G := by
  subst hZ hW
  have h := (preservesColimitsOfShape_nerve_of_finite (K := K)
    ((fibreNatIso (A := A)).hom ≫ G ≫ fibreNatIso.inv)).iso_comp_iso
      (fibreNatIso (A := A)).symm (fibreNatIso (A := A))
  simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using h

/-- A map of labels on the fibres over `{*, 1}`. -/
noncomputable def fibreLabelMap {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) :
    (fibre (proj A) (NFin.pt 1) : SSet.{0}) ⟶ fibre (proj B) (NFin.pt 1) :=
  (fibreIso 1).inv ≫ nerveMap (mapFibre φ 1) ≫ (fibreIso 1).hom

/-- The map of labels on the fibres is that of all families. -/
theorem fibreLabelMap_ι {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) :
    fibreLabelMap φ ≫ (fibre (proj B) (NFin.pt 1)).ι =
      (fibre (proj A) (NFin.pt 1)).ι ≫ nerveMap (mapLab φ) := by
  refine (cancel_epi (fibreIso (A := A) 1).hom).1 ?_
  rw [fibreLabelMap, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Without labels in the source, a map of labels keeps the colimits of simplicial objects. -/
theorem preservesColimitsOfShape_fibreLabelMap {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    [Subsingleton A] (φ : A →+ B) :
    PreservesColimitsOfShape (NDelta.{0} 1) (fibreLabelMap φ) := by
  obtain ⟨g, hg⟩ : ∃ g, nerveMap g = (fibreNatIso (A := A)).hom ≫
      (fibreIso 1).inv ≫ nerveMap (mapFibre φ 1) :=
    ⟨_, nerveMap_functorOfNerveMap _⟩
  have h := (preservesColimitsOfShape_fibreNat g).iso_comp_iso
    (fibreNatIso (A := A)).symm (fibreIso 1)
  rw [hg] at h
  simpa only [fibreLabelMap, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] using h

end LabFam

end InfinityCat

namespace HigherCat

open InfinityCat LabFam

/-- The functor of the degeneracy of the rows on the single numbers. -/
noncomputable def underlyingLabelMap (l : Fin 1 → SimplexCategory) :
    (underlying (labelledRows.app (op (zeroIndex 1))) : SSet.{0}) ⟶
      (underlying (labelledRows.app (op l)) : SSet.{0}) :=
  fibreLabelMap (Differences.restrict (toZero l 0))

/-- It is induced by the degeneracy of the rows. -/
theorem underlyingLabelMap_ι (l : Fin 1 → SimplexCategory) :
    underlyingLabelMap l ≫ (underlying (labelledRows.app (op l))).ι =
      (underlying (labelledRows.app (op (zeroIndex 1)))).ι ≫
        labelledRowsFunctor.map (toZero l).op :=
  fibreLabelMap_ι (Differences.restrict (toZero l 0))

/-- Simplicial objects of the row at `0` have their colimits in every row. -/
theorem isCompatibleRows_labelledRows : IsCompatibleRows (NDelta.{0} 1) labelledRows := by
  have : Subsingleton (Differences ((zeroIndex 1) 0)) := Differences.subsingleton_zero
  exact ⟨isCompatibleWithColimitsOfShape_proj, fun l =>
    ⟨underlyingLabelMap l, underlyingLabelMap_ι l, preservesColimitsOfShape_fibreLabelMap _⟩⟩

/-- The symmetric monoidal 2-category of labelled equalities is compatible with geometric
realizations. -/
theorem isCompatibleWithColimitsGamma_labelledCells :
    IsCompatibleWithColimitsGamma (m := 1) (NDelta.{0} 1) labelledCells :=
  ⟨_, labelledRows, ⟨fun _ => isSymmetricMonoidal_proj, labelledCells, labelledCells, 𝟙 _, 𝟙 _,
    isAlgRows_labelledCells, fun _ _ => ⟨isWeakEquivalence_id _, isWeakEquivalence_id _⟩⟩,
    isCompatibleRows_labelledRows⟩

/-- The numbers have binary suprema and addition preserves them: the row at `0` is compatible
with the colimits of pairs. -/
theorem isCompatibleWithColimitsOfShape_labelledRows_pair :
    IsCompatibleWithColimitsOfShape (nerve (Discrete (Fin 2))) (𝟙 NFin.{0})
      (labelledRows.app (op (zeroIndex 1))) := by
  have : Subsingleton (Differences ((zeroIndex 1) 0)) := Differences.subsingleton_zero
  refine ⟨fun Y hY => ?_, fun n Xs Y X e f he hf i V G _ => ?_⟩
  · obtain rfl : Y = NFin.pt 1 := hY
    exact ((hasColimitsOfShape_nerve_nerve_iff (J := Discrete (Fin 2)) (D := ℕ)).2
      inferInstance).of_iso fibreNatIso
  · have hX : X i = NFin.pt 1 :=
      (e i).tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) (he i).1).trans (NFin.rho n i).tgt_eq)
    have hY : Y = NFin.pt 1 :=
      f.tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) hf).trans (NFin.fold n).tgt_eq)
    have : Finite ((nerve (Discrete (Fin 2))) _⦋0⦌) := Finite.of_equiv _ nerveEquiv.symm
    have : Nonempty ((nerve (Discrete (Fin 2))) _⦋0⦌) := ⟨nerveEquiv.symm ⟨0⟩⟩
    exact preservesColimitsOfShape_fibre_of_finite hX hY G

/-- In the row `[1]` the coproduct of two copies of `1` in the numbers is no coproduct. -/
theorem not_preservesColimitsOfShape_labelledRows_pair :
    ¬ PreservesColimitsOfShape (nerve (Discrete (Fin 2))) (underlyingLabelMap fun _ => ⦋1⦌) := by
  intro h
  have h' := h.iso_comp_iso (fibreIso (A := Differences ((zeroIndex 1) 0)) 1)
    (fibreIso (A := Differences ⦋1⦌) 1).symm
  simp only [underlyingLabelMap, fibreLabelMap, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc] at h'
  have hP := (preservesColimitsOfShape_nerve_nerveMap_iff _).1 h'
  let x₀ : Fibre (Differences ((zeroIndex 1) 0)) 1 := ⟨fun _ => 1⟩
  let c : Cofan fun _ : Fin 2 => x₀ := Cofan.mk x₀ fun _ => 𝟙 x₀
  have hle : ∀ {y : Fibre (Differences ((zeroIndex 1) 0)) 1} (f g : x₀ ⟶ y), f = g :=
    fun f g => Subtype.ext (hom_ext (f.2.trans g.2.symm)
      (haveI := Differences.subsingleton_zero; Subsingleton.elim _ _))
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s => s.inj 0) (fun s j => hle _ _)
    fun s m _ => hle _ _
  have hx := isColimitOfPreserves
    (mapFibre (Differences.restrict (toZero (fun _ : Fin 1 => ⦋1⦌) 0)) 1) hc
  let one : Differences ⦋1⦌ := ⟨fun i j => ((j : ℕ) : ℤ) - (i : ℕ),
    fun i j p => by rw [sub_add_sub_cancel'], fun i j h => sub_nonneg.2 (by exact_mod_cast h)⟩
  let x : Fibre (Differences ⦋1⦌) 1 := ⟨fun _ => 1⟩
  let labelled (D : Differences ⦋1⦌) : x ⟶ x :=
    ⟨⟨some, fun b => (congrFun (SumFam.push_some x.mem) b).le, fun _ => D, fun b hb =>
      absurd ⟨congrFun (SumFam.push_some x.mem) b, one_ne_zero⟩ hb⟩, rfl⟩
  let s : Cocone (Discrete.functor (fun _ : Fin 2 => x₀) ⋙
      mapFibre (Differences.restrict (toZero (fun _ : Fin 1 => ⦋1⦌) 0)) 1) :=
    ⟨x, Discrete.natTrans fun j => labelled (if j.as = 0 then one else 0)⟩
  have h₀ := hx.fac s ⟨0⟩
  have h₁ := hx.fac s ⟨1⟩
  have he : ∀ j, ((mapFibre (Differences.restrict (toZero (fun _ : Fin 1 => ⦋1⦌) 0)) 1).mapCocone
      c).ι.app j = 𝟙 x := fun j => Subtype.ext (hom_ext rfl (funext fun _ => map_zero _))
  rw [he] at h₀ h₁
  replace h₀ := (Category.id_comp _).symm.trans h₀
  replace h₁ := (Category.id_comp _).symm.trans h₁
  have hl := congrArg (fun f : x ⟶ x => (f.1.lab 0).1 0 1) (h₀.symm.trans h₁)
  change ((if (0 : Fin 2) = 0 then one else 0 : Differences ⦋1⦌).1 0 1 : ℤ) =
    (if (1 : Fin 2) = 0 then one else 0 : Differences ⦋1⦌).1 0 1 at hl
  simp [one] at hl

/-- The rows are not compatible with the colimits of pairs, although the row at `0` is. -/
theorem not_isCompatibleRows_labelledRows_pair :
    ¬ IsCompatibleRows (nerve (Discrete (Fin 2))) labelledRows := by
  rintro ⟨-, h⟩
  obtain ⟨G, hG, hP⟩ := h fun _ => ⦋1⦌
  obtain rfl : G = underlyingLabelMap fun _ => ⦋1⦌ :=
    (cancel_mono (underlying (labelledRows.app (op fun _ => ⦋1⦌))).ι).1
      (hG.trans (underlyingLabelMap_ι _).symm)
  exact not_preservesColimitsOfShape_labelledRows_pair hP

end HigherCat
