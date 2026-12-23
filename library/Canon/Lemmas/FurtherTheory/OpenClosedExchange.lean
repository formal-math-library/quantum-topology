/-
Braidings of the open-closed cobordism category carry each summand to the other side.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Bordism.OpenClosed.Monoidal
import Canon.Lemmas.OpenClosedBordism.ExchangeClass
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedBordism.WordObjects
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# What every braiding of the open-closed cobordism category does to the components

Every one-manifold bounds a cobordism from the empty one. Naturality with respect to such a
cobordism decides on which side of the target the components of a braiding come out: a component
of one summand never comes out among those of the other summand.

## Main results

* `FurtherTheory.nonempty_hom_from_empty`: every one-manifold bounds.
* `FurtherTheory.braiding_not_joins_of_naturality`: the components of any braiding.
-/

open CategoryTheory MonoidalCategory CompactOrientedCurve OpenClosedBordism
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- A morphism from the empty one-manifold to the one-manifold of every sequence: discs and half
discs side by side. -/
theorem nonempty_hom_from_empty_ofSeq :
    ∀ l : List (Fin 2), Nonempty (𝟙_ CompactOrientedCurve ⟶ ofSeq l)
  | [] => ⟨𝟙 (𝟙_ CompactOrientedCurve)⟩
  | a :: l => by
    obtain ⟨g⟩ := nonempty_hom_from_empty_ofSeq l
    have d : Nonempty (𝟙_ CompactOrientedCurve ⟶ ofFin a) := by
      match a with
      | 0 => exact ⟨Hom.mk disc⟩
      | 1 => exact ⟨Hom.mk halfDisc⟩
    obtain ⟨d⟩ := d
    exact ⟨(λ_ (𝟙_ CompactOrientedCurve)).inv ≫ (d ⊗ₘ g)⟩

/-- Every compact oriented one-manifold bounds a cobordism from the empty one. -/
theorem nonempty_hom_from_empty (X : CompactOrientedCurve) :
    Nonempty (OpenClosedBordism CompactOrientedCurve.empty X) := by
  obtain ⟨l, ⟨e⟩⟩ := X.nonempty_iso_ofSeq
  obtain ⟨g⟩ := nonempty_hom_from_empty_ofSeq l
  obtain ⟨W, -⟩ := Hom.exists_rep (g ≫ e.hom : 𝟙_ CompactOrientedCurve ⟶ X)
  exact ⟨W⟩

/-- No path in a disjoint union of two surfaces joins a point of the first to one of the second. -/
theorem not_joined_sum {A B C D : CompactOrientedCurve} (W : OpenClosedBordism A B)
    (W' : OpenClosedBordism C D) (a : W.carrier) (b : W'.carrier) :
    ¬ Joined (Sum.inr b : (W.sum W').carrier) (Sum.inl a) := fun ⟨γ⟩ => by
  have hc : IsClopen (Set.range (Sum.inr : W'.carrier → W.carrier ⊕ W'.carrier)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  obtain ⟨z, hz⟩ := (isPreconnected_range γ.continuous).subset_isClopen hc
    ⟨_, ⟨0, γ.source⟩, ⟨b, rfl⟩⟩ ⟨1, γ.target⟩
  exact Sum.inr_ne_inl (hz : Sum.inr z = Sum.inl a)

/-- In any braiding of the category under disjoint union no component runs from a point of the
first summand to a point of the second summand: the two summands change sides. -/
theorem braiding_not_joins_of_naturality (B : BraidedCategory CompactOrientedCurve)
    {X Y : CompactOrientedCurve} {V : OpenClosedBordism (X.sum Y) (Y.sum X)}
    (h : Hom.mk V = (B.braiding X Y).hom) (x : X.carrier) (y : Y.carrier) :
    ¬ Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inl y)) := by
  obtain ⟨W⟩ := nonempty_hom_from_empty Y
  let g : 𝟙_ CompactOrientedCurve ⟶ Y := Hom.mk W
  let φ := (sumEmpty X).trans (emptySum X).symm
  have hφ := (preserves_sumEmpty X).diffeomorph_trans (preserves_emptySum X).diffeomorph_symm
  have e : (X ◁ g) ≫ (B.braiding X Y).hom =
      Hom.mk ((W.sum (cylinder X)).relabelIn φ hφ) := by
    let := B
    refine (BraidedCategory.braiding_naturality_right X g).trans ?_
    rw [braiding_tensorUnit_right]
    exact (congrArg (fun u => Hom.comp u (Hom.mk (W.sum (cylinder X))))
      (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans (Hom.ofDiffeo_comp_mk _ φ hφ)
  rw [← h] at e
  have e' : Hom.mk (glue ((cylinder X).sum W) V) = Hom.mk ((W.sum (cylinder X)).relabelIn φ hφ) :=
    (Hom.mk_comp_mk (isGluing_glue ((cylinder X).sum W) V)).symm.trans e
  intro j
  refine not_joined_sum W (cylinder X) (W.outEnd y) ((cylinder X).inEnd x)
    (((Hom.mk_eq_mk_iff.1 e').joined_iff (Sum.inl x) (Sum.inl y)).1 ?_)
  obtain ⟨-, hin, hout⟩ := isGluing_glue ((cylinder X).sum W) V
  suffices t : Joined (glueInl ((cylinder X).sum W) V (Sum.inl ((cylinder X).inEnd x)))
      (glueInr ((cylinder X).sum W) V (V.outEnd (Sum.inl y))) from
    ⟨t.somePath.cast (hin (Sum.inl x)).symm (hout (Sum.inl y)).symm⟩
  have j₁ : Joined ((cylinder X).inEnd x) ((cylinder X).outEnd x) := by
    have h0 : (cylinder X).inEnd x = ((⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1), x) :=
      Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl
    have h1 : (cylinder X).outEnd x = ((⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1), x) :=
      Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl
    have : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    rw [h0, h1]
    exact ⟨(PathConnectedSpace.somePath _ _).prod (Path.refl x)⟩
  have s : glueInl ((cylinder X).sum W) V (Sum.inl ((cylinder X).outEnd x)) =
      glueInr ((cylinder X).sum W) V (V.inEnd (Sum.inl x)) :=
    (glueInl_eq_glueInr_iff _ _ _ _).2
      ⟨Sum.inl x, (((cylinder X).sum W).outCollar_zero (Sum.inl x : (X.sum Y).carrier)).symm,
        (V.inCollar_zero (Sum.inl x : (X.sum Y).carrier)).symm⟩
  refine Joined.trans ?_ ⟨(j.somePath.map (GluedSpace.continuous_inr :
    Continuous (glueInr ((cylinder X).sum W) V)))⟩
  rw [← s]
  exact ⟨j₁.somePath.map ((GluedSpace.continuous_inl :
    Continuous (glueInl ((cylinder X).sum W) V)).comp continuous_inl)⟩

end FurtherTheory

end
