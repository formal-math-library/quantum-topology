import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Truth values of the objects of a topological category

A property of the objects of a topological category that is inherited along morphisms is a map from
the operadic nerve to truth values.

## Main results

* `FurtherTheory.GluedHomology.exists_isColimitCocone_nerveCocone_ofInvariant_iff`: when this map
  sends a cocone of objects to a colimit cocone.
* `FurtherTheory.GluedHomology.isCoCartesianEdge_ofInvariant_false_app`: the void property is a
  symmetric monoidal functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FurtherTheory.GluedHomology

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The map of a property that is inherited along morphisms sends a cocone of objects to a colimit
cocone of truth values exactly if its vertex has the property only if a member of the diagram has
it. -/
theorem exists_isColimitCocone_nerveCocone_ofInvariant_iff
    (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f)) (Q : C → Prop)
    (hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Q X → Q Y) {J : Type (u + 1)} [Category.{u} J] {G : J ⥤ C}
    (c : Limits.Cocone G) (j₀ : J) :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        nerveCocone c ≫ ofNerveUnderlying (hC := hC) hinj ≫ (underlying (proj U hC)).ι ≫
          ofInvariant Q hQ ∧ IsColimitCocone h x) ↔
      (Q c.pt → ∃ j, Q (G.obj j)) := by
  have hR : (nerveCocone c ≫ ofNerveUnderlying (hC := hC) hinj ≫ (underlying (proj U hC)).ι ≫
      ofInvariant Q hQ) ≫ PropFam.proj = SSet.const (NFin.pt 1) := by
    simp only [Category.assoc]
    rw [ofInvariant_comp_proj, fibre_ι_comp, comp_const, comp_const]
  have key : ∀ h : nerve J ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        nerveCocone c ≫ ofNerveUnderlying (hC := hC) hinj ≫ (underlying (proj U hC)).ι ≫
          ofInvariant Q hQ →
      ∀ k : (nerve J) _⦋0⦌, (PropFam.val ((ι₀ ≫ h).app _ k) ↔ Q (G.obj (nerveEquiv k))) ∧
        (PropFam.val ((ι₁ ≫ h).app _ k) ↔ Q c.pt) := by
    intro h he k
    have e₀ : ((ι₀ ≫ h).app _ k).1 =
        (ofInvariant Q hQ).app _ (pt U hC (G.obj (nerveEquiv k))) := by
      have := congrArg (fun φ => φ.app (op ⦋0⦌) k) (congrArg (fun φ => ι₀ ≫ φ) he)
      simp only [ι₀_nerveCocone_assoc] at this
      exact Eq.trans this (congrArg (fun v => (ofNerveUnderlying (hC := hC) hinj ≫
          (underlying (proj U hC)).ι ≫ ofInvariant Q hQ).app (op ⦋0⦌) v)
        (ComposableArrows.ext₀ rfl :
          (CategoryTheory.nerveMap G).app (op ⦋0⦌) k = nerveEquiv.symm (G.obj (nerveEquiv k))))
    have e₁ : ((ι₁ ≫ h).app _ k).1 = (ofInvariant Q hQ).app _ (pt U hC c.pt) := by
      have := congrArg (fun φ => φ.app (op ⦋0⦌) k) (congrArg (fun φ => ι₁ ≫ φ) he)
      simp only [ι₁_nerveCocone_assoc] at this
      exact this
    exact ⟨(iff_of_eq (congrArg PropFam.val (Subtype.ext e₀))).trans
      (val_ofInvariant_app_pt Q hQ _ (e₀ ▸ Subtype.property _)),
      (iff_of_eq (congrArg PropFam.val (Subtype.ext e₁))).trans
      (val_ofInvariant_app_pt Q hQ _ (e₁ ▸ Subtype.property _))⟩
  obtain ⟨k₀⟩ : Nonempty ((nerve J) _⦋0⦌) := ⟨nerveEquiv.symm j₀⟩
  constructor
  · rintro ⟨h, x, he, hcol⟩ hM
    obtain ⟨hx, hsup⟩ := (PropFam.isColimitCocone_iff h x).1 hcol
    have hv := (key h he k₀).2.2 hM
    rw [hx, SSet.const_app_vertex] at hv
    obtain ⟨k, hk⟩ := hsup hv
    exact ⟨_, (key h he k).1.1 hk⟩
  · intro hex
    let h := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
    have he : h ≫ (underlying PropFam.proj.{u + 1}).ι = _ := Subcomplex.lift_ι _ _
    refine ⟨h, (ι₁ ≫ h).app _ k₀, he,
      (PropFam.isColimitCocone_iff h _).2 ⟨PropFam.hom_ext fun k => ?_, fun hv => ?_⟩⟩
    · rw [SSet.const_app_vertex]
      exact (key h he k).2.trans (key h he k₀).2.symm
    · obtain ⟨j, hj⟩ := hex ((key h he k₀).2.1 hv)
      exact ⟨nerveEquiv.symm j, (key h he _).1.2 hj⟩

/-- The map of the void property sends all edges to coCartesian edges of truth values. -/
theorem isCoCartesianEdge_ofInvariant_false_app (e : (OperadicNerve U hC) _⦋1⦌) :
    IsCoCartesianEdge PropFam.proj.{u + 1}
      ((ofInvariant (U := U) (hC := hC) (fun _ => False) fun _ _ _ h => h).app _ e) := by
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  rw [ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun _ h => h.elim

end FurtherTheory.GluedHomology

end
