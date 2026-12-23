import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport

/-!
# Values of sheaves at the ends of an edge of points

A quasi-coherent sheaf has a module at every simplicial point, and its values at the ends of an
edge of simplicial points over a map of algebras differ by base change along that map.

## Main definitions and results

* `FurtherTheorems.PerfectStacks.fibreEdge φ`: a map of algebras as an edge, at one position.
* `FurtherTheorems.PerfectStacks.areNaturallyEquivalent_evalFibre`: values at the ends of an edge.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheorems.PerfectStacks

/-- The values at the ends of an edge of coCartesian sections with a fixed parameter differ by any
functor associated to the image of the edge. -/
theorem areNaturallyEquivalent_coCartesianSectionsEval {K T X S L : SSet.{u}} {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {g : K ⊗ T ⟶ S} {t : T _⦋0⦌}
    {i : L ⟶ (coCartesianSections q g : SSet.{u})}
    (hi : i ≫ coCartesianSectionsProj q g = SSet.const t) {v w : K _⦋0⦌} (ε : SSet.Edge v w)
    {s s' : S _⦋0⦌} {f : SSet.Edge s s'} (hf : g.app _ (ε.edge, T.σ 0 t) = f.edge)
    {F : (fibre q s : SSet.{u}) ⟶ fibre q s'} (hF : IsAssociatedFunctor q f F)
    {a : L ⟶ (fibre q s : SSet.{u})} (ha : a ≫ (fibre q s).ι = i ≫ coCartesianSectionsEval q g v)
    {b : L ⟶ (fibre q s' : SSet.{u})}
    (hb : b ≫ (fibre q s').ι = i ≫ coCartesianSectionsEval q g w) :
    AreNaturallyEquivalent (a ≫ F) b := by
  let j := i ≫ (coCartesianSections q g).ι ≫ fst _ _
  let h := lift (snd _ _ ≫ yonedaEquiv.symm ε.edge) (fst _ _) ≫ MonoidalClosed.uncurry j
  have hend : ∀ {v}, lift (SSet.const v) (𝟙 _) ≫ MonoidalClosed.uncurry j =
      i ≫ coCartesianSectionsEval q g v := fun {v} => by
    rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]
  have h₀ : ι₀ ≫ h = a ≫ (fibre q s).ι := by
    rw [comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, ι₀_fst, ε.src_eq, hend, ha]
  have h₁ : ι₁ ≫ h = b ≫ (fibre q s').ι := by
    rw [comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, ι₁_fst, ε.tgt_eq, hend, hb]
  refine hF.areNaturallyEquivalent_comp_of_transformation hq (h := h) ⟨?_, fun x => ?_⟩ h₀ h₁
  · have hj : MonoidalClosed.uncurry j ≫ q = K ◁ (i ≫ coCartesianSectionsProj q g) ≫ g := by
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
        coCartesianSectionsFamily_comp, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
    rw [Category.assoc, hj, hi, lift_whiskerLeft_assoc, comp_const,
      ← comp_const (snd L Δ[1]), ← comp_lift, Category.assoc]
    refine congrArg (snd _ _ ≫ ·) ((Equiv.eq_symm_apply _).2 ((yonedaEquiv_comp _ _).trans ?_))
    rw [← hf]
    exact congrArg (g.app _) (Prod.ext (yonedaEquiv.apply_symm_apply ε.edge)
      (const_app_one (A := Δ[1]) t _))
  · have hx := (i.app _ x).2.2 (𝟙 _) ε.edge
    rw [op_id, CategoryTheory.Functor.map_id] at hx
    have hh : h = j ▷ Δ[1] ≫ evalAtEdge X ε := by
      rw [evalAtEdge, comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_fst]
      change _ ≫ MonoidalClosed.uncurry j = _
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc]
    rw [hh, lift_whiskerRight_assoc, const_comp, component_evalAtEdge]
    exact hx

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- A map of simplicial algebras, at one position, as an edge of the base of the family. -/
abbrev fibreEdge (φ : A ⟶ B) : SSet.Edge (fibreVertex A) (fibreVertex B) :=
  SSet.Edge.map (X := nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}))
    (nerve.edgeMk (show (A, FinPtd.of.{u + 1} 1) ⟶ (B, FinPtd.of.{u + 1} 1) from (φ, 𝟙 _)))
    (nerveBase k)

/-- **The values of sheaves at the ends of an edge of points** differ by base change along the map
of algebras of the edge. -/
theorem areNaturallyEquivalent_evalFibre {Y : Prestack k}
    {y y' : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
    (hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm A)
    (hy' : (simplicialPointsOf.algebra Y).app _ y' = nerveEquiv.symm B) {φ : A ⟶ B}
    (hε : (simplicialPointsOf.algebra Y).app _ ε.edge = (nerve.edgeMk φ).edge)
    {F : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) (fibreVertex B)}
    (hF : IsAssociatedFunctor (simplicialModuleFamilyProj k) (fibreEdge φ) F) :
    AreNaturallyEquivalent (evalFibre y hy ≫ F) (evalFibre y' hy') :=
  areNaturallyEquivalent_coCartesianSectionsEval
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1 (i := (QC Y).ι) (t := NFin.pt.{u + 1} 1)
    (fibre_ι_comp _ _) ε (Prod.ext (hε.trans (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl))) hF (Subcomplex.lift_ι _ _)
    (Subcomplex.lift_ι _ _)

end FurtherTheorems.PerfectStacks

end
