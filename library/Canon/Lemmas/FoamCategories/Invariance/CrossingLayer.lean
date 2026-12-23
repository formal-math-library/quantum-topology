/-
The layer of a crossing and the complexes without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.KilledCarrier
import Canon.Lemmas.FoamCategories.Invariance.ShiftComposite
import Canon.Lemmas.FoamCategories.Link.StageWeight
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# The layer of a crossing

A crossing of the strands `x`, `y` has as complex the Rickard complex shifted by `c` in
homological and quantum degree.  Shifts that add up to zero cancel in horizontal composites, and
the complex of the layer is the image of the shifted complex without unbounded weights.

## Main results

* `FoamCat.killedShifted`: a complex shifted in both degrees.
* `FoamCat.nonempty_hcompComplex_killedShifted`: opposite shifts cancel.
* `FoamCat.IsFoamation.nonempty_layerComplex_cross`: the layer of a crossing.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex Diagram.Layered

noncomputable section

namespace FoamCat

section Shift

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- Homological shifts that add up to zero cancel in a horizontal composite. -/
theorem nonempty_hcompComplex_shiftHomComplex {a b c : B} (K : BoundedHomComplex a b)
    (L : BoundedHomComplex b c) {s t : ℤ} (hst : s + t = 0) :
    Nonempty ((hcompComplex (shiftHomComplex K s) (shiftHomComplex L t)).1 ≅
      (hcompComplex K L).1) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have hall : ∀ (K' : BoundedHomComplex a b) (L' : BoundedHomComplex b c),
      CochainComplex.HasMapBifunctor K'.1 L'.1 (precomposing a b c) :=
    fun K' L' => hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  have := hall K L
  have := hall K (shiftHomComplex L t)
  exact ⟨CochainComplex.mapBifunctorShift₁Iso K.1 (shiftHomComplex L t).1 (precomposing a b c) s ≪≫
    (shiftFunctor _ s).mapIso
      (CochainComplex.mapBifunctorShift₂Iso K.1 L.1 (precomposing a b c) t) ≪≫
    (shiftFunctorCompIsoId _ t s (by omega)).app _⟩

/-- Functors of the factors that do not change the horizontal composites of 1-morphisms do not
change those of complexes. -/
theorem nonempty_hcompComplex_restrict {a b c : B} (F₁ : (a ⟶ b) ⥤ (a ⟶ b))
    (F₂ : (b ⟶ c) ⥤ (b ⟶ c)) [F₁.Additive] [F₂.Additive]
    (e : restrictBifunctor F₁ F₂ (precomposing a b c) ≅ precomposing a b c)
    (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (hK : ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1).IsBounded)
    (hL : ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.1).IsBounded) :
    Nonempty ((hcompComplex ⟨_, hK⟩ ⟨_, hL⟩).1 ≅ (hcompComplex K L).1) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) hK hL
  have := hasMapBifunctor_of_isBounded (restrictBifunctor F₁ F₂ (precomposing a b c)) K.2 L.2
  exact ⟨mapBifunctorMapComplexIso (ComplexShape.up ℤ) _ _ _ K.1 L.1 ≪≫
    mapBifunctorIsoOfNatIso (ComplexShape.up ℤ) e K.1 L.1⟩

end Shift

variable {k : Type u} [Field k] {n m : ℕ}

/-- A complex shifted by `t` in homological and in quantum degree. -/
def killedShifted {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) (t : ℤ) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  shiftHomComplex
    ⟨((killedShiftFunctor (k := k) n lam mu t).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1,
      K.2.subset fun _ hp hz => hp ((killedShiftFunctor (k := k) n lam mu t).map_isZero hz)⟩ t

/-- **Opposite shifts cancel in a horizontal composite.** -/
theorem nonempty_hcompComplex_killedShifted {lam mu nu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
    (L : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)) {s t : ℤ}
    (hst : s + t = 0) :
    Nonempty ((hcompComplex (killedShifted K s) (killedShifted L t)).1 ≅
      (hcompComplex K L).1) := by
  obtain ⟨e⟩ := nonempty_hcompComplex_shiftHomComplex
    (⟨((killedShiftFunctor (k := k) n lam mu s).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1,
      K.2.subset fun _ hp hz => hp ((killedShiftFunctor (k := k) n lam mu s).map_isZero hz)⟩ :
        BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
    (⟨((killedShiftFunctor (k := k) n mu nu t).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.1,
      L.2.subset fun _ hp hz => hp ((killedShiftFunctor (k := k) n mu nu t).map_isZero hz)⟩ :
        BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)) hst
  obtain ⟨f⟩ := nonempty_hcompComplex_restrict (killedShiftFunctor (k := k) n lam mu s)
    (killedShiftFunctor n mu nu t) (killedUnshiftIso lam mu nu hst) K L
    (K.2.subset fun _ hp hz => hp ((killedShiftFunctor (k := k) n lam mu s).map_isZero hz))
    (L.2.subset fun _ hp hz => hp ((killedShiftFunctor (k := k) n mu nu t).map_isZero hz))
  exact ⟨e ≪≫ f⟩

variable {s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **The layer of a crossing** is the image of the shifted Rickard complex. -/
theorem IsFoamation.nonempty_layerComplex_cross (h : IsFoamation n Φ) (x y : Strand n)
    (over : Bool) (p q : List (Strand n)) (hp : p.length < 2 * s - 1)
    (hμ : glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) =
      stageWeight s (p ++ [y, x] ++ q)) :
    Nonempty ((layerComplex Φ h.additive h.rickardBounded (p, Piece.cross x y over, q)).1 ≅
      (h.killedImage (killedShifted (killedRickard (k := k) n ⟨p.length, hp⟩
        (stageWeight s (p ++ [x, y] ++ q)) (stageWeight s (p ++ [y, x] ++ q)) hμ over)
          (crossingShift x y over))).1) := by
  have hadd := completedFunctor_additive Φ h.additive
  have key : ∀ (lam mu : Fin (2 * s) → ℤ) (i : Fin (2 * s - 1)) (hμ : glReflect i lam = mu),
      Nonempty (((completedFunctor Φ lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (glCrossingComplex (k := k) x y over i lam mu) ≅
        (h.killedImage (killedShifted (killedRickard (k := k) n i lam mu hμ over)
          (crossingShift x y over))).1) := by
    intro lam mu i hμ
    subst hμ
    unfold glCrossingComplex
    rw [dif_pos rfl]
    have := h.killedHomFunctor_additive lam (glReflect i lam)
    refine ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun a b _ => ?_⟩
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact ((h.killedHomFunctor lam (glReflect i lam)).map_units_smul
        (r := (crossingShift x y over).negOnePow) (R := ℤ) _).trans
      ((completedFunctor Φ lam (glReflect i lam)).map_units_smul
        (r := (crossingShift x y over).negOnePow) (R := ℤ) _).symm
  obtain ⟨e⟩ := key _ _ ⟨p.length, hp⟩ hμ
  refine ⟨eqToIso ?_ ≪≫ e⟩
  show ((completedFunctor Φ _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (glLayerComplex s (p, Piece.cross x y over, q)) = _
  refine congrArg _ ?_
  show (if hp : p.length < 2 * s - 1 then glCrossingComplex (k := k) x y over ⟨p.length, hp⟩ _ _
    else _) = _
  rw [dif_pos hp]
  rfl

end FoamCat

end
