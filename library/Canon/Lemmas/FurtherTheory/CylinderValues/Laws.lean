/-
The laws of the values of homology cylinders, from the functor which the values form.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorMap
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackSeries

/-!
# The laws of the values of homology cylinders

When the values of the normalised LMO invariant form a functor, every homology cylinder has exactly
one, the value of a stack is the composite of the values and that of the product is the identity.
In the parts without struts the product has the empty diagram, and the composite is the sum over the
gluings of some legs `i⁺` of the lower factor to legs `i⁻` of the upper one.

## Main results

* `FurtherTheory.CylinderValues.yPart_id`.
* `FurtherTheory.CylinderValues.component_yPart_comp`.
* `FurtherTheory.CylinderValues.existsUnique_of_functor`.
* `FurtherTheory.CylinderValues.isLMOValue_mul_of_functor`.
* `FurtherTheory.CylinderValues.isLMOValue_identity_of_functor`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open CategoryTheory FiniteTypeFoundations FiniteTypeFoundations.CylinderLie StrandChord

/-! ### The parts without struts -/

section

variable {g : ℕ}

/-- **The identity without its struts is the empty diagram.** -/
theorem yPart_id (g : ℕ) : JacobiSeries.yPart ℚ _ (TsA.id ℚ g).1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.yPart, GradedCompletion.component_mapL, TsA.keepY_component_id,
    GradedCompletion.component_one]

/-- A stack has no struts. -/
theorem keepY_stackGlue (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    DiagramSpace.keepY _ (DiagramSpace.stackGlue x y) = DiagramSpace.stackGlue x y := by
  have h : ∀ z z' : DiagramSpace ℚ (Fin g ⊕ Fin g), DiagramSpace.keepY _
      (DiagramSpace.recolour ℚ Sum.inl (DiagramSpace.keepY _ z) *
        DiagramSpace.recolour ℚ (Sum.inr : _ → (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))
          (DiagramSpace.keepY _ z')) =
      DiagramSpace.recolour ℚ Sum.inl (DiagramSpace.keepY _ z) *
        DiagramSpace.recolour ℚ Sum.inr (DiagramSpace.keepY _ z') := fun z z' => by
    rw [← DiagramSpace.keepY_recolour, ← DiagramSpace.keepY_recolour, DiagramSpace.keepY_mul]
  rw [DiagramSpace.stackGlue_apply, DiagramSpace.keepY_recolour, ← h x y,
    DiagramSpace.keepY_glueExp]

/-- The projections to a degree and to the diagrams without struts commute. -/
theorem keepY_degreeProj {C : Type} (n : ℕ) (x : DiagramSpace ℚ C) :
    DiagramSpace.keepY C (DiagramSpace.degreeProj n x) =
      DiagramSpace.degreeProj n (DiagramSpace.keepY C x) := by
  refine LinearMap.congr_fun (f := (DiagramSpace.keepY C).comp (DiagramSpace.degreeProj n))
    (g := (DiagramSpace.degreeProj n).comp (DiagramSpace.keepY C))
    (DiagramSpace.hom_ext fun m L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.degreeProj_of, DiagramSpace.keep_of]
  split_ifs <;> simp_all [DiagramSpace.keep_of, DiagramSpace.degreeProj_of]

/-- **Composition is stacking** for series with the struts of the identity: the term of degree `n`
of the composite without its struts is that of the stack of long enough truncations. -/
theorem component_yPart_comp (u v : TsA ℚ g g)
    (hu : u.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ u.1)
    (hv : v.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ v.1) {n M : ℕ} (hM : 4 * n < M) :
    GradedCompletion.component _ n (JacobiSeries.yPart ℚ _ (TsA.comp u v).1) =
      DiagramSpace.degreeProj n (DiagramSpace.stackGlue
        (JacobiSeries.truncation (JacobiSeries.yPart ℚ _ u.1) M)
        (JacobiSeries.truncation (JacobiSeries.yPart ℚ _ v.1) M)) := by
  have h (z : JacobiSeries ℚ (Fin g ⊕ Fin g)) : GradedCompletion.component _ n
      (JacobiSeries.yPart ℚ _ z) = DiagramSpace.keepY _ (GradedCompletion.component _ n z) := by
    rw [JacobiSeries.yPart, GradedCompletion.component_mapL]
  rw [h, TsA.component_comp_id_mul u v hu hv hM, keepY_degreeProj, keepY_stackGlue,
    JacobiSeries.truncation_yPart, JacobiSeries.truncation_yPart, DiagramSpace.stackGlue_apply,
    DiagramSpace.stackGlue_apply, DiagramSpace.keepY_keepY, DiagramSpace.keepY_keepY]

end

/-! ### The functor of the values -/

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (F : LCobQ ⥤ TsACat ℚ)
  (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
  (hval : ∀ (w v : LCobQ) (M : w ⟶ v)
    (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
      (NonAssocWord.length (v : NonAssocWord Unit))),
    IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
      F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm)
include hval

/-- The one value of a class. -/
theorem existsUnique_of_functor {g f : ℕ} {w v : NonAssocWord Unit} (hw : w.length = g)
    (hv : v.length = f) (c : LagrangianClass g f) : ∃! z : TsA ℚ g f, IsLMOValue Φ w v c.1 z := by
  subst hw hv
  have k₁ : ∀ {A A' B B' : TsACat ℚ} (e : A = A') (e' : B = B') (u : A ⟶ B),
      u = eqToHom e ≫ (eqToHom e.symm ≫ u ≫ eqToHom e') ≫ eqToHom e'.symm := by
    rintro A _ B _ rfl rfl u; simp
  have k₂ : ∀ {A A' B B' : TsACat ℚ} (e : A = A') (e' : B' = B) (u u' : A' ⟶ B'),
      eqToHom e ≫ u ≫ eqToHom e' = eqToHom e ≫ u' ≫ eqToHom e' → u = u' := by
    rintro A _ _ B rfl rfl u u' h; simpa using h
  refine ⟨eqToHom (hF w).symm ≫ F.map (X := (w : LCobQ)) (Y := (v : LCobQ)) c ≫ eqToHom (hF v),
    (hval w v c _).2 (k₁ (hF w) (hF v) _), fun z hz => k₂ (hF w) (hF v).symm _ _ ?_⟩
  exact ((hval w v c z).1 hz).symm.trans (k₁ (hF w) (hF v) _)

/-- **The value of a composite** is the composite of the values. -/
theorem isLMOValue_comp_of_functor {g h f : ℕ} {w x v : NonAssocWord Unit} (hw : w.length = g)
    (hx : x.length = h) (hv : v.length = f) {c : LagrangianClass g h} {d : LagrangianClass h f}
    {y : TsA ℚ g h} {z : TsA ℚ h f} (hy : IsLMOValue Φ w x c.1 y) (hz : IsLMOValue Φ x v d.1 z) :
    IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y) := by
  subst hw hx hv
  have k : ∀ {A A' B B' C C' : TsACat ℚ} (e : A = A') (e' : B = B') (e'' : C = C')
      (u : A' ⟶ B') (u' : B' ⟶ C'), (eqToHom e ≫ u ≫ eqToHom e'.symm) ≫
        (eqToHom e' ≫ u' ≫ eqToHom e''.symm) = eqToHom e ≫ (u ≫ u') ≫ eqToHom e''.symm := by
    rintro A _ B _ C _ rfl rfl rfl u u'; simp
  have hcomp : ∀ (w x v : LCobQ) (c : w ⟶ x) (d : x ⟶ v) y z,
      IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
      IsLMOValue Φ w v (c ≫ d).1 (TsA.comp z y) := fun w x v c d y z hy hz => by
    refine (hval w v (c ≫ d) _).2 ?_
    rw [F.map_comp, (hval w x c y).1 hy, (hval x v d z).1 hz]
    exact k (hF w) (hF x) (hF v) y z
  exact hcomp w x v c d y z hy hz

/-- The value of the product is the identity. -/
theorem isLMOValue_identity_of_functor {g : ℕ} {w : NonAssocWord Unit} (hw : w.length = g) :
    IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g) := by
  subst hw
  refine (hval w w (LagrangianClass.mk (Cobordism.identity _)
    (Cobordism.isLagrangian_identity _)) _).2 ?_
  refine (F.map_id w).trans ?_
  exact ((congrArg (eqToHom (hF w) ≫ ·) (Category.id_comp _)).trans
    (eqToHom_trans (hF w) (hF w).symm)).symm

/-- **Stacking goes to composition** for homology cylinders. -/
theorem isLMOValue_mul_of_functor {g : ℕ} {x y : Cylinder g} {u v : TsA ℚ g g}
    (hu : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u)
    (hv : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) y.1 v) :
    IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (x * y).1 (TsA.comp u v) :=
  isLMOValue_comp_of_functor F hF hval (length_word g) (length_word g) (length_word g)
    (c := lagClass y) (d := lagClass x) hv hu

end FurtherTheory.CylinderValues

end
