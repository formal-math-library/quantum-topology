/-
Foam homology of a shifted complex.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.ShiftLinear
import Canon.Lemmas.FoamCategories.Comparison.ComponentComplexes
import Canon.Lemmas.FoamCategories.Comparison.ScalarComparison
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral

/-!
# Foam homology of a shifted complex

* `FurtherTheory.FoamComparison.nonempty_homology_op_shift`: a contravariant functor on the dual of
  a shifted complex.
* `FurtherTheory.FoamComparison.nonempty_dualFoamHomology_shift`: shifting a complex of 1-morphisms
  of `gl_m` in both degrees shifts the homology of its dual complex of foams.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory Limits PresentedBicategory KacMoody
  HomologicalComplex FoamCat

noncomputable section

namespace FurtherTheory.FoamComparison

/-- The homology of the image of the dual of a shifted complex. -/
theorem nonempty_homology_op_shift {C : Type*} [Category C] [Preadditive C] {R : Type u}
    [CommRing R] (G : Cᵒᵖ ⥤ ModuleCat.{w} R) [G.Additive] (K : CochainComplex C ℤ) (a i : ℤ) :
    Nonempty (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence C).functor.obj (Opposite.op
          ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) a).obj K)))).homology i ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K))).homology (i - a)) := by
  let M := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K))
  let M' := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence C).functor.obj (Opposite.op
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) a).obj K)))
  obtain ⟨e⟩ := nonempty_homology_offsetComplex M (-a) i
  let φ : ∀ p, M'.X p ≅ (offsetComplex M (-a)).X p := fun p =>
    (a * p).negOnePow • G.mapIso (K.XIsoOfEq (show -(p + -a) = -p + a by ring)).op
  have hφ : ∀ p p', (ComplexShape.up ℤ).Rel p p' →
      (φ p).hom ≫ (offsetComplex M (-a)).d p p' = M'.d p p' ≫ (φ p').hom := by
    intro p p' hp
    have key : ∀ {A B A' B' : ModuleCat.{w} R} (f : A ⟶ A') (g : B ⟶ B') (d' : A' ⟶ B')
        (d : A ⟶ B) (r t t' : ℤˣ), r = t * t' → f ≫ d' = d ≫ g →
        (r • f) ≫ d' = (t • d) ≫ (t' • g) := by
      rintro A B A' B' f g d' d _ t t' rfl h
      simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h, mul_smul]
      exact smul_comm _ _ _
    have hd : M'.d p p' = a.negOnePow • G.map (K.d (-p' + a) (-p + a)).op :=
      (congrArg G.map (op_zsmul (k := (a.negOnePow : ℤ)) (f := K.d (-p' + a) (-p + a)))).trans
        G.map_zsmul
    rw [hd]
    refine key _ _ _ _ _ _ _ ?_ ?_
    · obtain rfl : p + 1 = p' := hp
      rw [← Int.negOnePow_add, mul_add, mul_one, add_left_comm, Int.negOnePow_add,
        Int.negOnePow_even (a + a) ⟨a, rfl⟩, mul_one]
    · change G.map (K.XIsoOfEq _).hom.op ≫ G.map (K.d (-(p' + -a)) (-(p + -a))).op =
        G.map (K.d (-p' + a) (-p + a)).op ≫ G.map (K.XIsoOfEq _).hom.op
      rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, d_comp_XIsoOfEq_hom,
        XIsoOfEq_hom_comp_d]
  exact ⟨(homologyFunctor _ _ i).mapIso (Hom.isoOfComponents φ hφ) ≪≫ e⟩

variable {k : Type u} [Field k] {n m : ℕ}

/-- The quantum shift of a shifted identity. -/
theorem nonempty_killedShiftFunctor_unit (lam : Fin m → ℤ) (a t : ℤ) :
    Nonempty ((killedShiftFunctor (k := k) n lam lam t).obj (killedWord n [] lam lam rfl a) ≅
      killedWord n [] lam lam rfl (a + t)) := by
  obtain ⟨e⟩ := nonempty_killedWord_comp (k := k) (n := n) [] [] lam lam lam rfl rfl rfl a t
  exact ⟨(killedShiftFunctorIso lam lam t).app _ ≪≫ e⟩

/-- Composing the opposite of an additive functor with an additive functor. -/
theorem additive_op_comp {C D E : Type*} [Category C] [Category D] [Category E] [Preadditive C]
    [Preadditive D] [Preadditive E] (S : C ⥤ D) [S.Additive] (F : Dᵒᵖ ⥤ E) [F.Additive] :
    (S.op ⋙ F).Additive :=
  inferInstance

/-- A contravariant functor that kills a map kills the isomorphic ones. -/
theorem map_op_eq_zero_of_iso {D E : Type*} [Category D] [Category E] [Preadditive E]
    (F : Dᵒᵖ ⥤ E) {X Y X' Y' : D} (e : X ≅ Y) (e' : X' ≅ Y') (g : X ⟶ X')
    (h : F.map (e.inv ≫ g ≫ e'.hom).op = 0) : F.map g.op = 0 := by
  rw [show g = e.hom ≫ (e.inv ≫ g ≫ e'.hom) ≫ e'.inv by simp, op_comp, op_comp, F.map_comp,
    F.map_comp, h, comp_zero, zero_comp]

/-- The homology of the dual of the image of a complex. -/
theorem nonempty_homology_op_map {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {R : Type u} [CommRing R] (S : C ⥤ D) [S.Additive] (F : Dᵒᵖ ⥤ ModuleCat.{w} R)
    [F.Additive] [(S.op ⋙ F).Additive] (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    (e : L ≅ (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (i : ℤ) :
    Nonempty (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence D).functor.obj (Opposite.op L))).homology i ≅
      (((S.op ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K))).homology i) :=
  ⟨(homologyFunctor _ _ i).mapIso
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      ((CochainComplex.opEquivalence D).functor.mapIso e.symm.op ≪≫ (opComplexMapIso S K).symm) ≪≫
      Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
        (Category.id_comp _).trans (Category.comp_id _).symm)⟩

/-- Shifting a complex in both degrees shifts the homology of its dual complex of foams. -/
theorem nonempty_dualFoamHomology_shift {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (h : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (hs : HasScalarEnd k n (eraseZeros (labels lam)))
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    (K K' : BoundedHomComplex (completedObj Φ lam) (completedObj Φ lam))
    (L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam)) (a t : ℤ)
    (e : HomotopyEquiv K.1 (h.killedImage L).1)
    (e' : HomotopyEquiv K'.1 (h.killedImage
      (shiftHomComplex (hcompComplex L (killedUnitComplex lam t)) a)).1) (i j : ℤ) :
    Nonempty (dualFoamHomology (a := Φ.obj (glWeight k lam)) K'.1 i j ≃ₗ[k]
      dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 (i - a) (j + t)) := by
  let S := killedShiftFunctor (k := k) n lam lam t
  let F : (killedWeight (k := k) n lam ⟶ killedWeight n lam)ᵒᵖ ⥤ ModuleCat.{u} k :=
    h.foamsTo lam j
  have : F.Additive := h.foamsTo_additive lam j
  have : (S.op ⋙ F).Additive := additive_op_comp S F
  obtain ⟨e₁⟩ := h.nonempty_dualFoamHomology_iso K' _ e' i j
  obtain ⟨e₂⟩ := nonempty_homology_op_shift F (hcompComplex L (killedUnitComplex lam t)).1 a i
  obtain ⟨e₃⟩ := nonempty_homology_op_map S F L.1 _ (hcompComplexSingleIso L _ ≪≫
    (NatIso.mapHomologicalComplex (killedShiftFunctorIso lam lam t).symm
      (ComplexShape.up ℤ)).app L.1) (i - a)
  have eS : ∀ s, Nonempty (F.obj (Opposite.op (killedWord (k := k) n [] lam lam rfl (s + t))) ≅
      (S.op ⋙ F).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl s))) := fun s => by
    obtain ⟨e⟩ := nonempty_killedShiftFunctor_unit (k := k) (n := n) lam s t
    exact ⟨F.mapIso e.op⟩
  have hG : ∀ ⦃s s' : ℤ⦄, s ≠ s' → ∀ f : killedWord (k := k) n [] lam lam rfl s ⟶
      killedWord n [] lam lam rfl s', (S.op ⋙ F).map f.op = 0 := by
    intro s s' hne f
    obtain ⟨e⟩ := nonempty_killedShiftFunctor_unit (k := k) (n := n) lam s t
    obtain ⟨e'⟩ := nonempty_killedShiftFunctor_unit (k := k) (n := n) lam s' t
    exact map_op_eq_zero_of_iso F e e' (S.map f)
      (h.foamsTo_map_eq_zero hb hs j (fun he => hne (by omega)) _)
  obtain ⟨e₄⟩ := h.nonempty_homology_of_scalar hb hs htop (S.op ⋙ F)
    (fun X Z r f => by
      change F.map (S.map (r • f)).op = r • F.map (S.map f).op
      rw [killedShiftFunctor_map_smul]
      exact h.foamsTo_map_smul lam j _ _ r (S.map f)) hG (fun _ : Unit => j + t)
    (fun s => by
      obtain ⟨e⟩ := eS s
      by_cases hst : j + t = -s
      · obtain ⟨e'⟩ := h.nonempty_foamsTo_unit hb hs j
        have : Unique {b : Unit // j + t = -s} := ⟨⟨⟨(), hst⟩⟩, fun _ => rfl⟩
        rw [show s + t = -j by omega] at e
        exact ⟨(e'.trans e.toLinearEquiv).symm.trans (LinearEquiv.funUnique _ k k).symm⟩
      · have : Subsingleton (F.obj (Opposite.op (killedWord (k := k) n [] lam lam rfl (s + t)))) :=
          h.subsingleton_foamsTo_unit hb hs j (s + t) fun he => hst (by omega)
        have := e.toLinearEquiv.symm.toEquiv.subsingleton
        have : IsEmpty {b : Unit // j + t = -s} := ⟨fun b => hst b.2⟩
        exact ⟨LinearEquiv.ofSubsingleton _ _⟩) K L e (i - a)
  exact ⟨((e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv.trans e₄).trans
    (LinearEquiv.funUnique Unit k _)⟩

end FurtherTheory.FoamComparison

end
