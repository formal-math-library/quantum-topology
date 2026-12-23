import Canon.Lemmas.FurtherTheorems.TangleHypothesis.HomotopyClasses
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.StrictFamilies

/-!
# The evaluation of coherent transformations

Let `F` and `G` be diagrams of simplicial sets over the multi-indices.  The space of coherent
transformations from `F` to `G` has an evaluation, a coherent transformation from its product with
`F` to `G` that sends a cell `Z` and an element `a` to the value of `Z` at `a`.  The functors from
an `(∞, n)`-category `E` to the space are the coherent transformations from the product of `F` with
`E` to `G`, and the identity of the space corresponds to the evaluation.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.evaluationFamily P F G`: the evaluation.
* `FurtherTheorems.TangleHypothesis.classesIso_id`: it is the identity of the space.
* `FurtherTheorems.TangleHypothesis.exists_equiv_coherentHom_id`,
  `FurtherTheorems.TangleHypothesis.exists_equiv_coherentHom`: the universal property in the homotopy
  categories.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Checks.DiagramLocalization (IsReplete)
open Checks.FunctorSpace (directionSpace transformations)
open Published3.VogtTheorem (levelwise)

namespace FurtherTheorems.TangleHypothesis

section

variable {n : ℕ} {D : Type} [SmallCategory D] (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ)
  (F G : D ⥤ SSet.{u})

instance : IsIso (ofCellDiagram P F G) := NatIso.isIso_of_isIso_app _

/-- The evaluation of a coherent transformation at an element: the universal coherent transformation
out of the product of `F` with the space of coherent transformations from `F` to `G`. -/
noncomputable def evaluationFamily : coherentNat (F ⊗ (P ⋙ coherentHom P F G)) G _⦋0⦌ :=
  (coherentNat.precomp (F ◁ Functor.whiskerLeft P (inv (ofCellDiagram P F G))) G).app _
    ((representsDirection (P ⋙ toCells n) F G).family (𝟙 _))

/-- The evaluation at a cell evaluates it at the identity of its multi-index. -/
theorem evaluationFamily_apply {m : ℕ} (τ : ComposableArrows D m) {Δ : SimplexCategoryᵒᵖ}
    (a : (F.obj τ.left).obj Δ) (Z : ((coherentHom P F G).obj (P.obj τ.left)).obj Δ)
    (t : (Δ[m] : SSet.{u}).obj Δ) (v : (Δ[0] : SSet.{u}).obj Δ) :
    ((evaluationFamily P F G).1 m τ).app Δ ⟨⟨a, Z⟩, t, v⟩ =
      (Z.1 m τ).app Δ ⟨⟨a, ULift.up (Quot.mk _ (𝟙 (P.obj τ.left).unop))⟩, t, genericSimplex Δ⟩ := by
  let j := ofCellDiagram P F G
  let k := P.obj τ.left
  obtain ⟨Y, rfl⟩ : ∃ Y, (j.app k).app Δ Y = Z := ⟨((inv j).app k).app Δ Z,
    congrArg (fun m : coherentHom P F G ⟶ _ => (m.app k).app Δ Z) (IsIso.inv_hom_id j)⟩
  have h : ((inv j).app k).app Δ ((j.app k).app Δ Y) = Y :=
    congrArg (fun m : toCells n ⋙ directionSpace (P ⋙ toCells n) F G ⟶ _ => (m.app k).app Δ Y)
      (IsIso.hom_inv_id j)
  refine (congrArg (fun y : (directionSpace (P ⋙ toCells n) F G).obj _ |>.obj Δ =>
    (y.1 m τ).app Δ ⟨⟨a, ULift.up (𝟙 _)⟩, t, genericSimplex Δ⟩) h).trans ?_
  exact congrArg (fun i => (Y.1 m τ).app Δ ⟨⟨a, ULift.up i⟩, t, genericSimplex Δ⟩)
    ((toCells n).map_id k).symm

/-- The value of a composite of natural bijections and their inverses. -/
theorem exists_comp_apply {I : Type*} [Category* I] {T₀ T₁ T₂ T₃ T₄ T₅ T₆ T₇ T₈ : I ⥤ Type u}
    {φ : T₀ ≅ T₈} {a : T₁ ≅ T₀} {b : T₁ ≅ T₂} {c : T₃ ≅ T₂} {d : T₃ ≅ T₄} {e : T₅ ≅ T₄}
    {f : T₆ ≅ T₅} {g : T₇ ≅ T₆} {h : T₇ ≅ T₈}
    (hφ : φ = a.symm ≪≫ b ≪≫ c.symm ≪≫ d ≪≫ e.symm ≪≫ f.symm ≪≫ g.symm ≪≫ h) (i : I)
    (x : T₀.obj i) : ∃ x₁ x₃ x₇, φ.hom.app i x = h.hom.app i x₇ ∧
      a.hom.app i x₁ = x ∧ c.hom.app i x₃ = b.hom.app i x₁ ∧
        e.hom.app i (f.hom.app i (g.hom.app i x₇)) = d.hom.app i x₃ := by
  subst hφ
  refine ⟨_, _, _, rfl, a.inv_hom_id_app_apply i x, c.inv_hom_id_app_apply i _, ?_⟩
  exact (congrArg (fun y => e.hom.app i (f.hom.app i y)) (g.inv_hom_id_app_apply i _)).trans
    ((congrArg (fun y => e.hom.app i y) (f.inv_hom_id_app_apply i _)).trans
      (e.inv_hom_id_app_apply i _))

variable {P F G}

/-- The passage to the coherent transformations out of the products, step by step. -/
theorem classesIso_apply (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hP : ∀ i k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ coherentHom P F G))
    (E : InftyNCat.{u} n) (x : SSet.π₀ (coherentNat E.obj (coherentHom P F G))) :
    ∃ x₁ x₃ x₇,
      (classesIso hG hP).hom.app (op E) x =
        SSet.mapπ₀ (coherentNat.precomp (F ◁ Functor.whiskerLeft P (toCobar.app E.obj)) G) x₇ ∧
      SSet.mapπ₀ (coherentNat.precomp (toCobar.app E.obj) (coherentHom P F G)) x₁ = x ∧
      SSet.mapπ₀ (coherentNat.postcomp _ (ofCellDiagram P F G)) x₃ =
        SSet.mapπ₀ (coherentNat.precomp ((ranRestrict (toCells n)).app E.obj)
          (coherentHom P F G)) x₁ ∧
      SSet.mapπ₀ (coherentNat.postcomp _ (ranUnit (toCells n)
        (directionSpace (P ⋙ toCells n) F G)))
          (SSet.mapπ₀ ((representsDirection (P ⋙ toCells n) F G).transpose _)
            (SSet.mapπ₀ (coherentNat.precomp (F ◁ Functor.whiskerLeft P
              ((ranRestrict (toCells n)).app E.obj)) G) x₇)) =
          SSet.mapπ₀ ((representsRan (toCells n) _).transpose
            ((ranFunctor (toCells n)).obj E.obj)) x₃ :=
  have h := exists_comp_apply (φ := classesIso hG hP) rfl (op E) x
  h

/-- **The identity of the space of coherent transformations is its evaluation.** -/
theorem classesIso_id (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hb : IsCompleteNFoldSegal (coherentHom P F G)) :
    (classesIso hG hb.1.2).hom.app (op ⟨coherentHom P F G, hb⟩)
      (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _))) = SSet.π₀.mk (evaluationFamily P F G) := by
  obtain ⟨x₁, x₃, x₇, hx, h₁, h₃, h₅⟩ := classesIso_apply hG hb.1.2 ⟨coherentHom P F G, hb⟩
    (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)))
  have h₄ := precomp_ranUnitOver (toCells n) (ofCellDiagram P F G)
    (fun _ => isWeakEquivalence_of_isIso _) (fun _ => coherentNat.kanComplex_of_kanComplex hG)
    (fun _ => coherentNat.kanComplex_of_kanComplex hG) h₁ h₃
  have h₆ := precomp_eq_family (ofCellDiagram P F G) hG (isWeakEquivalence_ranUnit hG hb.1.2)
    ((congrArg _ h₅).trans h₄)
  refine hx.trans (Eq.trans ?_ (congrArg (SSet.mapπ₀ (coherentNat.precomp
    (F ◁ Functor.whiskerLeft P (inv (ofCellDiagram P F G))) G)) h₆))
  have e : coherentNat.precomp (F ◁ Functor.whiskerLeft P (ofCellDiagram P F G)) G ≫
      coherentNat.precomp (F ◁ Functor.whiskerLeft P (inv (ofCellDiagram P F G))) G = 𝟙 _ := by
    rw [← coherentNat.precomp_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp, IsIso.inv_hom_id, Functor.whiskerLeft_id',
      MonoidalCategory.whiskerLeft_id, coherentNat.precomp_id]
  rw [← SSet.mapπ₀_comp_apply, e, SSet.mapπ₀_id_apply]

end

/-- **The evaluation is universal**: the isomorphism classes of functors to the space of coherent
transformations are those of maps out of the products, naturally in strict functors, and the
identity goes to the evaluation. -/
theorem exists_equiv_coherentHom_id {n : ℕ} {D : Type} [SmallCategory D] {C H₁ H₂ : Type*}
    [Category* C] [Category* H₁] [Category* H₂] (L₁ : InftyNCat.{u} n ⥤ H₁)
    [L₁.IsLocalization ((levelwise _).inverseImage (toSpaces n))] {U : C ⥤ D ⥤ SSet.{u}}
    (L₂ : C ⥤ H₂) {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F : D ⥤ SSet.{u}} {b : C}
    (hG : ∀ d, SSet.KanComplex ((U.obj b).obj d))
    (e₂ : ∀ a, (L₂.obj a ⟶ L₂.obj b) ≃ SSet.π₀ (coherentNat (U.obj a) (U.obj b)))
    (he₂ : ∀ {a a' : C} (g : a ⟶ a') (m : L₂.obj a' ⟶ L₂.obj b),
      e₂ a (L₂.map g ≫ m) = SSet.mapπ₀ (coherentNat.precomp (U.map g) (U.obj b)) (e₂ a' m))
    (hb : IsCompleteNFoldSegal (coherentHom P F (U.obj b))) {T : InftyNCat.{u} n ⥤ C}
    (j : T ⋙ U ≅ toSpaces n ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj P ⋙ tensorLeft F) :
    ∃ e : ∀ E, (L₁.obj E ⟶ L₁.obj ⟨_, hb⟩) ≃ (L₂.obj (T.obj E) ⟶ L₂.obj b),
      (∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (m : L₁.obj E' ⟶ L₁.obj ⟨_, hb⟩),
        e E (L₁.map f ≫ m) = L₂.map (T.map f) ≫ e E' m) ∧
      e₂ _ (e ⟨_, hb⟩ (𝟙 _)) = SSet.mapπ₀ (coherentNat.precomp (j.hom.app ⟨_, hb⟩) _)
        (SSet.π₀.mk (evaluationFamily P F (U.obj b))) := by
  obtain ⟨e₁, he, he₁⟩ := Checks.DiagramLocalization.exists_equiv isReplete_toSpaces L₁ ⟨_, hb⟩
  obtain ⟨c, hc⟩ : ∃ c : (toSpaces n).op ⋙ transformations (coherentHom P F (U.obj b)) ⋙
      SSet.π₀Functor ≅ (T ⋙ U).op ⋙ transformations (U.obj b) ⋙ SSet.π₀Functor,
      c.hom.app (op ⟨_, hb⟩) (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _))) =
        SSet.mapπ₀ (coherentNat.precomp (j.hom.app ⟨_, hb⟩) _)
          (SSet.π₀.mk (evaluationFamily P F (U.obj b))) := by
    obtain ⟨c', hc'⟩ : ∃ c' : (toSpaces n).op ⋙ transformations (coherentHom P F (U.obj b)) ⋙
        SSet.π₀Functor ≅ (toSpaces n ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj P ⋙
          tensorLeft F).op ⋙ transformations (U.obj b) ⋙ SSet.π₀Functor,
        c'.hom.app (op ⟨_, hb⟩) (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _))) =
          SSet.π₀.mk (evaluationFamily P F (U.obj b)) :=
      ⟨classesIso hG hb.1.2, classesIso_id hG hb⟩
    exact ⟨c' ≪≫ Functor.isoWhiskerRight (NatIso.op j) (transformations (U.obj b) ⋙
      SSet.π₀Functor), congrArg (SSet.mapπ₀ (coherentNat.precomp (j.hom.app ⟨_, hb⟩) _)) hc'⟩
  refine ⟨fun E => (e₁ E).trans ((c.app (op E)).toEquiv.trans (e₂ _).symm), fun {E E'} f m => ?_,
    ?_⟩
  · refine (e₂ _).injective (((e₂ _).apply_symm_apply _).trans (Eq.trans ?_ (he₂ _ _).symm))
    refine Eq.trans ?_ (congrArg _ ((e₂ _).apply_symm_apply _).symm)
    exact (congrArg (c.hom.app (op E)) (he₁ f m)).trans
      (NatTrans.naturality_apply c.hom f.op (e₁ E' m))
  · refine ((e₂ _).apply_symm_apply _).trans ?_
    have h : e₁ _ (𝟙 _) = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 (coherentHom P F (U.obj b)))) :=
      (congrArg (e₁ _) (L₁.map_id _).symm).trans (he (𝟙 _))
    exact (congrArg (c.hom.app (op ⟨_, hb⟩)) h).trans hc

/-- **The universal property of the space of coherent transformations**: the isomorphism classes of
functors to it are those of maps out of the products, naturally in strict functors. -/
theorem exists_equiv_coherentHom {n : ℕ} {D : Type} [SmallCategory D] {C H₁ H₂ : Type*}
    [Category* C] [Category* H₁] [Category* H₂] (L₁ : InftyNCat.{u} n ⥤ H₁)
    [L₁.IsLocalization ((levelwise _).inverseImage (toSpaces n))] {U : C ⥤ D ⥤ SSet.{u}} [U.Full]
    [U.Faithful] (hU : IsReplete U) (L₂ : C ⥤ H₂) [L₂.IsLocalization ((levelwise D).inverseImage U)]
    {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F : D ⥤ SSet.{u}} {b : C}
    (hb : IsCompleteNFoldSegal (coherentHom P F (U.obj b))) {T : InftyNCat.{u} n ⥤ C}
    (j : T ⋙ U ≅ toSpaces n ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj P ⋙ tensorLeft F) :
    ∃ e : ∀ E, (L₁.obj E ⟶ L₁.obj ⟨_, hb⟩) ≃ (L₂.obj (T.obj E) ⟶ L₂.obj b),
      ∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (m : L₁.obj E' ⟶ L₁.obj ⟨_, hb⟩),
        e E (L₁.map f ≫ m) = L₂.map (T.map f) ≫ e E' m := by
  obtain ⟨e₂, -, he₂⟩ := Checks.DiagramLocalization.exists_equiv hU L₂ b
  obtain ⟨e, he, -⟩ := exists_equiv_coherentHom_id L₁ L₂ (hU.kanComplex b) e₂ he₂ hb j
  exact ⟨e, he⟩

end FurtherTheorems.TangleHypothesis
