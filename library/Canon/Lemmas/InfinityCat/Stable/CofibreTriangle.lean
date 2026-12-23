import Canon.Lemmas.InfinityCat.Stable.CofibreDiagrams
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation

/-!
# The triangle of a cofibre diagram, functorially

For an identification of the shift with suspension, reading a cofibre diagram as a triangle of
the homotopy category is a functor on the homotopy category of cofibre diagrams: the connecting
map is natural since the outer square is a map to the suspension squares.  A triangle is a
cofibre triangle exactly when it is isomorphic to a value of this functor.

## Main definitions and results

* `InfinityCat.cofibreTriangleFunctor φ`: the functor.
* `InfinityCat.isCofiberTriangle_iff`: cofibre triangles are its values up to isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.Pretriangulated
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Removing the change of the end of a morphism along an equality. -/
theorem conj_eqToHom_comp {A : Type*} [Category A] {a a' b b' : A} (p : a = a') (f : a' ⟶ b')
    (q : b' = b) (r : b = b') : (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom r = eqToHom p ≫ f := by
  subst q
  simp

/-- A composite ending in a connecting map, with the equalities of the ends removed. -/
theorem conj_connecting {A : Type*} [Category A] {a a' b b' d e : A} (p : a = a') (f : a' ⟶ b')
    (q : b' = b) (m : b ⟶ d) (n : d ⟶ e) (m' : b' ⟶ e) (h : eqToHom q ≫ m ≫ n = m') :
    ((eqToHom p ≫ f ≫ eqToHom q) ≫ m) ≫ n = eqToHom p ≫ f ≫ m' := by
  simp [← h]

/-- Components at equal objects agree along the equalities of their ends. -/
theorem conj_app_eqToHom {A B E : Type*} [Category A] [Category B] [Category E] {G : A ⥤ B}
    {K : A ⥤ E} {H : E ⥤ B} (α : G ⟶ K ⋙ H) {X Y : A} (h : X = Y) {r s m : B} {t t' : E}
    (a₀ : r = s) (a : s = m) (b : m = G.obj X) (c : (K ⋙ H).obj X = H.obj t) (d : t = t')
    (a' : r = G.obj Y) (d' : K.obj Y = t') :
    eqToHom a₀ ≫ eqToHom a ≫ eqToHom b ≫ α.app X ≫ eqToHom c ≫ H.map (eqToHom d) =
      eqToHom a' ≫ α.app Y ≫ H.map (eqToHom d') := by
  subst h a₀ a d d'
  simp

/-- The components of a whiskered isomorphism between functors given up to equality. -/
theorem eqToIso_isoWhiskerLeft_hom_app {A B D E : Type*} [Category A] [Category B] [Category D]
    [Category E] {P P' : A ⥤ E} {Q : A ⥤ D} {W : A ⥤ B} {G : B ⥤ E} {K : B ⥤ D} {H : D ⥤ E}
    (φ : K ⋙ H ≅ G) (p : P = P') (q : P' = W ⋙ G) (r : (W ⋙ K) ⋙ H = Q ⋙ H) (x : A) :
    (eqToIso p ≪≫ eqToIso q ≪≫ Functor.isoWhiskerLeft W φ.symm ≪≫
        (Functor.associator W K H).symm ≪≫ eqToIso r).hom.app x =
      eqToHom (Functor.congr_obj p x) ≫ eqToHom (Functor.congr_obj q x) ≫ φ.inv.app (W.obj x) ≫
        eqToHom (Functor.congr_obj r x) := by
  simp

/-- The corner of a cofibre diagram at a point of the rectangle. -/
def rectangleCorner (C : SSet.{u}) (i : Fin 3) (j : Fin 2) : (cofibreDiagrams C : SSet.{u}) ⟶ C :=
  (cofibreDiagrams C).ι ≫ SSet.evalAt C (cofiberShapeVertex i j)

/-- The corner of a cofibre diagram is its value. -/
theorem rectangleCorner_app (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) (i : Fin 3) (j : Fin 2) :
    (rectangleCorner C i j).app _ F = (homOfVertex F.1).app _ (cofiberShapeVertex i j) := by
  refine Eq.trans ?_ (evalAt_app_diagramVertex (homOfVertex F.1) _)
  exact congrArg ((SSet.evalAt C (cofiberShapeVertex i j)).app _)
    ((homVertexEquiv _ C).apply_symm_apply F.1).symm

/-- Restriction to the outer square. -/
def outerSquareMap (C : SSet.{u}) :
    (cofibreDiagrams C : SSet.{u}) ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C :=
  (cofibreDiagrams C).ι ≫
    (MonoidalClosed.pre (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u}))).app C

/-- The outer square of a cofibre diagram is its outer square. -/
theorem outerSquareMap_app (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) :
    (outerSquareMap C).app _ F = diagramVertex (cofiberShapeSquare (homOfVertex F.1) 1) := by
  have h := pre_app_homVertexEquiv (C := C) (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u}))
    (homOfVertex F.1)
  rw [show homVertexEquiv _ C (homOfVertex F.1) = F.1 from
    (homVertexEquiv _ C).apply_symm_apply F.1] at h
  exact h

/-- The outer square of a cofibre diagram, a suspension square. -/
def outerSuspension (C : SSet.{u}) :
    (cofibreDiagrams C : SSet.{u}) ⟶ (suspensionDiagrams C : SSet.{u}) :=
  Subcomplex.lift (outerSquareMap C)
    (range_le_fullSubcomplex (P := {F | IsCoexactTriangle C F ∧
        IsZeroVertex C (squareCorner C F 1 0)}) _ fun F => by
      rw [outerSquareMap_app]
      exact (vertex_mem_fullSubcomplex_iff
        (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).1
          (isCofiberDiagram_of_mem F).outer_mem)

/-- The upper left corner of the outer square. -/
theorem outerSuspension_source :
    outerSuspension C ≫ suspensionSource C = rectangleCorner C 0 0 := by
  have h : outerSuspension C ≫ (suspensionDiagrams C).ι = outerSquareMap C :=
    Subcomplex.lift_ι _ _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.evalAt C (unitSquareVertex 0 0)) h)

/-- The lower right corner of the outer square. -/
theorem outerSuspension_target :
    outerSuspension C ≫ suspensionTarget C = rectangleCorner C 2 1 := by
  have h : outerSuspension C ≫ (suspensionDiagrams C).ι = outerSquareMap C :=
    Subcomplex.lift_ι _ _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.evalAt C (unitSquareVertex 1 1)) h)

/-- A corner, as a functor on homotopy categories. -/
abbrev cornerFunctor (C : SSet.{u}) (i : Fin 3) (j : Fin 2) :
    hoFunctor.obj (cofibreDiagrams C : SSet.{u}) ⥤ hoFunctor.obj C :=
  (hoFunctor.map (rectangleCorner C i j)).toFunctor

variable [Quasicategory C]

/-- The natural map between two corners along an edge of the rectangle. -/
def cornerHom (C : SSet.{u}) [Quasicategory C] (i : Fin 3) (j : Fin 2) (k : Fin 3) (l : Fin 2)
    (h₁ : i ≤ k := by decide) (h₂ : j ≤ l := by decide) :
    cornerFunctor C i j ⟶ cornerFunctor C k l :=
  hoNatTrans ((cofibreDiagrams C).ι ▷ Δ[1] ≫
      evalHomotopy C (SSet.yonedaEquiv.symm (cofiberShapeEdge i j k l h₁ h₂).edge))
    (by
      rw [ι₀_comp_assoc, ι₀_evalHomotopy, yonedaEquiv_symm_app_zero,
        (cofiberShapeEdge i j k l h₁ h₂).src_eq]
      rfl)
    (by
      rw [ι₁_comp_assoc, ι₁_evalHomotopy, yonedaEquiv_symm_app_one,
        (cofiberShapeEdge i j k l h₁ h₂).tgt_eq]
      rfl)

/-- The natural map between two corners is the class of the edge. -/
theorem cornerHom_app (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) (i : Fin 3) (j : Fin 2)
    (k : Fin 3) (l : Fin 2) (h₁ : i ≤ k := by decide) (h₂ : j ≤ l := by decide) :
    (cornerHom C i j k l h₁ h₂).app (hoObj F) =
      eqToHom (congrArg hoObj (rectangleCorner_app F i j)) ≫
        cofiberShapeHom (homOfVertex F.1) i j k l h₁ h₂ ≫
          eqToHom (congrArg hoObj (rectangleCorner_app F k l)).symm := by
  refine homMk_eq_conj_of_edge_eq _ _ ?_ (rectangleCorner_app F i j) (rectangleCorner_app F k l)
  refine (congrArg SSet.yonedaEquiv (?_ :
    lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u})) ≫ (cofibreDiagrams C).ι ▷ Δ[1] ≫
      evalHomotopy C (SSet.yonedaEquiv.symm (cofiberShapeEdge i j k l h₁ h₂).edge) =
        SSet.yonedaEquiv.symm (cofiberShapeEdge i j k l h₁ h₂).edge ≫ homOfVertex F.1)).trans ?_
  · rw [evalHomotopy, lift_whiskerRight_assoc, comp_lift_assoc, ← Category.assoc (lift _ _),
      lift_snd, lift_fst, Category.id_comp, const_comp,
      show homOfVertex F.1 = lift (𝟙 _) (SSet.const F.1) ≫ (ihom.ev _).app C from
        homVertexEquiv_symm_eq_lift_ev F.1, comp_lift_assoc, Category.comp_id, comp_const]
    rfl
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

variable [HasShift (hoFunctor.obj C) ℤ]

/-- The connecting map of the outer square. -/
def cornerShift (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) :
    cornerFunctor C 2 1 ≅ cornerFunctor C 0 0 ⋙ shiftFunctor (hoFunctor.obj C) (1 : ℤ) :=
  eqToIso (congrArg (fun f => (hoFunctor.map f).toFunctor) outerSuspension_target.symm) ≪≫
    eqToIso (by rw [hoFunctor.map_comp]; rfl) ≪≫
    Functor.isoWhiskerLeft (hoFunctor.map (outerSuspension C)).toFunctor φ.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    eqToIso (congrArg (· ⋙ shiftFunctor (hoFunctor.obj C) (1 : ℤ))
      ((congrArg (fun f => f.toFunctor) (hoFunctor.map_comp (outerSuspension C)
        (suspensionSource C)).symm).trans
          (congrArg (fun f => (hoFunctor.map f).toFunctor) outerSuspension_source)))

/-- **The triangle of a cofibre diagram, as a functor.** -/
def cofibreTriangleFunctor (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) :
    hoFunctor.obj (cofibreDiagrams C : SSet.{u}) ⥤ Triangle (hoFunctor.obj C) :=
  Triangle.functorMk (cornerHom C 0 0 1 0) (cornerHom C 1 0 1 1)
    (cornerHom C 1 1 2 1 ≫ (cornerShift φ).hom)

/-- A cofibre diagram as an object of the homotopy category of cofibre diagrams. -/
def cofibreDiagramVertex {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    (cofibreDiagrams C : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ C D, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCofiberDiagram (homOfVertex F)}) _).2
      (((homVertexEquiv _ C).symm_apply_apply D).symm ▸ hD)⟩

/-- The triangle of a cofibre diagram is the value of the functor. -/
def triangleIso (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) :
    (cofibreTriangleFunctor φ).obj (hoObj F) ≅ (isCofiberDiagram_of_mem F).triangle φ := by
  refine Triangle.isoMk _ _ (eqToIso (congrArg hoObj (rectangleCorner_app F 0 0)))
    (eqToIso (congrArg hoObj (rectangleCorner_app F 1 0)))
    (eqToIso (congrArg hoObj (rectangleCorner_app F 1 1))) ?_ ?_ ?_
  · change (cornerHom C 0 0 1 0).app (hoObj F) ≫
        eqToHom (congrArg hoObj (rectangleCorner_app F 1 0)) =
      eqToHom (congrArg hoObj (rectangleCorner_app F 0 0)) ≫
      cofiberShapeHom (homOfVertex F.1) 0 0 1 0
    rw [cornerHom_app F 0 0 1 0]
    exact conj_eqToHom_comp _ _ _ _
  · change (cornerHom C 1 0 1 1).app (hoObj F) ≫
        eqToHom (congrArg hoObj (rectangleCorner_app F 1 1)) =
      eqToHom (congrArg hoObj (rectangleCorner_app F 1 0)) ≫
      cofiberShapeHom (homOfVertex F.1) 1 0 1 1
    rw [cornerHom_app F 1 0 1 1]
    exact conj_eqToHom_comp _ _ _ _
  · change ((cornerHom C 1 1 2 1).app (hoObj F) ≫ (cornerShift φ).hom.app (hoObj F)) ≫
      (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map
        (eqToHom (congrArg hoObj (rectangleCorner_app F 0 0))) =
      eqToHom (congrArg hoObj (rectangleCorner_app F 1 1)) ≫
        ((isCofiberDiagram_of_mem F).triangle φ).mor₃
    rw [cornerHom_app F 1 1 2 1]
    refine conj_connecting _ _ _ _ _ _ ?_
    rw [cornerShift, eqToIso_isoWhiskerLeft_hom_app, Category.assoc, Category.assoc, Category.assoc]
    have h : (outerSuspension C).app _ F =
        (⟨_, (isCofiberDiagram_of_mem F).outer_mem⟩ : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :=
      Subtype.ext (outerSquareMap_app F)
    refine conj_app_eqToHom (G := (hoFunctor.map (suspensionTarget C)).toFunctor)
      (K := (hoFunctor.map (suspensionSource C)).toFunctor)
      (H := shiftFunctor (hoFunctor.obj C) (1 : ℤ)) φ.inv (congrArg hoObj h :
      (hoFunctor.map (outerSuspension C)).toFunctor.obj (hoObj F) =
        (isCofiberDiagram_of_mem F).outer) _ _ _ _ _ _ _

/-- **Cofibre triangles are the triangles of cofibre diagrams, up to isomorphism.** -/
theorem isCofiberTriangle_iff (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (T : Triangle (hoFunctor.obj C)) :
    IsCofiberTriangle φ T ↔ ∃ F, Nonempty (T ≅ (cofibreTriangleFunctor φ).obj F) := by
  constructor
  · rintro ⟨D, hD, ⟨e⟩⟩
    have key : ∀ {D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hD' : IsCofiberDiagram D'), D' = D →
        Nonempty (hD.triangle φ ≅ hD'.triangle φ) := fun hD' h => by subst h; exact ⟨Iso.refl _⟩
    obtain ⟨e'⟩ := key (isCofiberDiagram_of_mem (cofibreDiagramVertex hD))
      ((homVertexEquiv _ C).symm_apply_apply D)
    exact ⟨hoObj (cofibreDiagramVertex hD), ⟨e ≪≫ e' ≪≫ (triangleIso φ _).symm⟩⟩
  · rintro ⟨F, ⟨e⟩⟩
    obtain ⟨F, rfl⟩ : ∃ v, F = hoObj v := ⟨F.1.as, rfl⟩
    exact ⟨_, _, ⟨e ≪≫ triangleIso φ F⟩⟩

end InfinityCat
