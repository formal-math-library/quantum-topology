import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.CategoryTheory.CommShiftOfOne
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Functors preserving pushouts are exact on homotopy categories

A functor of stable quasicategories that preserves pushouts and zero objects, in particular one
that preserves small colimits, carries suspension squares to suspension squares and cofibre
diagrams to cofibre diagrams.  So, for shifts identified with suspension and distinguished
triangles those of cofibre sequences, the functor it induces on homotopy categories commutes with
the shifts and is triangulated.

## Main results

* `InfinityCat.exists_isTriangulated_of_preservesPushouts`
* `InfinityCat.exists_isTriangulated_of_preservesSmallColimits`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A functor preserving colimits of spans preserves pushout squares. -/
theorem isPushoutSquare_comp_of_preserves {F : C ⟶ D}
    (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) :=
  (isPushoutSquare_iff_isColimitCocone _).2
    (hF _ _ ((isPushoutSquare_iff_isColimitCocone _).1 h))

omit [Quasicategory C] in
/-- A functor to a pointed quasicategory that preserves small colimits preserves zero objects. -/
theorem isZeroVertex_app_of_preservesSmallColimits {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) (hD : ∃ z, IsZeroVertex D z) {x : C _⦋0⦌}
    (hx : IsZeroVertex C x) : IsZeroVertex D (F.app _ x) :=
  isZeroVertex_of_isStronglyInitial hD
    (isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits hF hx.1))

/-- The image of a connecting morphism, up to identifications of objects. -/
theorem map_connecting {A B : Type*} [Category* A] [Category* B] (sA : A ⥤ A) (sB : B ⥤ B)
    (L : A ⥤ B) (e : sA ⋙ L ≅ L ⋙ sB) {U V V' W X : A} (f : U ⟶ V) (a : V = V')
    (g : V' ⟶ sA.obj W) (d : W = X) {N N' M M' : B} {x : N ⟶ sB.obj M} {b : L.obj V' = N}
    {c : M = L.obj W}
    (he : L.map g ≫ e.hom.app W = eqToHom b ≫ x ≫ sB.map (eqToHom c))
    {b' : N' = N} (hM : M = M') (y : N' ⟶ sB.obj M')
    (hy : y = eqToHom b' ≫ x ≫ eqToHom (congrArg sB.obj hM))
    (a' : L.obj V = N') (d' : M' = L.obj X) :
    L.map (f ≫ eqToHom a ≫ g ≫ sA.map (eqToHom d)) ≫ e.hom.app X =
      L.map f ≫ eqToHom a' ≫ y ≫ sB.map (eqToHom d') := by
  subst a d b c b'
  subst hM
  simp [hy, he]

variable {F : C ⟶ D} (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
  (hF₀ : ∀ x, IsZeroVertex C x → IsZeroVertex D (F.app _ x))

include hF hF₀

/-- Suspension squares go to suspension squares. -/
theorem mem_suspensionDiagrams_map {v : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hv : v ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app _ v ∈ (suspensionDiagrams D).obj (op ⦋0⦌) := by
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at hv ⊢
  obtain ⟨⟨h₀₁, h⟩, h₁₀⟩ := hv
  rw [← diagramVertex_homOfVertex_eq v, ihom_map_app_diagramVertex]
  unfold IsCoexactTriangle squareCorner
  rw [homOfVertex_diagramVertex_eq]
  exact ⟨⟨hF₀ _ h₀₁, isPushoutSquare_comp_of_preserves hF h⟩, hF₀ _ h₁₀⟩

/-- The map of suspension squares induced by a functor. -/
def suspensionDiagramsMap : (suspensionDiagrams C : SSet.{u}) ⟶ suspensionDiagrams D :=
  Subcomplex.lift ((suspensionDiagrams C).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F) (by
    rintro n _ ⟨σ, rfl⟩ f
    have h := mem_suspensionDiagrams_map hF hF₀ ((suspensionDiagrams C).map f.op σ.2)
    rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at h
    rw [NatTrans.naturality_apply] at h
    exact h)

/-- Induced maps of suspension squares commute with the first corners. -/
theorem suspensionDiagramsMap_source :
    suspensionDiagramsMap hF hF₀ ≫ suspensionSource D = suspensionSource C ≫ F := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D (unitSquareVertex 0 0))
    (Subcomplex.lift_ι _ _))).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg ((suspensionDiagrams C).ι ≫ ·) (ihom_map_comp_lift_const_ev _ F)).trans
    (Category.assoc _ _ _).symm

/-- Induced maps of suspension squares commute with the last corners. -/
theorem suspensionDiagramsMap_target :
    suspensionDiagramsMap hF hF₀ ≫ suspensionTarget D = suspensionTarget C ≫ F := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D (unitSquareVertex 1 1))
    (Subcomplex.lift_ι _ _))).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg ((suspensionDiagrams C).ι ≫ ·) (ihom_map_comp_lift_const_ev _ F)).trans
    (Category.assoc _ _ _).symm

/-- Cofibre diagrams go to cofibre diagrams. -/
theorem isCofiberDiagram_comp {K : Δ[2] ⊗ Δ[1] ⟶ C} (hK : IsCofiberDiagram K) :
    IsCofiberDiagram (K ≫ F) where
  isZero_upper := hF₀ _ hK.isZero_upper
  isZero_lower := hF₀ _ hK.isZero_lower
  isPushout_left := by
    rw [IsPushoutDiagram, show cofiberShapeSquare (K ≫ F) 2 = cofiberShapeSquare K 2 ≫ F from
      (Category.assoc _ _ _).symm]
    exact isPushoutSquare_comp_of_preserves hF hK.isPushout_left
  isPushout_right := by
    rw [IsPushoutDiagram, show cofiberShapeSquare (K ≫ F) 0 = cofiberShapeSquare K 0 ≫ F from
      (Category.assoc _ _ _).symm]
    exact isPushoutSquare_comp_of_preserves hF hK.isPushout_right
  outer_mem := by
    have h := mem_suspensionDiagrams_map hF hF₀ hK.outer_mem
    rw [ihom_map_app_diagramVertex] at h
    rwa [show cofiberShapeSquare (K ≫ F) 1 = cofiberShapeSquare K 1 ≫ F from
      (Category.assoc _ _ _).symm]

variable [HasShift (hoFunctor.obj C) ℤ] [HasShift (hoFunctor.obj D) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (ψ : SuspensionIso D (shiftFunctor (hoFunctor.obj D) (1 : ℤ)))
  (hC : ∃ z, IsZeroVertex C z) (hC' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)

include φ ψ hC hC'

/-- The functor commutes with the shift by `1`, by the identifications with suspension. -/
theorem exists_shiftOneIso :
    ∃ e : shiftFunctor (hoFunctor.obj C) (1 : ℤ) ⋙ (hoFunctor.map F).toFunctor ≅
        (hoFunctor.map F).toFunctor ⋙ shiftFunctor (hoFunctor.obj D) (1 : ℤ),
      ∀ X, (hoFunctor.map F).toFunctor.map (φ.inv.app X) ≫
        e.hom.app ((hoFunctor.map (suspensionSource C)).toFunctor.obj X) =
          eqToHom (congrArg (fun f => (hoFunctor.map f).toFunctor.obj X)
              (suspensionDiagramsMap_target hF hF₀)).symm ≫
            ψ.inv.app ((hoFunctor.map (suspensionDiagramsMap hF hF₀)).toFunctor.obj X) ≫
            (shiftFunctor (hoFunctor.obj D) (1 : ℤ)).map
              (eqToHom (congrArg (fun f => (hoFunctor.map f).toFunctor.obj X)
                (suspensionDiagramsMap_source hF hF₀))) := by
  let L := (hoFunctor.map F).toFunctor
  let S := (hoFunctor.map (suspensionSource C)).toFunctor
  let Φ := (hoFunctor.map (suspensionDiagramsMap hF hF₀)).toFunctor
  have : S.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_suspensionFirstCorner hC hC')
  have ht : Φ ⋙ (hoFunctor.map (suspensionTarget D)).toFunctor =
      (hoFunctor.map (suspensionTarget C)).toFunctor ⋙ L := by
    change (hoFunctor.map _ ≫ hoFunctor.map _).toFunctor =
      (hoFunctor.map _ ≫ hoFunctor.map F).toFunctor
    rw [← Functor.map_comp, ← Functor.map_comp, suspensionDiagramsMap_target]
  have hs : Φ ⋙ (hoFunctor.map (suspensionSource D)).toFunctor = S ⋙ L := by
    change (hoFunctor.map _ ≫ hoFunctor.map _).toFunctor =
      (hoFunctor.map _ ≫ hoFunctor.map F).toFunctor
    rw [← Functor.map_comp, ← Functor.map_comp, suspensionDiagramsMap_source]
  let e₀ : S ⋙ shiftFunctor (hoFunctor.obj C) (1 : ℤ) ⋙ L ≅
      S ⋙ L ⋙ shiftFunctor (hoFunctor.obj D) (1 : ℤ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.toIso L ≪≫ eqToIso ht.symm ≪≫
      Functor.isoWhiskerLeft Φ ψ.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hs) _ ≪≫ Functor.associator _ _ _
  refine ⟨((Functor.whiskeringLeft _ _ _).obj S).preimageIso e₀, fun X => ?_⟩
  have h : (((Functor.whiskeringLeft _ _ _).obj S).preimageIso e₀).hom.app (S.obj X) =
      e₀.hom.app X :=
    congrArg (fun t => t.app X) (((Functor.whiskeringLeft _ _ _).obj S).map_preimage e₀.hom)
  rw [h]
  simp [e₀, S, Φ]
  rfl

variable [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj D)] [Preadditive (hoFunctor.obj D)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D) n).Additive] [Pretriangulated (hoFunctor.obj D)]

/-- A functor preserving pushouts and zero objects induces a triangulated functor on homotopy
categories whose distinguished triangles are those of cofibre sequences. -/
theorem exists_isTriangulated_of_preservesPushouts
    (hdC : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hdD : ∀ T : Triangle (hoFunctor.obj D), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T) :
    ∃ h : (hoFunctor.map F).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoFunctor.map F).toFunctor h _ _ _ _ _ _ _ _ := by
  obtain ⟨e, he⟩ := exists_shiftOneIso hF hF₀ φ ψ hC hC'
  let := Functor.CommShift.ofOne e
  refine ⟨this, ⟨fun T hT => ?_⟩⟩
  obtain ⟨K, hK, ⟨i⟩⟩ := (hdC T).1 hT
  have hK' := isCofiberDiagram_comp hF hF₀ hK
  refine isomorphic_distinguished _ ((hdD _).2 ⟨K ≫ F, hK', ⟨Iso.refl _⟩⟩) _
    ((hoFunctor.map F).toFunctor.mapTriangle.mapIso i ≪≫
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hout : (hoFunctor.map (suspensionDiagramsMap hF hF₀)).toFunctor.obj hK.outer = hK'.outer :=
      congrArg (hoObj (X := (suspensionDiagrams D : SSet.{u})))
        (Subtype.ext (ihom_map_app_diagramVertex _ F))
    have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams D : SSet.{u})) (h : a = b),
        ψ.inv.app b = eqToHom (congrArg _ h.symm) ≫ ψ.inv.app a ≫ eqToHom (congrArg _ h) := by
      rintro a _ rfl
      simp
    refine ((congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans (congrArg (fun i => _ ≫ i.hom.app _)
      (Functor.CommShift.ofOne_commShiftIso_one e)) ?_
    exact map_connecting _ _ _ e _ _ _ _ (he hK.outer) (congrArg _ hout) _ (key _ _ hout) _ _

omit hF hF₀ φ ψ hC hC' in
/-- A colimit preserving functor induces a triangulated functor on homotopy categories whose
distinguished triangles are those of cofibre sequences. -/
theorem exists_isTriangulated_of_preservesSmallColimits [UnivLE.{w, u}]
    (hF : SSet.PreservesSmallColimits.{w} F) (hD : ∃ z, IsZeroVertex D z)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (ψ : SuspensionIso D (shiftFunctor (hoFunctor.obj D) (1 : ℤ)))
    (hC : ∃ z, IsZeroVertex C z) (hC' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hdC : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hdD : ∀ T : Triangle (hoFunctor.obj D), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T) :
    ∃ h : (hoFunctor.map F).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoFunctor.map F).toFunctor h _ _ _ _ _ _ _ _ :=
  exists_isTriangulated_of_preservesPushouts
    ((preservesSmallColimits_iff F).1 hF _ fun _ => inferInstance)
    (fun _ hx => isZeroVertex_app_of_preservesSmallColimits hF hD hx) φ ψ hC hC' hdC hdD

end InfinityCat

end
