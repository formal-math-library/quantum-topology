import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Transformations of exact functors commute with suspension

Let `f` and `g` be functors of quasicategories that preserve pushouts and zero objects.  A
transformation from `f` to `g` carries every suspension square to an arrow of suspension squares,
so on homotopy categories it commutes with the shifts by `1`, through the identifications of the
shifts with suspension.

See more: Lurie, *Higher algebra*, Section 1.1.4.

## Main results

* `InfinityCat.exists_shiftOneIso_natural`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

open MapEdge (component mapEdge)

/-- A natural square, up to identifications of its objects. -/
private theorem square_conj {A B : Type*} [Category* A] [Category* B] (S : A ⥤ B) {a a₁ : A}
    {a₂ a₃ a₄ a₅ : A} {b b₁ b₂ b₃ b₄ b₅ : B} {P : b₁ ⟶ b₂} {Q : a₁ ⟶ a₂}
    {p : b = b₁} {p' : b₂ = b₃} {q : a = a₁} {q' : a₂ = a₄}
    {Y' : b₃ ⟶ S.obj a₄} {Y : b ⟶ S.obj a}
    (key : (eqToHom p ≫ P ≫ eqToHom p') ≫ Y' = Y ≫ S.map (eqToHom q ≫ Q ≫ eqToHom q'))
    {r : b₄ = b₁} {r' : b₂ = b₅} {t : b₅ = b₃} {t' : b₄ = b} {v : a₄ = a₅} {v' : a = a₃}
    {c : a₃ = a₁} {c' : a₂ = a₅} :
    (eqToHom r ≫ P ≫ eqToHom r') ≫ eqToHom t ≫ Y' ≫ S.map (eqToHom v) =
      (eqToHom t' ≫ Y ≫ S.map (eqToHom v')) ≫ S.map (eqToHom c ≫ Q ≫ eqToHom c') := by
  subst p p' q q' r r' v v'
  simpa using key

/-- **A transformation of exact functors commutes with the shift by `1`.** -/
theorem exists_shiftOneIso_natural {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] {f g : C ⟶ D}
    (hf : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) f.hom)
    (hf₀ : ∀ x, IsZeroVertex C.obj x → IsZeroVertex D.obj (f.hom.app _ x))
    (hg : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) g.hom)
    (hg₀ : ∀ x, IsZeroVertex C.obj x → IsZeroVertex D.obj (g.hom.app _ x))
    [HasShift (hoFunctor.obj C.obj) ℤ] [HasShift (hoFunctor.obj D.obj) ℤ]
    (φ : SuspensionIso C.obj (shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)))
    (ψ : SuspensionIso D.obj (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)))
    (hC : ∃ z, IsZeroVertex C.obj z) (hC' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C.obj)
    (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) :
    ∃ (e : shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ) ⋙ (hoFunctor.map f.hom).toFunctor ≅
          (hoFunctor.map f.hom).toFunctor ⋙ shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ))
      (e' : shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ) ⋙ (hoFunctor.map g.hom).toFunctor ≅
          (hoFunctor.map g.hom).toFunctor ⋙ shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)),
      ∀ X : hoFunctor.obj C.obj,
        (TwoCells.homotopyNatTrans h h₀ h₁).app ((shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)).obj X) ≫ e'.hom.app X =
          e.hom.app X ≫ (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)).map
            ((TwoCells.homotopyNatTrans h h₀ h₁).app X) := by
  obtain ⟨e, he⟩ := exists_shiftOneIso hf hf₀ φ ψ hC hC'
  obtain ⟨e', he'⟩ := exists_shiftOneIso hg hg₀ φ ψ hC hC'
  let F := (hoFunctor.map f.hom).toFunctor
  let G := (hoFunctor.map g.hom).toFunctor
  let τ : F ⟶ G := TwoCells.homotopyNatTrans h h₀ h₁
  let sC := shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)
  let sD := shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)
  have : (hoFunctor.map (suspensionSource C.obj)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_suspensionFirstCorner hC hC')
  suffices key : Functor.whiskerLeft sC τ ≫ e'.hom = e.hom ≫ Functor.whiskerRight τ sD from
    ⟨e, e', fun X => congrArg (fun t => t.app X) key⟩
  refine ((Functor.whiskeringLeft _ _ _).obj
    (hoFunctor.map (suspensionSource C.obj)).toFunctor).map_injective ?_
  ext W
  obtain ⟨w, rfl⟩ : ∃ w : (suspensionDiagrams C.obj : SSet.{u}) _⦋0⦌,
      Truncated.HomotopyCategory.mk w = W := Truncated.HomotopyCategory.mk_surjective W
  -- the arrow of squares given by the transformation
  let z := homOfVertex w.1
  let H : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D.obj := (z ▷ Δ[1]) ≫ h
  let v := (suspensionDiagramsMap hf hf₀).app _ w
  let v' := (suspensionDiagramsMap hg hg₀).app _ w
  have hv : ((ihom _).map f.hom).app _ w.1 = diagramVertex (z ≫ f.hom) := by
    rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]
  have hv' : ((ihom _).map g.hom).app _ w.1 = diagramVertex (z ≫ g.hom) := by
    rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]
  have H₀ : ι₀ ≫ H = z ≫ f.hom := by rw [← h₀]; rfl
  have H₁ : ι₁ ≫ H = z ≫ g.hom := by rw [← h₁]; rfl
  let c : Edge v.1 v'.1 := Edge.mk (mapEdge H H₀ H₁).edge
    ((mapEdge H H₀ H₁).src_eq.trans (hv.symm.trans rfl))
    ((mapEdge H H₀ H₁).tgt_eq.trans (hv'.symm.trans rfl))
  let c' : Edge v v' := Edge.mk ⟨c.edge, edge_mem_fullSubcomplex_of_mem
      (P := {F | IsCoexactTriangle D.obj F ∧ IsZeroVertex D.obj (squareCorner D.obj F 1 0)}) c
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 v.2) ((vertex_mem_fullSubcomplex_iff_pred _ _).1 v'.2)⟩
    (Subtype.ext c.src_eq) (Subtype.ext c.tgt_eq)
  have hcomp : ∀ p, (evalAt D.obj p).app _ c.edge =
      (component h h₀ h₁ (z.app _ p)).edge := fun p =>
    (evalAt_app_mapEdge H H₀ H₁ p).trans (congrArg SSet.yonedaEquiv (by
      rw [← Category.assoc, lift_whiskerRight, const_comp]))
  have key := ψ.inv.naturality (edgeHoClass c')
  simp only [Functor.comp_map] at key
  rw [hoFunctor_map_edgeHoClass (suspensionTarget D.obj) c'
      (component h h₀ h₁ (z.app _ (unitSquareVertex 1 1))) (hcomp _),
    hoFunctor_map_edgeHoClass (suspensionSource D.obj) c'
      (component h h₀ h₁ (z.app _ (unitSquareVertex 0 0))) (hcomp _)] at key
  refine (cancel_epi (F.mapIso (φ.app _).symm).hom).1 ?_
  change F.map (φ.inv.app _) ≫ τ.app _ ≫ e'.hom.app _ =
    F.map (φ.inv.app _) ≫ e.hom.app _ ≫ sD.map (τ.app _)
  rw [NatTrans.naturality_assoc]
  refine (congrArg (τ.app _ ≫ ·) (he' _)).trans
    (Eq.trans ?_ ((reassoc_of% (he _)) _).symm)
  have hτ : ∀ {x y : C.obj _⦋0⦌} (hxy : x = y), τ.app (Truncated.HomotopyCategory.mk x) =
      eqToHom (congrArg (fun a => hoObj (f.hom.app _ a)) hxy) ≫
        edgeHoClass (component h h₀ h₁ y) ≫
          eqToHom (congrArg (fun a => hoObj (g.hom.app _ a)) hxy.symm) := by
    rintro x _ rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hT := hτ (evalAt_app_eq_homOfVertex_app w.1 (unitSquareVertex 1 1))
  have hS := hτ (evalAt_app_eq_homOfVertex_app w.1 (unitSquareVertex 0 0))
  refine Eq.trans (congrArg (· ≫ _) hT) (Eq.trans ?_
    (congrArg (fun t => _ ≫ sD.map t) hS).symm)
  exact square_conj _ key

end InfinityCat

end
