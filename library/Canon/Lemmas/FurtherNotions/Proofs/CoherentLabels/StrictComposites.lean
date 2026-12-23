/-
Strict triangles as comparisons of composites in the homotopy categories of a fold Segal space.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.EdgeComposites
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.StrictTetrahedra
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.StrictLift

/-!
# Composites of strict cells

A map `φ` from a multi-simplicial space to a fold Segal space sends the strict morphisms of its
source to 1-morphisms and the strict 2-morphisms to classes of arrows between these. A strict
triangle gives a comparison of the composite of its short sides with its long side. The comparisons
are natural, and those at the faces of a strict 3-simplex are compatible with the associator.

## Main definitions and results

* `CobordismLurie.FirstHoCat.arrow`: the class of an arrow.
* `CobordismLurie.strictComp`: the comparison of a strict triangle.
* `CobordismLurie.strictComp_naturality`, `CobordismLurie.strictComp_assoc`
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom faceMap mapCell₁ Simplices identity IsComposite)
open BraidedDualizability.BrTensModel BraidedDualizability.TensModel

namespace CobordismLurie

namespace FirstHoCat

variable {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} {h : IsSegalSpace Y.zeroSlice}
  {h' : IsSegalSpace Y'.zeroSlice}

/-- The class of an arrow. -/
noncomputable def arrow {x y : Y.Obj} (p : (Y.homSpace x y).Obj) :
    (⟨x⟩ : FirstHoCat Y h) ⟶ ⟨y⟩ :=
  (SSet.π₀.mk (X := mapSpace Y.zeroSlice (Y.objZero x) (Y.objZero y)) p :)

/-- The class of an identity arrow is the identity. -/
theorem arrow_idHom (x : Y.Obj) : arrow (h := h) (Y.idHom x) = 𝟙 _ :=
  (id_eq (⟨x⟩ : FirstHoCat Y h)).symm

/-- The class of the composite of a witness is the composite of the classes of its sides. -/
theorem arrow_comp {x y z : Y.Obj} (t : (Y.compSpace x y z).Obj) :
    arrow (h := h) (objMap (Y.compFirst x y z) t) ≫ arrow (objMap (Y.compSecond x y z) t) =
      arrow (objMap (Y.compComposite x y z) t) :=
  comp_eq (a := ⟨x⟩) (b := ⟨y⟩) (c := ⟨z⟩) ⟨t, rfl, rfl, rfl⟩

/-- The image of the class of an arrow, between named images of its ends. -/
theorem map_arrow (φ : Y ⟶ Y') {x y : Y.Obj} {x' y' : Y'.Obj} (hx : objMap φ x = x')
    (hy : objMap φ y = y') (p : (Y.homSpace x y).Obj) {q : (Y'.homSpace x' y').Obj}
    (hq : objMap (homSpaceMapOfEq φ hx hy) p = q) :
    (map (h := h) (h' := h') φ).map (arrow p) =
      eqToHom (congrArg FirstHoCat.mk hx) ≫ arrow q ≫ eqToHom (congrArg FirstHoCat.mk hy).symm := by
  subst hx hy hq
  rw [homSpaceMapOfEq_rfl]
  simp only [eqToHom_refl]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact SSet.mapπ₀_mk _ _

end FirstHoCat

section Faces

variable {n : ℕ} {X G : NUpleSimplicialSpace.{u} (n + 1)} (φ : G ⟶ X) {x y z : G.Obj}
  {f : (Hom x y).Object} {g : (Hom y z).Object} {h : (Hom x z).Object}

/-- The first side of the witness of a strict triangle. -/
theorem compFirst_triWitness {s : (triSpace x y z).Obj} (hf : objMap (triFace₂ x y z) s = f) :
    objMap (X.compFirst (objMap φ x) (objMap φ y) (objMap φ z)) (objMap (triWitness φ x y z) s) =
      objMap (homToMap φ x y) f :=
  (congrArg (objMap · s) (triWitness_first φ x y z)).trans (congrArg (objMap (homToMap φ x y)) hf)

/-- The second side of the witness of a strict triangle. -/
theorem compSecond_triWitness {s : (triSpace x y z).Obj} (hg : objMap (triFace₀ x y z) s = g) :
    objMap (X.compSecond (objMap φ x) (objMap φ y) (objMap φ z)) (objMap (triWitness φ x y z) s) =
      objMap (homToMap φ y z) g :=
  (congrArg (objMap · s) (triWitness_second φ x y z)).trans (congrArg (objMap (homToMap φ y z)) hg)

/-- The long side of the witness of a strict triangle. -/
theorem compComposite_triWitness {s : (triSpace x y z).Obj} (hh : objMap (triFace₁ x y z) s = h) :
    objMap (X.compComposite (objMap φ x) (objMap φ y) (objMap φ z))
      (objMap (triWitness φ x y z) s) = objMap (homToMap φ x z) h :=
  (congrArg (objMap · s) (triWitness_composite φ x y z)).trans
    (congrArg (objMap (homToMap φ x z)) hh)

end Faces

section Strict

open LabelledSimplex IsSegalDiagram StatementNotions StatementNotions.DiagramMap

variable {n : ℕ} {X G : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

include hX in
/-- The first direction of a space of arrows is a Segal space. -/
theorem isSegalSpace_edges (a b : X.Obj) : IsSegalSpace (X.homSpace a b).zeroSlice :=
  isSegalSpace_simplexSpace hX ![a, b]

include hX in
/-- The first direction of a space of composition witnesses is a Segal space. -/
theorem isSegalSpace_triangles (a b c : X.Obj) : IsSegalSpace (X.compSpace a b c).zeroSlice :=
  isSegalSpace_simplexSpace hX ![a, b, c]

/-- An arrow as an object of the homotopy category of the space of arrows. -/
abbrev edgeObj {a b : X.Obj} (f : (X.homSpace a b).Obj) :
    FirstHoCat (X.homSpace a b) (isSegalSpace_edges hX a b) :=
  ⟨f⟩

/-- A composition witness as an object of the homotopy category of the space of witnesses. -/
abbrev triangleObj {a b c : X.Obj} (T : (X.compSpace a b c).Obj) :
    FirstHoCat (X.compSpace a b c) (isSegalSpace_triangles hX a b c) :=
  ⟨T⟩

/-- The edge from 0 to 1 acts on composition witnesses as the first side. -/
theorem pr_edge₀₁ (a b c : X.Obj) : pr (simplexDiagram hX).toFunctor (edge₀₁ a b c) =
    FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX a b) (X.compFirst a b c) :=
  congrArg (fun f => FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX a b) f) (simplexMap_edge₀₁ X a b c)

/-- The edge from 1 to 2 acts on composition witnesses as the second side. -/
theorem pr_edge₁₂ (a b c : X.Obj) : pr (simplexDiagram hX).toFunctor (edge₁₂ a b c) =
    FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX b c) (X.compSecond a b c) :=
  congrArg (fun f => FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX b c) f) (simplexMap_edge₁₂ X a b c)

/-- The edge from 0 to 2 acts on composition witnesses as the long side. -/
theorem pr_edge₀₂ (a b c : X.Obj) : pr (simplexDiagram hX).toFunctor (edge₀₂ a b c) =
    FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX a c) (X.compComposite a b c) :=
  congrArg (fun f => FirstHoCat.map (h := isSegalSpace_triangles hX a b c)
      (h' := isSegalSpace_edges hX a c) f) (simplexMap_edge₀₂ X a b c)

variable (φ : G ⟶ X) {x y z : G.Obj} {f f' : (Hom x y).Object} {g g' : (Hom y z).Object}
  {h h' : (Hom x z).Object}

/-- The long side of a strict triangle is the composite of its short sides. -/
noncomputable def strictComp {s : (triSpace x y z).Obj} (hf : objMap (triFace₂ x y z) s = f)
    (hg : objMap (triFace₀ x y z) s = g) (hh : objMap (triFace₁ x y z) s = h) :
    ((isSegalDiagram_simplexDiagram hX).compFunctor _ _ _).obj
      (edgeObj hX (objMap (homToMap φ x y) f), edgeObj hX (objMap (homToMap φ y z) g)) ≅
        edgeObj hX (objMap (homToMap φ x z) h) :=
  (isSegalDiagram_simplexDiagram hX).edgeComp (triangleObj hX (objMap (triWitness φ x y z) s))
    ((Functor.congr_obj (pr_edge₀₁ hX _ _ _) _).trans
      (congrArg (edgeObj hX) (compFirst_triWitness φ hf)))
    ((Functor.congr_obj (pr_edge₁₂ hX _ _ _) _).trans
      (congrArg (edgeObj hX) (compSecond_triWitness φ hg)))
    ((Functor.congr_obj (pr_edge₀₂ hX _ _ _) _).trans
      (congrArg (edgeObj hX) (compComposite_triWitness φ hh)))

/-- The class of a strict 2-morphism. -/
noncomputable abbrev strictHom {f f' : (Hom x y).Object} (F : (Hom f f').Object) :
    edgeObj hX (objMap (homToMap φ x y) f) ⟶ edgeObj hX (objMap (homToMap φ x y) f') :=
  FirstHoCat.arrow (objMap (homToMap (homToMap φ x y) f f') F)

/-- Equal functors agree on morphisms. -/
theorem map_eq_of_functor_eq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    {T T' : C} (ω : T ⟶ T') {x x' : D} (hx : G.obj T = x) (hx' : G.obj T' = x') {α : x ⟶ x'}
    (hα : G.map ω = eqToHom hx ≫ α ≫ eqToHom hx'.symm) :
    F.map ω = eqToHom ((Functor.congr_obj h T).trans hx) ≫ α ≫
      eqToHom ((Functor.congr_obj h T').trans hx').symm := by
  subst h
  exact hα

/-- The comparison of composites is natural. -/
theorem strictComp_naturality {s s' : (triSpace x y z).Obj} (hf : objMap (triFace₂ x y z) s = f)
    (hg : objMap (triFace₀ x y z) s = g) (hh : objMap (triFace₁ x y z) s = h)
    (hf' : objMap (triFace₂ x y z) s' = f') (hg' : objMap (triFace₀ x y z) s' = g')
    (hh' : objMap (triFace₁ x y z) s' = h') {η : (Hom f f').Object} {θ : (Hom g g').Object}
    {ζ : (Hom h h').Object} (v : (Hom s s').Object) (k₂ : mapCell₁ (triFace₂ x y z) v.1 = η.1)
    (k₀ : mapCell₁ (triFace₀ x y z) v.1 = θ.1) (k₁ : mapCell₁ (triFace₁ x y z) v.1 = ζ.1) :
    ((isSegalDiagram_simplexDiagram hX).compFunctor _ _ _).map
        (strictHom hX φ η ×ₘ strictHom hX φ θ) ≫ (strictComp hX φ hf' hg' hh').hom =
      (strictComp hX φ hf hg hh).hom ≫ strictHom hX φ ζ := by
  refine (isSegalDiagram_simplexDiagram hX).edgeComp_naturality
    (T := triangleObj hX (objMap (triWitness φ x y z) s))
    (T' := triangleObj hX (objMap (triWitness φ x y z) s')) _ _ _ _ _ _
    (FirstHoCat.arrow (objMap (homToMap (triWitness φ x y z) s s') v)) ?_ ?_ ?_
  · have h₀ := compFirst_triWitness φ hf
    have h₁ := compFirst_triWitness φ hf'
    exact map_eq_of_functor_eq (pr_edge₀₁ hX _ _ _) _ (congrArg (edgeObj hX) h₀)
      (congrArg (edgeObj hX) h₁) (FirstHoCat.map_arrow _ h₀ h₁ _
        (objMap_homSpaceMapOfEq_homToMap _ _ _ _ (triWitness_first φ x y z) hf hf' _ _ v η k₂))
  · have h₀ := compSecond_triWitness φ hg
    have h₁ := compSecond_triWitness φ hg'
    exact map_eq_of_functor_eq (pr_edge₁₂ hX _ _ _) _ (congrArg (edgeObj hX) h₀)
      (congrArg (edgeObj hX) h₁) (FirstHoCat.map_arrow _ h₀ h₁ _
        (objMap_homSpaceMapOfEq_homToMap _ _ _ _ (triWitness_second φ x y z) hg hg' _ _ v θ k₀))
  · have h₀ := compComposite_triWitness φ hh
    have h₁ := compComposite_triWitness φ hh'
    exact map_eq_of_functor_eq (pr_edge₀₂ hX _ _ _) _ (congrArg (edgeObj hX) h₀)
      (congrArg (edgeObj hX) h₁) (FirstHoCat.map_arrow _ h₀ h₁ _
        (objMap_homSpaceMapOfEq_homToMap _ _ _ _ (triWitness_composite φ x y z) hh hh' _ _ v ζ k₁))

/-- The comparisons of composites at the faces of a 3-simplex. -/
theorem strictComp_assoc {t : G.Obj} (σ : Simplices G 3) {s₃ : (triSpace x y z).Obj}
    {s₀ : (triSpace y z t).Obj} {s₁ : (triSpace x z t).Obj} {s₂ : (triSpace x y t).Obj}
    (h₃ : objMap (faceMap G 3) σ = objMap (triι x y z) s₃)
    (h₀ : objMap (faceMap G 0) σ = objMap (triι y z t) s₀)
    (h₁ : objMap (faceMap G 1) σ = objMap (triι x z t) s₁)
    (h₂ : objMap (faceMap G 2) σ = objMap (triι x y t) s₂) {k : (Hom z t).Object}
    {gk : (Hom y t).Object} {hk : (Hom x t).Object} (a₂ : objMap (triFace₂ x y z) s₃ = f)
    (a₀ : objMap (triFace₀ x y z) s₃ = g) (a₁ : objMap (triFace₁ x y z) s₃ = h)
    (b₂ : objMap (triFace₂ y z t) s₀ = g) (b₀ : objMap (triFace₀ y z t) s₀ = k)
    (b₁ : objMap (triFace₁ y z t) s₀ = gk) (c₂ : objMap (triFace₂ x z t) s₁ = h)
    (c₀ : objMap (triFace₀ x z t) s₁ = k) (c₁ : objMap (triFace₁ x z t) s₁ = hk)
    (d₂ : objMap (triFace₂ x y t) s₂ = f) (d₀ : objMap (triFace₀ x y t) s₂ = gk)
    (d₁ : objMap (triFace₁ x y t) s₂ = hk) :
    ((isSegalDiagram_simplexDiagram hX).compFunctor _ _ _).map
        ((strictComp hX φ a₂ a₀ a₁).hom ×ₘ 𝟙 (edgeObj hX (objMap (homToMap φ z t) k))) ≫
          (strictComp hX φ c₂ c₀ c₁).hom =
      ((isSegalDiagram_simplexDiagram hX).assocIso (edgeObj hX (objMap (homToMap φ x y) f))
          (edgeObj hX (objMap (homToMap φ y z) g)) (edgeObj hX (objMap (homToMap φ z t) k))).hom ≫
        ((isSegalDiagram_simplexDiagram hX).compFunctor _ _ _).map
          (𝟙 (edgeObj hX (objMap (homToMap φ x y) f)) ×ₘ (strictComp hX φ b₂ b₀ b₁).hom) ≫
            (strictComp hX φ d₂ d₀ d₁).hom := by
  obtain ⟨U, e₃, e₀, e₁, e₂⟩ := exists_objMap_triangleMap (φ := φ) σ s₃ s₀ s₁ s₂ h₃ h₀ h₁ h₂
  have e : ∀ {s : LabelledSimplex X.Obj} {T T' : (simplexSpace X s.vert).Obj}, T = T' →
      (⟨T⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hX s.vert)) = ⟨T'⟩ := congrArg FirstHoCat.mk
  exact (isSegalDiagram_simplexDiagram hX).edgeComp_assoc
    (⟨U⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hX _)) (e e₃) (e e₀) (e e₁) (e e₂)
    _ _ _ _ _ _ _ _ _ _ _ _

/-- The class of the identity of a strict morphism is the identity. -/
theorem strictHom_identity (f : (Hom x y).Object) :
    strictHom hX φ (identity f) = 𝟙 (edgeObj hX (objMap (homToMap φ x y) f)) :=
  (congrArg (FirstHoCat.arrow (h := isSegalSpace_edges hX _ _))
    (objMap_homToMap_identity (homToMap φ x y) f)).trans (FirstHoCat.arrow_idHom _)

/-- The class of a strict composite is the composite of the classes. -/
theorem strictHom_comp {f₀ f₁ f₂ : (Hom x y).Object} {F : (Hom f₀ f₁).Object}
    {F' : (Hom f₁ f₂).Object} {F'' : (Hom f₀ f₂).Object} {σ : Simplices (Hom x y) 2}
    (hσ : IsComposite F F' F'' σ) :
    strictHom hX φ F ≫ strictHom hX φ F' = strictHom hX φ F'' := by
  have h₂ := compFirst_triWitness (homToMap φ x y) (objMap_triFace₂_triObj σ hσ)
  have h₀ := compSecond_triWitness (homToMap φ x y) (objMap_triFace₀_triObj σ hσ)
  have h₁ := compComposite_triWitness (homToMap φ x y) (objMap_triFace₁_triObj σ hσ)
  refine (congrArg₂ (fun p q => FirstHoCat.arrow (h := isSegalSpace_edges hX _ _) p ≫
    FirstHoCat.arrow q) h₂ h₀).symm.trans ?_
  exact (FirstHoCat.arrow_comp (h := isSegalSpace_edges hX _ _)
    (objMap (triWitness (homToMap φ x y) f₀ f₁ f₂) (triObj σ hσ))).trans
      (congrArg (FirstHoCat.arrow (h := isSegalSpace_edges hX _ _)) h₁)

end Strict

end CobordismLurie
