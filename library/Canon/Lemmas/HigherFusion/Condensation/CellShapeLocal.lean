import Canon.HigherFusion.Condensation.FreeCells
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Existence
import Canon.Lemmas.HigherFusion.Condensation.ShapeDecomposition
import Canon.Lemmas.HigherFusion.Condensation.SourcePushout

/-!
# The representable generates the cell with collapsed faces

In a complete n-fold Segal space the level `(0, k₂, …)` is the space of objects. So restriction
along the collapse of the faces `{j} × (k₂, …)` to points is a weak equivalence of coherent
transformations, and so, the faces being included by a monomorphism, is restriction along the map
from the representable to the cell whose faces are collapsed. Only this constancy is used.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_vertexFacesCollapse`
* `HigherFusion.isWeakEquivalence_precomp_cellShape_inl`
* `HigherFusion.isWeakEquivalence_precomp_of_isPushout_collapse`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory
open HigherCat

universe u

namespace HigherFusion

variable {n : ℕ} (k : Fin (n + 1) → SimplexCategory)

/-- Every morphism followed by a constant one is constant. -/
theorem comp_simplexConst {x y z : SimplexCategory} (f : x ⟶ y) (i : Fin (z.len + 1)) :
    f ≫ SimplexCategory.const y z i = SimplexCategory.const x z i :=
  rfl

/-- The index of the faces of a multi-index at the vertices of its first entry. -/
abbrev faceIndex (k : Fin (n + 1) → SimplexCategory) : Fin (n + 1) → SimplexCategory :=
  (freezeFunctor 0 k).obj k

/-- The index of the objects, written as a face index. -/
abbrev pointIndex (k : Fin (n + 1) → SimplexCategory) : Fin (n + 1) → SimplexCategory :=
  (freezeFunctor 0 k).obj (zeroIndex (n + 1))

/-- The face has length `0` in the first direction. -/
theorem faceIndex_zero : faceIndex k 0 = ⦋0⦌ := by
  simp [faceIndex, freezeFunctor]

/-- The face keeps the other directions. -/
theorem faceIndex_of_ne {i : Fin (n + 1)} (h : i ≠ 0) : faceIndex k i = k i := by
  simp [faceIndex, freezeFunctor, h]

/-- The point has length `0` in every direction. -/
theorem pointIndex_apply (i : Fin (n + 1)) : pointIndex k i = ⦋0⦌ := by
  rcases eq_or_ne i 0 with rfl | h
  · simp [pointIndex, freezeFunctor]
  · simp [pointIndex, freezeFunctor, zeroIndex, h]

/-- The identity of the face at the vertex `j`, as a simplex with constant first entry. -/
def faceElement (j : Fin ((k 0).len + 1)) :
    (firstConstantPresheaf.{u} k).toFunctor.obj (op (faceIndex k)) :=
  ⟨ULift.up fun i => if h : i = 0 then SimplexCategory.const _ _ (h ▸ j)
      else eqToHom (faceIndex_of_ne k h), fun _ => by simp⟩

/-- The vertex `j` as an element at the index of objects. -/
def pointElement (j : Fin ((k 0).len + 1)) :
    (firstVerticesPresheaf.{u} k).obj (op (pointIndex k)) :=
  ULift.up j

/-- A vertex of the first entry as the origin of the face at it. -/
def faceOrigin : firstVerticesPresheaf.{u} k ⟶ (firstConstantPresheaf.{u} k).toFunctor where
  app m := ↾fun j => ⟨ULift.up fun i => if h : i = 0 then SimplexCategory.const _ _ (h ▸ j.down)
      else SimplexCategory.const _ _ 0, fun _ => by simp⟩
  naturality m m' g := by
    ext j
    refine Subtype.ext (ULift.ext _ _ (funext fun i => ?_))
    change (if h : i = 0 then SimplexCategory.const _ _ (h ▸ j.down)
      else SimplexCategory.const _ _ 0) = g.unop i ≫ (if h : i = 0 then
        SimplexCategory.const _ _ (h ▸ j.down) else SimplexCategory.const _ _ 0)
    split_ifs <;> rw [comp_simplexConst]

/-- The origin of a face collapses to its vertex. -/
theorem faceOrigin_comp_collapse :
    faceOrigin.{u} k ≫ firstConstantCollapse k = 𝟙 _ := by
  ext m j
  refine ULift.ext _ _ ?_
  change ((if h : (0 : Fin (n + 1)) = 0 then SimplexCategory.const (m.unop 0) (k 0) (h ▸ j.down)
    else SimplexCategory.const _ _ 0)).toOrderHom 0 = j.down
  rw [dif_pos rfl]
  rfl

/-- The identities of the faces form a universal family. -/
theorem isUniversalFamily_faceElement :
    shapeSpace.IsUniversalFamily (T := (firstConstantPresheaf.{u} k).toFunctor)
      (I := ULift.{u} (Fin ((k 0).len + 1))) fun j => faceElement k j.down := by
  intro d p
  obtain ⟨⟨p⟩, hp⟩ := p
  have : Subsingleton (d.unop 0 ⟶ faceIndex k 0) := by
    rw [faceIndex_zero]
    infer_instance
  let h : d.unop ⟶ faceIndex k := fun i => if hi : i = 0 then
      SimplexCategory.const _ _ 0 else p i ≫ eqToHom (faceIndex_of_ne k hi).symm
  have key : ∀ (j : Fin ((k 0).len + 1)) (g : d.unop ⟶ faceIndex k),
      (firstConstantPresheaf.{u} k).toFunctor.map g.op (faceElement k j) = ⟨⟨p⟩, hp⟩ ↔
        ∀ i, g i ≫ (faceElement.{u} k j).1.down i = p i := fun j g =>
    ⟨fun e i => congrFun (congrArg (fun x => x.1.down) e) i,
      fun e => Subtype.ext (ULift.ext _ _ (funext e))⟩
  refine ⟨⟨⟨(p 0).toOrderHom 0⟩, h.op⟩, (key _ h).2 fun i => ?_, ?_⟩
  · change h i ≫ (if hi : i = 0 then SimplexCategory.const _ _ (hi ▸ (p 0).toOrderHom 0)
      else eqToHom (faceIndex_of_ne k hi)) = p i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [dif_pos rfl, comp_simplexConst]
      ext t : 3
      exact (hp t).symm
    · simp [h, dif_neg hi]
  · rintro ⟨⟨j⟩, g⟩ e
    obtain ⟨g, rfl⟩ : ∃ g' : d.unop ⟶ faceIndex k, g = g'.op := ⟨g.unop, rfl⟩
    have e' := (key j g).1 e
    obtain rfl : j = (p 0).toOrderHom 0 := by
      rw [← e' 0]
      change j = (g 0 ≫ dite ((0 : Fin (n + 1)) = 0) _ _).toOrderHom 0
      rw [dif_pos rfl, comp_simplexConst]
      rfl
    refine congrArg (Sigma.mk _) (congrArg Quiver.Hom.op (funext fun i => ?_))
    rcases eq_or_ne i 0 with rfl | hi
    · exact Subsingleton.elim _ _
    · have := e' i
      change g i ≫ dite (i = 0) _ _ = p i at this
      rw [dif_neg hi] at this
      simp [h, dif_neg hi, ← this]

/-- The vertices form a universal family at the index of objects. -/
theorem isUniversalFamily_pointElement :
    shapeSpace.IsUniversalFamily (T := firstVerticesPresheaf.{u} k)
      (I := ULift.{u} (Fin ((k 0).len + 1))) fun j => pointElement k j.down := by
  intro d p
  have : ∀ i, Subsingleton (d.unop i ⟶ pointIndex k i) := fun i => by
    rw [pointIndex_apply]
    infer_instance
  let h : d.unop ⟶ pointIndex k := fun i => SimplexCategory.const _ _ 0
  refine ⟨⟨p, h.op⟩, rfl, ?_⟩
  rintro ⟨j, g⟩ e
  obtain rfl : j = p := e
  exact congrArg (Sigma.mk j) (Quiver.Hom.unop_inj (funext fun i => Subsingleton.elim _ _))

variable {C : NUpleSimplicialSpace.{u} (n + 1)}

/-- Restriction along the collapse of the faces to points is a weak equivalence of coherent
transformations into a diagram of Kan complexes that is constant on the faces. -/
theorem isWeakEquivalence_precomp_vertexFacesCollapse_of_constant
    (kC : ∀ d, SSet.KanComplex (C.obj d))
    (h0 : IsWeakEquivalence (C.map ((freezeFunctor 0 k).map (toZero k)).op)) :
    IsWeakEquivalence (coherentNat.precomp ((vertexFacesCollapse.{u} n).app k) C) := by
  let H := coherentRan (𝟭 _) C
  have hH : HasFibrantRestrictions H :=
    hasFibrantRestrictions_coherentRan kC
  have hf : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (H.map ((freezeFunctor 0 k).map (zeroVertex k)).op) := by
    have hu : ∀ d, IsWeakEquivalence ((cobar.unit C).app d) :=
      cobar.isWeakEquivalence_unit_app C
    have hw : IsWeakEquivalence (H.map ((freezeFunctor 0 k).map (toZero k)).op) :=
      IsWeakEquivalence.of_comp_left (hu _) ((cobar.unit C).naturality _ ▸ h0.comp (hu _))
    have hv : ((freezeFunctor 0 k).map (toZero k)).op ≫
        ((freezeFunctor 0 k).map (zeroVertex k)).op = 𝟙 _ := by
      rw [← op_comp, ← Functor.map_comp,
        show zeroVertex k ≫ toZero k = 𝟙 _ from funext fun _ => Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, op_id]
    have := epi_of_epi_fac hv
    have := hH.fibration_map ((freezeFunctor 0 k).map (zeroVertex k)).op
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (IsWeakEquivalence.of_comp_left hw ?_)
    rw [← H.map_comp]
    erw [hv]
    erw [H.map_id]
    exact isWeakEquivalence_id _
  have hα : ∀ j : ULift.{u} (Fin ((k 0).len + 1)),
      (faceOrigin.{u} k).app _ (pointElement k j.down) =
        (firstConstantPresheaf.{u} k).toFunctor.map
          ((freezeFunctor 0 k).map (zeroVertex k)).op (faceElement k j.down) := fun j => by
    refine Subtype.ext (ULift.ext _ _ (funext fun i => ?_))
    change (dite (i = 0) _ _ : pointIndex k i ⟶ k i) =
      (freezeFunctor 0 k).map (zeroVertex k) i ≫ dite (i = 0) _ _
    rcases eq_or_ne i 0 with rfl | hi
    · rw [dif_pos rfl, dif_pos rfl, comp_simplexConst]
      rfl
    · rw [dif_neg hi, dif_neg hi]
      ext t : 3
      have hs : ∀ (F G : (Fin (n + 1) → SimplexCategory) ⥤ SimplexCategory) (e : F = G)
          {x y : Fin (n + 1) → SimplexCategory} (v : x ⟶ y) (w : G.obj y = k i)
          (t : Fin ((F.obj x).len + 1)),
          (F.map v ≫ eqToHom (by rw [e, w])).toOrderHom t =
            (G.map v ≫ eqToHom w).toOrderHom (Fin.cast (by rw [e]) t) := by
        rintro F G rfl x y v w t
        rfl
      exact ((hs _ _ ((if_neg (Fin.not_lt_zero i)).trans (if_neg hi)) (zeroVertex k) rfl t).trans
        rfl).symm
  have hs : IsWeakEquivalence (shapeSpace.res (faceOrigin.{u} k) H) :=
    isWeakEquivalence_of_rlp_monomorphisms (shapeSpace.rlp_res_of_universalFamily
      (isUniversalFamily_faceElement k) (isUniversalFamily_pointElement k) _
      (fun _ => ((freezeFunctor 0 k).map (zeroVertex k)).op) hα fun _ => hf)
  have hq : IsWeakEquivalence (shapeSpace.res (firstConstantCollapse.{u} k) H) := by
    refine IsWeakEquivalence.of_comp_right hs ?_
    rw [← shapeSpace.res_comp, faceOrigin_comp_collapse, shapeSpace.res_id]
    exact isWeakEquivalence_id _
  have e := res_comp_shapeSpaceResolutionIso (G := C) (firstConstantCollapse.{u} k)
  change IsWeakEquivalence (HigherCat.coherentNat.res (firstConstantCollapse.{u} k) C)
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    (shapeSpaceResolutionIso _ C).hom) ?_
  rw [← e]
  exact hq.comp (isWeakEquivalence_of_isIso _)

/-- **Collapse of the faces.** Restriction along the collapse of the faces to points is a weak
equivalence of coherent transformations into a complete n-fold Segal space. -/
theorem isWeakEquivalence_precomp_vertexFacesCollapse (hC : IsCompleteNFoldSegal C) :
    IsWeakEquivalence (coherentNat.precomp ((vertexFacesCollapse.{u} n).app k) C) :=
  isWeakEquivalence_precomp_vertexFacesCollapse_of_constant k (fun d => hC.2.1 d.unop)
    (hC.1.2 0 k k)

/-- Restriction along the representable into any pushout of the collapse of the faces is a weak
equivalence of coherent transformations into a diagram of Kan complexes constant on the faces. -/
theorem isWeakEquivalence_precomp_of_isPushout_collapse (kC : ∀ d, SSet.KanComplex (C.obj d))
    (h0 : IsWeakEquivalence (C.map ((freezeFunctor 0 k).map (toZero k)).op))
    {Q : NUpleSimplicialSpace.{u} (n + 1)} {a : (representableFunctor.{u} (n + 1)).obj k ⟶ Q}
    {b : (vertexPoints.{u} n).obj k ⟶ Q}
    (sq : IsPushout ((vertexFacesι.{u} n).app k) ((vertexFacesCollapse.{u} n).app k) a b) :
    IsWeakEquivalence (coherentNat.precomp a C) := by
  have : ∀ d, Mono (((vertexFacesι.{u} n).app k).app d) := fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2
      fun x y h => Subtype.ext h
  have := HigherCat.coherentNat.fibration_precomp_of_mono (G := C)
    ((vertexFacesι.{u} n).app k) kC
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (G := C)
    (F := (vertexFaces.{u} n).obj k) kC
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (G := C)
    (F := (vertexPoints.{u} n).obj k) kC
  obtain ⟨g, hfg, hgf⟩ :=
    (isWeakEquivalence_precomp_vertexFacesCollapse_of_constant k kC h0).exists_homotopyInverse
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse g hfg hgf
    (coherentNat.isPullback_precomp sq)

/-- **The representable generates the collapsed cell.** Restriction along the map from the
representable to the cell with collapsed faces is a weak equivalence of coherent transformations
into a complete n-fold Segal space. -/
theorem isWeakEquivalence_precomp_cellShape_inl (hC : IsCompleteNFoldSegal C) :
    IsWeakEquivalence (coherentNat.precomp
      ((pushout.inl (vertexFacesι.{u} n) (vertexFacesCollapse.{u} n)).app k) C) :=
  isWeakEquivalence_precomp_of_isPushout_collapse k (fun d => hC.2.1 d.unop) (hC.1.2 0 k k)
    ((IsPushout.of_hasPushout _ _).app k)

end HigherFusion
