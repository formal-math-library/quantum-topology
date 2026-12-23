import Canon.Lemmas.InfinityCat.RigidCospan

/-!
# Rigidified cospans pulled back along a retraction

A functor `φ : J ⥤ I` of thin categories with a section on objects `σ`, such that every arrow
from `i` to an object under `φ` lifts to one from `σ i`, pulls a shape of a rigidified cospan on
`I` back to `J`: parts are preimages and the least objects are chosen by `σ`. When `σ` is a
functor, restriction along it carries locality and the contractibility of the legs to the shape on
`J`, and is a weak equivalence on the relative fibres of the parts at the end.

## Main definitions and results

* `InfinityCat.CospanShape.comap`, with `InfinityCat.CospanShape.isLocal_comap`,
  `InfinityCat.CospanShape.isWeakEquivalence_evalTo_comap_left`,
  `InfinityCat.CospanShape.isWeakEquivalence_evalTo_comap_right`,
  `InfinityCat.CospanShape.isWeakEquivalence_pieceRestrict`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

namespace CospanShape

variable {I J : Type} [SmallCategory I] [SmallCategory J]

/-- The shape pulled back along a functor with liftings of arrows out of a section on objects. -/
def comap (c : CospanShape I) (φ : J ⥤ I) (σ : I → J) (hσ : ∀ i, φ.obj (σ i) = i)
    (hle : ∀ i j, Nonempty (i ⟶ φ.obj j) → Nonempty (σ i ⟶ j)) : CospanShape J where
  P := φ.obj ⁻¹' c.P
  Q := φ.obj ⁻¹' c.Q
  left := σ c.left
  right := σ c.right
  mid := σ c.mid
  left_mem := Set.mem_preimage.2 ((hσ _).symm ▸ c.left_mem)
  right_mem := Set.mem_preimage.2 ((hσ _).symm ▸ c.right_mem)
  mid_mem :=
    ⟨Set.mem_preimage.2 ((hσ _).symm ▸ c.mid_mem.1),
      Set.mem_preimage.2 ((hσ _).symm ▸ c.mid_mem.2)⟩
  left_le _ hj := hle _ _ (c.left_le _ hj)
  right_le _ hj := hle _ _ (c.right_le _ hj)
  mid_le _ hj := hle _ _ (c.mid_le _ hj)
  hom_to _ hi _ hj h := c.hom_to _ hi _ hj (h.map φ.map)
  hom_from _ hi _ hj h := c.hom_from _ hi _ hj (h.map φ.map)
  apex := σ c.apex
  star := σ c.star
  A := φ.obj ⁻¹' c.A
  E := φ.obj ⁻¹' c.E
  apex_le _ := hle _ _ (c.apex_le _)
  star_mem :=
    ⟨Set.mem_preimage.2 ((hσ _).symm ▸ c.star_mem.1),
      Set.mem_preimage.2 ((hσ _).symm ▸ c.star_mem.2)⟩
  apex_mem_A := Set.mem_preimage.2 ((hσ _).symm ▸ c.apex_mem_A)
  star_mem_A := Set.mem_preimage.2 ((hσ _).symm ▸ c.star_mem_A)
  mid_mem_E := Set.mem_preimage.2 ((hσ _).symm ▸ c.mid_mem_E)
  star_mem_E := Set.mem_preimage.2 ((hσ _).symm ▸ c.star_mem_E)
  E_subset _ hj := ⟨(c.E_subset hj).1, (c.E_subset hj).2⟩

variable [Quiver.IsThin I] [Quiver.IsThin J] {B : SSet.{u}} {F : Over B} {b : B _⦋0⦌}

/-- Restriction of the relative fibres of parts with matching least objects is a weak
equivalence. -/
theorem isWeakEquivalence_pieceRestrict (c : CospanShape I) {d : nerve (AsSmall.{u} I) ⟶ B}
    (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c.star)) = b)
    (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)) (hF : SSet.leftFibrations F.hom)
    (c' : CospanShape J) (φ : J ⥤ I) (hstar : φ.obj c'.star = c.star)
    (hb' : (smallMap.{u} φ ≫ d).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj c'.star)) = b)
    {S : Set I} {T : Set J} (hS : c.star ∈ S) (hT : c'.star ∈ T) (h : ∀ j ∈ T, φ.obj j ∈ S)
    {a : J} (ha : a ∈ T) (hle : ∀ j ∈ T, Nonempty (a ⟶ j))
    (hle' : ∀ i ∈ S, Nonempty (φ.obj a ⟶ i)) :
    HigherCat.IsWeakEquivalence (c.pieceRestrict hb x c' φ hstar hb' hS hT h) :=
  relFibre.isWeakEquivalence_restrict _ x hF _ _ _ _
    (mapOver.isWeakEquivalence_precomp_of_vertex hF _ _ (pieceMap_objectVertex φ h ha)
      (leftAnodyne_const_objectVertex (h a ha) hle') (leftAnodyne_const_objectVertex ha hle))

/-- Values at `star` on parts with matching least objects are weak equivalences together. -/
theorem isWeakEquivalence_evalTo_of_functor {d : nerve (AsSmall.{u} I) ⟶ B} (φ : J ⥤ I)
    (hF : SSet.leftFibrations F.hom) {S : Set I} {T : Set J} (h : ∀ j ∈ T, φ.obj j ∈ S)
    {i : I} (hi : i ∈ S) {s : J} (hs : s ∈ T) (his : φ.obj s = i) {a : J} (ha : a ∈ T)
    (hle : ∀ j ∈ T, Nonempty (a ⟶ j)) (hle' : ∀ k ∈ S, Nonempty (φ.obj a ⟶ k))
    (hb : ((objectSubcomplex.{u} S).ι ≫ d).app _ (objectVertex hi) = b)
    (hb' : ((objectSubcomplex.{u} T).ι ≫ smallMap φ ≫ d).app _ (objectVertex hs) = b)
    (h' : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom hb')) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom hb) := by
  subst his
  rw [← mapOver.precomp_evalTo F.hom (pieceMap.{u} φ h) (pieceMap_ι_assoc φ h d)
    (pieceMap_objectVertex φ h hs) hb hb']
  exact (mapOver.isWeakEquivalence_precomp_of_vertex hF _ _ (pieceMap_objectVertex φ h ha)
    (leftAnodyne_const_objectVertex (h a ha) hle') (leftAnodyne_const_objectVertex ha hle)).comp h'

variable (c : CospanShape I) {φ : J ⥤ I} (σ : I ⥤ J) (hσ : ∀ i, φ.obj (σ.obj i) = i)
  (hle : ∀ i j, Nonempty (i ⟶ φ.obj j) → Nonempty (σ.obj i ⟶ j))
  {d : nerve (AsSmall.{u} J) ⟶ B} (hF : SSet.leftFibrations F.hom)

omit [Quiver.IsThin I] [Quiver.IsThin J] in
include hσ in
/-- The section carries parts into their preimages. -/
theorem mem_preimage_obj {S : Set I} {i : I} (hi : i ∈ S) : σ.obj i ∈ φ.obj ⁻¹' S :=
  Set.mem_preimage.2 ((hσ i).symm ▸ hi)

include hF

/-- **Locality of the shape pulled back** from that along the section. -/
theorem isLocal_comap (h : c.toCospanLegs.IsLocal (smallMap σ ≫ d) F) :
    (c.comap φ σ.obj hσ hle).toCospanLegs.IsLocal d F :=
  CospanLegs.isLocal_of_functor c.toCospanLegs (c.comap φ σ.obj hσ hle).toCospanLegs σ
    (fun _ => mem_preimage_obj σ hσ) (fun _ => mem_preimage_obj σ hσ) rfl rfl rfl c.apex_le
    (fun j => hle _ _ (c.apex_le (φ.obj j))) d hF h

variable (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (σ.obj c.star))) = b)
  (hb' : (smallMap.{u} σ ≫ d).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c.star)) = b)

/-- The left leg of the shape pulled back. -/
theorem isWeakEquivalence_evalTo_comap_left
    (h : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} c.P).ι ≫ smallMap σ ≫ d)
      (v := objectVertex c.star_mem.1) hb')) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} (c.comap φ σ.obj hσ hle).P).ι ≫ d)
      (v := objectVertex (c.comap φ σ.obj hσ hle).star_mem.1) hb) :=
  isWeakEquivalence_evalTo_of_functor σ hF (fun _ => mem_preimage_obj σ hσ) _ c.star_mem.1 rfl
    c.left_mem c.left_le (fun _ hj => hle _ _ (c.left_le _ hj)) _ _ h

/-- The right leg of the shape pulled back. -/
theorem isWeakEquivalence_evalTo_comap_right
    (h : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} c.Q).ι ≫ smallMap σ ≫ d)
      (v := objectVertex c.star_mem.2) hb')) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} (c.comap φ σ.obj hσ hle).Q).ι ≫ d)
      (v := objectVertex (c.comap φ σ.obj hσ hle).star_mem.2) hb) :=
  isWeakEquivalence_evalTo_of_functor σ hF (fun _ => mem_preimage_obj σ hσ) _ c.star_mem.2 rfl
    c.right_mem c.right_le (fun _ hj => hle _ _ (c.right_le _ hj)) _ _ h

end CospanShape

end InfinityCat

end
