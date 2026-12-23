/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Category
import Canon.Lemmas.HQFT.GCobordism.Proofs.CylinderUnion
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of `G`-cobordisms

The category `Cob^G` is symmetric monoidal: the product is the disjoint union and the unit is the
empty surface.  The mapping cylinder `cyl e` of an isomorphism `e` of `G`-surfaces is an isomorphism
of the category, and all its constraints are of this kind.

## Main definitions and results

* `HQFT.GCob.isoMk e`: the isomorphism of an isomorphism of `G`-surfaces.
* `HQFT.GCob.union f g`: the disjoint union of two morphisms.
* the instances `MonoidalCategory (HQFT.GCob E)` and `SymmetricCategory (HQFT.GCob E)`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory FieldTheoryResults.HQFTUnique

universe v w

noncomputable section

namespace HQFT.GCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {R S T U R' S' T' U' : HomotopyXManifold.{0} X x 2}

/-- A mapping cylinder composed with a `G`-cobordism. -/
theorem cyl_comp_hom (e : R.XHomeomorph S) {W : XCobordism.{0} X x 2}
    (s : S.XHomeomorph W.xBase₀.toHomotopy) (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    (cyl e : (of R : GCob E) ⟶ of S) ≫ hom (.ofX W s t) = hom (.ofX W (e.trans s) t) :=
  comp_mappingCylinder_left e s t

/-- A `G`-cobordism composed with a mapping cylinder. -/
theorem hom_comp_cyl (e : T.XHomeomorph U) {W : XCobordism.{0} X x 2}
    (s : S.XHomeomorph W.xBase₀.toHomotopy) (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    (hom (.ofX W s t) : (of S : GCob E) ⟶ of T) ≫ cyl e = hom (.ofX W s (e.symm.trans t)) :=
  comp_mappingCylinder_right e s t

/-- A cylinder with identifications of its ends is a mapping cylinder. -/
theorem hom_cylinder {M : XManifold.{0} X x 2} {a : S.XHomeomorph M.toHomotopy}
    {b : T.XHomeomorph M.toHomotopy} {e : S.XHomeomorph T}
    (h : ∀ s, b.toDiffeomorph (e.toDiffeomorph s) = a.toDiffeomorph s) :
    (hom (.cylinder a b) : (of S : GCob E) ⟶ of T) = cyl e :=
  (hom_eq_hom_iff.2 (isEquivalent_mappingCylinder h)).symm

/-- The composite of two mapping cylinders. -/
theorem cyl_comp_cyl (e : S.XHomeomorph T) (f : T.XHomeomorph U) :
    (cyl e : (of S : GCob E) ⟶ of T) ≫ cyl f = cyl (e.trans f) :=
  (cyl_comp_hom e _ _).trans (hom_cylinder fun _ => rfl)

/-- An isomorphism of `G`-surfaces gives one in the category. -/
@[simps]
def isoMk (e : S.XHomeomorph T) : (of S : GCob E) ≅ of T where
  hom := cyl e
  inv := cyl e.symm
  hom_inv_id := (cyl_comp_cyl _ _).trans (congrArg cyl
    (HomotopyXManifold.XHomeomorph.ext_apply e.toDiffeomorph.symm_apply_apply))
  inv_hom_id := (cyl_comp_cyl _ _).trans (congrArg cyl
    (HomotopyXManifold.XHomeomorph.ext_apply e.toDiffeomorph.apply_symm_apply))

/-- The disjoint union of two classes of `G`-cobordisms. -/
def union : ((of S : GCob E) ⟶ of T) → ((of S' : GCob E) ⟶ of T') →
    ((of (S.sum S') : GCob E) ⟶ of (T.sum T')) :=
  Quotient.map₂ GCobordism.sum fun _ _ h _ _ h' => h.sum h'

/-- The disjoint union of X-cobordisms with identifications of their ends. -/
theorem union_ofX {W W' : XCobordism.{0} X x 2} (a : S.XHomeomorph W.xBase₀.toHomotopy)
    (b : T.XHomeomorph W.xBase₁.toHomotopy) (a' : S'.XHomeomorph W'.xBase₀.toHomotopy)
    (b' : T'.XHomeomorph W'.xBase₁.toHomotopy) :
    union (hom (.ofX W a b)) (hom (.ofX W' a' b')) = (hom (.ofX (sumCobordism W W')
      ((a.sumCongr a').trans (W.toHomotopy.sumBase₀ W'.toHomotopy))
      ((b.sumCongr b').trans (W.toHomotopy.sumBase₁ W'.toHomotopy))) :
        (of (S.sum S') : GCob E) ⟶ of (T.sum T')) :=
  rfl

/-- The disjoint union of two mapping cylinders. -/
theorem union_cyl (e : S.XHomeomorph T) (f : S'.XHomeomorph T') :
    union (cyl e) (cyl f) = (cyl (e.sumCongr f) : (of (S.sum S') : GCob E) ⟶ of (T.sum T')) :=
  (hom_eq_hom_iff.2 (GCobordism.isEquivalent_sum_cylinder _ _ _ _)).trans (hom_cylinder (by
    rintro (s | s) <;> rfl))

/-- The disjoint union of two composites. -/
theorem union_comp (f : (of S : GCob E) ⟶ of T) (g : (of T : GCob E) ⟶ of U)
    (f' : (of S' : GCob E) ⟶ of T') (g' : (of T' : GCob E) ⟶ of U') :
    union f f' ≫ union g g' = union (f ≫ g) (f' ≫ g') := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨M', rfl⟩ := exists_hom f'
  obtain ⟨N', rfl⟩ := exists_hom g'
  obtain ⟨P, hP⟩ := M.exists_isGluing N
  obtain ⟨P', hP'⟩ := M'.exists_isGluing N'
  rw [hom_comp_hom hP, hom_comp_hom hP']
  exact hom_comp_hom (hP.sum hP')

/-- The associativity of disjoint unions is natural. -/
theorem union_assoc (f : (of S : GCob E) ⟶ of S') (g : (of T : GCob E) ⟶ of T')
    (h : (of U : GCob E) ⟶ of U') :
    union (union f g) h ≫ cyl (.sumAssoc S' T' U') =
      cyl (.sumAssoc S T U) ≫ union f (union g h) := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨P, rfl⟩ := exists_hom h
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  obtain ⟨W', a', b', rfl⟩ := N.exists_ofX
  obtain ⟨W'', a'', b'', rfl⟩ := P.exists_ofX
  simp only [union_ofX]
  rw [hom_comp_cyl, cyl_comp_hom, hom_eq_hom_iff, GCobordism.isEquivalent_ofX_iff]
  refine ⟨Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) W.W ∞ W'.W W''.W,
    W.orientation.isPreserving_sumAssoc W'.orientation W''.orientation, ?_, ?_, ?_⟩
  · convert ContinuousMap.HomotopicRel.refl _
    refine ContinuousMap.ext ?_
    rintro ((p | p) | p) <;> rfl
  · rintro ((p | p) | p) <;> rfl
  · rintro (p | p | p) <;> rfl

/-- The symmetry of disjoint unions is natural. -/
theorem union_comm (f : (of S : GCob E) ⟶ of S') (g : (of T : GCob E) ⟶ of T') :
    union f g ≫ cyl (.sumComm S' T') = cyl (.sumComm S T) ≫ union g f := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  obtain ⟨W', a', b', rfl⟩ := N.exists_ofX
  rw [union_ofX, union_ofX, hom_comp_cyl, cyl_comp_hom, hom_eq_hom_iff,
    GCobordism.isEquivalent_ofX_iff]
  refine ⟨Diffeomorph.sumComm (𝓡∂ (2 + 1)) W.W ∞ W'.W,
    W.orientation.isPreserving_swap W'.orientation, ?_, ?_, ?_⟩
  · convert ContinuousMap.HomotopicRel.refl _
    refine ContinuousMap.ext ?_
    rintro (p | p) <;> rfl
  · rintro (p | p) <;> rfl
  · rintro (p | p) <;> rfl

/-- The unit of disjoint unions is natural. -/
theorem union_empty (f : (of S : GCob E) ⟶ of T) :
    union f (𝟙 (of (.empty X x 2))) ≫ cyl (.sumEmpty T) = cyl (.sumEmpty S) ≫ f := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  let M := Model.emptyX X x 2
  obtain ⟨a', b', h⟩ : ∃ (a' : (HomotopyXManifold.empty X x 2).XHomeomorph
      M.cylinderCobordism.xBase₀.toHomotopy) (b' : (HomotopyXManifold.empty X x 2).XHomeomorph
      M.cylinderCobordism.xBase₁.toHomotopy),
      (𝟙 (of (.empty X x 2)) : (of (.empty X x 2) : GCob E) ⟶ _) = hom (.ofX _ a' b') :=
    ⟨.refl _, .refl _, (hom_cylinder (M := M) fun _ => rfl).symm⟩
  have : IsEmpty M.cylinderCobordism.W := inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × M.M))
  rw [h, union_ofX, hom_comp_cyl, cyl_comp_hom, hom_eq_hom_iff, GCobordism.isEquivalent_ofX_iff]
  refine ⟨Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) W.W ∞ (M' := M.cylinderCobordism.W),
    W.orientation.isPreserving_sumEmpty M.cylinderCobordism.orientation, ?_, ?_, ?_⟩
  · convert ContinuousMap.HomotopicRel.refl _
    refine ContinuousMap.ext ?_
    rintro (p | p)
    exacts [rfl, isEmptyElim p]
  · rintro (p | p)
    exacts [rfl, isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) p]
  · exact fun _ => rfl

/-- The unit of disjoint unions is natural on the left. -/
theorem empty_union (f : (of S : GCob E) ⟶ of T) :
    union (𝟙 (of (.empty X x 2))) f ≫ cyl (.emptySum T) = cyl (.emptySum S) ≫ f := by
  have h (R : HomotopyXManifold.{0} X x 2) :
      (cyl (.emptySum R) : (of ((HomotopyXManifold.empty X x 2).sum R) : GCob E) ⟶ of R) =
        cyl (.sumComm _ R) ≫ cyl (.sumEmpty R) := (cyl_comp_cyl _ _).symm
  rw [h, h, Category.assoc, ← union_empty, ← Category.assoc, union_comm, Category.assoc]

/-- The disjoint union of two identities. -/
theorem union_id (S T : HomotopyXManifold.{0} X x 2) :
    union (𝟙 (of S)) (𝟙 (of T)) = 𝟙 (of (S.sum T) : GCob E) := by
  rw [← cyl_refl, ← cyl_refl, ← cyl_refl, union_cyl]
  exact congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by rintro (x | x) <;> rfl))

/-- The disjoint union of a mapping cylinder and an identity. -/
theorem union_cyl_id (g : S.XHomeomorph T) (U : HomotopyXManifold.{0} X x 2) :
    union (cyl g) (𝟙 (of U)) =
      (cyl (g.sumCongr (.refl U)) : (of (S.sum U) : GCob E) ⟶ of (T.sum U)) := by
  rw [← union_cyl, cyl_refl]

/-- The disjoint union of an identity and a mapping cylinder. -/
theorem union_id_cyl (U : HomotopyXManifold.{0} X x 2) (g : S.XHomeomorph T) :
    union (𝟙 (of U)) (cyl g) =
      (cyl ((HomotopyXManifold.XHomeomorph.refl U).sumCongr g) :
        (of (U.sum S) : GCob E) ⟶ of (U.sum T)) := by
  rw [← union_cyl, cyl_refl]

/-- The pentagon of associators. -/
theorem pentagon (R S T U : HomotopyXManifold.{0} X x 2) :
    union (cyl (.sumAssoc R S T)) (𝟙 (of U)) ≫ cyl (.sumAssoc R (S.sum T) U) ≫
        union (𝟙 (of R)) (cyl (.sumAssoc S T U)) =
      (cyl (.sumAssoc (R.sum S) T U) ≫ cyl (.sumAssoc R S (T.sum U)) :
        (of (((R.sum S).sum T).sum U) : GCob E) ⟶ of (R.sum (S.sum (T.sum U)))) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  exact congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by
    rintro (((x | x) | x) | x) <;> rfl))

/-- The triangle of the associator and the units. -/
theorem triangle (S T : HomotopyXManifold.{0} X x 2) :
    cyl (.sumAssoc S (.empty X x 2) T) ≫ union (𝟙 (of S)) (cyl (.emptySum T)) =
      (union (cyl (.sumEmpty S)) (𝟙 (of T)) :
        (of ((S.sum (.empty X x 2)).sum T) : GCob E) ⟶ of (S.sum T)) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  refine congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply ?_)
  rintro ((p | p) | p)
  · rfl
  · exact isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) p
  · rfl

/-- The product is the disjoint union and the unit is the empty surface. -/
instance : MonoidalCategoryStruct (GCob E) where
  tensorObj S T := of (HomotopyXManifold.sum S T)
  whiskerLeft S _ _ g := union (𝟙 S) g
  whiskerRight f T := union f (𝟙 T)
  tensorHom f g := union f g
  tensorUnit := of (.empty X x 2)
  associator S T U := isoMk (.sumAssoc S T U)
  leftUnitor S := isoMk (.emptySum S)
  rightUnitor S := isoMk (.sumEmpty S)

/-- The disjoint union makes `Cob^G` monoidal. -/
instance : MonoidalCategory (GCob E) :=
  .ofTensorHom
    (id_tensorHom_id := fun S T => union_id S T)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f f' g g' => union_comp f g f' g')
    (associator_naturality := fun f g h => union_assoc f g h)
    (leftUnitor_naturality := fun f => empty_union f)
    (rightUnitor_naturality := fun f => union_empty f)
    (pentagon := fun R S T U => pentagon R S T U)
    (triangle := fun S T => triangle S T)

/-- The first hexagon of the symmetry. -/
theorem hexagon_forward (S T U : HomotopyXManifold.{0} X x 2) :
    cyl (.sumAssoc S T U) ≫ cyl (.sumComm S (T.sum U)) ≫ cyl (.sumAssoc T U S) =
      (union (cyl (.sumComm S T)) (𝟙 (of U)) ≫ cyl (.sumAssoc T S U) ≫
        union (𝟙 (of T)) (cyl (.sumComm S U)) :
          (of ((S.sum T).sum U) : GCob E) ⟶ of (T.sum (U.sum S))) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  exact congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by
    rintro ((x | x) | x) <;> rfl))

/-- The second hexagon of the symmetry. -/
theorem hexagon_reverse (S T U : HomotopyXManifold.{0} X x 2) :
    (isoMk (.sumAssoc S T U)).inv ≫ cyl (.sumComm (S.sum T) U) ≫
        (isoMk (.sumAssoc U S T)).inv =
      (union (𝟙 (of S)) (cyl (.sumComm T U)) ≫ (isoMk (.sumAssoc S U T)).inv ≫
        union (cyl (.sumComm S U)) (𝟙 (of T)) :
          (of (S.sum (T.sum U)) : GCob E) ⟶ of ((U.sum S).sum T)) := by
  simp only [union_cyl_id, union_id_cyl, isoMk_inv, cyl_comp_cyl]
  exact congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by
    rintro (x | x | x) <;> rfl))

/-- The symmetry is its own inverse. -/
theorem symmetry (S T : HomotopyXManifold.{0} X x 2) :
    cyl (.sumComm S T) ≫ cyl (.sumComm T S) = 𝟙 (of (S.sum T) : GCob E) := by
  rw [cyl_comp_cyl, ← cyl_refl]
  exact congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by rintro (x | x) <;> rfl))

/-- The exchange of the pieces of a disjoint union makes `Cob^G` symmetric. -/
instance : SymmetricCategory (GCob E) where
  braiding S T := isoMk (.sumComm S T)
  braiding_naturality_right S _ _ g := union_comm (𝟙 S) g
  braiding_naturality_left f T := union_comm f (𝟙 T)
  hexagon_forward S T U := hexagon_forward S T U
  hexagon_reverse S T U := hexagon_reverse S T U
  symmetry S T := symmetry S T

end HQFT.GCob

end
