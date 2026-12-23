import Canon.Lemmas.DouglasReutter.Strictification.Delooping
import Canon.Lemmas.Links2.Proofs.DouglasReutter.RibbonStateSum

/-!
# The 10j symbols and the state sum of a ribbon category are those of its delooping

`Canon.StateSum.tenJPos` and `Canon.StateSum.tenJNeg` are the 10j symbols of Douglas and Reutter,
and `Canon.StateSum.douglasReutterSum` is their state sum, written for a ribbon fusion category: the
triangles are labelled with objects and the tetrahedra with morphisms.  The official notions
`DouglasReutter.State.tenJ` and `DouglasReutter.stateSum` take a spherical prefusion 2-category.
Every ribbon fusion category has a delooping, a spherical prefusion 2-category with one object, and
on a delooping the notions agree.

## Main results

* `Published2.Links.Delooping.exists_delooping`: the delooping.
* `Published2.Links.Delooping.exists_state`, `Published2.Links.Delooping.exists_labels`: labellings
  by simple objects and states of the delooping, with their spaces of morphisms, their pairings and
  their 10j symbols.
* `Published2.Links.Delooping.tenJ_eq`: the 10j symbol of a state of an oriented triangulation.
* `Published2.Links.Delooping.stateSum_eq_douglasReutterSum`,
  `Published2.Links.Delooping.douglasReutterSum_eq_stateSum`: the state sums.
-/

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory
open PreAbstractSimplicialComplex DouglasReutter
open CraneYetter.Bridge (combinatorialFourManifold)

namespace Published2.Links.Delooping

universe w' w v u v₁ u₁ u₂ i

variable {k : Type w'} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]

variable (k C) in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Canon.IsFiniteSemisimpleSpherical k C] in
/-- Every ribbon fusion category has a delooping that is a spherical prefusion 2-category. -/
theorem exists_delooping :
    ∃ (B : Type u₁) (_ : Bicategory.{v₁, u₁} B) (_ : Bicategory.Strict B)
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear k (a ⟶ b))
      (M : SemistrictMonoidal B) (P : M.PlanarPivotal) (S : Pivotal P),
      M.IsPrefusion k ∧ S.IsSpherical ∧ IsRibbonDelooping k (TensorCat.otherTwist C) S :=
  exists_isRibbonDelooping k _ ⟨inferInstance, TensorCat.isRibbon_otherTwist C⟩

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B}
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

section Symbols

variable {V : Type u₂} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- A labelling `a` of the triangles of an ordered complex with objects of a ribbon category
*describes* a state `Γ` of a prefusion 2-category: linear isomorphisms from the spaces of morphisms
of the tetrahedra, between the products of the labels of two faces, to the associator state spaces
of `Γ`.  They take the trace pairing to the pairing of `Γ`, and the 10j symbols of five morphisms of
the ribbon category to those of `Γ`. -/
structure Description (a : K.OrdTriangle → C) (Γ : State M K) where
  /-- The isomorphism to the positive associator state space of a tetrahedron. -/
  pos (κ : K.OrdTetrahedron) :
    (a κ.face1 ⊗ a κ.face3 ⟶ a κ.face2 ⊗ a κ.face0) ≃ₗ[k] Γ.AssocSpace true κ
  /-- The isomorphism to the negative associator state space of a tetrahedron. -/
  neg (κ : K.OrdTetrahedron) :
    (a κ.face2 ⊗ a κ.face0 ⟶ a κ.face1 ⊗ a κ.face3) ≃ₗ[k] Γ.AssocSpace false κ
  /-- The pairing of the state is the trace pairing. -/
  pairing_eq (κ : K.OrdTetrahedron) (p : a κ.face1 ⊗ a κ.face3 ⟶ a κ.face2 ⊗ a κ.face0)
    (m : a κ.face2 ⊗ a κ.face0 ⟶ a κ.face1 ⊗ a κ.face3) :
    Γ.pairing h S κ (neg κ m) (pos κ p) = Canon.endScalar k (Canon.catTrace (p ≫ m))
  /-- The 10j symbols of the positive 4-simplices agree. -/
  tenJPos_eq (ξ : K.OrdFourSimplex)
    (p0123 : a ξ.face4.face1 ⊗ a ξ.face4.face3 ⟶ a ξ.face4.face2 ⊗ a ξ.face4.face0)
    (p0134 : a ξ.face2.face1 ⊗ a ξ.face2.face3 ⟶ a ξ.face2.face2 ⊗ a ξ.face2.face0)
    (p1234 : a ξ.face0.face1 ⊗ a ξ.face0.face3 ⟶ a ξ.face0.face2 ⊗ a ξ.face0.face0)
    (m0124 : a ξ.face3.face2 ⊗ a ξ.face3.face0 ⟶ a ξ.face3.face1 ⊗ a ξ.face3.face3)
    (m0234 : a ξ.face1.face2 ⊗ a ξ.face1.face0 ⟶ a ξ.face1.face1 ⊗ a ξ.face1.face3) :
    Γ.tenJOfSign h S ξ true (pos _ p1234) (neg _ m0234) (pos _ p0134) (neg _ m0124)
      (pos _ p0123) = Canon.StateSum.tenJPos k p0123 p0134 p1234 m0124 m0234
  /-- The 10j symbols of the negative 4-simplices agree. -/
  tenJNeg_eq (ξ : K.OrdFourSimplex)
    (p0234 : a ξ.face1.face1 ⊗ a ξ.face1.face3 ⟶ a ξ.face1.face2 ⊗ a ξ.face1.face0)
    (p0124 : a ξ.face3.face1 ⊗ a ξ.face3.face3 ⟶ a ξ.face3.face2 ⊗ a ξ.face3.face0)
    (m1234 : a ξ.face0.face2 ⊗ a ξ.face0.face0 ⟶ a ξ.face0.face1 ⊗ a ξ.face0.face3)
    (m0134 : a ξ.face2.face2 ⊗ a ξ.face2.face0 ⟶ a ξ.face2.face1 ⊗ a ξ.face2.face3)
    (m0123 : a ξ.face4.face2 ⊗ a ξ.face4.face0 ⟶ a ξ.face4.face1 ⊗ a ξ.face4.face3) :
    Γ.tenJOfSign h S ξ false (neg _ m1234) (pos _ p0234) (neg _ m0134) (pos _ p0124)
      (neg _ m0123) = Canon.StateSum.tenJNeg k p0234 p0124 m1234 m0134 m0123

variable {S} (hd : IsRibbonDelooping k (TensorCat.otherTwist C) S)

include hd in
/-- A delooping has an equivalence from the ribbon category to the 1-endomorphisms of its object.  A
labelling of the triangles describes every state whose 1-morphisms are the images of the labels. -/
theorem exists_equivalence : ∃ F : C ⥤ EndUnit M, F.IsEquivalence ∧
    ∀ (Γ : State M K) (a : K.OrdTriangle → C) (Y : K.OrdTriangle → EndUnit M),
      (∀ t, HEq (Γ.hom t) ((Y t).unmop : M.tensorUnit ⟶ M.tensorUnit)) →
      (∀ t, Nonempty (F.obj (a t) ≅ Y t)) → Nonempty (Description h S a Γ) := by
  obtain ⟨-, hB, hi, he, hC, hD, -, F, hF, hFe, -, hadd, hsmul, hτ⟩ := hd
  refine ⟨F, hFe, fun Γ a Y hY e => ?_⟩
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  replace e := fun t => (e t).some
  have hp : ∀ κ, ∃ φ : (a κ.face1 ⊗ a κ.face3 ⟶ a κ.face2 ⊗ a κ.face0) ≃ₗ[k]
      Γ.AssocSpace true κ, ∀ x, CellEq (φ x : (Γ.assocLabels κ).1 ⟶ (Γ.assocLabels κ).2)
        ((tensorImageIso F (e κ.face1) (e κ.face3)).inv ≫ F.map x ≫
          (tensorImageIso F (e κ.face2) (e κ.face0)).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocLeft_heq (hY κ.face3) (hY κ.face1))
      (assocRight_heq (hY κ.face0) (hY κ.face2))
  have hm : ∀ κ, ∃ ψ : (a κ.face2 ⊗ a κ.face0 ⟶ a κ.face1 ⊗ a κ.face3) ≃ₗ[k]
      Γ.AssocSpace false κ, ∀ x, CellEq (ψ x : (Γ.assocLabels κ).2 ⟶ (Γ.assocLabels κ).1)
        ((tensorImageIso F (e κ.face2) (e κ.face0)).inv ≫ F.map x ≫
          (tensorImageIso F (e κ.face1) (e κ.face3)).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocRight_heq (hY κ.face0) (hY κ.face2))
      (assocLeft_heq (hY κ.face3) (hY κ.face1))
  choose φ hφ using hp
  choose ψ hψ using hm
  exact ⟨{
    pos := φ
    neg := ψ
    pairing_eq κ p m := DouglasReutter.Delooping.endUnitEquiv_backTrace_catTrace h S
      (θ := TensorCat.otherTwist C) (fun _ => rfl) hi he hC hD hsmul hτ
      (tensorImageIso F (e κ.face1) (e κ.face3)) (p ≫ m)
      ((CellEq.comp (hφ κ p) (hψ κ m)).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop
        (show (_ ≫ F.map p ≫ _) ≫ (_ ≫ F.map m ≫ _) = _ by
          simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]))))
    tenJPos_eq ξ p0123 p0134 p1234 m0124 m0234 :=
      DouglasReutter.Delooping.tenJ_true_eq h S (θ := TensorCat.otherTwist C) (fun _ => rfl)
        hi he hC hD hsmul hτ Γ a hY e ξ (hφ _ _) (hφ _ _) (hφ _ _) (hψ _ _) (hψ _ _)
    tenJNeg_eq ξ p0234 p0124 m1234 m0134 m0123 :=
      DouglasReutter.Delooping.tenJ_false_eq h S (θ := TensorCat.otherTwist C) (fun _ => rfl)
        hi he hC hD hsmul hτ Γ a hY e ξ (hφ _ _) (hφ _ _) (hψ _ _) (hψ _ _) (hψ _ _) }⟩

include hd in
/-- In a delooping every labelling of the triangles with simple objects describes a state. -/
theorem exists_state (a : K.OrdTriangle → C) (ha : ∀ t, Simple (a t)) :
    ∃ Γ : State M K, Nonempty (Description h S a Γ) := by
  obtain ⟨F, hF, H⟩ := exists_equivalence h hd (K := K)
  have := hd.2.1
  choose f hf using fun t => DouglasReutter.Delooping.exists_heq_of_endUnit (M := M)
    (M.tensorObj M.tensorUnit M.tensorUnit) M.tensorUnit (F.obj (a t))
  exact ⟨⟨fun _ => M.tensorUnit, f, fun _ => h.isSimple_tensorUnit, fun t =>
    (simple_iff_simple_of_iso F (Iso.refl _) (hf t)).2 (ha t)⟩, H _ a _ hf fun _ => ⟨Iso.refl _⟩⟩

include hd in
/-- In a delooping every state is described by a labelling of the triangles with simple objects. -/
theorem exists_labels (Γ : State M K) :
    ∃ a : K.OrdTriangle → C, (∀ t, Simple (a t)) ∧ Nonempty (Description h S a Γ) := by
  obtain ⟨F, hF, H⟩ := exists_equivalence h hd (K := K)
  have := hd.2.1
  choose a Y hY e using fun t => exists_iso_obj F (Γ.hom t)
  exact ⟨a, fun t => (simple_iff_simple_of_iso F (e t).some (hY t)).1 (Γ.simple_hom t),
    H Γ a Y hY e⟩

end Symbols

section Triangulation

variable {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X}

omit [TensorCat.IsFusion k C] in
/-- At a 4-simplex of an oriented triangulation the official 10j symbol of a state that is described
by a labelling is the positive symbol of the ribbon category if the orientation agrees with the
order of the vertices, and the negative one if it does not. -/
theorem tenJ_eq {a : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → C}
    {Γ : State M T.complex.toPreAbstractSimplicialComplex} (D : Description h S a Γ)
    (oT : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (p : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      a κ.face1 ⊗ a κ.face3 ⟶ a κ.face2 ⊗ a κ.face0)
    (m : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      a κ.face2 ⊗ a κ.face0 ⟶ a κ.face1 ⊗ a κ.face3) :
    let x := fun s κ => Γ.assocVector (fun κ => D.pos κ (p κ)) (fun κ => D.neg κ (m κ)) s κ
    Γ.tenJ h S oT ξ (x _ ξ.face0) (x _ ξ.face1) (x _ ξ.face2) (x _ ξ.face3) (x _ ξ.face4) =
      if agreesWithOrder oT ξ then
        Canon.StateSum.tenJPos k (p ξ.face4) (p ξ.face2) (p ξ.face0) (m ξ.face3) (m ξ.face1)
      else
        Canon.StateSum.tenJNeg k (p ξ.face1) (p ξ.face3) (m ξ.face0) (m ξ.face2) (m ξ.face4) := by
  refine (Γ.tenJ_assocVector h S oT ξ _ _).trans ?_
  rw [agreesWithOrder]
  simp only [decide_eq_true_eq]
  split_ifs
  · exact D.tenJPos_eq ξ _ _ _ _ _
  · exact D.tenJNeg_eq ξ _ _ _ _ _

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- A complete family of simple objects has one member in each class of simple objects, and the sum
of the squares of their dimensions is the dimension of the category. -/
theorem family_representatives (hJ : Canon.IsCompleteSimpleFamily k J) :
    (∀ a, Simple (J a)) ∧ (∀ a b, Nonempty (J a ≅ J b) → a = b) ∧
      (∀ W : C, Simple W → ∃ a, Nonempty (W ≅ J a)) ∧
      Canon.StateSum.familyDimension k J =
        TensorCat.premodularDimAux k (TensorCat.otherTwist C) := by
  have hs : ∀ a, Simple (J a) := fun a =>
    TensorCat.simple_of_finrank_end_eq_one k _ (hJ.finrank_end a)
  have hi : ∀ a b, Nonempty (J a ≅ J b) → a = b := fun a b ⟨e⟩ =>
    by_contra fun hab => (hJ.not_iso a b hab).false e
  have he : ∀ W : C, Simple W → ∃ a, Nonempty (W ≅ J a) := fun W _ =>
    have := TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k W)
    hJ.exists_iso
  refine ⟨hs, hi, he, ?_⟩
  rw [TensorCat.premodularDimAux, ← finsum_eq_of_bijective
    (fun a => @TensorCat.SimpleClass.mk C _ _ (J a) (hs a)) ⟨fun a b hab => ?_, fun x => ?_⟩
    (fun a => ?_), finsum_eq_sum_of_fintype]
  · rfl
  · exact hi a b (Quotient.exact hab)
  · obtain ⟨a, ⟨e⟩⟩ := he x.out inferInstance
    exact ⟨a, (Quotient.sound (show Nonempty _ from ⟨e.symm⟩)).trans (Quotient.out_eq x)⟩
  · obtain ⟨e⟩ := Quotient.exact
      (Quotient.out_eq (@TensorCat.SimpleClass.mk C _ _ (J a) (hs a)))
    rw [← CraneYetter.Bridge.qdim_eq_ribbonScalarDim fun _ => rfl]
    exact congrArg (fun d => Canon.endScalar k d ^ 2) (Canon.catDim_congr e.symm)

variable [CharZero k] {S} (hd : IsRibbonDelooping k (TensorCat.otherTwist C) S)
  (hS : S.IsSpherical) (Ω : Skeleton M) (hJ : Canon.IsCompleteSimpleFamily k J)

include hd hJ

/-- On every oriented triangulation that is a combinatorial 4-manifold the official state sum of a
delooping is the state sum of the ribbon category in representatives of its simple objects. -/
theorem stateSum_eq_douglasReutterSum
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4) :
    stateSum h S hS (Triangulation.natCard_cofaces_le_two hT) Ω oT =
      Canon.StateSum.douglasReutterSum k J (combinatorialFourManifold T hT oT) := by
  obtain ⟨hs, hi, he, hdim⟩ := family_representatives hJ
  obtain ⟨hR, hB, hi', he', hC, hD, -, F, hF, hFe, -, hadd, hsmul, hτ⟩ := hd
  exact DouglasReutter.Delooping.stateSum_eq_douglasReutterSum (θ := TensorCat.otherTwist C)
    (fun _ => rfl) h S hi' he' hC hD hadd hsmul hτ hT oT J hR hs hi he hdim hS _ Ω

/-- On every ordered oriented combinatorial 4-manifold `N` the state sum of a ribbon fusion category
in representatives of its simple objects is the official state sum of each of its deloopings, on
the triangulation that numbers the vertices of `N` in their order. -/
theorem douglasReutterSum_eq_stateSum {V : Type u₂} [DecidableEq V] [Fintype V]
    (N : Canon.OrientedCombinatorialFourManifold V) :
    Canon.StateSum.douglasReutterSum k J N =
      stateSum h S hS (Triangulation.natCard_cofaces_le_two
        (Triangulation.isCombinatorialFourManifold_triangulation N)) Ω
        (Triangulation.signOrientation N) := by
  rw [stateSum_eq_douglasReutterSum h hd hS Ω hJ
    (Triangulation.isCombinatorialFourManifold_triangulation N)]
  exact (DouglasReutter.douglasReutterSum_eq_of_equiv (g := (Triangulation.numbering N).symm)
    (E := fun n => (CraneYetter.Bridge.simplexEquiv _ n).trans (Triangulation.tupleEquiv N n))
    (fun _ s i => congrArg (Triangulation.numbering N).symm
      (CraneYetter.Bridge.vertex_simplexEquiv s i)) fun _ => rfl).symm

end Triangulation

end Published2.Links.Delooping
