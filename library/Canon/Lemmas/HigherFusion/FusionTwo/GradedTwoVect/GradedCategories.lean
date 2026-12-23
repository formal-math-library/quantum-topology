/-
Graded finite semisimple categories are graded 2-vector spaces.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.MarkedModels
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.FamilyBiequivalence

/-!
# Graded finite semisimple categories

Over an algebraically closed field the 2-category of graded 2-vector spaces in coordinates is
equivalent to the one of finite semisimple categories with a grading, functors that preserve it
and natural transformations: the vector spaces in each degree form a simple family, and a graded
category is the sum of one copy for each of its simple objects.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.Marked.isSimpleFamily_vecIn`: the simple family.
* `HigherFusion.GradedTwoVect.areLinearlyBiequivalent_graded`: the equivalence.
-/

universe v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple HigherFusion

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type v} [Field k] {C D : FinSemisimpleLinCat.{v, v, v + 1} k}

section Family

variable {I : Type*} {S : I → C} (hd : ∀ A : C, Nonempty (Decomposition S A)) {F F' : C ⟶ D}
include hd

/-- A natural transformation of linear functors is determined at simple objects. -/
theorem hom₂_ext_of_family {τ τ' : F ⟶ F'}
    (h : ∀ i, NatTrans.app τ (S i) = NatTrans.app τ' (S i)) : τ = τ' :=
  natTrans_ext_of_additive (P := F.functor) (Q := F'.functor) hd h

variable (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
include o hs

/-- A natural transformation of linear functors takes any values at simple objects. -/
theorem exists_hom₂_of_family (t : ∀ i, F.functor.obj (S i) ⟶ F'.functor.obj (S i)) :
    ∃ τ : F ⟶ F', ∀ i, NatTrans.app τ (S i) = t i :=
  exists_natTrans_of_additive hd F.functor F'.functor t fun u => natural_of_scalar o hs F F' t u

/-- Two linear functors with isomorphic values at simple objects are isomorphic. -/
theorem nonempty_iso_of_family (h : ∀ i, Nonempty (F.functor.obj (S i) ≅ F'.functor.obj (S i))) :
    Nonempty (F ≅ F') := by
  obtain ⟨τ, hτ⟩ := exists_hom₂_of_family (F := F) (F' := F') hd o hs fun i => (h i).some.hom
  obtain ⟨τ', hτ'⟩ := exists_hom₂_of_family (F := F') (F' := F) hd o hs fun i => (h i).some.inv
  refine ⟨⟨τ, τ', hom₂_ext_of_family hd fun i => ?_, hom₂_ext_of_family hd fun i => ?_⟩⟩
  · exact (congrArg₂ (· ≫ ·) (hτ i) (hτ' i)).trans (Iso.hom_inv_id _)
  · exact (congrArg₂ (· ≫ ·) (hτ' i) (hτ i)).trans (Iso.inv_hom_id _)

end Family

namespace Marked

variable {L : Type}

/-- A functor preserves a grading as soon as it does so at simple objects. -/
theorem preserving_of_family {a b : Graded k L} {I : Type*} {S : I → a.cat}
    {deg : I → L} (h0 : ∀ i, 𝟙 (S i) ≠ 0) (hdeg : ∀ i, a.marking.part (deg i) (S i))
    (hd : ∀ A, Nonempty (Decomposition S A)) {F : a.cat ⟶ b.cat}
    (hF : ∀ i, b.marking.part (deg i) (F.functor.obj (S i))) : preserving a b F := fun l X hX => by
  obtain ⟨d⟩ := hd X
  have hl : ∀ j, deg (d.idx j) = l := fun j => by
    by_contra h
    exact h0 _ (a.prop.eq_zero _ _ h _ _ (hdeg _)
      (a.marking.part_of_retract l hX (d.ι j) (d.π j) (d.ι_π j)) _)
  exact b.marking.of_sumRetract l _ (IsSumRetractOf.mk (fun j => F.functor.obj (S (d.idx j)))
    (fun j => F.functor.map (d.π j)) (fun j => F.functor.map (d.ι j)) (fun j => hl j ▸ hF _)
    (d.sum_map_π_comp_map_ι F.functor))

variable [IsAlgClosed k]

variable (k L) in
/-- The vector spaces in the different degrees form a simple family. -/
theorem isSimpleFamily_vecIn : IsSimpleFamily k (vecIn k : L → Graded k L) := by
  have : Simple (𝟙 (vecObj k)) := simple_id_fgModuleCat k
  obtain ⟨P, h0, hs, hd⟩ := exists_unique_family_of_simple_id (C := vecObj k)
  have o : HomOrthogonal fun _ : PUnit.{1} => P := fun x y h => absurd (Subsingleton.elim x y) h
  refine ⟨fun {g h} hgh f => SemisimpleAbelian.isZero_fullSubcategory _
    (isZero_of_forall_isZero _ fun A => (f.property g A (.inl rfl)).resolve_left hgh),
    fun g η => ?_, fun g h => ?_, fun g f => ?_⟩
  · obtain ⟨c, hc⟩ := hs (NatTrans.app η.hom P)
    exact ⟨c, ObjectProperty.hom_ext _ (hom₂_ext_of_family hd fun _ => hc)⟩
  · exact h0 (congrArg (fun t : 𝟙 (vecIn k g) ⟶ 𝟙 (vecIn k g) => NatTrans.app t.hom P) h)
  · obtain ⟨d⟩ := hd (f.obj.functor.obj P)
    choose ι hι using fun j => exists_hom₂_of_family (F := 𝟙 (vecObj k)) (F' := f.obj) hd o
      (fun _ => hs) fun _ => d.ι j
    choose π hπ using fun j => exists_hom₂_of_family (F := f.obj) (F' := 𝟙 (vecObj k)) hd o
      (fun _ => hs) fun _ => d.π j
    refine ⟨⟨d.n, fun _ => (), fun j => ObjectProperty.homMk (ι j),
      fun j => ObjectProperty.homMk (π j), fun j => ObjectProperty.hom_ext _ ?_,
      fun j j' hj => ObjectProperty.hom_ext _ ?_, ?_⟩⟩
    · exact hom₂_ext_of_family hd fun i => (congrArg₂ (· ≫ ·) (hι j i) (hπ j i)).trans (d.ι_π j)
    · exact hom₂_ext_of_family hd fun i =>
        (congrArg₂ (· ≫ ·) (hι j i) (hπ j' i)).trans (d.ι_π_ne j j' hj)
    · refine (preserving (vecIn k g) (vecIn k g)).ι.map_injective ?_
      refine (Functor.map_sum _ _ _).trans (hom₂_ext_of_family hd fun i => ?_)
      refine (sum_app _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans d.total)
      exact congrArg₂ (· ≫ ·) (hπ j i) (hι j i)

open ZeroObject in
/-- A graded category is the sum of one copy of the vector spaces for each simple object, in the
degree of that object. -/
theorem exists_legs_vecIn (a : Graded k L) :
    ∃ A : GradedTwoVect k L, Nonempty (Legs (vecIn k) A a) := by
  classical
  have : Simple (𝟙 (vecObj k)) := simple_id_fgModuleCat k
  have : HasZeroObject (vecObj k) := hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨P, h0, hs, hd⟩ := exists_unique_family_of_simple_id (C := vecObj k)
  have o : HomOrthogonal fun _ : PUnit.{1} => P := fun x y h => absurd (Subsingleton.elim x y) h
  obtain ⟨I, _, S, oS, hS0, hSs, hSd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := a.cat) k
  choose deg hdeg using fun i => exists_part_of_scalar a.prop (hS0 i) (hSs i)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  choose E hEa hEl hE using fun i => exists_linearFunctor_of_family (k := k) o (fun _ => h0)
    (fun _ => hs) hd fun _ => S i
  choose R hRa hRl hR using fun i => exists_linearFunctor_of_family (k := k) oS hS0 hSs hSd
    fun j => if j = i then P else 0
  let E' : ∀ i, vecIn k (deg i) ⟶ a := fun i => ⟨{ functor := E i },
    preserving_of_family (a := vecIn k (deg i)) (S := fun _ : PUnit.{1} => P)
      (deg := fun _ => deg i) (fun _ => h0) (fun _ => .inl rfl) hd
      fun j => a.marking.part_of_iso _ (hdeg i) (hE i j).some⟩
  let R' : ∀ i, a ⟶ vecIn k (deg i) := fun i => ⟨{ functor := R i },
    preserving_of_family (b := vecIn k (deg i)) hS0 hdeg hSd fun j => by
      by_cases h : j = i
      · exact .inl (congrArg deg h)
      · exact .inr ((isZero_zero _).of_iso ((hR i j).some ≪≫ eqToIso (if_neg h)))⟩
  have hR0 : ∀ i j, j ≠ i → IsZero ((R i).obj (S j)) := fun i j h =>
    (isZero_zero _).of_iso ((hR i j).some ≪≫ eqToIso (if_neg h))
  -- a simple object from its component
  let ε : ∀ i, S i ≅ (E i).obj ((R i).obj (S i)) := fun i =>
    (hE i PUnit.unit).some.symm ≪≫ (E i).mapIso ((hR i i).some ≪≫ eqToIso (if_pos rfl)).symm
  choose p hp using fun i => exists_hom₂_of_family (F := 𝟙 a.cat) (F' := (R' i ≫ E' i).obj) hSd oS
    hSs (Pi.single (M := fun j => S j ⟶ (E i).obj ((R i).obj (S j))) i (ε i).hom)
  choose q hq using fun i => exists_hom₂_of_family (F := (R' i ≫ E' i).obj) (F' := 𝟙 a.cat) hSd oS
    hSs (Pi.single (M := fun j => (E i).obj ((R i).obj (S j)) ⟶ S j) i (ε i).inv)
  refine ⟨⟨Fin n, fun x => deg (e.symm x)⟩, ⟨⟨fun x => E' (e.symm x), fun x => R' (e.symm x),
    fun x => ?_, fun x y hxy => ?_, fun x => ObjectProperty.homMk (p (e.symm x)),
    fun x => ObjectProperty.homMk (q (e.symm x)), ?_⟩⟩⟩
  · obtain ⟨t⟩ := nonempty_iso_of_family (F := (E' (e.symm x) ≫ R' (e.symm x)).obj)
      (F' := 𝟙 (vecObj k)) hd o (fun _ => hs) fun j =>
        ⟨(R _).mapIso (hE _ j).some ≪≫ (hR _ _).some ≪≫ eqToIso (if_pos rfl)⟩
    exact ⟨ObjectProperty.isoMk _ t⟩
  · exact SemisimpleAbelian.isZero_fullSubcategory _ ((IsZero.iff_id_eq_zero _).2
      (hom₂_ext_of_family hd fun j => ((hR0 _ _ (e.symm.injective.ne hxy)).of_iso
        ((R _).mapIso (hE _ j).some)).eq_of_src _ _))
  · refine (preserving a a).ι.map_injective ?_
    refine (Functor.map_sum _ _ _).trans (hom₂_ext_of_family hSd fun j => ?_)
    refine (sum_app _ _ _).trans ((Finset.sum_eq_single (e j) (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · have hne : j ≠ e.symm x := fun h => hx (e.symm_apply_eq.1 h.symm)
      refine (congrArg₂ (· ≫ ·) (hp (e.symm x) j) (hq (e.symm x) j)).trans ?_
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
      exact zero_comp
    · change (fun i => NatTrans.app (p i) (S j) ≫ NatTrans.app (q i) (S j)) (e.symm (e j)) = _
      rw [e.symm_apply_apply]
      refine (congrArg₂ (· ≫ ·) (hp j j) (hq j j)).trans ?_
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact Iso.hom_inv_id _

end Marked

end CategoryTheory.FinSemisimpleLinCat

namespace HigherFusion.GradedTwoVect

/-- **Graded 2-vector spaces are graded categories.** Over an algebraically closed field `k` the
2-category of `G`-graded 2-vector spaces in coordinates is equivalent, as a `k`-linear 2-category,
to the one of `G`-graded finite semisimple categories, linear functors that preserve the grading
and natural transformations. -/
theorem areLinearlyBiequivalent_graded (k : Type v) [Field k] [IsAlgClosed k] (G : Type) :
    AreLinearlyBiequivalent k (GradedTwoVect k G) (FinSemisimpleLinCat.Marked.Graded k G) :=
  have := FinSemisimpleLinCat.Marked.hasFiniteDirectSums_graded k G
  areLinearlyBiequivalent_of_isSimpleFamily
    (FinSemisimpleLinCat.Marked.isSimpleFamily_vecIn k G)
    FinSemisimpleLinCat.Marked.exists_legs_vecIn

end HigherFusion.GradedTwoVect
