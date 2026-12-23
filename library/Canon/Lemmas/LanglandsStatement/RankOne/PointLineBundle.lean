import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.VectRigid.HomologyBasis
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Line bundles on the point are trivial

Over a field of characteristic zero a complex is homotopy equivalent to its homology, a free
module with zero differential.  If the tensor product of two connective ones is the unit then each
has one generator, of degree zero.  So every line bundle on the point is the structure sheaf.

## Main results

* `DerivedGeometry.nonempty_hoObj_iso_of_homotopyEquiv`: homotopy equivalences are isomorphisms
  in the homotopy category of modules.
* `DerivedGeometry.Prestack.nonempty_iso_structureSheaf_point`: line bundles on the point are
  trivial.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory

noncomputable section

namespace DerivedGeometry

open DGModule (IsHomotopicTo homCycleOfHom)

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q : SemifreeModule R.1.obj}

omit [Algebra ℚ k] in
/-- Homotopic maps have one class. -/
theorem homClass_eq_of_isHomotopicTo {f g : P.toDGModule ⟶ Q.toDGModule}
    (h : IsHomotopicTo f g) :
    DGModule.homClass (homCycleOfHom f) = DGModule.homClass (homCycleOfHom g) := by
  refine QuotientAddGroup.eq.2 ?_
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add_eq_sub]
  exact h.symm

/-- A homotopy equivalence is an isomorphism in the homotopy category of modules. -/
theorem nonempty_hoObj_iso_of_homotopyEquiv (f : P.toDGModule ⟶ Q.toDGModule)
    (g : Q.toDGModule ⟶ P.toDGModule) (hfg : IsHomotopicTo (f ≫ g) (𝟙 _))
    (hgf : IsHomotopicTo (g ≫ f) (𝟙 _)) :
    Nonempty (hoObj (moduleObject R P) ≅ hoObj (moduleObject R Q)) :=
  ⟨{ hom := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom f)).toTruncated
     inv := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom g)).toTruncated
     hom_inv_id := (homMk_chainMapEdge_comp _ _).trans
       ((homMk_chainMapEdge_eq_iff.2 (homClass_eq_of_isHomotopicTo hfg)).trans
         homMk_chainMapEdge_id)
     inv_hom_id := (homMk_chainMapEdge_comp _ _).trans
       ((homMk_chainMapEdge_eq_iff.2 (homClass_eq_of_isHomotopicTo hgf)).trans
         homMk_chainMapEdge_id) }⟩

omit [Algebra ℚ k] in
/-- Homotopic maps of modules with zero differential are equal. -/
theorem eq_of_isHomotopicTo_of_d_eq_zero {M N : DGModule R.1.obj} (hM : ∀ x, M.d x = 0)
    (hN : ∀ x, N.d x = 0) {f g : M ⟶ N} (h : IsHomotopicTo f g) : f = g := by
  obtain ⟨s, -, hs⟩ := h
  refine DGModule.hom_ext fun x => ?_
  have e := DFunLike.congr_fun hs x
  rw [DGModule.homD_apply, hM, hN, map_zero, smul_zero, sub_zero] at e
  exact sub_eq_zero.1 e.symm

/-- An isomorphism in the homotopy category between modules with zero differential is given by
mutually inverse maps. -/
theorem exists_inverse_maps_of_hoObj_iso (hP : ∀ x, P.toDGModule.d x = 0)
    (hQ : ∀ x, Q.toDGModule.d x = 0)
    (e : hoObj (moduleObject R P) ≅ hoObj (moduleObject R Q)) :
    ∃ (f : P.toDGModule ⟶ Q.toDGModule) (g : Q.toDGModule ⟶ P.toDGModule),
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge e.hom
  obtain ⟨d, hd⟩ := exists_homMk_chainMapEdge e.inv
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq d
  have key : ∀ {A B : SemifreeModule R.1.obj} (_ : ∀ x, A.toDGModule.d x = 0)
      (a : A.toDGModule ⟶ B.toDGModule) (b : B.toDGModule ⟶ A.toDGModule),
      Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom a)).toTruncated ≫
        Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom b)).toTruncated =
          𝟙 (hoObj (moduleObject R A)) → a ≫ b = 𝟙 _ := by
    intro A B hA a b hab
    have h := homMk_chainMapEdge_eq_iff.1
      ((homMk_chainMapEdge_comp _ _).symm.trans (hab.trans homMk_chainMapEdge_id.symm))
    have hm := QuotientAddGroup.eq.1 h
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      neg_add_eq_sub] at hm
    exact (eq_of_isHomotopicTo_of_d_eq_zero hA hA (f := 𝟙 _) (g := a ≫ b) hm).symm
  exact ⟨f, g, key hP f g ((congrArg₂ (· ≫ ·) hc hd).trans e.hom_inv_id),
    key hQ g f ((congrArg₂ (· ≫ ·) hd hc).trans e.inv_hom_id)⟩

end

variable {k : Type u} [Field k]

/-- A semifree module over the ground ring whose generators are cycles has zero differential. -/
theorem d_eq_zero_of_differential_ground {M : SemifreeModule (groundAlgebra k).obj}
    (h : ∀ i, M.differential i = 0) (x : M.toDGModule.carrier) : M.toDGModule.d x = 0 := by
  have h' : SemifreeModule.extendD (groundAlgebra k).obj M.differential = 0 :=
    Finsupp.addHom_ext fun i c => by
      rw [SemifreeModule.extendD_single, h]
      show Finsupp.single i (0 : (groundAlgebra k).obj.carrier) + _ • (0 : _ →₀ _) = 0
      rw [Finsupp.single_zero, smul_zero, add_zero]
  exact DFunLike.congr_fun h' x

/-- An element of a degree without generators is zero. -/
theorem eq_zero_of_mem_degSubgroup_ground {M : SemifreeModule (groundAlgebra k).obj} {n : ℤ}
    {x : M.basis →₀ (groundAlgebra k).obj.carrier} (hx : x ∈ M.degSubgroup n)
    (h : ∀ i, M.degree i ≠ n) : x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (sub_ne_zero.2 (h i).symm) (hx i)

variable [CharZero k]

omit [CharZero k] in
/-- The tensor product of free modules with zero differential has zero differential. -/
theorem d_pairTensor_free {ι ι' : Type u} (d : ι → ℤ) (d' : ι' → ℤ)
    (x : (pairTensor (R := groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj d)
      (SemifreeModule.free (groundAlgebra k).obj d')).toDGModule.carrier) :
    (pairTensor (R := groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj d)
      (SemifreeModule.free (groundAlgebra k).obj d')).toDGModule.d x = 0 := by
  refine d_eq_zero_of_differential_ground (fun i => ?_) x
  let F := SemifreeModule.free (groundAlgebra k).obj d
  let F' := SemifreeModule.free (groundAlgebra k).obj d'
  let f := semifreeTensorMap (𝟙 (groundAlgebra k).obj)
    (pairTuple (R := groundSemifree k) F F').obj Finset.univ
  refine ((pairTensor (R := groundSemifree k) F F').d_gen i).symm.trans ?_
  refine (congrArg _ (semifreeTensorMap_genTuple _ _ _ i).symm).trans ?_
  refine (f.d_apply' _).trans (Finset.sum_eq_zero fun a _ => ?_)
  have h0 : ∀ (b : Fin 2) (y : ((pairTuple (R := groundSemifree k) F F').obj b).toDGModule.carrier),
      ((pairTuple (R := groundSemifree k) F F').obj b).toDGModule.d y = 0 :=
    Fin.forall_fin_two.2 ⟨d_free_ground d, d_free_ground d'⟩
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  refine (congrArg f.toFun (congrArg (DGModule.slot (genTuple i) a)
    (DGModule.Homog.ext rfl (h0 a _) : (genTuple i a).boundary =
      ⟨(genTuple i a).degree - 1, 0, zero_mem _⟩))).trans ?_
  exact (f.inSlot (Finset.mem_univ a) (genTuple i) ((genTuple i a).degree - 1)).map_zero

/-- Free modules with zero differential whose tensor product is the unit have one generator
each, of opposite degrees. -/
theorem exists_unique_of_pairTensor_iso {ι ι' : Type u} (d : ι → ℤ) (d' : ι' → ℤ)
    (e : hoObj (moduleObject (groundSemifree k) (pairTensor (R := groundSemifree k)
        (SemifreeModule.free (groundAlgebra k).obj d)
        (SemifreeModule.free (groundAlgebra k).obj d'))) ≅
      hoObj (moduleObject (groundSemifree k) (SemifreeModule.unit (groundAlgebra k).obj))) :
    Subsingleton ι ∧ ∃ i i', d i + d' i' = 0 := by
  let F := SemifreeModule.free (groundAlgebra k).obj d
  let F' := SemifreeModule.free (groundAlgebra k).obj d'
  let T := pairTensor (R := groundSemifree k) F F'
  let U := SemifreeModule.unit (groundAlgebra k).obj
  obtain ⟨f, g, hfg, hgf⟩ := exists_inverse_maps_of_hoObj_iso (d_pairTensor_free d d')
    (d_free_ground _) e
  have hgf' : ∀ x, g.toLinearMap (f.toLinearMap x) = x := fun x => by
    rw [← DGModule.comp_apply, hfg, DGModule.id_apply]
  have hfg' : ∀ x, f.toLinearMap (g.toLinearMap x) = x := fun x => by
    rw [← DGModule.comp_apply, hgf, DGModule.id_apply]
  let E : (T.basis →₀ k) ≃ₗ[k] (PUnit.{u + 1} →₀ k) :=
    { toLinearMap := (f.toLinearMap : (T.basis →₀ k) →ₗ[k] (PUnit.{u + 1} →₀ k))
      invFun := g.toLinearMap
      left_inv := hgf'
      right_inv := hfg' }
  let b : T.basis ≃ PUnit.{u + 1} :=
    ((Finsupp.basisSingleOne (R := k) (ι := T.basis)).map E).indexEquiv Finsupp.basisSingleOne
  have hdeg : ∀ t, T.degree t = 0 := fun t => by
    by_contra ht
    have h0 : f.toLinearMap (T.gen t).val = 0 :=
      eq_zero_of_mem_degSubgroup_ground (M := U) (n := T.degree t)
        (f.map_mem (T.gen t).mem) fun _ => Ne.symm ht
    have h1 := (hgf' (T.gen t).val).symm.trans ((congrArg g.toLinearMap h0).trans (map_zero _))
    exact one_ne_zero ((Finsupp.single_eq_zero.1 h1 :) : (1 : k) = 0)
  let mk : ι → ι' → T.basis := fun i i' a =>
    Fin.cases (motive := fun l => ((pairTuple (R := groundSemifree k) F F').obj l).basis) i
      (fun j => Fin.cases (motive := fun l =>
        ((pairTuple (R := groundSemifree k) F F').obj l.succ).basis) i' (fun j => j.elim0) j) a.1
  let t₀ := b.symm PUnit.unit
  let i₀ : ι := t₀ ⟨0, Finset.mem_univ _⟩
  let i₁ : ι' := t₀ ⟨1, Finset.mem_univ _⟩
  refine ⟨⟨fun i j => congrFun (b.injective (Subsingleton.elim (b (mk i i₁)) (b (mk j i₁))))
    ⟨0, Finset.mem_univ _⟩⟩, i₀, i₁, ?_⟩
  have h := hdeg (mk i₀ i₁)
  change ∑ a : (Finset.univ : Finset (Fin 2)),
    ((pairTuple (R := groundSemifree k) F F').obj a.1).degree (mk i₀ i₁ a) = 0 at h
  rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm, Fin.sum_univ_two] at h
  exact h

/-- A free module on one generator of degree zero is the unit. -/
theorem nonempty_iso_unit_of_subsingleton {ι : Type u} (d : ι → ℤ) [Subsingleton ι] {i : ι}
    (hi : d i = 0) :
    Nonempty (hoObj (moduleObject (groundSemifree k)
        (SemifreeModule.free (groundAlgebra k).obj d)) ≅
      hoObj (moduleObject (groundSemifree k) (SemifreeModule.unit (groundAlgebra k).obj))) := by
  let F := SemifreeModule.free (groundAlgebra k).obj d
  let U := SemifreeModule.unit (groundAlgebra k).obj
  have hj : ∀ j : ι, j = i := fun j => Subsingleton.elim j i
  let f : F.toDGModule ⟶ U.toDGModule := F.lift (fun _ => (U.gen PUnit.unit).val)
    (fun j => by
      have e : F.degree j = U.degree PUnit.unit := (congrArg d (hj j)).trans hi
      exact e ▸ (U.gen PUnit.unit).mem)
    (fun j => (d_free_ground _ _).trans (map_zero _).symm)
  let g : U.toDGModule ⟶ F.toDGModule := U.lift (fun _ => (F.gen i).val)
    (fun j => (show F.degree i = U.degree j from hi) ▸ (F.gen i).mem)
    (fun j => (d_free_ground _ _).trans (map_zero _).symm)
  have hfg : f ≫ g = 𝟙 _ := DGModule.hom_ext fun x => by
    refine (F.apply_eq_extend (f ≫ g) x).trans (Eq.trans ?_
      (F.apply_eq_extend (𝟙 F.toDGModule) x).symm)
    refine congrArg (fun v => F.extend _ v x) (funext fun j => ?_)
    refine (DGModule.comp_apply f g _).trans ?_
    refine (congrArg g.toLinearMap (F.lift_gen _ _ _ j)).trans ((U.lift_gen _ _ _ _).trans ?_)
    exact (congrArg (fun j => (F.gen j).val) (hj j)).symm
  have hgf : g ≫ f = 𝟙 _ := DGModule.hom_ext fun x => by
    refine (U.apply_eq_extend (g ≫ f) x).trans (Eq.trans ?_
      (U.apply_eq_extend (𝟙 U.toDGModule) x).symm)
    refine congrArg (fun v => U.extend _ v x) (funext fun j => ?_)
    refine (DGModule.comp_apply g f _).trans ?_
    exact (congrArg f.toLinearMap (U.lift_gen _ _ _ j)).trans (F.lift_gen _ _ _ _)
  exact nonempty_hoObj_iso_of_homotopyEquiv f g (hfg ▸ IsHomotopicTo.refl _)
    (hgf ▸ IsHomotopicTo.refl _)

namespace Prestack

/-- Every line bundle on the point over a field of characteristic zero is trivial. -/
theorem nonempty_iso_structureSheaf_point (M : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)
    (hM : IsLineBundle (point k) M) :
    Nonempty (hoObj M ≅ hoObj (structureSheaf (point k))) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let R := groundSemifree k
  let C := modTensorCategory R
  let ev : (QCohTensor (point k) : SSet.{u + 1}) ⟶ Mod (algebraVertex R) :=
    evaluation (point k) (groundPoint k)
  have hev : IsSymMonFunctor (qcohProj (point k)) (modProj (algebraVertex R)) ev :=
    isSymMonFunctor_evaluation hq (point k) (groundPoint k)
  have hS := (isSymmetricMonoidal_qcohProj hq (point k)).isCoCartesianFibration
  have hT := (isSymmetricMonoidal_modProj R).isCoCartesianFibration
  let E := InfinityCat.underlyingMap ev hev.1
  have := hS.1
  have hE : (hoFunctor.map E).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (@IsEquivalenceOver.isEquivalence_underlyingMap _ _ _ _ hS.1 hT.1 _
      ((isVectAtGround hq.1).isEquivalenceOver hS hT hev.1))
  have := isEquivalence_underlyingToColours C
  let col := underlyingToColours C
  -- a sheaf is a free complex with zero differential
  have hfree : ∀ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌, IsConnectiveSheaf (point k) x →
      ∃ (ι : Type u) (d : ι → ℤ), (∀ i, 0 ≤ d i) ∧
        Nonempty (hoObj (E.app (op ⦋0⦌) x) ≅
          hoObj (moduleObject R (SemifreeModule.free (groundAlgebra k).obj d))) := by
    intro x hx
    obtain ⟨Q, hQ⟩ := exists_eq_moduleObject (E.app (op ⦋0⦌) x)
    obtain ⟨ι, d, f, g, hfg, hgf⟩ := exists_free_homotopyEquiv Q
    refine ⟨ι, d, fun i => not_lt.1 fun hi => ?_, hQ ▸
      nonempty_hoObj_iso_of_homotopyEquiv (R := R) g f hgf hfg⟩
    have hv : Q.toDGModule.HomologyVanishes (d i) := by
      have h := hx (groundPoint k)
      have e : ((evaluation (point k) (groundPoint k) ≫ (Mod _).ι).app _ x.1) =
          (moduleCategoryIncl R).app _ (moduleObject R Q) :=
        congrArg ((moduleCategoryIncl R).app (op ⦋0⦌)) hQ
      rw [e] at h
      exact h (0 : Fin 1) (d i) hi
    let F := SemifreeModule.free (groundAlgebra k).obj d
    obtain ⟨y, -, hy⟩ := hv (show f.toLinearMap (F.gen i).val ∈ Q.toDGModule.cycles (d i) from
      ⟨f.map_mem (F.gen i).mem, (f.map_d _).symm.trans
        ((congrArg f.toLinearMap (d_free_ground d _)).trans (map_zero _))⟩)
    have h0 : (f ≫ g).toLinearMap (F.gen i).val = 0 := by
      rw [DGModule.comp_apply, ← hy, g.map_d, d_free_ground]
    rw [eq_of_isHomotopicTo_of_d_eq_zero (R := R) (d_free_ground d) (d_free_ground d) hfg,
      DGModule.id_apply] at h0
    exact one_ne_zero ((Finsupp.single_eq_zero.1 h0 :) : (1 : k) = 0)
  obtain ⟨hMc, M', hM'c, t, ht, ht₀⟩ := hM
  obtain ⟨ι, d, hd, ⟨a⟩⟩ := hfree M hMc
  obtain ⟨ι', d', hd', ⟨a'⟩⟩ := hfree M' hM'c
  -- the unit of the modules
  let U := SemifreeModule.unit R.1.obj
  have hunit : ∀ {z : (moduleCategory R) _⦋0⦌}, IsUnitVertex (modProj (algebraVertex R)) z.1 →
      Nonempty (underlyingColour (C := C) z ≅ 𝟙_ _) := fun {z} hz =>
    nonempty_iso_unit_of_isTensorOf (C := C)
      ((congrArg (fun v => IsTensorOf C.proj v z.1) (funext fun i => i.elim0)).mp
        (hz.isTensorOf_const hT 0)) (underlyingColour (C := C) z).2
  obtain ⟨u⟩ := hunit (z := moduleObject R U) (isUnitVertex_unitObject R)
  -- the tensor product with an inverse
  have htu : Nonempty (underlyingColour (C := C) (E.app (op ⦋0⦌) M) ⊗
      underlyingColour (C := C) (E.app (op ⦋0⦌) M') ≅ 𝟙_ _) := by
    have h₂ : IsTensorOf C.proj ![(E.app (op ⦋0⦌) M).1, (E.app (op ⦋0⦌) M').1] (ev.app _ t) :=
      (congrArg (fun v => IsTensorOf C.proj v _) (funext fun i => by fin_cases i <;> rfl)).mp
        (ht.map hev)
    have h₀ : IsTensorOf C.proj ![] (ev.app _ t) :=
      (congrArg (fun v => IsTensorOf C.proj v _) (funext fun i => i.elim0)).mp (ht₀.map hev)
    obtain ⟨w, -, e, he, hpe⟩ := id h₀
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    have h1 := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0)
      (Operators.edgeClass C e)
    obtain ⟨c⟩ := nonempty_iso_tensor_of_isTensorOf h₂ h1
    obtain ⟨c₀⟩ := nonempty_iso_unit_of_isTensorOf h₀ h1
    exact ⟨c.symm ≪≫ c₀⟩
  obtain ⟨c⟩ := htu
  obtain ⟨hι, i, i', hii⟩ := exists_unique_of_pairTensor_iso d d'
    (col.preimageIso (eqToIso (colour_moduleObject _) ≪≫ pairTensorIso _ _ ≪≫
      tensorIso ((eqToIso (colour_moduleObject _)).symm ≪≫ (col.mapIso a).symm)
        ((eqToIso (colour_moduleObject _)).symm ≪≫ (col.mapIso a').symm) ≪≫ c ≪≫ u.symm))
  have := hd i
  have := hd' i'
  obtain ⟨b⟩ := nonempty_iso_unit_of_subsingleton (k := k) d (i := i) (by omega)
  obtain ⟨s⟩ := hunit (z := E.app (op ⦋0⦌) (structureSheaf (point k)))
    ((isUnitVertex_structureSheaf_point k).map hev)
  exact ⟨(hoFunctor.map E).toFunctor.preimageIso (a ≪≫ b ≪≫ col.preimageIso (u ≪≫ s.symm))⟩

end Prestack

end DerivedGeometry

end
