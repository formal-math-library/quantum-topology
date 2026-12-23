import Canon.Lemmas.FurtherTheory.AtiyahVectorField
import Canon.Lemmas.FurtherTheory.SemifreeProduct

/-!
# The Atiyah class of a tensor product

The Atiyah class of the tensor product of two semifree modules is `a_E ⊗ 1 + 1 ⊗ a_F`, and the
Atiyah classes of two modules that are paired into a module with Atiyah class zero are adjoint up to
the sign `-1`.

* `FurtherTheory.AtiyahTensor.atiyahClass_product`
* `FurtherTheory.AtiyahTensor.atiyahClass_natural`
* `FurtherTheory.AtiyahTensor.atiyahClass_pairing`
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.Twist

namespace FurtherTheory.AtiyahTensor

open SemifreeProduct DerivedGeometry.DG

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (E F : SemifreeModule R.obj)

/-- The map `a_E ⊗ 1` on elements. -/
noncomputable def left : (product E F).toDGModule.carrier →+
    ((differentials R).tensorSemifree (product E F)).carrier :=
  ((assoc _ E F).1.comp (tensorMap F (boundaryMap E))).comp (pair E F).1

/-- The map `1 ⊗ a_F` on elements. -/
noncomputable def right : (product E F).toDGModule.carrier →+
    ((differentials R).tensorSemifree (product E F)).carrier :=
  ((tensorSwap _ F E).1.comp (left F E)).comp (swap E F).1

theorem left_mem : left E F ∈ gradedHom (product E F).toDGModule
    ((differentials R).tensorSemifree (product E F)) (-1) := by
  simpa [left] using comp_mem_gradedHom (comp_mem_gradedHom (assoc (differentials R) E F).2.1
    (tensorMap_mem_gradedHom F (boundaryMap_mem E).1)) (pair E F).2.1

theorem right_mem : right E F ∈ gradedHom (product E F).toDGModule
    ((differentials R).tensorSemifree (product E F)) (-1) := by
  simpa [right] using comp_mem_gradedHom (comp_mem_gradedHom (tensorSwap (differentials R) F E).2.1
    (left_mem F E)) (swap E F).2.1

open scoped Classical in
theorem left_gen (j l : F.basis) (i m : E.basis) :
    (show F.basis × E.basis →₀ (differentials R).carrier from
      left E F ((product E F).gen (j, i)).val) (l, m) =
      if j = l then universalDerivation R (E.differential i m) else 0 := by
  let b : E.toDGModule.carrier →+ ((differentials R).tensorSemifree E).carrier := boundaryMap E
  have h : (tensorMap F b) ((pair E F).1 ((product E F).gen (j, i)).val) =
      (Finsupp.single j (b (E.gen i).val) :
        F.basis →₀ ((differentials R).tensorSemifree E).carrier) := by
    refine (congrArg (tensorMap F b) ((curry_single E F (j, i) 1).trans (one_smul _ _))).trans ?_
    exact Finsupp.mapRange_single (hf := map_zero b) ..
  let e := assocEquiv (differentials R) E F
  have h' : ∀ y, (e.symm y) (l, m) = (show E.basis →₀ (differentials R).carrier from y l) m :=
    fun y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      rfl
  refine (congrArg (fun y => (e.symm y) (l, m)) h).trans ((h' _).trans ?_)
  rw [Finsupp.single_apply]
  split
  · exact AtiyahVectorField.boundaryMap_single E i m
  · rfl

open scoped Classical in
theorem right_gen (j l : F.basis) (i m : E.basis) :
    (show F.basis × E.basis →₀ (differentials R).carrier from
      right E F ((product E F).gen (j, i)).val) (l, m) =
      if i = m then (sign E F (j, i) * sign E F (l, i)) •
        universalDerivation R (F.differential j l) else 0 := by
  let b : (product F E).toDGModule.carrier →+
    (E.basis × F.basis →₀ (differentials R).carrier) := left F E
  have h : b ((swap E F).1 ((product E F).gen (j, i)).val) =
      sign E F (j, i) • b ((product F E).gen (i, j)).val :=
    (congrArg b (exchange_single E F (j, i) 1)).trans (map_zsmul b _ _)
  refine (exchange_apply F E _ (m, l)).trans ?_
  refine (congrArg (fun x : E.basis × F.basis →₀ (differentials R).carrier =>
    sign F E (m, l) • x (m, l)) h).trans ?_
  rw [Finsupp.smul_apply,
    show b ((product F E).gen (i, j)).val (m, l) = _ from left_gen F E i m j l]
  split
  · next h =>
    subst h
    rw [smul_smul, mul_comm]
    congr 2
    exact congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (mul_comm _ _)
  · rw [smul_zero, smul_zero]

/-- The Atiyah class of a tensor product is `a_E ⊗ 1 + 1 ⊗ a_F`. -/
theorem atiyahClass_product : atiyahClass (product E F) =
    onLeft _ E F (atiyahClass E) + onRight _ E F (atiyahClass F) := by
  classical
  have h : boundaryMap (product E F) = left E F + right E F := by
    refine (product E F).gradedHom_ext (boundaryMap_mem _).1
      (add_mem (left_mem E F) (right_mem E F)) ?_
    rintro ⟨j, i⟩
    refine Finsupp.ext fun p => ?_
    obtain ⟨l, m⟩ := p
    refine (AtiyahVectorField.boundaryMap_single (product E F) (j, i) (l, m)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (left_gen E F j l i m) (right_gen E F j l i m)).symm
    rw [differential_apply, map_add]
    congr 1
    · split
      · rfl
      · exact map_zero _
    · split
      · rw [twistPow_apply _ (F.differential_mem j l), smul_smul, map_zsmul]
        congr 1
        simp only [sign, ← Units.val_mul, ← Int.negOnePow_add]
        congr 1
        rw [Int.negOnePow_eq_iff]
        exact ⟨-(E.degree i * F.degree l), by ring⟩
      · exact map_zero _
  exact congrArg homClass (Subtype.ext h)

section Natural

variable {E F} {G : SemifreeModule R.obj} {n l : ℤ}

/-- The map `1 ⊗ f` on `Ω ⊗ -`. -/
noncomputable def oneTensorCycle (f : homCycles F.toDGModule G.toDGModule n) :
    homCycles ((differentials R).tensorSemifree F) ((differentials R).tensorSemifree G) n :=
  ⟨oneTensor n f.1, oneTensor_mem f.2⟩

/-- The Atiyah class is natural in the graded sense. -/
theorem atiyahClass_natural (h1 : n + -1 = l) (h2 : -1 + n = l)
    (f : homCycles F.toDGModule G.toDGModule n) :
    homComp h1 (atiyahClass G) (homClass f) =
      (n.negOnePow : ℤ) • homComp h2 (homClass (oneTensorCycle f)) (atiyahClass F) := by
  subst h1
  exact QuotientAddGroup.eq_iff_sub_mem.2 (boundary_natural f.2)

/-- If `E ⊗ F` is mapped to a module with Atiyah class zero, then the Atiyah classes of `E` and `F`
are adjoint up to the sign `-1`. -/
theorem atiyahClass_pairing (hG : atiyahClass G = 0)
    (e : homCycles (product E F).toDGModule G.toDGModule 0) :
    homComp (add_zero (-1)) (homClass (oneTensorCycle e)) (onLeft _ E F (atiyahClass E)) =
      -homComp (add_zero (-1)) (homClass (oneTensorCycle e)) (onRight _ E F (atiyahClass F)) := by
  have h := atiyahClass_natural (zero_add (-1)) (add_zero (-1)) e
  rw [hG, map_zero, AddMonoidHom.zero_apply, Int.negOnePow_zero, Units.val_one, one_smul,
    atiyahClass_product, map_add] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Natural

end FurtherTheory.AtiyahTensor
