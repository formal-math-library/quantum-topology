import Canon.Bridge.Proofs.StateSum.SimplicialInvariant
import Canon.Lemmas.Links2.Proofs.StateSum.OrientedComplex
import Canon.Lemmas.Links2.Proofs.TensorCat.HopfLinkScalar

/-!
# The simplicial invariant of a labelled oriented singular manifold

For a finite semisimple spherical category the functionals of the tetrahedra of a labelled oriented
singular manifold are contracted along its triangles.  `Canon.StateSum.simplicialInvariant` sums
over dual bases of the trace pairings; `StateSum.simplicialInvariant` sums the matrix coefficients
of the partition functions of the state sum model of the category.  The results are equal, for
every oriented singular manifold with ordered simplices and every labelling of its edges.

## Main results

* `Published2.Links.StateSum.isFiniteSemisimpleSpherical_iff`: the two forms of the hypothesis on
  the category agree.
* `Published2.Links.StateSum.simplicialInvariant_eq`: the two invariants agree for labellings by
  simple objects, which are the labels of `StateSum.categoryModel`.
* `Published2.Links.StateSum.simplicialInvariant_familyModel_eq`: they agree for labellings by
  arbitrary objects.
-/

universe w v u t

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex Equiv

namespace Published2.Links.StateSum

section Simplices

variable {V : Type t} [DecidableEq V] [Fintype V] [LT V] {T : Canon.OrientedSingularManifold V}
  (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces)

include hrel in
/-- A relation `<` that is the order of the edges of an oriented singular manifold orders the
simplices of its complex. -/
theorem isOrdered_complex : (complex T).IsOrdered := by
  refine ⟨fun s hs => ?_⟩
  have h {v w : V} (hv : v ∈ s) (hw : w ∈ s) : v < w ↔ T.rel v w :=
    ⟨fun h => (hrel v w).2 ⟨h, mem_faces_of_subset hs (Finset.insert_subset hv
      (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩, fun h => ((hrel v w).1 h).1⟩
  refine ⟨fun v hv hvv => T.rel_irrefl v ((h hv hv).1 hvv), fun x hx y hy z hz hxy hyz =>
    (h hx hz).2 (T.rel_trans hs x hx y hy z hz ((h hx hy).1 hxy) ((h hy hz).1 hyz)),
    fun x hx y hy hne => ?_⟩
  exact (T.rel_or_rel hs x hx y hy hne).imp (h hx hy).2 (h hy hx).2

include hrel in
/-- Two vertices of a simplex with `v < w` are related. -/
theorem rel_of_mem {s : Finset V} (hs : s ∈ T.faces) {v w : V} (hv : v ∈ s) (hw : w ∈ s)
    (h : v < w) : T.rel v w :=
  (hrel v w).2 ⟨h, mem_faces_of_subset (K := complex T) hs (Finset.insert_subset hv
    (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩

/-- The edges of an oriented singular manifold are the ordered edges of its complex. -/
def edgeEquiv : T.Simplex 1 ≃ (complex T).OrdEdge where
  toFun f := ⟨(f.1 0, f.1 1), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2], fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact (hrel _ _).2 p.2 | exact absurd hij (by decide), by
    convert p.2.2 using 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

/-- The triangles of an oriented singular manifold are the ordered triangles of its complex. -/
def triangleEquiv : T.Simplex 2 ≃ (complex T).OrdTriangle where
  toFun f := ⟨(f.1 0, f.1 1, f.1 2), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1,
    ((hrel _ _).1 (f.2.1 1 2 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2], fun i j hij => by
      have h := p.2
      have h01 := rel_of_mem hrel h.2.2 (by simp) (by simp) h.1
      have h12 := rel_of_mem hrel h.2.2 (by simp) (by simp) h.2.1
      have h02 := T.rel_trans h.2.2 _ (by simp) _ (by simp) _ (by simp) h01 h12
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact h01 | exact h12 | exact h02, by
    convert p.2.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

/-- The tetrahedra of an oriented singular manifold are the ordered tetrahedra of its complex. -/
def tetrahedronEquiv : T.Simplex 3 ≃ (complex T).OrdTetrahedron where
  toFun f := ⟨(f.1 0, f.1 1, f.1 2, f.1 3), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1,
    ((hrel _ _).1 (f.2.1 1 2 (by decide))).1, ((hrel _ _).1 (f.2.1 2 3 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2], fun i j hij => by
      have h := p.2
      have h01 := rel_of_mem hrel h.2.2.2 (by simp) (by simp) h.1
      have h12 := rel_of_mem hrel h.2.2.2 (by simp) (by simp) h.2.1
      have h23 := rel_of_mem hrel h.2.2.2 (by simp) (by simp) h.2.2.1
      have h02 := T.rel_trans h.2.2.2 _ (by simp) _ (by simp) _ (by simp) h01 h12
      have h13 := T.rel_trans h.2.2.2 _ (by simp) _ (by simp) _ (by simp) h12 h23
      have h03 := T.rel_trans h.2.2.2 _ (by simp) _ (by simp) _ (by simp) h01 h13
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact h01 | exact h12 | exact h23 | exact h02 | exact h13 | exact h03, by
    convert p.2.2.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

end Simplices

section Category

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k C) in
/-- For corresponding pivotal structures the two notions of an additive spherical category
agree. -/
theorem isAdditiveSpherical_iff [P : Canon.PivotalCategory C] :
    letI := TensorCat.pivotalEquiv C P
    IsAdditiveSpherical k C ↔ Canon.IsAdditiveSpherical k C := by
  let Q := TensorCat.pivotalEquiv C P
  have he : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
    funext fun c => Algebra.algebraMap_eq_smul_one c
  exact ⟨fun _ => IsAdditiveSpherical.toOther fun _ => rfl, fun h =>
    { leftTrace_eq_rightTrace := fun f => (h.trace_eq f).symm
      algebraMap_bijective := he ▸ h.unit_bijective
      finite_hom := h.finiteDimensional }⟩

variable (k C) in
/-- For corresponding pivotal structures the two notions of a finite semisimple spherical category
agree. -/
theorem isFiniteSemisimpleSpherical_iff [P : Canon.PivotalCategory C] :
    letI := TensorCat.pivotalEquiv C P
    IsFiniteSemisimpleSpherical k C ↔ Canon.IsFiniteSemisimpleSpherical k C := by
  let Q := TensorCat.pivotalEquiv C P
  constructor
  · intro h
    have := h.1.1
    exact h.toOther fun _ => rfl
  · intro h
    have := (isAdditiveSpherical_iff k C).2 h.toIsAdditiveSpherical
    exact IsFiniteSemisimpleSpherical.of_other fun _ => rfl

variable {V : Type t} [DecidableEq V] [Fintype V] [LT V] {T : Canon.OrientedSingularManifold V}

/-- The two simplicial invariants of an oriented singular manifold agree for every labelling of its
edges by members of a family `S` of objects, for instance the family of all objects.  The relation
`<` is the order of the simplices; it can be `T.rel` itself. -/
theorem simplicialInvariant_familyModel_eq [P : Canon.PivotalCategory C]
    [hC : Canon.IsFiniteSemisimpleSpherical k C]
    (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces) {J : Type*} (S : J → C)
    (ℓ : (complex T).OrdEdge → J) :
    letI := TensorCat.pivotalEquiv C P
    haveI := (isFiniteSemisimpleSpherical_iff k C).2 hC |>.1.1
    haveI : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
    StateSum.simplicialInvariant (StateSum.familyModel (StateSum.sphericalTrace k) S) (complex T)
        (positiveOrderings T) ℓ =
      Canon.StateSum.simplicialInvariant k T fun e => S (ℓ (edgeEquiv hrel e)) := by
  classical
  let Q := TensorCat.pivotalEquiv C P
  have hA : IsAdditiveSpherical k C := (isFiniteSemisimpleSpherical_iff k C).2 hC |>.1.1
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  have hord := isOrdered_complex hrel
  have hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X :=
    fun _ => rfl
  rw [StateSum.simplicialInvariant_eq_ite, if_pos ⟨isSingularManifold_complex T,
    isOrientation_positiveOrderings T⟩]
  unfold StateSum.Model.contraction Canon.StateSum.simplicialInvariant Canon.pairingContraction
  let _ : Fintype (complex T).OrdTriangle := Fintype.ofEquiv _ (triangleEquiv hrel)
  let _ : Fintype (complex T).OrdTetrahedron := Fintype.ofEquiv _ (tetrahedronEquiv hrel)
  rw [finsum_eq_sum_of_fintype]
  have hpair : ∀ X Y : C, Canon.StateSum.homTracePairing k X Y =
      StateSum.tracePairing (StateSum.sphericalTrace k) X Y := fun X Y =>
    LinearMap.ext₂ fun f g => StateSum.endScalar_catTrace_eq_sphericalTrace hp (f ≫ g)
  have hflip := fun X Y : C => Canon.StateSum.homTracePairing_flip_bijective k X Y
  have hkey (X Y : C) (x : X ⟶ Y) (j : Fin (Module.finrank k (X ⟶ Y))) :
      StateSum.tracePairing (StateSum.sphericalTrace k) X Y x
        (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k X Y) (hflip X Y)
          (Module.finBasis k _) j) = (Module.finBasis k (X ⟶ Y)).repr x j := by
    rw [← hpair]
    exact Canon.pairing_dualBasis_eq_repr _ _ _ x j
  have hdual (X Y : C) : TensorNetwork.IsDualPair
      (StateSum.tracePairing (StateSum.sphericalTrace k) X Y) (Module.finBasis k (X ⟶ Y))
      (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k X Y) (hflip X Y)
        (Module.finBasis k _)) := by
    rw [← hpair]
    exact Canon.isDualPair_pairingDualBasis _ _ _
  refine Fintype.sum_bijective (fun s a => s (triangleEquiv hrel a))
    (Equiv.piCongrLeft (fun x : (complex T).OrdTriangle =>
      Fin (Module.finrank k ((StateSum.familyModel (StateSum.sphericalTrace k) S).H
        (ℓ x.edge0) (ℓ x.edge1) (ℓ x.edge2)))) (triangleEquiv hrel)).symm.bijective
    _ _ fun s => ?_
  rw [finprod_eq_prod_of_fintype]
  refine ((tetrahedronEquiv hrel).prod_comp _).symm.trans (Finset.prod_congr rfl fun τ _ => ?_)
  have hfun : (tetrahedronEquiv hrel τ).toFun = τ.1 := funext fun i => by fin_cases i <;> rfl
  unfold StateSum.Model.tetrahedronWeight Canon.StateSum.tetrahedronValue
  by_cases h : T.sign τ = 1
  · rw [if_pos (hfun.symm ▸ (mem_positiveOrderings_iff τ).2 h), if_pos h]
    refine ((StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hdual _ _) (hdual _ _)
      (hkey _ _) (hkey _ _) _ _ _).trans (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  · rw [if_neg (hfun.symm ▸ fun h' => h ((mem_positiveOrderings_iff τ).1 h')), if_neg h]
    refine ((StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hdual _ _) (hdual _ _)
      (hkey _ _) (hkey _ _) _ _ _).trans (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm

/-- The two simplicial invariants of an oriented singular manifold agree for every labelling of its
edges by simple objects, with the state sum model of the category.  The relation `<` is the order
of the simplices; it can be `T.rel` itself. -/
theorem simplicialInvariant_eq [P : Canon.PivotalCategory C]
    [hC : Canon.IsFiniteSemisimpleSpherical k C]
    (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces)
    (ℓ : (complex T).OrdEdge → {X : C // IsSimpleObject k X}) :
    letI := TensorCat.pivotalEquiv C P
    haveI := (isFiniteSemisimpleSpherical_iff k C).2 hC |>.1.1
    StateSum.simplicialInvariant (StateSum.categoryModel k C) (complex T) (positiveOrderings T) ℓ =
      Canon.StateSum.simplicialInvariant k T fun e => (ℓ (edgeEquiv hrel e) : C) :=
  simplicialInvariant_familyModel_eq hrel (fun a : {X : C // IsSimpleObject k X} => (a : C)) ℓ

end Category

end Published2.Links.StateSum
