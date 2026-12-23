/-
The part over a union of components of a class of a surface.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Published2.Bordism.InteriorCupForm
import Canon.Published2.ClopenHomology

/-!
# Parts of classes of a surface

A cohomology class of a space has a part over every open and closed subset.  For a surface the parts
of a class that vanishes on the boundary also vanish there, and classes supported in disjoint unions
of components are orthogonal for the cup product form.

## Main statements

* `Published2.map_cohomologyPart_eq`: parts are compatible with pull-back.
* `Published2.cohomologyPart_mem_supportedClasses`: the part over a union of components is supported
  there.
* `Published2.interiorCupForm_eq_zero_of_disjoint`: orthogonality.
-/

open AlgebraicTopology BordismB Set Published2.ClopenHomology
open scoped Manifold

namespace Published2

section Space

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X}

/-- A class is determined by its restrictions to an open and closed subset and to the
complement. -/
theorem eq_of_restrict_eq (hU : IsClopen U) {n : ℕ} {a b : singularCohomologyB ℝ X ℝ n}
    (h : singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict U) a =
      singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict U) b)
    (h' : singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict Uᶜ) a =
      singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict Uᶜ) b) : a = b :=
  (cohomologyEquivProd ℝ ℝ hU n).injective (Prod.ext h h')

/-- The part of a class over a subset has the same pull-back along a map into the subset. -/
theorem map_cohomologyPart_of_forall_mem (hU : IsClopen U) {n : ℕ} (f : C(Y, X))
    (hf : ∀ y, f y ∈ U) (a : singularCohomologyB ℝ X ℝ n) :
    singularCohomologyB.map ℝ ℝ n f (cohomologyPart ℝ ℝ hU n a) =
      singularCohomologyB.map ℝ ℝ n f a := by
  let g : C(Y, U) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
  have h1 : singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict U)
      (cohomologyPart ℝ ℝ hU n a) =
        singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict U) a :=
    congrArg Prod.fst ((cohomologyEquivProd ℝ ℝ hU n).apply_symm_apply _)
  have h2 := congrArg (singularCohomologyB.map ℝ ℝ n g) h1
  rwa [singularCohomologyB.map_map, singularCohomologyB.map_map] at h2

/-- The part of a class over a subset has pull-back zero along a map that avoids the subset. -/
theorem map_cohomologyPart_of_forall_notMem (hU : IsClopen U) {n : ℕ} (f : C(Y, X))
    (hf : ∀ y, f y ∉ U) (a : singularCohomologyB ℝ X ℝ n) :
    singularCohomologyB.map ℝ ℝ n f (cohomologyPart ℝ ℝ hU n a) = 0 := by
  let g : C(Y, ↥Uᶜ) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
  have h1 : singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id X).restrict Uᶜ)
      (cohomologyPart ℝ ℝ hU n a) = 0 :=
    congrArg Prod.snd ((cohomologyEquivProd ℝ ℝ hU n).apply_symm_apply _)
  have h2 := congrArg (singularCohomologyB.map ℝ ℝ n g) h1
  rwa [singularCohomologyB.map_map, map_zero] at h2

/-- **Parts are compatible with pull-back.** -/
theorem map_cohomologyPart_eq (hU : IsClopen U) {n : ℕ} (f : C(Y, X))
    (a : singularCohomologyB ℝ X ℝ n) :
    singularCohomologyB.map ℝ ℝ n f (cohomologyPart ℝ ℝ hU n a) =
      cohomologyPart ℝ ℝ (hU.preimage f.continuous) n (singularCohomologyB.map ℝ ℝ n f a) := by
  refine eq_of_restrict_eq (hU.preimage f.continuous) ?_ ?_
  · rw [singularCohomologyB.map_map, map_cohomologyPart_of_forall_mem hU _ fun y => y.2,
      map_cohomologyPart_of_forall_mem (hU.preimage f.continuous) _ fun y => y.2,
      singularCohomologyB.map_map]
  · rw [singularCohomologyB.map_map, map_cohomologyPart_of_forall_notMem hU _ fun y => y.2,
      map_cohomologyPart_of_forall_notMem (hU.preimage f.continuous) _ fun y => y.2]

/-- A class is the sum of its parts over an open and closed subset and over the complement. -/
theorem cohomologyPart_add_compl (hU : IsClopen U) {n : ℕ} (a : singularCohomologyB ℝ X ℝ n) :
    cohomologyPart ℝ ℝ hU n a + cohomologyPart ℝ ℝ hU.compl n a = a := by
  refine eq_of_restrict_eq hU ?_ ?_
  · rw [map_add, map_cohomologyPart_of_forall_mem hU _ fun y => y.2,
      map_cohomologyPart_of_forall_notMem hU.compl _ fun y => not_not.2 y.2, add_zero]
  · rw [map_add, map_cohomologyPart_of_forall_notMem hU _ fun y => y.2,
      map_cohomologyPart_of_forall_mem hU.compl _ fun y => y.2, zero_add]

/-- On a connected space the part of a class over an open and closed subset is zero or the class. -/
theorem cohomologyPart_eq_zero_or_eq [PreconnectedSpace X] (hU : IsClopen U) {n : ℕ}
    (a : singularCohomologyB ℝ X ℝ n) :
    cohomologyPart ℝ ℝ hU n a = 0 ∨ cohomologyPart ℝ ℝ hU n a = a := by
  have h (b : singularCohomologyB ℝ X ℝ n) :
      singularCohomologyB.map ℝ ℝ n (ContinuousMap.id X) b = b :=
    LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ n) b
  obtain rfl | rfl := isClopen_iff.1 hU
  · exact .inl ((h _).symm.trans (map_cohomologyPart_of_forall_notMem hU _ (fun _ => id) a))
  · exact .inr ((h _).symm.trans
      ((map_cohomologyPart_of_forall_mem hU _ (fun _ => trivial) a).trans (h a)))

/-- If the pull-back of a class to a connected space is in a subspace, so are those of its parts. -/
theorem map_cohomologyPart_mem [PreconnectedSpace Y] (hU : IsClopen U) {n : ℕ} (f : C(Y, X))
    {a : singularCohomologyB ℝ X ℝ n} {L : Submodule ℝ (singularCohomologyB ℝ Y ℝ n)}
    (ha : singularCohomologyB.map ℝ ℝ n f a ∈ L) :
    singularCohomologyB.map ℝ ℝ n f (cohomologyPart ℝ ℝ hU n a) ∈ L := by
  rw [map_cohomologyPart_eq]
  obtain h | h := cohomologyPart_eq_zero_or_eq (hU.preimage f.continuous)
    (singularCohomologyB.map ℝ ℝ n f a)
  · exact h ▸ zero_mem L
  · rwa [h]

end Space

section Surface

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {A A' : Set S.carrier} {n : ℕ}
  {a b : singularCohomologyB ℝ S.carrier ℝ n}

/-- The part over `A` of a class that vanishes on the boundary is supported in `A`. -/
theorem cohomologyPart_mem_supportedClasses (hA : IsClopen A)
    (ha : a ∈ Bordism.interiorCohomology S n) :
    cohomologyPart ℝ ℝ hA n a ∈ Bordism.supportedClasses S n A := by
  refine ⟨?_, map_cohomologyPart_of_forall_notMem hA _ (fun y => y.2) a⟩
  rw [Bordism.interiorCohomology, SetLike.mem_coe, LinearMap.mem_ker, map_cohomologyPart_eq,
    LinearMap.mem_ker.1 ha, map_zero]

/-- A class supported in `A` has pull-back zero along a map that avoids `A`. -/
theorem map_eq_zero_of_mem_supportedClasses {Y : Type} [TopologicalSpace Y] (f : C(Y, S.carrier))
    (hf : ∀ y, f y ∉ A) (ha : a ∈ Bordism.supportedClasses S n A) :
    singularCohomologyB.map ℝ ℝ n f a = 0 := by
  let g : C(Y, ↥Aᶜ) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
  have h := congrArg (singularCohomologyB.map ℝ ℝ n g) (LinearMap.mem_ker.1 ha.2)
  rwa [singularCohomologyB.map_map, map_zero] at h

/-- Every class that vanishes on the boundary is supported in the whole surface. -/
theorem supportedClasses_univ (S : BordismB M N) (n : ℕ) :
    Bordism.supportedClasses S n univ = Bordism.interiorCohomology S n :=
  inf_eq_left.2 (le_top.trans_eq (singularCohomologyB.ker_map_val_eq_top ℝ ℝ n compl_univ).symm)

/-- A class supported in a subset of `A` is its own part over `A`. -/
theorem cohomologyPart_eq_self (hA : IsClopen A) (h : A' ⊆ A)
    (ha : a ∈ Bordism.supportedClasses S n A') : cohomologyPart ℝ ℝ hA n a = a := by
  refine eq_of_restrict_eq hA (map_cohomologyPart_of_forall_mem hA _ (fun y => y.2) a) ?_
  rw [map_cohomologyPart_of_forall_notMem hA _ fun y => y.2,
    map_eq_zero_of_mem_supportedClasses _ (fun y hy => y.2 (h hy)) ha]

/-- A class supported off `A` has part zero over `A`. -/
theorem cohomologyPart_eq_zero (hA : IsClopen A) (h : Disjoint A A')
    (ha : a ∈ Bordism.supportedClasses S n A') : cohomologyPart ℝ ℝ hA n a = 0 := by
  refine eq_of_restrict_eq hA ?_ ?_
  · rw [map_cohomologyPart_of_forall_mem hA _ fun y => y.2,
      map_eq_zero_of_mem_supportedClasses _ (fun y => disjoint_left.1 h y.2) ha, map_zero]
  · rw [map_cohomologyPart_of_forall_notMem hA _ fun y => y.2, map_zero]

/-- Only the zero class is supported in two disjoint unions of components. -/
theorem disjoint_supportedClasses (hA : IsClopen A) (h : Disjoint A A') :
    Disjoint (Bordism.supportedClasses S n A) (Bordism.supportedClasses S n A') :=
  Submodule.disjoint_def.2 fun _ ha ha' =>
    (cohomologyPart_eq_self hA subset_rfl ha).symm.trans (cohomologyPart_eq_zero hA h ha')

/-- The classes supported in a set are supported in every larger set. -/
theorem supportedClasses_le (h : A ⊆ A') :
    Bordism.supportedClasses S n A ≤ Bordism.supportedClasses S n A' := fun _ ha =>
  ⟨ha.1, map_eq_zero_of_mem_supportedClasses _ (fun y hy => y.2 (h hy)) ha⟩

/-- A class supported in the union of two disjoint unions of components is the sum of its parts over
them. -/
theorem cohomologyPart_add_of_disjoint (hA : IsClopen A) (hA' : IsClopen A') (h : Disjoint A A')
    (ha : a ∈ Bordism.supportedClasses S n (A ∪ A')) :
    cohomologyPart ℝ ℝ hA n a + cohomologyPart ℝ ℝ hA' n a = a := by
  have h' : cohomologyPart ℝ ℝ hA' n (cohomologyPart ℝ ℝ hA.compl n a) =
      cohomologyPart ℝ ℝ hA' n a := by
    refine eq_of_restrict_eq hA' ?_ ?_
    · rw [map_cohomologyPart_of_forall_mem hA' _ fun y => y.2,
        map_cohomologyPart_of_forall_mem hA' _ fun y => y.2,
        map_cohomologyPart_of_forall_mem hA.compl _ fun y => disjoint_right.1 h y.2]
    · rw [map_cohomologyPart_of_forall_notMem hA' _ fun y => y.2,
        map_cohomologyPart_of_forall_notMem hA' _ fun y => y.2]
  have h0 : cohomologyPart ℝ ℝ hA.compl n a ∈ Bordism.supportedClasses S n A' := by
    refine ⟨(cohomologyPart_mem_supportedClasses hA.compl ha.1).1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_cohomologyPart_eq]
    refine eq_of_restrict_eq (hA.compl.preimage
      ((ContinuousMap.id S.carrier).restrict A'ᶜ).continuous) ?_ ?_
    · rw [map_cohomologyPart_of_forall_mem _ _ fun y => y.2, singularCohomologyB.map_map, map_zero]
      exact map_eq_zero_of_mem_supportedClasses _ (fun y hy => hy.elim y.2 y.1.2) ha
    · rw [map_cohomologyPart_of_forall_notMem _ _ fun y => y.2, map_zero]
  rw [← h', cohomologyPart_eq_self hA' subset_rfl h0, cohomologyPart_add_compl]

end Surface

/-- Classes of a surface that are supported in disjoint unions of components are orthogonal for the
cup product form. -/
theorem interiorCupForm_eq_zero_of_disjoint {M N : ClosedOrientedManifold 1} (S : BordismB M N)
    {A A' : Set S.carrier} (hA : IsClopen A) (hA' : IsClopen A') (hd : Disjoint A A')
    {a b : Bordism.interiorCohomology S 1} (ha : a.1 ∈ Bordism.supportedClasses S 1 A)
    (hb : b.1 ∈ Bordism.supportedClasses S 1 A') : Bordism.interiorCupForm S a b = 0 := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  have key {A : Set S.carrier} (hA : IsClopen A) {a : Bordism.interiorCohomology S 1}
      (ha : a.1 ∈ Bordism.supportedClasses S 1 A) :
      ∃ φ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1,
        Bordism.interiorClass S 1 φ = a ∧ ∀ σ, φ.1 σ ≠ 0 → ∀ t, SingularSimplex.toMap σ t ∈ A := by
    obtain ⟨φ, rfl⟩ := Bordism.interiorClass_surjective S 1 a
    let ι : C(A, S.carrier) := (ContinuousMap.id S.carrier).restrict A
    have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
    have hr : IsClopen (range ι) := (Subtype.range_val : range ι = A).symm ▸ hA
    let φ' : relativeCocycles ℝ A ℝ (ι ⁻¹' (𝓡∂ 2).boundary S.carrier) 1 :=
      ⟨singularCochainMap ℝ ℝ 1 ι φ.1, mem_relativeCochains_iff_forall.2 fun σ hσ =>
        mem_relativeCochains_iff_forall.1 φ.2.1 _ hσ, (singularCocycleMap ℝ ℝ 1 ι ⟨φ.1, φ.2.2⟩).2⟩
    refine ⟨relativeCocycleExtend ℝ ℝ 1 ι hι hr subset_rfl φ', Subtype.ext ?_, fun σ hσ => ?_⟩
    · refine eq_of_restrict_eq hA ?_ ?_
      · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        exact singularCochainMap_singularCochainExtend (R := ℝ) 1 ι hι.injective
          (singularCochainMap ℝ ℝ 1 ι φ.1)
      · refine Eq.trans ?_ (LinearMap.mem_ker.1 ha.2).symm
        refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
        refine singularCochainExtend_apply_of_not_exists (R := ℝ) 1 ι _ _ ?_
        rintro ⟨τ, hτ⟩
        have h : (SingularSimplex.toMap τ (stdSimplex.vertex 0) : S.carrier) =
            SingularSimplex.toMap σ (stdSimplex.vertex 0) :=
          congrArg (fun ρ => SingularSimplex.toMap ρ (stdSimplex.vertex 0)) hτ
        exact (SingularSimplex.toMap σ (stdSimplex.vertex 0)).2
          (h ▸ (SingularSimplex.toMap τ (stdSimplex.vertex 0)).2)
    · by_contra h
      refine hσ (singularCochainExtend_apply_of_not_exists (R := ℝ) 1 ι _ _ ?_)
      rintro ⟨τ, rfl⟩
      exact h fun t => (SingularSimplex.toMap τ t).2
  obtain ⟨φ, rfl, hφ⟩ := key hA ha
  obtain ⟨ψ, rfl, hψ⟩ := key hA' hb
  refine ((Bordism.existsUnique_cupForm S).exists.choose_spec z hz φ ψ).trans ?_
  have h0 : cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1 = 0 := funext fun σ => by
    refine (cochainCup_apply _ _ _ _ _ _).trans ?_
    by_contra h
    have h1 := hφ _ (left_ne_zero_of_mul h) (stdSimplex.vertex 1)
    have h2 := hψ _ (right_ne_zero_of_mul h) (stdSimplex.vertex 0)
    rw [SingularSimplex.toMap_map_op_apply, stdSimplex.map_vertex] at h1 h2
    exact disjoint_left.1 hd h1 h2
  rw [h0, Finsupp.linearCombination_zero, LinearMap.zero_apply]

end Published2
