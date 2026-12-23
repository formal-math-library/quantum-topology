import Canon.KLR.Grading
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.PointModule

/-!
# One-dimensional graded modules of Khovanov–Lauda–Rouquier algebras

For a multiset `ν` of pairwise different colours and a sequence `s` of content `ν` such that
the polynomials `Q` of the neighbouring colours of `s` have no constant term, the augmentation
`KLRAlgebra.augment` of `R(ν)` at `s` makes the ground ring a graded `R(ν)`-module placed in
degree `0`: the idempotent `1_s` acts as the identity, and the other idempotents, the dots and
the crossings act as zero.

* `KLRAlgebra.augmentModule`: this graded module.
* `KLRAlgebra.augmentModuleFirst`, `KLRAlgebra.augmentModuleSecond`: for two colours `i ≠ j`
  with `i · j + j · i ≠ 0`, the modules of `R(i + j)` at the sequences `ij` and `ji`. The
  idempotent of the parabolic inclusion of `R(i) ⊗ R(j)` is `1_{ij}`: it acts as the identity
  on the first module and as zero on the second.
-/

universe u

namespace KLRAlgebra

variable {I k : Type u} [CommRing k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] {ν : Multiset I} (hν : ν.Nodup) (s : Seq ν)
  (hs : ∀ a, (Q (s (lo a)) (s (hi a))).coeff 0 = 0)

omit [Fact (IsHomogeneous c Q)] in
/-- The augmentation is homogeneous for the trivial grading of the ground ring: it is zero on
the homogeneous elements of degree other than `0`. -/
theorem augment_mem_trivialGrading {n : ℤ} {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν n) :
    augment Q hν s hs x ∈ GradedModule.trivialGrading k n := by
  by_cases hn : n = 0
  · rw [hn]
    exact GradedModule.mem_trivialGrading_zero _
  · rw [GradedModule.mem_trivialGrading_of_ne hn]
    exact augment_eq_zero_of_mem_grading c Q hν s hs n x hn hx

/-- The one-dimensional graded module of `R(ν)` at the sequence `s`: the ground ring, placed
in degree `0`, on which `R(ν)` acts through its augmentation at `s`. -/
noncomputable def augmentModule : GradedModuleCatB (grading c Q ν) where
  carrier := k
  isModule := Module.compHom k (augment Q hν s hs : KLRAlgebra Q ν →+* k)
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := fun ha hm => (GradedModule.smul_mem_concentratedAt (K := k) (V := k) 0
    (augment_mem_trivialGrading c Q hν s hs ha) hm :)

/-- An element of `R(ν)` acts on the one-dimensional module at `s` through the augmentation. -/
theorem smul_augmentModule (a : KLRAlgebra Q ν) (x : augmentModule c Q hν s hs) :
    a • x = (augment Q hν s hs a * (show k from x) : k) :=
  rfl

/-- Every element of the one-dimensional module at `s` has degree `0`. -/
theorem mem_deg_zero_augmentModule (x : augmentModule c Q hν s hs) :
    x ∈ (augmentModule c Q hν s hs).deg 0 :=
  GradedModule.mem_concentratedAt_self (G := k) 0 x

/-- The one-dimensional module at `s` has no element of degree `n ≠ 0` other than zero. -/
theorem eq_zero_of_mem_deg_augmentModule {n : ℤ} (hn : n ≠ 0) {x : augmentModule c Q hν s hs}
    (hx : x ∈ (augmentModule c Q hν s hs).deg n) : x = 0 :=
  (GradedModule.mem_concentratedAt_of_ne (G := k) hn).1 hx

/-- The one-dimensional module at `s` has an element other than zero when the ground ring is
not zero. -/
theorem exists_ne_zero_augmentModule [Nontrivial k] :
    ∃ x : augmentModule c Q hν s hs, x ≠ 0 :=
  ⟨(1 : k), one_ne_zero (α := k)⟩

section Pair

open KLR.TensorProductAlgebra (seqPair nodup_pair coeff_zero_of_pair seqPair_zero)

variable {i j : I}

/-- The sequence `ji`, as a sequence of content `i + j`. -/
def seqPairRev (i j : I) : Seq (({i} : Multiset I) + {j}) :=
  (seqPair j i).cast (add_comm ({j} : Multiset I) {i})

/-- The sequences `ij` and `ji` are different when `i ≠ j`. -/
theorem seqPair_ne_seqPairRev (hij : i ≠ j) : seqPair i j ≠ seqPairRev i j := fun h => by
  have h0 : 0 < Multiset.card (({i} : Multiset I) + {j}) := by simp
  have h1 := congrArg (fun u : Seq (({i} : Multiset I) + {j}) => u ⟨0, h0⟩) h
  have h2 : seqPairRev i j ⟨0, h0⟩ = j := by
    rw [seqPairRev, Seq.cast_apply]
    exact seqPair_zero _ rfl
  have h3 : seqPair i j ⟨0, h0⟩ = i := seqPair_zero _ rfl
  exact hij (h3.symm.trans (h1.trans h2))

/-- The idempotent of the parabolic inclusion of `R(i) ⊗ R(j)` is the idempotent `1_{ij}`. -/
theorem splitIdem_eq_idem_seqPair (i j : I) :
    splitIdem Q ({i} : Multiset I) {j} = idem Q (seqPair i j) := by
  have hi : Subsingleton (Seq ({i} : Multiset I)) :=
    Seq.subsingleton_of_forall_eq (forall_eq_singleton i)
  have hj : Subsingleton (Seq ({j} : Multiset I)) :=
    Seq.subsingleton_of_forall_eq (forall_eq_singleton j)
  rw [splitIdem, Fintype.sum_subsingleton _ (Seq.single i),
    Fintype.sum_subsingleton _ (Seq.single j)]
  rfl

/-- The idempotent of the parabolic inclusion of `R(j) ⊗ R(i)`, read in `R(i + j)`, is the
idempotent `1_{ji}`. -/
theorem congr_splitIdem_eq_idem_seqPairRev (i j : I) :
    congr Q (add_comm ({j} : Multiset I) {i}) (splitIdem Q ({j} : Multiset I) {i}) =
      idem Q (seqPairRev i j) := by
  rw [splitIdem_eq_idem_seqPair, congr_idem]
  rfl

variable (hij : i ≠ j) (hc : c i j + c j i ≠ 0)

/-- For two colours `i ≠ j` with `i · j + j · i ≠ 0`, the one-dimensional graded module of
`R(i + j)` on which the idempotent `1_{ij}` acts as the identity. -/
noncomputable def augmentModuleFirst : GradedModuleCatB (grading c Q (({i} : Multiset I) + {j})) :=
  augmentModule c Q (nodup_pair hij) (seqPair i j) (coeff_zero_of_pair c Q hij hc _)

/-- For two colours `i ≠ j` with `i · j + j · i ≠ 0`, the one-dimensional graded module of
`R(i + j)` on which the idempotent `1_{ji}` acts as the identity. -/
noncomputable def augmentModuleSecond :
    GradedModuleCatB (grading c Q (({i} : Multiset I) + {j})) :=
  augmentModule c Q (nodup_pair hij) (seqPairRev i j) (coeff_zero_of_pair c Q hij hc _)

/-- The first module has an element other than zero when the ground ring is not zero. -/
theorem exists_ne_zero_augmentModuleFirst [Nontrivial k] :
    ∃ x : augmentModuleFirst c Q hij hc, x ≠ 0 :=
  exists_ne_zero_augmentModule c Q _ _ _

/-- The second module has an element other than zero when the ground ring is not zero. -/
theorem exists_ne_zero_augmentModuleSecond [Nontrivial k] :
    ∃ x : augmentModuleSecond c Q hij hc, x ≠ 0 :=
  exists_ne_zero_augmentModule c Q _ _ _

/-- Every element of the first module has degree `0`. -/
theorem mem_deg_zero_augmentModuleFirst (x : augmentModuleFirst c Q hij hc) :
    x ∈ (augmentModuleFirst c Q hij hc).deg 0 :=
  mem_deg_zero_augmentModule c Q _ _ _ x

/-- Every element of the second module has degree `0`. -/
theorem mem_deg_zero_augmentModuleSecond (x : augmentModuleSecond c Q hij hc) :
    x ∈ (augmentModuleSecond c Q hij hc).deg 0 :=
  mem_deg_zero_augmentModule c Q _ _ _ x

/-- The first module has no element of degree `n ≠ 0` other than zero. -/
theorem eq_zero_of_mem_deg_augmentModuleFirst {n : ℤ} (hn : n ≠ 0)
    {x : augmentModuleFirst c Q hij hc} (hx : x ∈ (augmentModuleFirst c Q hij hc).deg n) :
    x = 0 :=
  eq_zero_of_mem_deg_augmentModule c Q _ _ _ hn hx

/-- The second module has no element of degree `n ≠ 0` other than zero. -/
theorem eq_zero_of_mem_deg_augmentModuleSecond {n : ℤ} (hn : n ≠ 0)
    {x : augmentModuleSecond c Q hij hc} (hx : x ∈ (augmentModuleSecond c Q hij hc).deg n) :
    x = 0 :=
  eq_zero_of_mem_deg_augmentModule c Q _ _ _ hn hx

/-- The idempotent `1_{ij}` acts as the identity on the first module. -/
theorem splitIdem_smul_augmentModuleFirst (x : augmentModuleFirst c Q hij hc) :
    splitIdem Q ({i} : Multiset I) {j} • x = x := by
  rw [splitIdem_eq_idem_seqPair]
  change (augment Q (nodup_pair hij) (seqPair i j) (coeff_zero_of_pair c Q hij hc _)
    (idem Q (seqPair i j)) * (show k from x) : k) = x
  rw [augment_idem, if_pos rfl, one_mul]

/-- The idempotent `1_{ij}` acts as zero on the second module. -/
theorem splitIdem_smul_augmentModuleSecond (x : augmentModuleSecond c Q hij hc) :
    splitIdem Q ({i} : Multiset I) {j} • x = 0 := by
  rw [splitIdem_eq_idem_seqPair]
  change (augment Q (nodup_pair hij) (seqPairRev i j) (coeff_zero_of_pair c Q hij hc _)
    (idem Q (seqPair i j)) * (show k from x) : k) = 0
  rw [augment_idem, if_neg (seqPair_ne_seqPairRev hij), zero_mul]

/-- The idempotent `1_{ji}` acts as zero on the first module. -/
theorem congr_splitIdem_smul_augmentModuleFirst (x : augmentModuleFirst c Q hij hc) :
    congr Q (add_comm ({j} : Multiset I) {i}) (splitIdem Q ({j} : Multiset I) {i}) • x = 0 := by
  rw [congr_splitIdem_eq_idem_seqPairRev]
  change (augment Q (nodup_pair hij) (seqPair i j) (coeff_zero_of_pair c Q hij hc _)
    (idem Q (seqPairRev i j)) * (show k from x) : k) = 0
  rw [augment_idem, if_neg (Ne.symm (seqPair_ne_seqPairRev hij)), zero_mul]

/-- The idempotent `1_{ji}` acts as the identity on the second module. -/
theorem congr_splitIdem_smul_augmentModuleSecond (x : augmentModuleSecond c Q hij hc) :
    congr Q (add_comm ({j} : Multiset I) {i}) (splitIdem Q ({j} : Multiset I) {i}) • x = x := by
  rw [congr_splitIdem_eq_idem_seqPairRev]
  change (augment Q (nodup_pair hij) (seqPairRev i j) (coeff_zero_of_pair c Q hij hc _)
    (idem Q (seqPairRev i j)) * (show k from x) : k) = x
  rw [augment_idem, if_pos rfl, one_mul]

end Pair

section Graph

/-- In the graph with two vertices joined by an edge, `0 · 1 + 1 · 0 = -2` is not zero. -/
theorem graphForm_top_add_ne_zero :
    graphForm (⊤ : SimpleGraph (Fin 2)) 0 1 + graphForm (⊤ : SimpleGraph (Fin 2)) 1 0 ≠ 0 := by
  simp [graphForm]

end Graph

end KLRAlgebra
