/-
The homology of a graded differential module is the direct sum of the homologies of its pieces.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Canon.Lemmas.Filtration.Basic

/-!
# The total homology of a graded differential module

Let `d` be an endomorphism of a module `M` that is the direct sum of submodules `P i`, `i : ℤ`,
with `d (P i) ≤ P (i + 1)`.  The homology in degree `i` is the module of the elements of `P i`
killed by `d`, modulo the images under `d` of the elements of `P (i - 1)`; the total homology is
`ker d / im d`, written `LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)`.

## Main results

* `ModuleComplex.piecesTotalEquiv`: the direct sum of the homologies in all degrees is linearly
  equivalent to the total homology.
* `ModuleComplex.isInternal_inducedFiltration`: the total homology is the internal direct sum of
  the submodules of the classes of the cycles lying in `P i`.
* `ModuleComplex.piecesTotalEquiv_mem_inducedFiltration_iff`: a filtration of `M` whose terms
  contain the components of their elements induces on the total homology the filtration by the
  families of classes that are represented, degree by degree, in the term.
* `ModuleComplex.supportedOnDecomposition`: the functions on a finite type with a degree are the
  direct sum of the functions supported on each degree, so that the results apply to an
  endomorphism of the functions on a finite type that raises a degree by one.
-/

open DirectSum

namespace ModuleComplex

section Total

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (d : M →ₗ[R] M) (P : ℤ → Submodule R M)

/-- The map from the homology in one degree to the total homology induced by the inclusion of
the cycles of that degree into all cycles. -/
def pieceToTotal (i : ℤ) :
    (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) →ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (by
    rintro z ⟨w, -, hw⟩
    exact ⟨w, hw⟩)

/-- The map from the homology in degree `i` to the total homology sends the class of a cycle to
its class. -/
theorem pieceToTotal_mk (i : ℤ) (z : ↥(LinearMap.ker d ⊓ P i)) :
    pieceToTotal d P i (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩ :=
  rfl

/-- The map from the direct sum of the homologies in all degrees to the total homology. -/
def piecesToTotal :
    (⨁ i : ℤ, (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) →ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  DirectSum.toModule R ℤ _ (pieceToTotal d P)

/-- The map from the direct sum sends the class of a cycle of degree `i`, placed in the summand
`i`, to its class in the total homology. -/
theorem piecesToTotal_lof (i : ℤ) (z : ↥(LinearMap.ker d ⊓ P i)) :
    piecesToTotal d P (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩ := by
  unfold piecesToTotal
  rw [DirectSum.toModule_lof, pieceToTotal_mk]

/-- The image of the homology in degree `i` in the total homology consists of the classes of the
cycles lying in `P i`. -/
theorem range_pieceToTotal (i : ℤ) :
    LinearMap.range (pieceToTotal d P i) = FilteredComplex.inducedFiltration d P i := by
  ext ξ
  rw [FilteredComplex.mem_inducedFiltration_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩, (Submodule.mem_inf.1 z.2).2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨(z : M), Submodule.mem_inf.2 ⟨z.2, hz⟩⟩, rfl⟩

section Decomposition

variable [Decomposition P]

/-- The component of an element in one degree, as a linear endomorphism. -/
def component (i : ℤ) : M →ₗ[R] M :=
  (P i).subtype ∘ₗ DirectSum.component R ℤ (fun i => ↥(P i)) i ∘ₗ
    (decomposeLinearEquiv P).toLinearMap

/-- The component in degree `i` is the `i`-th coordinate of the decomposition. -/
theorem component_apply (i : ℤ) (x : M) : component P i x = (decompose P x i : M) := rfl

/-- The component in degree `i` lies in `P i`. -/
theorem component_mem (i : ℤ) (x : M) : component P i x ∈ P i := (decompose P x i).2

/-- The component in degree `i` of an element of `P i` is the element. -/
theorem component_of_mem {i : ℤ} {x : M} (hx : x ∈ P i) : component P i x = x :=
  decompose_of_mem_same P hx

/-- The component in another degree of an element of `P i` is zero. -/
theorem component_of_mem_ne {i j : ℤ} {x : M} (hx : x ∈ P i) (hij : i ≠ j) : component P j x = 0 :=
  decompose_of_mem_ne P hx hij

/-- Every element is the sum of its components over a finite set of degrees, outside of which
the components vanish. -/
theorem exists_sum_component (x : M) :
    ∃ s : Finset ℤ, ∑ i ∈ s, component P i x = x ∧ ∀ i, i ∉ s → component P i x = 0 := by
  classical
  refine ⟨(decompose P x).support, sum_support_decompose P x, fun i hi => ?_⟩
  rw [component_apply, DFinsupp.notMem_support_iff.1 hi]
  rfl

variable {d P}
variable (hd : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))

include hd in
/-- An endomorphism that raises the degree by one sends the component in degree `i` to the
component in degree `i + 1` of the image. -/
theorem component_succ_apply (w : M) (i : ℤ) : component P (i + 1) (d w) = d (component P i w) := by
  induction w using Decomposition.inductionOn P with
  | zero => simp
  | @homogeneous j m =>
    by_cases hij : j = i
    · subst hij
      rw [component_of_mem P m.2, component_of_mem P (hd j m m.2)]
    · rw [component_of_mem_ne P m.2 hij, map_zero,
        component_of_mem_ne P (hd j m m.2) (fun h => hij (by omega))]
  | add m m' ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']

include hd in
/-- The components of a cycle are cycles. -/
theorem component_mem_ker {z : M} (hz : d z = 0) (i : ℤ) : d (component P i z) = 0 := by
  rw [← component_succ_apply hd, hz, map_zero]

/-- The class in degree `i` of the component of a cycle. -/
def componentClass (z : LinearMap.ker d) (i : ℤ) :
    ↥(LinearMap.ker d ⊓ P i) ⧸ ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype :=
  Submodule.Quotient.mk ⟨component P i z, Submodule.mem_inf.2
    ⟨LinearMap.mem_ker.2 (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i), component_mem P i z⟩⟩

include hd in
/-- The class of a cycle is the image of the family of the classes of its components. -/
theorem piecesToTotal_sum_lof_componentClass (z : LinearMap.ker d) (s : Finset ℤ)
    (hs : ∑ i ∈ s, component P i (z : M) = z) :
    piecesToTotal d P (∑ i ∈ s, DirectSum.lof R ℤ _ i (componentClass hd z i)) =
      Submodule.Quotient.mk z := by
  rw [map_sum]
  have h1 : ∀ i ∈ s, piecesToTotal d P (DirectSum.lof R ℤ _ i (componentClass hd z i)) =
      Submodule.mkQ _ (⟨component P i z, LinearMap.mem_ker.2
        (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i)⟩ : LinearMap.ker d) :=
    fun i _ => piecesToTotal_lof d P i _
  have h2 : (∑ i ∈ s, (⟨component P i z, LinearMap.mem_ker.2
      (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i)⟩ : LinearMap.ker d)) = z := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  rw [Finset.sum_congr rfl h1, ← map_sum, h2]
  rfl

include hd in
/-- Every class of the total homology comes from the direct sum of the homologies in all
degrees. -/
theorem piecesToTotal_surjective : Function.Surjective (piecesToTotal d P) := by
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨s, hs, -⟩ := exists_sum_component P (z : M)
  exact ⟨_, piecesToTotal_sum_lof_componentClass hd z s hs⟩

include hd in
/-- A family of classes whose sum vanishes in the total homology is zero: the components of a
bounding element bound the components. -/
theorem piecesToTotal_injective : Function.Injective (piecesToTotal d P) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- representatives of the components
  have hrep : ∀ i, ∃ z : ↥(LinearMap.ker d ⊓ P i), Submodule.Quotient.mk z = x i := fun i =>
    Submodule.Quotient.mk_surjective _ (x i)
  choose rep hrep using hrep
  have hxsum : x = ∑ i ∈ x.support, DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i)) := by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrep, DirectSum.lof_eq_of]
  rw [hxsum, map_sum] at hx
  have h1 : ∀ i ∈ x.support,
      piecesToTotal d P (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i))) =
      Submodule.mkQ _ (⟨(rep i : M), (Submodule.mem_inf.1 (rep i).2).1⟩ : LinearMap.ker d) :=
    fun i _ => piecesToTotal_lof d P i _
  rw [Finset.sum_congr rfl h1, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  replace hw : d w = ∑ i ∈ x.support, (rep i : M) := by
    rw [hw, Submodule.subtype_apply, Submodule.coe_sum]
  -- compare the components
  ext j
  rw [DirectSum.zero_apply]
  by_cases hj : j ∈ x.support
  · rw [← hrep j, Submodule.Quotient.mk_eq_zero]
    refine ⟨component P (j - 1) w, component_mem P _ w, ?_⟩
    have h2 := congrArg (component P j) hw
    rw [map_sum, Finset.sum_eq_single j] at h2
    · rw [component_of_mem P (Submodule.mem_inf.1 (rep j).2).2] at h2
      have h3 := component_succ_apply hd w (j - 1)
      rw [sub_add_cancel] at h3
      rw [← h3]
      exact h2
    · intro i _ hij
      exact component_of_mem_ne P (Submodule.mem_inf.1 (rep i).2).2 hij
    · intro h
      exact absurd hj h
  · exact DFinsupp.notMem_support_iff.1 hj

/-- **The total homology is the direct sum of the homologies in each degree.**  Let `d` be an
endomorphism of a module that is the direct sum of submodules `P i`, `i : ℤ`, with
`d (P i) ≤ P (i + 1)`.  Then the direct sum over `i` of the cycles in `P i` modulo the images of
elements of `P (i - 1)` is linearly equivalent to the cycles of `d` modulo its boundaries. -/
noncomputable def piecesTotalEquiv :
    (⨁ i : ℤ, (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) ≃ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  LinearEquiv.ofBijective (piecesToTotal d P)
    ⟨piecesToTotal_injective hd, piecesToTotal_surjective hd⟩

/-- The equivalence sends the class of a cycle of degree `i`, placed in the summand `i`, to its
class in the total homology. -/
theorem piecesTotalEquiv_lof (i : ℤ) (z : ↥(LinearMap.ker d ⊓ P i)) :
    piecesTotalEquiv hd (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩ :=
  piecesToTotal_lof d P i z

/-- The class of a cycle corresponds to the family of the classes of its components. -/
theorem piecesTotalEquiv_symm_mk_apply (z : LinearMap.ker d) (i : ℤ) :
    (piecesTotalEquiv hd).symm (Submodule.Quotient.mk z) i = componentClass hd z i := by
  classical
  obtain ⟨s, hs, hs'⟩ := exists_sum_component P (z : M)
  have h1 : (piecesTotalEquiv hd).symm (Submodule.Quotient.mk z) =
      ∑ j ∈ s, DirectSum.lof R ℤ _ j (componentClass hd z j) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (piecesToTotal_sum_lof_componentClass hd z s hs).symm
  rw [h1, DFinsupp.finsetSum_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i]
    · exact DirectSum.lof_apply R i _
    · intro j _ hji
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ hji.symm
    · intro h
      exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · unfold componentClass
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      exact (hs' i hi).symm
    · intro j hj
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ (fun h => hi (h ▸ hj))

/-! ### The graded pieces inside the total homology -/

include hd in
/-- The homology in degree `i` embeds in the total homology. -/
theorem pieceToTotal_injective (i : ℤ) : Function.Injective (pieceToTotal d P i) := by
  classical
  intro x y hxy
  have h : piecesToTotal d P (DirectSum.lof R ℤ _ i x) =
      piecesToTotal d P (DirectSum.lof R ℤ _ i y) := by
    unfold piecesToTotal
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, hxy]
  exact DirectSum.of_injective (β := fun i => ↥(LinearMap.ker d ⊓ P i) ⧸
    ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) i (piecesToTotal_injective hd h)

/-- The homology in degree `i` as the submodule of the total homology of the classes of the
cycles lying in `P i`. -/
noncomputable def pieceRangeEquiv (i : ℤ) :
    (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) ≃ₗ[R]
      ↥(FilteredComplex.inducedFiltration d P i) :=
  (LinearEquiv.ofInjective (pieceToTotal d P i) (pieceToTotal_injective hd i)).trans
    (LinearEquiv.ofEq _ _ (range_pieceToTotal d P i))

/-- The equivalence onto the classes of the cycles lying in `P i` is the map to the total
homology. -/
theorem coe_pieceRangeEquiv (i : ℤ) (x : ↥(LinearMap.ker d ⊓ P i) ⧸
    ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) :
    (pieceRangeEquiv hd i x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
      pieceToTotal d P i x :=
  rfl

include hd in
/-- **The total homology is the internal direct sum of its graded pieces.**  Under the
hypotheses of `piecesTotalEquiv`, the submodules of the total homology formed by the classes of the
cycles lying in `P i`, for `i : ℤ`, decompose the total homology as an internal direct sum. -/
theorem isInternal_inducedFiltration :
    DirectSum.IsInternal fun i => FilteredComplex.inducedFiltration d P i := by
  classical
  have h : (DirectSum.coeLinearMap fun i => FilteredComplex.inducedFiltration d P i) ∘ₗ
      DirectSum.lmap (fun i => (pieceRangeEquiv hd i).toLinearMap) = piecesToTotal d P := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.lmap_lof,
      DirectSum.coeLinearMap_lof, LinearEquiv.coe_coe, coe_pieceRangeEquiv]
    unfold piecesToTotal
    rw [DirectSum.toModule_lof]
  have hb : Function.Bijective (DirectSum.lmap (fun i => (pieceRangeEquiv hd i).toLinearMap)) :=
    ⟨(DirectSum.lmap_injective _).2 fun i => (pieceRangeEquiv hd i).injective,
      (DirectSum.lmap_surjective _).2 fun i => (pieceRangeEquiv hd i).surjective⟩
  have hc : Function.Bijective ((DirectSum.coeLinearMap fun i =>
      FilteredComplex.inducedFiltration d P i) ∘
      DirectSum.lmap (fun i => (pieceRangeEquiv hd i).toLinearMap)) := by
    rw [← LinearMap.coe_comp, h]
    exact ⟨piecesToTotal_injective hd, piecesToTotal_surjective hd⟩
  exact (Function.Bijective.of_comp_iff _ hb).1 hc

/-! ### A filtration compatible with the grading -/

/-- If every term of a family `F` of submodules contains the components of its elements, then a
family of classes of the graded pieces corresponds to a class of the `n`-th term of the filtration
induced by `F` on the total homology exactly when each of them is the class of a cycle lying in
`F n`. -/
theorem piecesTotalEquiv_mem_inducedFiltration_iff {F : ℤ → Submodule R M}
    (hF : ∀ n i x, x ∈ F n → component P i x ∈ F n) {n : ℤ}
    (x : ⨁ i : ℤ, (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) :
    piecesTotalEquiv hd x ∈ FilteredComplex.inducedFiltration d F n ↔
      ∀ i, ∃ z : ↥(LinearMap.ker d ⊓ P i), (z : M) ∈ F n ∧ Submodule.Quotient.mk z = x i := by
  classical
  rw [FilteredComplex.mem_inducedFiltration_iff]
  constructor
  · rintro ⟨z, hz, hzx⟩ i
    have hx : x = (piecesTotalEquiv hd).symm (Submodule.Quotient.mk z) := by
      rw [LinearEquiv.eq_symm_apply, hzx]
    refine ⟨⟨component P i z, Submodule.mem_inf.2
      ⟨LinearMap.mem_ker.2 (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i),
        component_mem P i z⟩⟩,
      hF n i _ hz, ?_⟩
    rw [hx, piecesTotalEquiv_symm_mk_apply]
    rfl
  · intro h
    choose rep hrepF hrep using h
    refine ⟨∑ i ∈ x.support, ⟨(rep i : M), (Submodule.mem_inf.1 (rep i).2).1⟩, ?_, ?_⟩
    · rw [Submodule.coe_sum]
      exact Submodule.sum_mem _ fun i _ => hrepF i
    · have hxsum : x = ∑ i ∈ x.support,
          DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i)) := by
        conv_lhs => rw [← DirectSum.sum_support_of x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hrep, DirectSum.lof_eq_of]
      conv_rhs => rw [hxsum]
      rw [map_sum]
      have h1 : ∀ i ∈ x.support,
          piecesTotalEquiv hd (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i))) =
          Submodule.mkQ _ (⟨(rep i : M), (Submodule.mem_inf.1 (rep i).2).1⟩ : LinearMap.ker d) :=
        fun i _ => piecesTotalEquiv_lof hd i _
      rw [Finset.sum_congr rfl h1, ← map_sum]
      rfl

end Decomposition

end Total

/-! ### Functions on a finite type graded by a degree -/

section Support

variable (R : Type*) {G : Type*} [Ring R] (deg : G → ℤ)

/-- The functions on `G` that vanish at the elements whose degree is not `i`. -/
def supportedOn (i : ℤ) : Submodule R (G → R) where
  carrier := {f | ∀ g, deg g ≠ i → f g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hf' g hg => by
    rw [Pi.add_apply, hf g hg, hf' g hg, add_zero]
  smul_mem' := fun c f hf g hg => by
    rw [Pi.smul_apply, hf g hg, smul_zero]

/-- A function lies in the submodule of degree `i` exactly when it vanishes at the elements of
every other degree. -/
theorem mem_supportedOn {i : ℤ} {f : G → R} :
    f ∈ supportedOn R deg i ↔ ∀ g, deg g ≠ i → f g = 0 :=
  Iff.rfl

/-- The part of a function in degree `i`: its values at the elements of degree `i`, and zero
elsewhere. -/
def degreePart (i : ℤ) : (G → R) →ₗ[R] ↥(supportedOn R deg i) where
  toFun f := ⟨fun g => if deg g = i then f g else 0, fun _ hg => if_neg hg⟩
  map_add' f f' := by
    apply Subtype.ext
    funext g
    show (if deg g = i then (f + f') g else 0) =
      (if deg g = i then f g else 0) + (if deg g = i then f' g else 0)
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c f := by
    apply Subtype.ext
    funext g
    show (if deg g = i then (c • f) g else 0) = c • (if deg g = i then f g else 0)
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The values of the part of a function in degree `i`. -/
theorem degreePart_apply (i : ℤ) (f : G → R) (g : G) :
    (degreePart R deg i f : G → R) g = if deg g = i then f g else 0 :=
  rfl

/-- The part in degree `i` of a function supported on the degree `i` is the function. -/
theorem degreePart_coe {i : ℤ} (x : ↥(supportedOn R deg i)) :
    degreePart R deg i (x : G → R) = x := by
  apply Subtype.ext
  funext g
  rw [degreePart_apply]
  split_ifs with h
  · rfl
  · exact (x.2 g h).symm

/-- The part in another degree of a function supported on the degree `i` is zero. -/
theorem degreePart_coe_of_ne {i j : ℤ} (x : ↥(supportedOn R deg i)) (hji : j ≠ i) :
    degreePart R deg j (x : G → R) = 0 := by
  apply Subtype.ext
  funext g
  rw [degreePart_apply]
  split_ifs with h
  · exact x.2 g (fun h' => hji (h.symm.trans h'))
  · rfl

variable [Fintype G]

/-- The part of a function in a degree that no element has is zero. -/
theorem degreePart_eq_zero_of_notMem {i : ℤ} (hi : i ∉ Finset.univ.image deg) (f : G → R) :
    degreePart R deg i f = 0 := by
  apply Subtype.ext
  funext g
  rw [degreePart_apply]
  split_ifs with h
  · exact absurd (h ▸ Finset.mem_image_of_mem deg (Finset.mem_univ g)) hi
  · rfl

/-- The functions on a finite type `G` are the direct sum of the functions supported on the
elements of each degree. -/
instance supportedOnDecomposition : Decomposition (supportedOn R deg) :=
  Decomposition.ofLinearMap (supportedOn R deg)
    (∑ i ∈ Finset.univ.image deg, DirectSum.lof R ℤ _ i ∘ₗ degreePart R deg i)
    (by
      ext f g
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
        map_sum, DirectSum.coeLinearMap_lof, LinearMap.id_coe, id_eq, degreePart_apply]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ g))])
    (by
      apply DirectSum.linearMap_ext
      intro i
      ext x : 1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.sum_apply, LinearMap.id_comp]
      rw [Finset.sum_eq_single i]
      · rw [LinearMap.comp_apply, degreePart_coe]
      · intro j _ hji
        rw [LinearMap.comp_apply, degreePart_coe_of_ne R deg x hji, map_zero]
      · intro hi
        rw [LinearMap.comp_apply, degreePart_eq_zero_of_notMem R deg hi, map_zero])

/-- The component in degree `i` of a function is its part in degree `i`. -/
theorem decompose_supportedOn (f : G → R) (i : ℤ) :
    decompose (supportedOn R deg) f i = degreePart R deg i f := by
  have h : decompose (supportedOn R deg) f =
      ∑ j ∈ Finset.univ.image deg, DirectSum.lof R ℤ _ j (degreePart R deg j f) := by
    show (∑ i ∈ Finset.univ.image deg, DirectSum.lof R ℤ _ i ∘ₗ degreePart R deg i) f = _
    rw [LinearMap.sum_apply]
    rfl
  rw [h, DFinsupp.finsetSum_apply]
  by_cases hi : i ∈ Finset.univ.image deg
  · rw [Finset.sum_eq_single i]
    · exact DirectSum.lof_apply R i _
    · intro j _ hji
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ hji.symm
    · intro h'
      exact absurd hi h'
  · rw [degreePart_eq_zero_of_notMem R deg hi, Finset.sum_eq_zero]
    intro j hj
    rw [DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ (fun h' => hi (h' ▸ hj))

/-- The component in degree `i` of a function, as a function. -/
theorem component_supportedOn_apply (f : G → R) (i : ℤ) (g : G) :
    component (supportedOn R deg) i f g = if deg g = i then f g else 0 := by
  rw [component_apply, decompose_supportedOn]
  rfl

/-- Where the component in degree `i` of a function does not vanish, the function does not
vanish and the degree is `i`. -/
theorem component_supportedOn_ne_zero {f : G → R} {i : ℤ} {g : G}
    (h : component (supportedOn R deg) i f g ≠ 0) : f g ≠ 0 ∧ deg g = i := by
  rw [component_supportedOn_apply] at h
  by_cases hg : deg g = i
  · rw [if_pos hg] at h
    exact ⟨h, hg⟩
  · rw [if_neg hg] at h
    exact absurd rfl h

/-- The functions supported on the elements of degree `i` are spanned by the vectors of the
standard basis at the elements of degree `i`. -/
theorem span_basisFun_image_eq_supportedOn (i : ℤ) :
    Submodule.span R (Pi.basisFun R G '' {g | deg g = i}) = supportedOn R deg i := by
  ext f
  rw [(Pi.basisFun R G).mem_span_image, mem_supportedOn]
  constructor
  · intro h g hg
    by_contra hne
    exact hg (h (Finsupp.mem_support_iff.2 (by rwa [Pi.basisFun_repr])))
  · intro h g hg
    by_contra hne
    exact Finsupp.mem_support_iff.1 hg (by rw [Pi.basisFun_repr]; exact h g hne)

end Support

end ModuleComplex
