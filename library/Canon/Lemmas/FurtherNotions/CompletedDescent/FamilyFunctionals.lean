/-
The Čech complex of families of functionals with compact support along a Weiss cover is exact.
-/
import Canon.Lemmas.FieldTheory.BV.WeissRows

/-!
# Families of functionals along a Weiss cover

In a family of functionals of degree `k` on an open `U` the supports lie in the power of one compact
subset of `U`, and the values on each smooth array lie in a given space of functions of the
parameter.  One partition of unity serves all members of such a family.  So the families on `U` are
resolved by the Čech chains of families on the intersections of the members of a Weiss cover, as
single functionals are.

## Main definitions

* `BVTheory.familyTerms`: the families of coefficients of observables.

## Main results

* `Cech.exact_of_partition`: exactness from partitions.
* `BVTheory.familyTerms_cech_exact`: the exactness for families.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

namespace Cech

variable {ι M A : Type*} [AddCommGroup A] [Module ℝ A] {W : ι → Set M}
  {P : Set M → Submodule ℝ A}

/-- The contraction by maps that take the piece of each set into the one of its intersection with a
member keeps the chains with values in the pieces of the intersections. -/
theorem contraction_mem {p : ℕ} {f : Chain ι A p} (hf : ∀ J, f J ∈ P (⋂ i, W (J i)))
    (hP : Monotone P) {t : Finset ι} {L : ι → A →ₗ[ℝ] A}
    (hL : ∀ j ∈ t, ∀ V, ∀ F ∈ P V, L j F ∈ P (W j ∩ V)) (J' : Fin (p + 2) → ι) :
    contraction t L p f J' ∈ P (⋂ i, W (J' i)) := by
  classical
  rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, contraction_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  refine Submodule.sum_mem _ fun J _ => Submodule.sum_mem _ fun j hj => ?_
  split_ifs with h
  · subst h
    refine hP (subset_iInter fun i => ?_) (hL j hj _ _ (hf J))
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [inter_subset_left]
    · simpa using inter_subset_right.trans (iInter_subset (fun i => W (J i)) i)
  · exact Submodule.zero_mem _

/-- **Exactness from partitions.**  Pieces of a module, one for each set, that grow with the set are
resolved by those on the intersections of the members of a family of subsets of `U`, if for finitely
many elements of the piece of `U` there are linear maps into the pieces of finitely many members
with sum the identity on these elements. -/
theorem exact_of_partition {U : Set M} (hP : Monotone P) (hWU : ∀ j, W j ⊆ U)
    (hpart : ∀ S : Finset A, (∀ F ∈ S, F ∈ P U) → ∃ (t : Finset ι) (L : ι → A →ₗ[ℝ] A),
      (∀ F ∈ S, ∑ j ∈ t, L j F = F) ∧ ∀ j ∈ t, ∀ V, ∀ F ∈ P V, L j F ∈ P (W j ∩ V)) :
    (∀ (p : ℕ) (f : Chain ι A (p + 1)), (∀ J, f J ∈ P (⋂ i, W (J i))) → boundary ℤ p f = 0 →
        ∃ g : Chain ι A (p + 2), (∀ J, g J ∈ P (⋂ i, W (J i))) ∧ boundary ℤ (p + 1) g = f) ∧
      (∀ f : Chain ι A 0, (∀ J, f J ∈ P (⋂ i, W (J i))) → augmentation ℤ f = 0 →
        ∃ g : Chain ι A 1, (∀ J, g J ∈ P (⋂ i, W (J i))) ∧ boundary ℤ 0 g = f) ∧
      ∀ y ∈ P U, ∃ g : Chain ι A 0, (∀ J, g J ∈ P (⋂ i, W (J i))) ∧ augmentation ℤ g = y := by
  classical
  have hmem {p : ℕ} {f : Chain ι A p} (hf : ∀ J, f J ∈ P (⋂ i, W (J i))) (F)
      (hF : F ∈ f.support.image f) : F ∈ P U := by
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hF
    exact hP ((iInter_subset _ 0).trans (hWU (J 0))) (hf J)
  refine ⟨fun p f hf h0 => ?_, fun f hf h0 => ?_, fun y hy => ?_⟩
  · obtain ⟨t, L, hL, hL'⟩ := hpart _ (hmem hf)
    refine ⟨contraction t L (p + 1) f, contraction_mem hf hP hL', ?_⟩
    rw [← boundary_restrictScalars (R := ℝ)] at h0 ⊢
    exact boundary_contraction t L f (fun J hJ => hL _ (Finset.mem_image_of_mem f hJ)) h0
  · obtain ⟨t, L, hL, hL'⟩ := hpart _ (hmem hf)
    refine ⟨contraction t L 0 f, contraction_mem hf hP hL', ?_⟩
    rw [← augmentation_restrictScalars (R := ℝ)] at h0
    rw [← boundary_restrictScalars (R := ℝ)]
    exact boundary_contraction_zero t L f (fun J hJ => hL _ (Finset.mem_image_of_mem f hJ)) h0
  · obtain ⟨t, L, hL, hL'⟩ := hpart {y} (by simpa using hy)
    refine ⟨∑ j ∈ t, Finsupp.single (fun _ => j) (L j y), fun J => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hP (subset_iInter fun _ => inter_subset_left) (hL' j hj _ y hy)
      · exact Submodule.zero_mem _
    · simpa [map_sum, augmentation] using hL y (Finset.mem_singleton_self y)

end Cech

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {U : Set M} {d : ℤ}
  {β : Type*} {K : Submodule ℝ (β → ℝ)}

variable (E k) in
/-- The **families of coefficients** of degree `k` of the observables of degree `d` on `U`, with
values in the space `K` of functions: the supports lie in the power of one compact subset of `U`,
and the values on each smooth array are a function in `K`. -/
def familyTerms (K : Submodule ℝ (β → ℝ)) (U : Set M) (d : ℤ) :
    Submodule ℝ (β → Functional E k) where
  carrier := {F | (∀ t, F t ∈ observableTerms E k U d) ∧
    (∃ C ⊆ U, IsCompact C ∧ ∀ t, distSupport (F t) ⊆ univ.pi fun _ => C) ∧
      ∀ s, IsSmoothKernel s → (fun t => F t s) ∈ K}
  add_mem' {F G} := by
    rintro ⟨hF, ⟨C, hCU, hC, hFC⟩, hFb⟩ ⟨hG, ⟨D, hDU, hD, hGD⟩, hGb⟩
    refine ⟨fun t => add_mem (hF t) (hG t), ⟨C ∪ D, union_subset hCU hDU, hC.union hD,
      fun t => ?_⟩, fun s hs => K.add_mem (hFb s hs) (hGb s hs)⟩
    refine ((hF t).1.add_spec (hG t).1 (hF t).2.1.isCompact_distSupport
      (hG t).2.1.isCompact_distSupport).2.trans (union_subset ?_ ?_)
    · exact (hFC t).trans (pi_mono fun _ _ => subset_union_left)
    · exact (hGD t).trans (pi_mono fun _ _ => subset_union_right)
  zero_mem' := ⟨fun _ => zero_mem _, ⟨∅, empty_subset U, isCompact_empty, fun _ => by
    simp [distSupport_zero]⟩, fun _ _ => K.zero_mem⟩
  smul_mem' c F := by
    rintro ⟨hF, ⟨C, hCU, hC, hFC⟩, hFb⟩
    refine ⟨fun t => Submodule.smul_mem _ c (hF t), ⟨C, hCU, hC, fun t x hx => hFC t
      fun W hW hxW => ?_⟩, fun s hs => K.smul_mem c (hFb s hs)⟩
    obtain ⟨s, hs, hsW, h0⟩ := hx W hW hxW
    exact ⟨s, hs, hsW, right_ne_zero_of_mul h0⟩

/-- The families on a smaller set are families on a larger one. -/
theorem familyTerms_mono : Monotone fun U : Set M => familyTerms E k K U d :=
  fun _ _ h _ ⟨hF, ⟨C, hCU, hC⟩, hFb⟩ =>
    ⟨fun t => observableTerms_mono h (hF t), ⟨C, hCU.trans h, hC⟩, hFb⟩

/-- **A partition adapted to finitely many families on `U`**: finitely many linear maps, one
for each of some members of the cover, that take the families on each set to those on its
intersection with the member and have sum the identity on the given families. -/
theorem exists_family_partition {ι : Type*} {W : ι → Set M} (hW : ∀ j, IsOpen (W j))
    (hcover : ∀ s ⊆ U, s.Finite → ∃ j, s ⊆ W j) (S : Finset (β → Functional E k))
    (hS : ∀ F ∈ S, F ∈ familyTerms E k K U d) :
    ∃ (t : Finset ι) (L : ι → (β → Functional E k) →ₗ[ℝ] β → Functional E k),
      (∀ F ∈ S, ∑ j ∈ t, L j F = F) ∧ ∀ j ∈ t, ∀ (V : Set M), ∀ F ∈ familyTerms E k K V d,
        L j F ∈ familyTerms E k K (W j ∩ V) d := by
  classical
  choose! C hCU hC hsupp using fun F (hF : F ∈ S) => (hS F hF).2.1
  obtain ⟨Q, ψ, j, hψ, hsum⟩ := exists_symmetric_cutoffs (n := n) (k := k) W hW
    (S.isCompact_biUnion hC) fun s hs => hcover s (hs.trans (iUnion₂_subset hCU))
  refine ⟨Q.image j, fun i => ∑ p ∈ Q.filter (fun p => j p = i),
    (mulFunctionalLinear (ψ p)).compLeft β, fun F hF => ?_, fun i hi V F hF => ?_⟩
  · simp only [LinearMap.sum_apply]
    rw [Finset.sum_fiberwise_of_maps_to fun p hp => Finset.mem_image_of_mem j hp]
    funext t
    rw [Finset.sum_apply]
    exact (((hS F hF).1 t).1.eq_sum_mulFunctional ((hS F hF).1 t).2.1.isCompact_distSupport
      Q (fun p hp => (hψ p hp).1) fun x hx => hsum x fun i _ => mem_biUnion hF
        (hsupp F hF t hx i trivial)).symm
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p hp => ?_
    obtain ⟨hpP, rfl⟩ := Finset.mem_filter.1 hp
    obtain ⟨hsm, hsymm, D, hD, hDc, hDs⟩ := hψ p hpP
    obtain ⟨hFt, ⟨C', hC'V, hC', hFC'⟩, hFb⟩ := hF
    have hsupp' (t : β) : distSupport (mulFunctional (ψ p) (F t)) ⊆ univ.pi fun _ => D ∩ C' :=
      fun x hx i hi =>
        have h := ((hFt t).1.mulFunctional_spec (hFt t).2.1.isCompact_distSupport hsm).2 hx
        ⟨hDs h.2 i hi, hFC' t h.1 i hi⟩
    have hDC : IsCompact (D ∩ C') := hDc.inter_right hC'.isClosed
    refine ⟨fun t => ⟨((hFt t).1.mulFunctional_spec (hFt t).2.1.isCompact_distSupport hsm).1,
      ⟨D ∩ C', inter_subset_inter hD hC'V, hDC, hsupp' t⟩, (hFt t).2.2.1.mulFunctional hsm hsymm,
      (hFt t).2.2.2.mulFunctional hsm⟩, ⟨D ∩ C', inter_subset_inter hD hC'V, hDC, hsupp'⟩,
      fun s hs => ?_⟩
    convert hFb (ψ p • s) (hs.mul_fun hsm) using 1
    exact funext fun t => mulFunctional_apply hs

/-- **The rows of families are exact**: for a Weiss cover of `U` the families of coefficients on `U`
are resolved by those on the finite intersections of the members. -/
theorem familyTerms_cech_exact {q : ℤ} {U : Opens M} {ι : Type u} {V : ι → Opens M}
    (hV : U.IsWeissCover V) :
    (∀ (p : ℕ) (f : Cech.Chain ι (β → Functional E k) (p + 1)),
        (∀ J, f J ∈ familyTerms E k K (⨅ i, V (J i) : Opens M) q) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι (β → Functional E k) (p + 2),
          (∀ J, g J ∈ familyTerms E k K (⨅ i, V (J i) : Opens M) q) ∧
            Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι (β → Functional E k) 0,
        (∀ J, f J ∈ familyTerms E k K (⨅ i, V (J i) : Opens M) q) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι (β → Functional E k) 1,
          (∀ J, g J ∈ familyTerms E k K (⨅ i, V (J i) : Opens M) q) ∧
            Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ familyTerms E k K (U : Set M) q, ∃ g : Cech.Chain ι (β → Functional E k) 0,
        (∀ J, g J ∈ familyTerms E k K (⨅ i, V (J i) : Opens M) q) ∧
          Cech.augmentation ℤ g = y := by
  have hc (s : Set M) (hs : s ⊆ U) (hf : s.Finite) : ∃ j, s ⊆ (V j : Set M) := by
    simpa using hV.2 hf.toFinset (by simpa using hs)
  simp only [Opens.coe_iInf]
  exact Cech.exact_of_partition (W := fun j => (V j : Set M)) familyTerms_mono hV.1
    (exists_family_partition (fun j => (V j).2) hc)

end BVTheory
