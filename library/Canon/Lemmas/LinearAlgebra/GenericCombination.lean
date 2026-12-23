import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Generic rational combinations of diagonalisable operators

A family of operators of a finite dimensional space over a field of characteristic zero that is
simultaneously diagonalisable with integral joint weights has finitely many joint weights, so a
generic rational combination of the operators takes different values on different weights. The
combination then separates a given weight from the others.

## Main results

* `Module.End.exists_rat_forall_sum_mul_ne_zero`: finitely many nonzero integral vectors are
  avoided by the kernel of one rational linear form.
* `Module.End.exists_generic_combination`: a rational combination of the operators whose
  eigenvectors for the value at a weight `θ` are the joint eigenvectors of weight `θ`, whose
  shifted range is a complement of them, and which has not the value at `θ + σ` as an eigenvalue
  for finitely many given `σ` with `θ + σ` not a joint weight.
-/

namespace Module.End

variable {I : Type*} [Fintype I] {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V]
  [Module K V]

/-- Finitely many nonzero integral vectors are avoided by the kernel of one rational linear
form: a rational vector space is not a finite union of hyperplanes. -/
theorem exists_rat_forall_sum_mul_ne_zero (Z : Finset (I → ℤ)) (hZ : ∀ z ∈ Z, z ≠ 0) :
    ∃ c : I → ℚ, ∀ z ∈ Z, ∑ i, c i * (z i : ℚ) ≠ 0 := by
  classical
  let φ : (I → ℤ) → ((I → ℚ) →ₗ[ℚ] ℚ) := fun z => ∑ i, (z i : ℚ) • LinearMap.proj i
  have hφ : ∀ z c, φ z c = ∑ i, c i * (z i : ℚ) := fun z c => by
    simp [φ, mul_comm]
  have hs : ⊤ ∉ Z.image fun z => LinearMap.ker (φ z) := by
    intro h
    obtain ⟨z, hz, hzt⟩ := Finset.mem_image.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hZ z hz)
    have hmem : Pi.single i 1 ∈ LinearMap.ker (φ z) := hzt ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hφ, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)] at hmem
    simp only [Pi.single_eq_same, one_mul, Int.cast_eq_zero] at hmem
    exact hi hmem
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  refine ⟨c, fun z hz h0 => hc ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, Finset.mem_image_of_mem _ hz, (hφ z c).trans h0⟩

omit [CharZero K] in
/-- If a sum of eigenvectors of an operator is an eigenvector for the value `M`, then it is the
sum of those of its terms whose eigenvalue is `M`. -/
theorem sum_eq_sum_filter_of_apply_eq_smul {ι : Type*} [DecidableEq K] (T : Module.End K V)
    (Ω : Finset ι) (w : ι → V) (m : ι → K) (hw : ∀ ν ∈ Ω, T (w ν) = m ν • w ν) (M : K)
    (h : T (∑ ν ∈ Ω, w ν) = M • ∑ ν ∈ Ω, w ν) :
    ∑ ν ∈ Ω, w ν = ∑ ν ∈ Ω with m ν = M, w ν := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Ω (fun ν => m ν = M) w
  have hb : ∑ ν ∈ Ω with ¬m ν = M, w ν ∈ ⨆ (μ : K) (_ : μ ≠ M), T.eigenspace μ :=
    Submodule.sum_mem _ fun ν hν => by
      rw [Finset.mem_filter] at hν
      exact Submodule.mem_iSup_of_mem (m ν) (Submodule.mem_iSup_of_mem hν.2
        (mem_eigenspace_iff.2 (hw ν hν.1)))
  have ha : ∑ ν ∈ Ω with m ν = M, w ν ∈ T.eigenspace M :=
    Submodule.sum_mem _ fun ν hν => by
      rw [Finset.mem_filter] at hν
      exact mem_eigenspace_iff.2 (hν.2 ▸ hw ν hν.1)
  have hb' : ∑ ν ∈ Ω with ¬m ν = M, w ν ∈ T.eigenspace M := by
    have hv : ∑ ν ∈ Ω, w ν ∈ T.eigenspace M := mem_eigenspace_iff.2 h
    rw [← hsplit] at hv
    exact (Submodule.add_mem_iff_right _ ha).1 hv
  have h0 := (Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep M)) _ hb' hb
  rw [← hsplit, h0, add_zero]

/-- A generic rational combination `T` of finitely many operators that are simultaneously
diagonalisable with integral joint weights separates a weight `θ` whose joint eigenvectors are
the multiples of `e`: the eigenvectors of `T` for its value at `θ` are multiples of `e`, every
vector is a multiple of `e` plus a vector of the shifted range of `T`, and the value at `θ + σ`
is not an eigenvalue of `T` for the finitely many given `σ` with `θ + σ` not a joint weight. The
combination can be chosen off the kernels of finitely many given nonzero integral vectors. -/
theorem exists_generic_combination [Module.Finite K V] (D : I → Module.End K V)
    (hdiag : ⨆ ν : I → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) = ⊤)
    (e : V) (θ : I → ℤ) (hline : ∀ v : V, (∀ i, D i v = (θ i : K) • v) → ∃ a : K, v = a • e)
    (S P : Finset (I → ℤ)) (hS : ∀ σ ∈ S, σ ≠ 0)
    (hP : ∀ σ ∈ P, ∀ v : V, (∀ i, D i v = ((θ i + σ i : ℤ) : K) • v) → v = 0) :
    ∃ c : I → ℚ, (∀ σ ∈ S, ∑ i, c i * (σ i : ℚ) ≠ 0) ∧
      (∀ v : V, (∑ i, algebraMap ℚ K (c i) • D i) v =
        algebraMap ℚ K (∑ i, c i * (θ i : ℚ)) • v → ∃ a : K, v = a • e) ∧
      (∀ v : V, ∃ (a : K) (y : V), v = a • e + ((∑ i, algebraMap ℚ K (c i) • D i) y -
        algebraMap ℚ K (∑ i, c i * (θ i : ℚ)) • y)) ∧
      ∀ σ ∈ P, ∀ v : V, (∑ i, algebraMap ℚ K (c i) • D i) v =
        algebraMap ℚ K (∑ i, c i * ((θ i : ℚ) + (σ i : ℚ))) • v → v = 0 := by
  classical
  -- finitely many joint weights span
  obtain ⟨Ω, hΩ⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact ⊤).1 Module.Finite.fg_top)
    (fun ν : I → ℤ => ⨅ i, Module.End.eigenspace (D i) (ν i : K)) hdiag.ge
  have hdec : ∀ v : V, ∃ w : (I → ℤ) → V, (∀ ν i, D i (w ν) = (ν i : K) • w ν) ∧
      ∑ ν ∈ Ω, w ν = v := fun v => by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ v).1 (hΩ Submodule.mem_top)
    exact ⟨fun ν => μ ν, fun ν i => mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (μ ν).2 i), hμ⟩
  -- the combination
  obtain ⟨c, hc⟩ := exists_rat_forall_sum_mul_ne_zero
    (((Ω.filter (· ≠ θ)).image (· - θ) ∪
      ((Ω ×ˢ P).filter fun p => p.1 ≠ θ + p.2).image fun p => p.1 - θ - p.2) ∪ S) (by
    intro z hz
    rw [Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hz
      exact sub_ne_zero.2 (Finset.mem_filter.1 hν).2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      rw [sub_sub]
      exact sub_ne_zero.2 (Finset.mem_filter.1 hp).2
    · exact hS z hz)
  set T : Module.End K V := ∑ i, algebraMap ℚ K (c i) • D i with hT
  set m : (I → ℤ) → K := fun ν => algebraMap ℚ K (∑ i, c i * (ν i : ℚ)) with hm
  -- the combination acts on a joint eigenvector by the value at its weight
  have hact : ∀ (ν : I → ℤ) (x : V), (∀ i, D i x = (ν i : K) • x) → T x = m ν • x := by
    intro ν x hx
    simp only [hT, hm, LinearMap.sum_apply, LinearMap.smul_apply, hx, smul_smul, map_sum, map_mul,
      map_intCast, Finset.sum_smul]
  -- the values at the weights are separated
  have hθ : ∀ ν ∈ Ω, m ν = m θ → ν = θ := by
    intro ν hν h
    by_contra hne
    refine hc (ν - θ) ?_ ?_
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hν, hne⟩)))
    · have h' := (algebraMap ℚ K).injective h
      simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, h', sub_self]
  have hσ : ∀ σ ∈ P, ∀ ν ∈ Ω, m ν = m (θ + σ) → ν = θ + σ := by
    intro σ hσP ν hν h
    by_contra hne
    refine hc (ν - θ - σ) ?_ ?_
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(ν, σ), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hν, hσP⟩, hne⟩, rfl⟩))
    · have h' := (algebraMap ℚ K).injective h
      simp only [Pi.add_apply, Int.cast_add] at h'
      simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, h', mul_add,
        Finset.sum_add_distrib]
      ring
  refine ⟨c, fun σ hσS => hc σ (Finset.mem_union_right _ hσS), ?_, ?_, ?_⟩
  · -- the eigenvectors for the value at `θ`
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hdec v
    rw [sum_eq_sum_filter_of_apply_eq_smul T Ω w m (fun ν _ => hact ν _ (hw ν)) (m θ) hv]
    refine hline _ fun i => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.mem_filter] at hν
    rw [hw ν i, hθ ν hν.1 hν.2]
  · -- the shifted range
    intro v
    obtain ⟨w, hw, rfl⟩ := hdec v
    obtain ⟨a, ha⟩ := hline (∑ ν ∈ Ω with ν = θ, w ν) fun i => by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [Finset.mem_filter] at hν
      rw [hw ν i, hν.2]
    refine ⟨a, ∑ ν ∈ Ω with ¬ν = θ, (m ν - m θ)⁻¹ • w ν, ?_⟩
    rw [← ha, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Ω (fun ν => ν = θ) w]
    congr 1
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.mem_filter] at hν
    have hne : m ν - m θ ≠ 0 := sub_ne_zero.2 fun h => hν.2 (hθ ν hν.1 h)
    rw [map_smul, hact ν _ (hw ν), smul_comm (m θ), ← smul_sub, ← sub_smul, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  · -- the gaps
    intro σ hσP v hv
    have hmσ : algebraMap ℚ K (∑ i, c i * ((θ i : ℚ) + (σ i : ℚ))) = m (θ + σ) := by
      simp only [hm, Pi.add_apply, Int.cast_add]
    rw [hmσ] at hv
    obtain ⟨w, hw, rfl⟩ := hdec v
    rw [sum_eq_sum_filter_of_apply_eq_smul T Ω w m (fun ν _ => hact ν _ (hw ν)) (m (θ + σ)) hv]
    refine Finset.sum_eq_zero fun ν hν => ?_
    rw [Finset.mem_filter] at hν
    refine hP σ hσP _ fun i => ?_
    rw [hw ν i, hσ σ hσP ν hν.1 hν.2, Pi.add_apply]

end Module.End
