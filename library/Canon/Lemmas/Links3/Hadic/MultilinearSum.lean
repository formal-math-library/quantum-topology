/-
Multilinear maps and convergent sums over a power series ring.
-/
import Canon.Lemmas.Hadic.PowerBasis
import Canon.Hadic.Convergent
import Canon.Hadic.Core
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Convergent sums in completed tensor powers

A multilinear map over `k⟦X⟧` sends convergent combinations of a family to convergent combinations
of its values on the family.  So the tensors of elements of the convergent span of a family lie in
the convergent span of the tensors of its members.  For a linear map `f` from an algebra with a
topological basis `e`, the range of the map of completed tensor powers is the convergent span of the
tensors of the `f (e i)`.

## Main statements

* `Hadic.HasSum.multilinearMap`: the value of a multilinear map on convergent sums.
* `Hadic.toCompletion_tprod_mem_convergentSpan`: the tensors of elements of a convergent span.
* `Hadic.range_completedPowerMap`: the range of the map of completed tensor powers.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W]
  [Module k⟦X⟧ W] {ι : Type*} {m : ℕ}

/-- The values of a multilinear map at two families that are equal modulo `X ^ n` are equal modulo
`X ^ n`. -/
theorem exists_multilinearMap_sub_eq_smul (f : MultilinearMap k⟦X⟧ (fun _ : Fin m => V) W)
    (x y : Fin m → V) (n : ℕ) :
    ∃ w : W, f (x + (X ^ n : k⟦X⟧) • y) - f x = (X ^ n : k⟦X⟧) • w := by
  classical
  have h : ∀ s ∈ (Finset.univ : Finset (Finset (Fin m))).erase Finset.univ,
      ∃ w : W, f (s.piecewise x ((X ^ n : k⟦X⟧) • y)) = (X ^ n : k⟦X⟧) • w := fun s hs => by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hcon
      exact (Finset.mem_erase.1 hs).1 (Finset.eq_univ_iff_forall.2 (by simpa using hcon))
    have e : s.piecewise x ((X ^ n : k⟦X⟧) • y) =
        Function.update (s.piecewise x ((X ^ n : k⟦X⟧) • y)) i ((X ^ n : k⟦X⟧) • y i) := by
      rw [eq_comm, Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
      rfl
    exact ⟨_, by rw [e, f.map_update_smul]⟩
  obtain ⟨w, hw⟩ := exists_sum_eq_smul k _ h
  refine ⟨w, ?_⟩
  rw [f.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), hw,
    Finset.piecewise_univ, add_sub_cancel_left]

/-- The products of the members of `0`-convergent families form a `0`-convergent family. -/
theorem IsZeroConvergent.prod {a : Fin m → ι → k⟦X⟧} (ha : ∀ i, IsZeroConvergent k (a i)) :
    IsZeroConvergent k fun p : Fin m → ι => ∏ i, a i (p i) := by
  classical
  rw [isZeroConvergent_iff]
  intro n
  choose F hF using fun i => (isZeroConvergent_iff k).1 (ha i) n
  refine ⟨Fintype.piFinset F, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ∉ F i := by simpa [Fintype.mem_piFinset] using hp
  obtain ⟨y, hy⟩ := hF i (p i) hi
  refine ⟨y * ∏ j ∈ Finset.univ.erase i, a j (p j), ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hy, smul_mul_assoc]

/-- **The value of a multilinear map on convergent sums.**  If the `xᵢ` are the sums of combinations
of a family `b` with `0`-convergent coefficients, then the value of a multilinear map at `x` is the
sum of its values at the members of `b`, with the products of the coefficients. -/
theorem HasSum.multilinearMap (f : MultilinearMap k⟦X⟧ (fun _ : Fin m => V) W) {b : ι → V}
    {a : Fin m → ι → k⟦X⟧} (ha : ∀ i, IsZeroConvergent k (a i)) {x : Fin m → V}
    (hx : ∀ i, HasSum k (fun j => a i j • b j) (x i)) :
    HasSum k (fun p : Fin m → ι => (∏ i, a i (p i)) • f fun i => b (p i)) (f x) := by
  classical
  intro n
  choose F hF using fun i => hx i n
  choose F' hF' using fun i => (isZeroConvergent_iff k).1 (ha i) n
  choose y hy using fun i => hF i (F i ∪ F' i) Finset.subset_union_left
  set s : Fin m → V := fun i => ∑ j ∈ F i ∪ F' i, a i j • b j
  have hs : f s = ∑ p ∈ Fintype.piFinset fun i => F i ∪ F' i,
      (∏ i, a i (p i)) • f fun i => b (p i) := by
    rw [f.map_sum_finset]
    exact Finset.sum_congr rfl fun p _ => f.map_smul_univ _ _
  obtain ⟨w, hw⟩ := exists_multilinearMap_sub_eq_smul k f s y n
  have hxs : s + (X ^ n : k⟦X⟧) • y = x := funext fun i => by
    rw [Pi.add_apply, Pi.smul_apply, ← hy, add_sub_cancel]
  rw [hxs, hs] at hw
  refine ⟨Fintype.piFinset fun i => F i ∪ F' i, fun G hG => ?_⟩
  obtain ⟨z, hz⟩ := exists_sum_eq_smul k (n := n)
    (x := fun p : Fin m → ι => (∏ i, a i (p i)) • f fun i => b (p i))
    (G \ Fintype.piFinset fun i => F i ∪ F' i) fun p hp => by
      obtain ⟨i, hi⟩ : ∃ i, p i ∉ F i ∪ F' i := by
        simpa [Fintype.mem_piFinset] using (Finset.mem_sdiff.1 hp).2
      obtain ⟨y, hy⟩ := hF' i (p i) fun h => hi (Finset.mem_union_right _ h)
      refine ⟨(y * ∏ j ∈ Finset.univ.erase i, a j (p j)) • f fun i => b (p i), ?_⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hy, smul_mul_assoc, smul_assoc]
  refine ⟨w - z, ?_⟩
  rw [← Finset.sum_sdiff hG, hz, smul_sub, ← hw]
  abel

/-- The members of a family lie in its convergent span. -/
theorem mem_convergentSpan (b : ι → V) (i : ι) : b i ∈ convergentSpan k b := by
  classical
  refine ⟨Pi.single i 1, isZeroConvergent_of_eq_zero k {i} fun j hj => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (by simpa using hj)]
  · have h := hasSum_of_eq_zero k {i} (x := fun j => (Pi.single i 1 : ι → k⟦X⟧) j • b j)
      fun j hj => by rw [Pi.single_eq_of_ne (by simpa using hj), zero_smul]
    rwa [Finset.sum_singleton, Pi.single_eq_same, one_smul] at h

/-- The image of the convergent span of a family under a linear isomorphism is the convergent span
of the images. -/
theorem map_convergentSpan (e : V ≃ₗ[k⟦X⟧] W) (b : ι → V) :
    (convergentSpan k b).map e.toLinearMap = convergentSpan k fun i => e (b i) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, ⟨a, ha, hx⟩, rfl⟩
    exact ⟨a, ha, by simpa using hx.map k e.toLinearMap⟩
  · rintro x ⟨a, ha, hx⟩
    exact ⟨e.symm x, ⟨a, ha, by simpa using hx.map k e.symm.toLinearMap⟩, e.apply_symm_apply x⟩

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The tensor of elements of the convergent span of a family is in the convergent span of the
tensors of its members. -/
theorem toCompletion_tprod_mem_convergentSpan {b : ι → A} {x : Fin m → A}
    (hx : ∀ i, x i ∈ convergentSpan k b) :
    (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x) : completedPower k A m) ∈
      convergentSpan k fun p : Fin m → ι =>
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => b (p i)) :
          completedPower k A m) := by
  choose a ha hs using hx
  exact ⟨_, IsZeroConvergent.prod k ha, HasSum.multilinearMap k
    ((toCompletion k (⨂[k⟦X⟧] _ : Fin m, A)).toLinearMap.compMultilinearMap
      (PiTensorProduct.tprod k⟦X⟧)) ha hs⟩

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- The range of the map of completed tensor powers induced by a linear map `f` from an algebra with
a topological basis `e` is the convergent span of the tensors of the `f (e i)`. -/
theorem range_completedPowerMap {e : ι → B} (he : IsTopologicalBasis k e) (f : B →ₗ[k⟦X⟧] A) :
    LinearMap.range (completedPowerMap k m f) = convergentSpan k fun p : Fin m → ι =>
      (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => f (e (p i))) :
        completedPower k A m) := by
  have hf : ∀ a : (Fin m → ι) → k⟦X⟧, (fun p => completedPowerMap k m f
      (a p • toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)))) = fun p => a p •
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => f (e (p i))) :
          completedPower k A m) := fun a => by
    funext p
    rw [map_smul, completedPowerMap, completionLinearMap_toCompletion, PiTensorProduct.map_tprod]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨(he.tprod m).coord z, (he.tprod m).isZeroConvergent_coord z, ?_⟩
    rw [← hf]
    exact ((he.tprod m).hasSum_coord z).map k (completedPowerMap k m f)
  · rintro x ⟨a, ha, hx⟩
    obtain ⟨z, hz⟩ := (ha.smul_right k fun p : Fin m → ι => (toCompletion k _
      (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) : completedPower k B m)).exists_hasSum k
    refine ⟨z, (hz.map k (completedPowerMap k m f)).unique k ?_⟩
    rw [hf]
    exact hx

end Hadic
