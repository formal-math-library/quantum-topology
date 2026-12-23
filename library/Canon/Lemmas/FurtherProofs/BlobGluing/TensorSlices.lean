/-
Tensor products of submodules of free modules over a field.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# Tensor products of spaces of combinations

Over a field, the tensor product of finitely many submodules `L t` of the free modules on sets
`E t` embeds into the free module on the product of these sets.  Its image consists of the
combinations all of whose slices in direction `t` lie in `L t`, for every `t`.

## Main results

* `FurtherProofs.BlobGluing.mapIncl_injective`
* `FurtherProofs.BlobGluing.mem_range_productCombination`
-/

open Function PiTensorProduct
open scoped TensorProduct

noncomputable section

namespace FurtherProofs.BlobGluing

variable {K τ : Type*} [Field K] {E : τ → Type*} (L : ∀ t, Submodule K (E t →₀ K))

theorem exists_projections : ∃ P : ∀ t, (E t →₀ K) →ₗ[K] L t, ∀ t, P t ∘ₗ (L t).subtype = .id := by
  choose M hM using fun t => (L t).exists_isCompl
  exact ⟨fun t => (L t).projectionOnto (M t) (hM t), fun t => LinearMap.ext fun x => by simp⟩

theorem mapIncl_injective : Injective (mapIncl L) := by
  obtain ⟨P, hP⟩ := exists_projections L
  refine LeftInverse.injective (g := PiTensorProduct.map P) fun x => ?_
  have h : PiTensorProduct.map P ∘ₗ mapIncl L = .id := by
    rw [mapIncl, ← PiTensorProduct.map_comp]
    simp only [hP, PiTensorProduct.map_id]
  exact congr($h x)

variable [DecidableEq τ]

/-- The slice of a combination in direction `t`, with the other entries as in `e`. -/
def slice (t : τ) (e : ∀ t, E t) : ((∀ t, E t) →₀ K) →ₗ[K] (E t →₀ K) :=
  Finsupp.lcomapDomain (update e t) (update_injective e t)

@[simp]
theorem slice_apply (t : τ) (e : ∀ t, E t) (w : (∀ t, E t) →₀ K) (a : E t) :
    slice t e w a = w (update e t a) := rfl

open scoped Classical in
theorem slice_single (t : τ) (e e' : ∀ t, E t) (r : K) : slice t e (Finsupp.single e' r) =
    if ∀ s ≠ t, e' s = e s then Finsupp.single (e' t) r else 0 := by
  ext a
  have h : e' = update e t a ↔ (∀ s ≠ t, e' s = e s) ∧ e' t = a := by
    rw [eq_update_iff, and_comm]
  rw [slice_apply, Finsupp.single_apply, h]
  split_ifs with h1 h2 h2
  · rw [h1.2, Finsupp.single_eq_same]
  · exact absurd h1.1 h2
  · rw [Finsupp.single_eq_of_ne fun h3 => h1 ⟨h2, h3.symm⟩]
  · rfl

variable [Fintype τ]

open scoped Classical in
/-- The combination of tuples with the products of the coefficients. -/
def productCombination : (⨂[K] t, (E t →₀ K)) ≃ₗ[K] ((∀ t, E t) →₀ K) :=
  ofFinsuppEquiv'

@[simp]
theorem productCombination_tprod (v : ∀ t, E t →₀ K) (e : ∀ t, E t) :
    productCombination (tprod K v) e = ∏ t, v t (e t) := by
  classical exact ofFinsuppEquiv'_apply_apply v e

theorem slice_productCombination_tprod (t : τ) (e : ∀ t, E t) (v : ∀ t, E t →₀ K) :
    slice t e (productCombination (tprod K v)) =
      (∏ s ∈ Finset.univ.erase t, v s (e s)) • v t := by
  ext a
  rw [slice_apply, productCombination_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    update_self, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun s hs => by rw [update_of_ne (Finset.ne_of_mem_erase hs)]

/-- A linear map in one factor acts on the slices. -/
theorem slice_productCombination_map (t : τ) (p : (E t →₀ K) →ₗ[K] (E t →₀ K)) (e : ∀ t, E t)
    (x : ⨂[K] t, (E t →₀ K)) :
    slice t e (productCombination (PiTensorProduct.map (update (fun _ => .id) t p) x)) =
      p (slice t e (productCombination x)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, PiTensorProduct.map_tprod, slice_productCombination_tprod, update_self]
    congr 2
    exact Finset.prod_congr rfl fun s hs => by rw [update_of_ne (Finset.ne_of_mem_erase hs)]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The image of the tensor product of the submodules `L t`. -/
theorem mem_range_productCombination {w : (∀ t, E t) →₀ K} :
    w ∈ LinearMap.range (productCombination.toLinearMap ∘ₗ mapIncl L) ↔
      ∀ t e, slice t e w ∈ L t := by
  constructor
  · rintro ⟨x, rfl⟩ t e
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [LinearMap.comp_apply, map_smul, mapIncl, PiTensorProduct.map_tprod,
        LinearEquiv.coe_coe, slice_productCombination_tprod]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (v t).2)
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
  · intro h
    obtain ⟨P, hP⟩ := exists_projections L
    let p : ∀ t, (E t →₀ K) →ₗ[K] (E t →₀ K) := fun t => (L t).subtype ∘ₗ P t
    have hp : ∀ t, ∀ u ∈ L t, p t u = u := fun t u hu => congrArg Subtype.val congr($(hP t) ⟨u, hu⟩)
    obtain ⟨x, rfl⟩ := productCombination.surjective w
    have key : ∀ s : Finset τ,
        PiTensorProduct.map (fun t => if t ∈ s then p t else .id) x = x := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert t s hts ih =>
        have hcomp : (fun i => if i ∈ insert t s then p i else .id) =
            fun i => update (fun i => (.id : (E i →₀ K) →ₗ[K] (E i →₀ K))) t (p t) i ∘ₗ
              if i ∈ s then p i else .id := by
          funext i
          rcases eq_or_ne i t with rfl | hi
          · simp [hts]
          · simp [hi]
        rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
        refine productCombination.injective (Finsupp.ext fun e => ?_)
        have := congr($(slice_productCombination_map t (p t) e x) (e t))
        rwa [hp t _ (h t e), slice_apply, slice_apply, update_eq_self] at this
    have hcomp : mapIncl L ∘ₗ PiTensorProduct.map P = PiTensorProduct.map p :=
      (PiTensorProduct.map_comp _ _).symm
    have h1 := key Finset.univ
    simp only [Finset.mem_univ, if_true] at h1
    exact ⟨PiTensorProduct.map P x, congrArg productCombination (congr($hcomp x).trans h1)⟩

end FurtherProofs.BlobGluing

end
