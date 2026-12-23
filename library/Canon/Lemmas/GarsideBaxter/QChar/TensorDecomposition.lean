import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of decompositions

The tensor products of the members of two decompositions decompose the tensor product, and over a
field their dimensions are the products.

## Main statements

* `GarsideBaxter.QChar.iSupIndep_range_mapIncl`, `iSup_range_mapIncl_eq_top`.
* `GarsideBaxter.QChar.finrank_range_mapIncl`.
-/

open Module TensorProduct

namespace GarsideBaxter.QChar

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A : ι → Submodule K V} {B : κ → Submodule K W}

/-- The tensor products of the members of two spanning families span. -/
theorem iSup_range_mapIncl_eq_top (hA : ⨆ i, A i = ⊤) (hB : ⨆ j, B j = ⊤) :
    ⨆ p : ι × κ, LinearMap.range (mapIncl (A p.1) (B p.2)) = ⊤ := by
  refine eq_top_iff.2 fun z hz => ?_
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul v w =>
    have hv : v ∈ ⨆ i, A i := hA ▸ Submodule.mem_top
    have hw : w ∈ ⨆ j, B j := hB ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => rw [zero_tmul]; exact zero_mem _
    | add u u' _ _ hu hu' => rw [add_tmul]; exact add_mem hu hu'
    | mem i u hu =>
      induction hw using Submodule.iSup_induction' with
      | zero => rw [tmul_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [tmul_add]; exact add_mem hy hy'
      | mem j y hy =>
        exact Submodule.mem_iSup_of_mem (i, j) ⟨(⟨u, hu⟩ : A i) ⊗ₜ (⟨y, hy⟩ : B j), rfl⟩

/-- The tensor product of two sums of subspaces is the sum of the tensor products. -/
theorem range_mapIncl_iSup :
    LinearMap.range (mapIncl (⨆ i, A i) (⨆ j, B j)) =
      ⨆ (i) (j), LinearMap.range (mapIncl (A i) (B j)) := by
  simp only [range_mapIncl, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  exact iSup_comm

/-- An independent spanning family has projections: each is one on its member and zero on the
others. -/
theorem exists_projection (hind : iSupIndep A) (htop : ⨆ i, A i = ⊤) (i : ι) :
    ∃ π : V →ₗ[K] V, (∀ v ∈ A i, π v = v) ∧ ∀ i', i' ≠ i → ∀ v ∈ A i', π v = 0 := by
  have hC : IsCompl (A i) (⨆ (i' : ι) (_ : i' ≠ i), A i') := by
    refine ⟨hind i, codisjoint_iff_le_sup.2 ?_⟩
    rw [← htop]
    refine iSup_le fun i' => ?_
    rcases eq_or_ne i' i with rfl | hne
    · exact le_sup_left
    · exact le_trans (le_iSup₂_of_le i' hne le_rfl) le_sup_right
  refine ⟨(A i).subtype ∘ₗ (A i).projectionOnto _ hC,
    fun v hv => congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨v, hv⟩),
    fun i' hne v hv => ?_⟩
  rw [LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff hC).2
    (Submodule.mem_iSup_of_mem i' (Submodule.mem_iSup_of_mem hne hv)), map_zero]

/-- The tensor products of the members of two decompositions are independent. -/
theorem iSupIndep_range_mapIncl (hA : iSupIndep A) (hAtop : ⨆ i, A i = ⊤) (hB : iSupIndep B)
    (hBtop : ⨆ j, B j = ⊤) :
    iSupIndep fun p : ι × κ => LinearMap.range (mapIncl (A p.1) (B p.2)) := by
  intro p
  obtain ⟨π, hπ, hπ'⟩ := exists_projection hA hAtop p.1
  obtain ⟨σ, hσ, hσ'⟩ := exists_projection hB hBtop p.2
  set P := TensorProduct.map π σ
  have hval : ∀ p' : ι × κ, P ∘ₗ mapIncl (A p'.1) (B p'.2) =
      TensorProduct.map (π ∘ₗ (A p'.1).subtype) (σ ∘ₗ (B p'.2).subtype) := fun p' =>
    (map_comp _ _ _ _).symm
  have h1 : ∀ z ∈ LinearMap.range (mapIncl (A p.1) (B p.2)), P z = z := by
    rintro _ ⟨z, rfl⟩
    rw [← LinearMap.comp_apply, hval,
      show π ∘ₗ (A p.1).subtype = (A p.1).subtype from LinearMap.ext fun v => hπ v v.2,
      show σ ∘ₗ (B p.2).subtype = (B p.2).subtype from LinearMap.ext fun v => hσ v v.2]
  have h0 : (⨆ (p' : ι × κ) (_ : p' ≠ p), LinearMap.range (mapIncl (A p'.1) (B p'.2))) ≤
      LinearMap.ker P := by
    refine iSup₂_le fun p' hne => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hval]
    by_cases h : p'.1 = p.1
    · rw [show σ ∘ₗ (B p'.2).subtype = 0 from
        LinearMap.ext fun v => hσ' p'.2 (fun h' => hne (Prod.ext h h')) v v.2, map_zero_right,
        LinearMap.zero_apply]
    · rw [show π ∘ₗ (A p'.1).subtype = 0 from LinearMap.ext fun v => hπ' p'.1 h v v.2,
        map_zero_left, LinearMap.zero_apply]
  rw [Submodule.disjoint_def]
  intro z hz hz'
  rw [← h1 z hz]
  exact h0 hz'

/-- A tensor product with a zero subspace is zero. -/
theorem range_mapIncl_eq_bot {U : Submodule K V} {U' : Submodule K W} (h : U = ⊥ ∨ U' = ⊥) :
    LinearMap.range (mapIncl U U') = ⊥ := by
  rw [LinearMap.range_eq_bot, mapIncl]
  rcases h with rfl | rfl
  · rw [show (⊥ : Submodule K V).subtype = 0 from
      LinearMap.ext fun v => (Submodule.mem_bot K).1 v.2, map_zero_left]
  · rw [show (⊥ : Submodule K W).subtype = 0 from
      LinearMap.ext fun v => (Submodule.mem_bot K).1 v.2, map_zero_right]

/-- The dimension of the tensor product of two subspaces is the product of their dimensions. -/
theorem finrank_range_mapIncl (U : Submodule K V) (U' : Submodule K W) :
    finrank K ↥(LinearMap.range (mapIncl U U')) = finrank K U * finrank K U' := by
  rw [LinearMap.finrank_range_of_inj (Flat.tensorProduct_mapIncl_injective_of_right U U'),
    finrank_tensorProduct (R := K) (S := K)]

end GarsideBaxter.QChar
