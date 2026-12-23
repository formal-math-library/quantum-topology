import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases

/-!
# Small Lie superalgebras

Examples of the structure `LieSuperalgebra` used to test graded ideals and simplicity:

* `so3`: `k³` with the cross product, purely even;
* `so3Sq`: `so₃ ⊕ so₃`, with its two summands `inlIdeal` and `inrIdeal`;
* `oddLine`: the odd line `k^{0|1}` with zero bracket;
* `abelianPlane`: the super plane `k^{1|1}` with zero bracket;
* `unitLie`: the zero Lie superalgebra.

A subspace of `so₃` that is stable under the cross product with every vector is zero or
everything (`eq_top_of_cross_closed`).
-/

noncomputable section

open Matrix

namespace LieSuperalgebra.Witness

section Grading

variable (k : Type*) [Field k] (L : Type*) [AddCommGroup L] [Module k L]

/-- The purely even grading `L₀ = L`, `L₁ = 0`. -/
def evenGrading : ZMod 2 → Submodule k L := fun i => if i = 0 then ⊤ else ⊥

/-- Membership in the purely even grading: `L₀ = L` and `L₁ = 0`. -/
theorem mem_evenGrading {i : ZMod 2} {x : L} : x ∈ evenGrading k L i ↔ i = 0 ∨ x = 0 := by
  unfold evenGrading
  split_ifs with h <;> simp [h]

/-- `L` is the internal direct sum of `L₀ = L` and `L₁ = 0`. -/
theorem evenGrading_isInternal : DirectSum.IsInternal (evenGrading k L) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 le_rfl)⟩
  fin_cases i
  · refine (disjoint_bot_right).mono_right (iSup₂_le fun j hj => ?_)
    fin_cases j
    · exact absurd rfl hj
    · exact le_rfl
  · exact disjoint_bot_left

/-- The decomposition of `L` for the purely even grading. -/
instance : DirectSum.Decomposition (evenGrading k L) :=
  (evenGrading_isInternal k L).chooseDecomposition

/-- For the purely even grading every subspace is homogeneous. -/
theorem decompose_evenGrading_mem (J : Submodule k L) {x : L} (hx : x ∈ J) (i : ZMod 2) :
    (DirectSum.decompose (evenGrading k L) x i : L) ∈ J := by
  have h0 : x ∈ evenGrading k L 0 := (mem_evenGrading k L).2 (Or.inl rfl)
  by_cases hi : i = 0
  · subst hi
    rw [DirectSum.decompose_of_mem_same _ h0]
    exact hx
  · rw [DirectSum.decompose_of_mem_ne _ h0 (Ne.symm hi)]
    exact J.zero_mem

/-- A skew bilinear bracket with the Jacobi identity, as a purely even Lie superalgebra. -/
def ofEvenBracket (B : L →ₗ[k] L →ₗ[k] L) (skew : ∀ x y, B x y = -B y x)
    (jacobi : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) :
    LieSuperalgebra (evenGrading k L) where
  bracket := B
  bracket_mem i j x y hx hy := by
    rw [mem_evenGrading] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  skew i j x y hx hy := by
    have hs := skew x y
    rw [mem_evenGrading] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hs]
  jacobi i j l x y z hx hy hz := by
    have hj := jacobi x y z
    rw [mem_evenGrading] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [hj]

/-- The bracket of `ofEvenBracket` is the given bilinear map. -/
@[simp]
theorem ofEvenBracket_bracket (B : L →ₗ[k] L →ₗ[k] L) (skew) (jacobi) (x y : L) :
    (ofEvenBracket k L B skew jacobi).bracket x y = B x y := rfl

end Grading

section Cross

variable (k : Type*) [Field k]

/-- The Jacobi identity of the cross product, in the cyclic form `[[x, y], z] + … = 0`. -/
theorem cross_jacobi (x y z : Fin 3 → k) : x ⨯₃ y ⨯₃ z + y ⨯₃ z ⨯₃ x + z ⨯₃ x ⨯₃ y = 0 := by
  rw [← cross_anticomm z (x ⨯₃ y), ← cross_anticomm x (y ⨯₃ z), ← cross_anticomm y (z ⨯₃ x)]
  calc _ = -(z ⨯₃ (x ⨯₃ y) + x ⨯₃ (y ⨯₃ z) + y ⨯₃ (z ⨯₃ x)) := by abel
    _ = 0 := by rw [jacobi_cross, neg_zero]

/-- A subspace of `k³` closed under `w ⨯₃ -` and containing a standard basis vector is `k³`. -/
theorem eq_top_of_basis_mem (S : Submodule k (Fin 3 → k)) (hS : ∀ w, ∀ v ∈ S, w ⨯₃ v ∈ S)
    (h : ![1, 0, 0] ∈ S ∨ ![0, 1, 0] ∈ S ∨ ![0, 0, 1] ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rcases h with h | h | h
  · have e : x = x 0 • ![1, 0, 0] + ![0, -x 2, x 1] ⨯₃ ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [e]
    exact S.add_mem (S.smul_mem _ h) (hS _ _ h)
  · have e : x = x 1 • ![0, 1, 0] + ![x 2, 0, -x 0] ⨯₃ ![0, 1, 0] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [e]
    exact S.add_mem (S.smul_mem _ h) (hS _ _ h)
  · have e : x = x 2 • ![0, 0, 1] + ![-x 1, x 0, 0] ⨯₃ ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [e]
    exact S.add_mem (S.smul_mem _ h) (hS _ _ h)

/-- A subspace of `k³` closed under `w ⨯₃ -` and containing a non-zero vector is `k³` (over any
field: `v + eᵢ ⨯₃ (eᵢ ⨯₃ v) = vᵢ eᵢ`, so no isotropy issue arises). -/
theorem eq_top_of_cross_closed (S : Submodule k (Fin 3 → k)) (hS : ∀ w, ∀ v ∈ S, w ⨯₃ v ∈ S)
    {v : Fin 3 → k} (hv : v ∈ S) (hv0 : v ≠ 0) : S = ⊤ := by
  have key : ∀ u : Fin 3 → k, v + u ⨯₃ (u ⨯₃ v) ∈ S := fun u =>
    S.add_mem hv (hS _ _ (hS _ _ hv))
  have get : ∀ (u : Fin 3 → k) (c : k), c ≠ 0 → v + u ⨯₃ (u ⨯₃ v) = c • u → u ∈ S := by
    intro u c hc e
    have := S.smul_mem c⁻¹ (key u)
    rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine eq_top_of_basis_mem k S hS ?_
  by_cases a0 : v 0 = 0
  · by_cases a1 : v 1 = 0
    · have a2 : v 2 ≠ 0 := fun a2 => hv0 (by ext j; fin_cases j <;> simp [a0, a1, a2])
      exact Or.inr (Or.inr (get _ (v 2) a2 (by ext j; fin_cases j <;> simp [cross_apply])))
    · exact Or.inr (Or.inl (get _ (v 1) a1 (by ext j; fin_cases j <;> simp [cross_apply])))
  · exact Or.inl (get _ (v 0) a0 (by ext j; fin_cases j <;> simp [cross_apply]))

/-- `so₃`: `k³` with the cross product, purely even (over `ℂ`, `so₃ ≅ sl₂`). -/
def so3 : LieSuperalgebra (evenGrading k (Fin 3 → k)) :=
  ofEvenBracket k _ crossProduct (fun x y => (cross_anticomm y x).symm) (cross_jacobi k)

/-- The componentwise cross product on `k³ × k³`. -/
def prodCross : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (Fin 3 → k) × (Fin 3 → k) →ₗ[k]
    (Fin 3 → k) × (Fin 3 → k) :=
  LinearMap.mk₂ k (fun x y => (x.1 ⨯₃ y.1, x.2 ⨯₃ y.2))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- `prodCross` takes the cross product in each factor. -/
@[simp]
theorem prodCross_apply (x y : (Fin 3 → k) × (Fin 3 → k)) :
    prodCross k x y = (x.1 ⨯₃ y.1, x.2 ⨯₃ y.2) := rfl

/-- `so₃ ⊕ so₃`, purely even. -/
def so3Sq : LieSuperalgebra (evenGrading k ((Fin 3 → k) × (Fin 3 → k))) :=
  ofEvenBracket k _ (prodCross k)
    (fun x y => Prod.ext (by simp [cross_anticomm]) (by simp [cross_anticomm]))
    (fun x y z => Prod.ext (by simpa using cross_jacobi k x.1 y.1 z.1)
      (by simpa using cross_jacobi k x.2 y.2 z.2))

/-- The first summand `so₃ ⊕ 0`. -/
abbrev inlIdeal : Submodule k ((Fin 3 → k) × (Fin 3 → k)) :=
  LinearMap.range (LinearMap.inl k (Fin 3 → k) (Fin 3 → k))

/-- The second summand `0 ⊕ so₃`. -/
abbrev inrIdeal : Submodule k ((Fin 3 → k) × (Fin 3 → k)) :=
  LinearMap.range (LinearMap.inr k (Fin 3 → k) (Fin 3 → k))

/-- The first summand `so₃ ⊕ 0` is not zero. -/
theorem inlIdeal_ne_bot : inlIdeal k ≠ ⊥ := fun h => by
  have : LinearMap.inl k (Fin 3 → k) (Fin 3 → k) ![1, 0, 0] ∈ (⊥ : Submodule k _) := by
    rw [← h]; exact LinearMap.mem_range_self _ _
  have := congrArg (fun p => p.1 0) ((Submodule.mem_bot k).1 this)
  simp at this

/-- The first summand `so₃ ⊕ 0` is not the whole of `so₃ ⊕ so₃`. -/
theorem inlIdeal_ne_top : inlIdeal k ≠ ⊤ := fun h => by
  have : ((0 : Fin 3 → k), (![1, 0, 0] : Fin 3 → k)) ∈ inlIdeal k := by
    rw [h]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 this
  have := congrArg (fun p => p.2 0) ha
  simp at this

end Cross

section Lines

variable (k : Type*) [Field k]

/-- The purely odd grading of the line `k`: `k^{0|1}`. -/
def oddGrading : ZMod 2 → Submodule k k := fun i => if i = 0 then ⊥ else ⊤

/-- The decomposition of the line `k` for the purely odd grading. -/
instance : DirectSum.Decomposition (oddGrading k) :=
  ((DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
    (by ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
        revert x; decide)).2
    (by rw [oddGrading, oddGrading, if_pos rfl, if_neg (by decide)]; exact isCompl_bot_top)
    ).chooseDecomposition

/-- The odd line `k^{0|1}` with zero bracket. -/
def oddLine : LieSuperalgebra (oddGrading k) where
  bracket := 0
  bracket_mem _ _ _ _ _ _ := by simp
  skew _ _ _ _ _ _ := by simp
  jacobi _ _ _ _ _ _ _ _ _ := by simp

/-- The grading `k^{1|1}` of `k × k`: first factor even, second odd. -/
def superPlane : ZMod 2 → Submodule k (k × k) := fun i =>
  if i = 0 then LinearMap.range (LinearMap.inl k k k) else LinearMap.range (LinearMap.inr k k k)

/-- The first factor of `k × k` is even in `k^{1|1}`. -/
theorem inl_mem_superPlane (a : k) : LinearMap.inl k k k a ∈ superPlane k 0 := by
  rw [superPlane, if_pos rfl]; exact LinearMap.mem_range_self _ _

/-- The second factor of `k × k` is odd in `k^{1|1}`. -/
theorem inr_mem_superPlane (a : k) : LinearMap.inr k k k a ∈ superPlane k 1 := by
  rw [superPlane, if_neg (by decide)]; exact LinearMap.mem_range_self _ _

/-- The decomposition of `k × k` for the grading `k^{1|1}`. -/
instance : DirectSum.Decomposition (superPlane k) :=
  ((DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
    (by ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
        revert x; decide)).2
    (by rw [superPlane, superPlane, if_pos rfl, if_neg (by decide)]
        exact LinearMap.isCompl_range_inl_inr)).chooseDecomposition

/-- The abelian super plane `k^{1|1}` (zero bracket). -/
def abelianPlane : LieSuperalgebra (superPlane k) where
  bracket := 0
  bracket_mem _ _ _ _ _ _ := by simp
  skew _ _ _ _ _ _ := by simp
  jacobi _ _ _ _ _ _ _ _ _ := by simp

/-- The zero superalgebra on `Unit`. -/
def unitLie : LieSuperalgebra (evenGrading k Unit) :=
  ofEvenBracket k Unit 0 (fun _ _ => by simp) (fun _ _ _ => by simp)

end Lines

end LieSuperalgebra.Witness
