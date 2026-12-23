import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Cochains into a complex concentrated in one degree

A cochain into a complex that is zero away from the degree `j` is its one component into that
degree.  If that term is injective, the cocycles of degree `p` up to coboundaries are the
morphisms to it from the cohomology in degree `j - p` of the source.

## Main definitions and results

* `CochainComplex.HomComplex.IsClass`: the morphism on cohomology of a cochain.
* `CochainComplex.HomComplex.exists_isClass`, `CochainComplex.HomComplex.exists_cocycle_isClass`,
  `CochainComplex.HomComplex.exists_eq_δ_of_isClass_zero`
-/

universe v u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CochainComplex.HomComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {X X' W : CochainComplex A ℤ} {i j : ℤ}
  {p : ℤ}

/-- The morphism on cohomology given by a cochain on the cycles. -/
def IsClass (z : Cochain X W p) (hi : i + p = j) (c : X.homology i ⟶ W.X j) : Prop :=
  X.iCycles i ≫ z.v i j hi = X.homologyπ i ≫ c

variable {z z' : Cochain X W p} {hi : i + p = j} {c c' : X.homology i ⟶ W.X j}

/-- The morphism on cohomology is unique. -/
theorem IsClass.unique (h : IsClass z hi c) (h' : IsClass z hi c') : c = c' :=
  (cancel_epi (X.homologyπ i)).1 (h.symm.trans h')

/-- The morphism on cohomology is additive. -/
theorem IsClass.add (h : IsClass z hi c) (h' : IsClass z' hi c') :
    IsClass (z + z') hi (c + c') := by
  rw [IsClass, Cochain.add_v, Preadditive.comp_add, Preadditive.comp_add, h, h']

/-- The morphism on cohomology of a multiple. -/
theorem IsClass.units_smul (ε : ℤˣ) (h : IsClass z hi c) : IsClass (ε • z) hi (ε • c) := by
  rw [IsClass, Cochain.units_smul_v, Linear.comp_units_smul, Linear.comp_units_smul, h]

/-- The morphism on cohomology of zero. -/
theorem isClass_zero (hi : i + p = j) : IsClass (0 : Cochain X W p) hi 0 := by
  simp [IsClass]

/-- The morphism on cohomology of a difference. -/
theorem IsClass.sub (h : IsClass z hi c) (h' : IsClass z' hi c') :
    IsClass (z - z') hi (c - c') := by
  rw [IsClass, Cochain.sub_v, Preadditive.comp_sub, Preadditive.comp_sub, h, h']

/-- The morphism on cohomology of a sum. -/
theorem IsClass.sum {ι : Type*} (s : Finset ι) {z : ι → Cochain X W p}
    {c : ι → (X.homology i ⟶ W.X j)} (h : ∀ t ∈ s, IsClass (z t) hi (c t)) :
    IsClass (∑ t ∈ s, z t) hi (∑ t ∈ s, c t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isClass_zero hi
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self t s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- The morphism on cohomology after a chain map. -/
theorem IsClass.comp_left (φ : X' ⟶ X) (h : IsClass z hi c) :
    IsClass ((Cochain.ofHom φ).comp z (zero_add p)) hi
      (HomologicalComplex.homologyMap φ i ≫ c) := by
  rw [IsClass, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    HomologicalComplex.homologyπ_naturality_assoc, ← h,
    HomologicalComplex.cyclesMap_i_assoc]

variable (hW : ∀ l, l ≠ j → IsZero (W.X l))
include hW

/-- A cochain is determined by its component into the degree `j`. -/
theorem eq_zero_of_v_eq_zero (hi : i + p = j) (h : z.v i j hi = 0) : z = 0 := by
  ext a b hab
  by_cases hb : b = j
  · subst hb
    obtain rfl : a = i := by omega
    simpa using h
  · exact (hW b hb).eq_of_tgt _ _

/-- The component of a coboundary. -/
theorem δ_v_eq {n : ℤ} (hn : n + 1 = p) (w : Cochain X W n) (hi : i + p = j) (l : ℤ)
    (hl : i + 1 = l) :
    (δ n p w).v i j hi = p.negOnePow • (X.d i l ≫ w.v l j (by omega)) := by
  rw [δ_v n p hn w i j hi (j - 1) l rfl hl, (hW (j - 1) (by omega)).eq_of_tgt (w.v i (j - 1) _) 0,
    zero_comp, zero_add]

/-- The morphism on cohomology of a coboundary is zero. -/
theorem isClass_δ {n : ℤ} (hn : n + 1 = p) (w : Cochain X W n) (hi : i + p = j) :
    IsClass (δ n p w) hi 0 := by
  rw [IsClass, δ_v_eq hW hn w hi (i + 1) rfl, Linear.comp_units_smul,
    HomologicalComplex.iCycles_d_assoc, zero_comp, smul_zero, comp_zero]
  exact hi

/-- A cocycle has a morphism on cohomology. -/
theorem exists_isClass {m : ℤ} (hm : p + 1 = m) (hz : δ p m z = 0) (hi : i + p = j) :
    ∃ c, IsClass z hi c := by
  have h0 : X.d (i - 1) i ≫ z.v i j hi = 0 := by
    have h := congrArg (fun w : Cochain X W m => w.v (i - 1) j (by omega)) hz
    rw [Cochain.zero_v, δ_v_eq hW hm z (show i - 1 + m = j by omega) i (by omega)] at h
    · exact (smul_eq_zero_iff_eq _).1 h
    · omega
  have h1 : X.toCycles (i - 1) i ≫ X.iCycles i ≫ z.v i j hi = 0 := by
    rw [HomologicalComplex.toCycles_i_assoc, h0]
  exact ⟨(X.homologyIsCokernel (i - 1) i (by simp)).desc (CokernelCofork.ofπ _ h1),
    ((X.homologyIsCokernel (i - 1) i (by simp)).fac (CokernelCofork.ofπ _ h1)
      WalkingParallelPair.one).symm⟩

variable [Injective (W.X j)]

/-- Every morphism on cohomology is that of a cocycle. -/
theorem exists_cocycle_isClass (hi : i + p = j) (c : X.homology i ⟶ W.X j) {m : ℤ}
    (hm : p + 1 = m) : ∃ z : Cochain X W p, δ p m z = 0 ∧ IsClass z hi c := by
  let f : X.X i ⟶ W.X j := Injective.factorThru (X.homologyπ i ≫ c) (X.iCycles i)
  have hf : X.iCycles i ≫ f = X.homologyπ i ≫ c := Injective.comp_factorThru _ _
  refine ⟨Cochain.single f p, eq_zero_of_v_eq_zero hW (i := i - 1) (by omega) ?_, ?_⟩
  · rw [δ_v_eq hW hm _ (show i - 1 + m = j by omega) i (by omega), Cochain.single_v,
      ← HomologicalComplex.toCycles_i X (i - 1) i, Category.assoc, hf,
      X.toCycles_comp_homologyπ_assoc, zero_comp, smul_zero]
    omega
  · rw [IsClass, Cochain.single_v, hf]

/-- A cochain with zero morphism on cohomology is a coboundary. -/
theorem exists_eq_δ_of_isClass_zero (hi : i + p = j) (h : IsClass z hi 0) {n : ℤ}
    (hn : n + 1 = p) : ∃ w : Cochain X W n, δ n p w = z := by
  let S := ShortComplex.mk (X.iCycles i) (X.d i (i + 1)) (X.iCycles_d i (i + 1))
  have hS : S.Exact := S.exact_of_f_is_kernel (X.cyclesIsKernel i (i + 1) (by simp))
  have h' : S.f ≫ z.v i j hi = 0 := h.trans comp_zero
  refine ⟨p.negOnePow • Cochain.single (hS.descToInjective _ h') n, sub_eq_zero.1
    (eq_zero_of_v_eq_zero hW (i := i) hi ?_)⟩
  rw [δ_units_smul, Cochain.sub_v, Cochain.units_smul_v, δ_v_eq hW hn _ hi (i + 1) rfl,
    Cochain.single_v, hS.comp_descToInjective, smul_smul, Int.units_mul_self, one_smul, sub_self]
  exact hi

end CochainComplex.HomComplex

end
