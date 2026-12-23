/-
The identity of a state space as a sum of classes times pairings with foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting

/-!
# The expansion of the identity

An integral splitting of the colourings of a web writes every class of its state space over `ℤ` as
a combination of finitely many classes, whose coefficients are combinations of the pairings with
foams out of the web.  The trace of this expansion is the number of colourings.

* `GlFoam.HasIntegralSplitting.exists_expansion`: the expansion.
* `GlFoam.HasIntegralSplitting.mem_smul_top_iff`: a class is a combination with coefficients in an
  ideal exactly when its pairings lie in the ideal.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ : PlaneWeb}

/-- A column gives a combination of the pairings with foams. -/
theorem exists_functional_of_mem_columnPart {d : ℤ}
    {y : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hy : y ∈ columnPart N Γ d) :
    ∃ φ ∈ Submodule.span (SymPoly N ℤ) (Set.range (StateSpace.pairingWith N ℤ (Γ := Γ))),
      ∀ z : colourLattice N Γ, algebraMap (SymPoly N ℤ) (RatFunInt N) (φ (classOfVector N Γ z)) =
        (fun γ : {γ // γ ∈ Γ.colourings N} => z.1 γ.1) ⬝ᵥ y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, n, G, -, -, -, rfl⟩ := hy
    refine ⟨p • StateSpace.pairingWith N ℤ G,
      Submodule.smul_mem _ p (Submodule.subset_span ⟨G, rfl⟩), fun z => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, pairingWith_classOfVector]
    simp only [dotProduct]
    rw [sum_labelling_eq_sum_colourings (N := N) (fun γ => z.1 γ * colourCovector N G γ)
      fun γ hγ => by rw [eq_zero_of_mem_colourLattice z.2 hγ, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  | zero => exact ⟨0, zero_mem _, fun z => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨φ, hφ, h⟩ := ha
    obtain ⟨ψ, hψ, h'⟩ := hb
    exact ⟨φ + ψ, add_mem hφ hψ, fun z => by
      rw [LinearMap.add_apply, map_add, h, h', dotProduct_add]⟩
  | smul a b _ hb =>
    obtain ⟨φ, hφ, h⟩ := hb
    exact ⟨a • φ, zsmul_mem hφ a, fun z => by
      rw [LinearMap.smul_apply, map_zsmul, h]
      simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]⟩

namespace HasIntegralSplitting

/-- **The identity** of the state space is a sum of classes times combinations of the pairings with
foams, and the sum of the values of these combinations at the classes is the number of
colourings. -/
theorem exists_expansion (h : HasIntegralSplitting N Γ) :
    ∃ (n : ℕ) (φ : Fin n → StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] SymPoly N ℤ)
      (y : Fin n → StateSpace N ℤ Γ),
      (∀ a, φ a ∈ Submodule.span (SymPoly N ℤ)
        (Set.range (StateSpace.pairingWith N ℤ (Γ := Γ)))) ∧
      (∀ x, ∑ a, φ a x • y a = x) ∧ ∑ a, φ a (y a) = (Γ.colourings N).card := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  choose φ hφ hφC using fun a => exists_functional_of_mem_columnPart (hC a)
  choose z hz hzX using fun a => exists_mem_colourLattice_of_mem_rowPart (hX a)
  refine ⟨n, φ, fun a => classOfVector N Γ ⟨z a, hz a⟩, hφ, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := classOfVector_surjective x
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (Subtype.ext (funext fun γ => ?_))
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    by_cases hγ : Γ.IsColouring γ
    · let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      refine Eq.trans (b := Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) (C * X) g)
        ?_ (by rw [hCX, Matrix.vecMul_one])
      rw [← Matrix.vecMul_vecMul]
      show _ = ∑ a, Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) C a * X a g
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, hφC]
      exact congrArg _ (congrFun (hzX a) g)
    · rw [eq_zero_of_mem_colourLattice x.2 hγ]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Submodule.coe_smul, Pi.smul_apply]
        exact (congrArg _ (eq_zero_of_mem_colourLattice (hz a) hγ)).trans (smul_zero _)
  · refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) ?_)
    show algebraMap (SymPoly N ℤ) (RatFunInt N) _ = algebraMap (SymPoly N ℤ) (RatFunInt N) _
    rw [map_sum, map_natCast, ← Fintype.card_coe, ← Matrix.trace_one, ← hCX,
      Matrix.trace_mul_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hφC]
    exact congrArg (· ⬝ᵥ _) (hzX a)

/-- **The test modulo an ideal.**  A class is a combination of classes with coefficients in an ideal
exactly when its pairings with all foams out of the web lie in the ideal. -/
theorem mem_smul_top_iff (h : HasIntegralSplitting N Γ)
    (I : Ideal (SymPoly N ℤ)) (x : StateSpace N ℤ Γ) :
    x ∈ I • (⊤ : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ)) ↔
      ∀ G : FoamBetween Γ PlaneWeb.empty, StateSpace.pairingWith N ℤ G x ∈ I := by
  constructor
  · intro hx G
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun y z hy hz => ?_
    · rw [map_smul]
      exact I.mul_mem_right _ ha
    · rw [map_add]
      exact I.add_mem hy hz
  · intro hx
    obtain ⟨n, φ, y, hφ, hy, -⟩ := h.exists_expansion
    rw [← hy x]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul ?_ trivial
    have hle : Submodule.span (SymPoly N ℤ) (Set.range (StateSpace.pairingWith N ℤ (Γ := Γ))) ≤
        Submodule.comap (LinearMap.applyₗ x) I := Submodule.span_le.2 (by
      rintro _ ⟨G, rfl⟩
      exact hx G)
    exact hle (hφ a)

end HasIntegralSplitting

end GlFoam
