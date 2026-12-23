/-
Frames of modules near a point.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IsTensorProduct

/-!
# Frames near a point

Near a point finitely generated projective modules have a frame, chosen from given generators.

## Main definitions and results

* `Supplements.IsFrameNear ε x`: the elements `x` are a frame near the point `ε`.
* `Supplements.exists_isFrameNear`: frames exist.
* `Supplements.IsFrameNear.baseChange`: a change of the ring takes frames to frames.
-/

open Matrix

namespace Supplements

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {ε : R →ₐ[k] k}
  {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → M}

/-- The elements `x` of a module are a frame near the point `ε`: after the multiplication with a
function that is `1` there every element is their combination, with linear coefficients that are
those of a basis at the point. -/
def IsFrameNear (ε : R →ₐ[k] k) (x : ι → M) : Prop :=
  ∃ (r : R) (g : ι → M →ₗ[R] R), ε r = 1 ∧ (∀ y, r • y = ∑ i, g i y • x i) ∧
    ∀ i j, ε (g i (x j)) = if i = j then 1 else 0

/-- Coefficients of zero vanish near the point. -/
theorem IsFrameNear.exists_mul_eq_zero (hx : IsFrameNear ε x) :
    ∃ s, ε s = 1 ∧ ∀ a : ι → R, ∑ i, a i • x i = 0 → ∀ i, s * a i = 0 := by
  obtain ⟨r, g, -, -, hg⟩ := hx
  let G : Matrix ι ι R := .of fun j i => g i (x j)
  have hG : ε.toRingHom.mapMatrix G = 1 := by
    ext i j
    simpa [G, Matrix.one_apply, eq_comm] using hg j i
  refine ⟨G.det, ?_, fun a ha i => ?_⟩
  · have := ε.toRingHom.map_det G
    rw [hG, det_one] at this
    exact this
  · have h : a ᵥ* G = 0 := funext fun i => by
      have := congrArg (g i) ha
      simpa [G, vecMul, dotProduct] using this
    have h' : (a ᵥ* G) ᵥ* G.adjugate = G.det • a := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    rw [h, zero_vecMul] at h'
    exact (congrFun h' i).symm

/-- Frames near a point exist. -/
theorem exists_isFrameNear [Module.Projective R M] {m : ℕ} (y : Fin m → M)
    (hy : Submodule.span R (Set.range y) = ⊤) : ∃ (n : ℕ) (a : Fin n → Fin m),
      IsFrameNear ε (y ∘ a) := by
  let I := RingHom.ker ε
  let Q := M ⧸ (I • ⊤ : Submodule R M)
  let π : M →ₗ[R] Q := Submodule.mkQ _
  let : Module k Q := Module.compHom Q (algebraMap k R)
  have hQ (r : R) (q : Q) : r • q = ε r • q := by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    show r • π z = algebraMap k R (ε r) • π z
    rw [← sub_eq_zero, ← sub_smul, ← map_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ?_ trivial)
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k (π ∘ y)
  have := Finite.of_injective a ha
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, a ∘ e.symm, ?_⟩
  have hli' : LinearIndependent k fun j => π (y (a (e.symm j))) := hli.comp _ e.symm.injective
  -- the elements at the point
  have h₁ (l : Fin m) : ∃ (c : Fin n → k) (b : Fin m → R), (∀ p, ε (b p) = 0) ∧
      y l - ∑ j, algebraMap k R (c j) • y (a (e.symm j)) = ∑ p, b p • y p := by
    have h : π (y l) ∈ Submodule.span k (Set.range ((π ∘ y) ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨l, rfl⟩
    rw [← e.symm.surjective.range_comp] at h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 h
    refine ⟨c, ?_⟩
    have h₂ : y l - ∑ j, algebraMap k R (c j) • y (a (e.symm j)) ∈ (I • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      refine hc.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      exact (map_smul π _ _).symm
    rw [← hy, Submodule.mem_ideal_smul_span_iff_exists_sum] at h₂
    obtain ⟨b, hb, h₂⟩ := h₂
    exact ⟨b, hb, h₂.symm.trans (Finsupp.sum_fintype _ _ fun i => zero_smul _ _)⟩
  choose c b hb h₁ using h₁
  let A : Matrix (Fin m) (Fin m) R := 1 - .of b
  let D : Matrix (Fin m) (Fin n) R := A.adjugate * .of fun l j => algebraMap k R (c l j)
  have hA : ε A.det = 1 := by
    have h : ε.toRingHom.mapMatrix A = 1 := by
      ext i j
      simp [A, hb, Matrix.one_apply, apply_ite ε]
    have := ε.toRingHom.map_det A
    rw [h, det_one] at this
    exact this
  have h₂ (l : Fin m) : ∑ p, A l p • y p = ∑ j, algebraMap k R (c l j) • y (a (e.symm j)) := by
    have : ∑ p, A l p • y p = y l - ∑ p, b l p • y p := by
      simp [A, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul]
    rw [this, ← h₁ l, sub_sub_cancel]
  have h₃ (l : Fin m) : A.det • y l = ∑ j, D l j • y (a (e.symm j)) := by
    have : ∑ i, A.adjugate l i • ∑ p, A i p • y p = A.det • y l := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, adjugate_mul]
      simp [Matrix.one_apply, ite_smul]
    rw [← this]
    simp only [h₂, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rfl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Fintype.linearCombination R y) LinearMap.id
    (by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hy])
  have h₄ (z : M) : A.det • z = ∑ j, (∑ l, s z l * D l j) • y (a (e.symm j)) := by
    have : z = ∑ l, s z l • y l := by
      have := LinearMap.congr_fun hs z
      simpa [Fintype.linearCombination_apply] using this.symm
    conv_lhs => rw [this]
    simp only [Finset.smul_sum, smul_comm A.det, h₃, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  refine ⟨A.det, fun j => ∑ l, D l j • (LinearMap.proj l ∘ₗ s), hA, fun z => ?_, fun i j => ?_⟩
  · rw [h₄]
    simp [mul_comm]
  · have h := congrArg π (h₄ (y (a (e.symm j))))
    rw [map_smul, hQ, hA, one_smul, map_sum] at h
    simp only [map_smul, hQ] at h
    have h' : ∑ i, (ε (∑ l, s (y (a (e.symm j))) l * D l i) - if i = j then 1 else 0) •
        π (y (a (e.symm i))) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli' _ h' i)
    simpa [mul_comm] using this

variable {S : Type*} [CommRing S] [Algebra k S] [Algebra R S] {ε' : S →ₐ[k] k} {N : Type*}
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] {φ : M →ₗ[R] N}

/-- A change of the ring takes frames near a point to such. -/
theorem IsFrameNear.baseChange (hx : IsFrameNear ε x) (hφ : IsBaseChange S φ)
    (hε : ∀ r, ε' (algebraMap R S r) = ε r) : IsFrameNear ε' (φ ∘ x) := by
  obtain ⟨r, g, hr, h, hg⟩ := hx
  refine ⟨algebraMap R S r, fun i => hφ.lift (Algebra.linearMap R S ∘ₗ g i), (hε r).trans hr,
    fun y => ?_, fun i j => ?_⟩
  · induction y using hφ.inductionOn with
    | zero => simp
    | tmul m =>
      simp only [algebraMap_smul, ← map_smul, h, map_sum, hφ.lift_eq, LinearMap.comp_apply,
        Algebra.linearMap_apply, Function.comp_apply]
    | smul s n hn =>
      simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hn]
      rw [smul_comm]
    | add y z hy hz => simp only [smul_add, map_add, add_smul, Finset.sum_add_distrib, hy, hz]
  · rw [Function.comp_apply, hφ.lift_eq, LinearMap.comp_apply, Algebra.linearMap_apply, hε, hg]

end Supplements
