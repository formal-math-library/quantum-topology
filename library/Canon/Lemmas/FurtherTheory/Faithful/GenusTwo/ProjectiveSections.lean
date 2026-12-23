/-
Holomorphic sections on a moduli space with homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame

/-!
# The Verlinde bundle in homogeneous coordinates

If the moduli space is a projective space with the coordinates `F`, the fibre of the Verlinde bundle
of level `k` is the space of the homogeneous polynomials of degree `k` in the coordinates.

## Main results

* `FurtherTheory.Faithful.ProjectiveFrame.verlindeFibre_eq_map`
* `FurtherTheory.Faithful.ProjectiveFrame.finiteDimensional_verlindeFibre`
* `FurtherTheory.Faithful.ProjectiveFrame.eventuallyEmbeds`: ampleness.
-/

open FlatConnection QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {m : ℕ}

/-- The values of a polynomial in functions. -/
theorem aeval_function_apply {σ X : Type*} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) :
    MvPolynomial.aeval z P x = MvPolynomial.eval (fun i => z i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P P' hP hP' => rw [map_add, map_add, Pi.add_apply, hP, hP']
  | mul_X P i hP => simp [← hP]

/-- Homogeneous polynomials in holomorphic sections of the line bundle are holomorphic sections of
its powers. -/
theorem aeval_mem_verlindeFibre {z : Fin m → IrrTotal Q → ℂ}
    (hz : ∀ i, z i ∈ Q.verlindeFibre 1 h hh) {k : ℕ+} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous k) : MvPolynomial.aeval z P ∈ Q.verlindeFibre k h hh := by
  have h1 : ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous 1 →
      MvPolynomial.aeval z P ∈ Q.verlindeFibre 1 h hh := fun P hP => by
    rw [← MvPolynomial.mem_homogeneousSubmodule,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hP
    induction hP using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [MvPolynomial.aeval_X]
      exact hz i
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul a _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ a h1
  have key : ∀ (j : ℕ) (k : ℕ+), (k : ℕ) = j + 1 → ∀ P : MvPolynomial (Fin m) ℂ,
      P ∈ MvPolynomial.homogeneousSubmodule (Fin m) ℂ 1 ^ (j + 1) →
      MvPolynomial.aeval z P ∈ Q.verlindeFibre k h hh := by
    intro j
    induction j with
    | zero =>
      intro k hk P hP
      obtain rfl : k = 1 := PNat.eq hk
      rw [zero_add, pow_one] at hP
      exact h1 P hP
    | succ j ih =>
      intro k hk P hP
      obtain rfl : k = ⟨j + 1, j.succ_pos⟩ + 1 := PNat.eq hk
      rw [pow_succ] at hP
      refine Submodule.mul_induction_on hP (fun P₁ hP₁ P₂ hP₂ => ?_) fun P₁ P₂ h1 h2 => by
        rw [map_add]; exact add_mem h1 h2
      rw [map_mul]
      exact mul_mem_verlindeFibre (ih _ rfl P₁ hP₁) (h1 P₂ hP₂)
  refine key (k - 1) k (by have := k.pos; omega) P ?_
  rw [show (k : ℕ) - 1 + 1 = k by have := k.pos; omega, MvPolynomial.homogeneousSubmodule_one_pow]
  exact hP

namespace ProjectiveFrame

variable (F : ProjectiveFrame Q h hh m)

/-- The values of the polynomials at the coordinates. -/
def evalHom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] (IrrTotal Q → ℂ) :=
  MvPolynomial.aeval fun i p => F.restrict p i

theorem evalHom_apply (P : MvPolynomial (Fin m) ℂ) (p : IrrTotal Q) :
    F.evalHom P p = MvPolynomial.eval (F.restrict p) P :=
  aeval_function_apply _ P p

/-- Homogeneous polynomials in the coordinates are holomorphic sections. -/
theorem evalHom_mem_verlindeFibre {k : ℕ+} {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) :
    F.evalHom P ∈ Q.verlindeFibre k h hh :=
  aeval_mem_verlindeFibre F.mem_verlindeFibre hP

variable (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]

include F hm

/-- **The Verlinde bundle in homogeneous coordinates**: the fibre of level `k` consists of the
homogeneous polynomials of degree `k`. -/
theorem verlindeFibre_eq_map (k : ℕ+) : Q.verlindeFibre k h hh =
    (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k).map F.evalHom.toLinearMap := by
  refine le_antisymm (fun s hs => ?_) ?_
  · obtain ⟨P, hP, hPs⟩ := F.exists_isHomogeneous hm hs
    exact ⟨P, hP, funext fun p => (F.evalHom_apply P p).trans (hPs p).symm⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact F.evalHom_mem_verlindeFibre hP

/-- The fibres of the Verlinde bundle are finite dimensional. -/
theorem finiteDimensional_verlindeFibre (k : ℕ+) :
    FiniteDimensional ℂ (Q.verlindeFibre k h hh) := by
  rw [F.verlindeFibre_eq_map hm]
  have : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) :=
    Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  infer_instance

/-- A homogeneous polynomial that vanishes at all points of the moduli space is zero. -/
theorem eq_zero_of_evalHom {k : ℕ} {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k)
    (h0 : F.evalHom P = 0) : P = 0 := by
  refine MvPolynomial.funext fun z => ?_
  have h1 : ∀ p, MvPolynomial.eval (F.toFun p) P = 0 := fun p => congrFun
    (Continuous.ext_on (F.dense_irreducible hm)
      ((MvPolynomial.continuous_eval P).comp F.continuous_toFun) continuous_const fun q hq =>
        (F.evalHom_apply P ⟨q, hq⟩).symm.trans (congrFun h0 ⟨q, hq⟩)) p
  obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
  rw [eval_smul_of_isHomogeneous hP, h1, mul_zero, map_zero]

/-- The rank of the Verlinde bundle of level `k` is the number of monomials of degree `k`. -/
theorem finrank_verlindeFibre (k : ℕ+) : finrank ℂ (Q.verlindeFibre k h hh) =
    finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) := by
  rw [F.verlindeFibre_eq_map hm]
  refine (LinearEquiv.ofBijective _ ⟨LinearMap.submoduleMap_injective_of_injOn fun P hP P' hP' e =>
    sub_eq_zero.1 (F.eq_zero_of_evalHom hm (MvPolynomial.IsHomogeneous.sub hP hP') ?_),
    LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm
  rw [map_sub]
  exact sub_eq_zero.2 e

omit hm [Nonempty (IrrTotal Q)] in
/-- Homogeneous polynomials in the coordinates as functions on the whole circle bundle. -/
theorem eval_mem_globalSections {k : ℕ+} {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) :
    (fun p => MvPolynomial.eval (F.toFun p) P) ∈ Q.globalSections k h hh := by
  refine ⟨(MvPolynomial.continuous_eval P).comp F.continuous_toFun, ?_⟩
  have e : (fun p => MvPolynomial.eval (F.toFun p) P) ∘
      (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => q.1) = F.evalHom P :=
    funext fun p => (F.evalHom_apply P p).symm
  rw [e]
  exact F.evalHom_mem_verlindeFibre hP

omit hm [Nonempty (IrrTotal Q)] in
/-- **Ampleness**: if the coordinates separate the points of the moduli space, the sections of every
positive power have no common zero and separate them too. -/
theorem eventuallyEmbeds (hF : ∀ p q (a : ℂ), F.toFun q = a • F.toFun p → Q.proj q = Q.proj p) :
    EventuallyEmbeds Q.proj fun k => Q.globalSections k h hh := by
  refine Eventually.of_forall fun k => ⟨fun x => ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero x)
    refine ⟨_, F.eval_mem_globalSections (P := MvPolynomial.X i ^ (k : ℕ))
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow k), ?_⟩
    simpa using pow_ne_zero k hi
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero x)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (F.ne_zero y)
    obtain ⟨j, hj⟩ : ∃ j, F.toFun x i * F.toFun y j - F.toFun x j * F.toFun y i ≠ 0 := by
      by_contra! h0
      refine hxy (hF x y (F.toFun y i / F.toFun x i) (funext fun j => ?_)).symm
      have hi' : F.toFun x i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h0 j
    have h1 : (MvPolynomial.C (F.toFun x i) * MvPolynomial.X j -
        MvPolynomial.C (F.toFun x j) * MvPolynomial.X i : MvPolynomial (Fin m) ℂ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
    refine ⟨_, F.eval_mem_globalSections (P := (MvPolynomial.C (F.toFun x i) * MvPolynomial.X j -
      MvPolynomial.C (F.toFun x j) * MvPolynomial.X i) * MvPolynomial.X l ^ ((k : ℕ) - 1)) ?_, ?_,
      ?_⟩
    · have h2 := h1.mul ((MvPolynomial.isHomogeneous_X ℂ l).pow ((k : ℕ) - 1))
      rwa [one_mul, show 1 + ((k : ℕ) - 1) = k by have := k.pos; omega] at h2
    · simp [mul_comm]
    · simpa using ⟨hj, fun h0 => absurd h0 hl⟩

end ProjectiveFrame

end FurtherTheory.Faithful

end
