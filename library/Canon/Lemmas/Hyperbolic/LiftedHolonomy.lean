/-
Lifts to `SL(2, ℂ)` of Möbius transformations: signs, continuity and traces.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies
import Mathlib.Topology.Instances.Matrix

/-!
# Lifts of Möbius transformations to `SL(2, ℂ)`

A Möbius transformation of hyperbolic 3-space determines its matrix in `SL(2, ℂ)` up to sign.
This file collects what is needed to fix such signs by continuity.

* `Hyperbolic.eq_or_eq_neg_of_moebius_eq`, `Hyperbolic.moebius_neg`, `Hyperbolic.ne_neg_self`:
  the two lifts of a Möbius transformation are opposite, and distinct.
* `Hyperbolic.eq_of_moebius_eq_of_apply_eq`: two continuous maps from a preconnected space to
  `SL(2, ℂ)` with the same Möbius transformations that agree at one point are equal.
* `Hyperbolic.continuous_specialLinearGroup_smul`: the action of `SL(2, ℂ)` on the upper
  half-space is jointly continuous.
* `Hyperbolic.DevelopingPair.continuous_postcomp_moebius`: a developing pair followed by the
  Möbius transformation of a matrix depends continuously on the matrix.
* `Hyperbolic.trace_eq_or_of_forall_moebius_smul`: the trace of a matrix whose Möbius
  transformation is conjugate to the affine map `z ↦ exp u * z + c`.
-/

open Matrix Topology

noncomputable section

namespace Hyperbolic

/-- Two matrices of `SL(2, ℂ)` with the same Möbius transformation are equal or opposite. -/
theorem eq_or_eq_neg_of_moebius_eq {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : moebius A = moebius B) : A = B ∨ A = -B := by
  have h1 : moebius (A * B⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (moebius_eq_one_iff _).1 h1 with h2 | h2
  · exact Or.inl (mul_inv_eq_one.1 h2)
  · exact Or.inr (by rw [mul_inv_eq_iff_eq_mul.1 h2, neg_one_mul])

/-- A matrix of `SL(2, ℂ)` and its negative have the same Möbius transformation. -/
theorem moebius_neg (A : SpecialLinearGroup (Fin 2) ℂ) : moebius (-A) = moebius A := by
  have h1 : moebius (-A * A⁻¹) = 1 := (moebius_eq_one_iff _).2 (Or.inr (by simp))
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

/-- A matrix of `SL(2, ℂ)` is not its own negative. -/
theorem ne_neg_self (A : SpecialLinearGroup (Fin 2) ℂ) : A ≠ -A := by
  intro h
  have h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) = -(A : Matrix (Fin 2) (Fin 2) ℂ) := by
    conv_lhs => rw [h]
    rfl
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    have h3 : (2 : ℂ) • (A : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h1]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h3 := A.det_coe
  rw [h2, det_zero] at h3
  exact zero_ne_one h3

/-- The negative of a matrix of `SL(2, ℂ)` depends continuously on the matrix. -/
theorem continuous_specialLinearGroup_neg :
    Continuous fun A : SpecialLinearGroup (Fin 2) ℂ => -A := by
  have h : (fun A : SpecialLinearGroup (Fin 2) ℂ => -A) = fun A => -1 * A :=
    funext fun A => (neg_one_mul A).symm
  rw [h]
  exact continuous_const.mul continuous_id

/-- **The signs of continuous lifts are locally constant.** Two continuous maps from a
preconnected space to `SL(2, ℂ)` that have the same Möbius transformations at every point and
agree at one point are equal. -/
theorem eq_of_moebius_eq_of_apply_eq {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f g : T → SpecialLinearGroup (Fin 2) ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, moebius (f t) = moebius (g t)) {t₀ : T} (h₀ : f t₀ = g t₀) : f = g := by
  have hcl : IsClosed {t | f t = g t} := isClosed_eq hf hg
  have hop : IsOpen {t | f t = g t} := by
    have hcl' : IsClosed {t | f t = -g t} :=
      isClosed_eq hf (continuous_specialLinearGroup_neg.comp hg)
    have hc : {t | f t = g t} = {t | f t = -g t}ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · intro h1 h2
        exact ne_neg_self (g t) (h1.symm.trans h2)
      · intro h1
        exact (eq_or_eq_neg_of_moebius_eq (h t)).resolve_right h1
    rw [hc]
    exact hcl'.isOpen_compl
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨t₀, h₀⟩
  funext t
  have ht : t ∈ {t | f t = g t} := by rw [huniv]; trivial
  exact ht

/-- The action of `SL(2, ℂ)` on the upper half-space is continuous in the matrix and the point
together. -/
theorem continuous_specialLinearGroup_smul :
    Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => q.1 • q.2 := by
  have hA : ∀ i j, Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => q.1 i j :=
    fun i j => by fun_prop
  have hz : Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => q.2.z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have ht : Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => q.2.t :=
    (continuous_snd.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have hden : Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace =>
      Complex.normSq (q.1 1 0 * q.2.z + q.1 1 1) + Complex.normSq (q.1 1 0) * q.2.t ^ 2 :=
    (Complex.continuous_normSq.comp (((hA 1 0).mul hz).add (hA 1 1))).add
      ((Complex.continuous_normSq.comp (hA 1 0)).mul (ht.pow 2))
  have hne : ∀ q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace,
      Complex.normSq (q.1 1 0 * q.2.z + q.1 1 1) + Complex.normSq (q.1 1 0) * q.2.t ^ 2 ≠ 0 := by
    intro q h0
    have h1 := (q.1 • q.2).t_pos
    rw [smul_t_eq, h0, div_zero] at h1
    exact lt_irrefl _ h1
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · show Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => (q.1 • q.2).z
    simp only [smul_z_eq]
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp hden)
      fun q => Complex.ofReal_ne_zero.2 (hne q)
    exact ((((hA 0 0).mul hz).add (hA 0 1)).mul
      (Complex.continuous_conj.comp (((hA 1 0).mul hz).add (hA 1 1)))).add
      (((hA 0 0).mul (Complex.continuous_conj.comp (hA 1 0))).mul
        ((Complex.continuous_ofReal.comp ht).pow 2))
  · show Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => (q.1 • q.2).t
    simp only [smul_t_eq]
    exact ht.div hden hne

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing pair `P.postcomp (moebius A)`, whose developing map is that of `P` followed by
the Möbius transformation of `A`, depends continuously on the matrix `A` of `SL(2, ℂ)`. -/
theorem continuous_postcomp_moebius (P : DevelopingPair e) :
    Continuous fun A : SpecialLinearGroup (Fin 2) ℂ => P.postcomp (moebius A) := by
  have key : Continuous fun q : SpecialLinearGroup (Fin 2) ℂ × E => q.1 • P.dev q.2 :=
    Continuous.comp (g := fun q : SpecialLinearGroup (Fin 2) ℂ × UpperHalfSpace => q.1 • q.2)
      (f := fun q : SpecialLinearGroup (Fin 2) ℂ × E => (q.1, P.dev q.2))
      continuous_specialLinearGroup_smul
      (continuous_fst.prodMk (P.continuous_dev.comp continuous_snd))
  exact continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun A : SpecialLinearGroup (Fin 2) ℂ => (P.postcomp (moebius A)).devMap) key)

end DevelopingPair

/-- **The trace of a lift of a conjugate of an affine map.** If the Möbius transformation of the
matrix `B` of `SL(2, ℂ)` is, in the coordinate `g`, the extension of the complex affine map
`z ↦ exp u * z + c`, then the trace of `B` is `exp (u / 2) + exp (-(u / 2))` up to sign. -/
theorem trace_eq_or_of_forall_moebius_smul {B g : SpecialLinearGroup (Fin 2) ℂ} {u c : ℂ}
    (h : ∀ p : UpperHalfSpace, moebius B (g • p) = g • affineMatrix u c • p) :
    (B : Matrix (Fin 2) (Fin 2) ℂ).trace = Complex.exp (u / 2) + Complex.exp (-(u / 2)) ∨
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -(Complex.exp (u / 2) + Complex.exp (-(u / 2))) := by
  have h1 : moebius B = moebius g * moebius (affineMatrix u c) * (moebius g)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact IsometryEquiv.ext fun p => h p
  have h2 := trace_eq_or_of_moebius_eq_conj h1
  rwa [trace_affineMatrix] at h2

end Hyperbolic
