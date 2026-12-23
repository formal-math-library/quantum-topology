/-
Frames which are stretched in the direction of the gradient of a function.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Stretched frames

A function `σ` on a framed manifold whose gradient has length one is a time there.  The fields of
the frame are changed in the direction of the gradient only, by a factor which is a function of the
time.  On a neck this is a change of its length.

## Main definitions

* `FurtherProofs.PropertyP.frameGradient e σ`: the gradient.
* `FurtherProofs.PropertyP.stretchFrame e σ ρ`: the frame stretched by the factor `ρ`.

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_stretchFrame`: it is a frame.
* `FurtherProofs.PropertyP.IsTwist.stretchFrame`: it is invariant if `σ` is.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} [Fintype ι]

/-- The gradient of `σ` for the metric of the frame `e`. -/
def frameGradient (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) (x : M) : TangentSpace I x :=
  ∑ k, frameDeriv e k σ x • e k x

/-- The frame `e` stretched by the factor `ρ (σ x)` in the direction of the gradient of `σ`. -/
def stretchFrame (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) (ρ : ℝ → ℝ) (i : ι) (x : M) :
    TangentSpace I x :=
  e i x + ((ρ (σ x) - 1) * frameDeriv e i σ x) • frameGradient e σ x

variable {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {ρ : ℝ → ℝ} {x : M}

theorem stretchFrame_eq_self (h : ρ (σ x) = 1) (i : ι) : stretchFrame e σ ρ i x = e i x := by
  rw [stretchFrame, h, sub_self, zero_mul, zero_smul, add_zero]

/-- The derivative of a function along a stretched field. -/
theorem frameDeriv_stretchFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : ι)
    (f : M → V) (x : M) : frameDeriv (stretchFrame e σ ρ) i f x =
      frameDeriv e i f x + ((ρ (σ x) - 1) * frameDeriv e i σ x) •
        ∑ k, frameDeriv e k σ x • frameDeriv e k f x := by
  have key : ∀ (a : ℝ) (c : ι → ℝ), mfderiv I 𝓘(ℝ, V) f x (e i x + a • ∑ k, c k • e k x) =
      mfderiv I 𝓘(ℝ, V) f x (e i x) + a • ∑ k, c k • mfderiv I 𝓘(ℝ, V) f x (e k x) :=
    fun a c => by simp only [map_add, map_smul, map_sum]
  exact key _ fun k => frameDeriv e k σ x

/-- Where the gradient has length one, the derivative of `σ` is multiplied by the factor. -/
theorem frameDeriv_stretchFrame_self
    (h : ρ (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1) (i : ι) :
    frameDeriv (stretchFrame e σ ρ) i σ x = ρ (σ x) * frameDeriv e i σ x := by
  rw [frameDeriv_stretchFrame]
  simp only [smul_eq_mul]
  rcases h with h | h
  · rw [h]
    ring
  · rw [h]
    ring

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H' L] {e' : ι → (x : L) → TangentSpace J x}

/-- A map which carries a frame along carries the stretched frame along. -/
theorem mfderiv_stretchFrame {l : L → M} {s : L → ℝ} {x : L} (hl : MDifferentiableAt J I l x)
    (hσ : MDifferentiableAt I 𝓘(ℝ) σ (l x)) (hs : ∀ x, σ (l x) = s x)
    (h : ∀ i, mfderiv J I l x (e' i x) = e i (l x)) (i : ι) :
    mfderiv J I l x (stretchFrame e' s ρ i x) = stretchFrame e σ ρ i (l x) := by
  have hd : ∀ k, frameDeriv e' k s x = frameDeriv e k σ (l x) := fun k => by
    have h1 := mfderiv_comp_apply x hσ hl (e' k x)
    rw [show σ ∘ l = s from funext hs, h] at h1
    exact h1
  have key : ∀ (a : ℝ) (c : ι → ℝ), mfderiv J I l x (e' i x + a • ∑ k, c k • e' k x) =
      e i (l x) + a • ∑ k, c k • e k (l x) :=
    fun a c => by simp only [map_add, map_smul, map_sum, h]
  simpa only [stretchFrame, frameGradient, hd, ← hs] using
    key ((ρ (s x) - 1) * frameDeriv e' i s x) fun k => frameDeriv e' k s x

end Map

/-- The stretched frame is invariant if the function is. -/
theorem IsTwist.stretchFrame {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (h : IsTwist e q) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hg : ∀ (g : G) x, σ (g • x) = σ x) :
    IsTwist (stretchFrame e σ ρ) q where
  contMDiff_smul := h.contMDiff_smul
  eq_one_of_smul_eq := h.eq_one_of_smul_eq
  mfderiv_smul g i x := mfderiv_stretchFrame ((h.contMDiff_smul g).mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp)) (hg g) (fun i => h.mfderiv_smul g i x) i
  norm_eq_one := h.norm_eq_one
  mul := h.mul

/-- A stretched frame is joined to the frame by a segment. -/
theorem exists_matrix_stretchFrame [DecidableEq ι] (h0 : 0 < ρ (σ x))
    (h1 : ρ (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1) :
    ∃ A : Matrix ι ι ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 - t) • (1 : Matrix ι ι ℝ) + t • A).det) ∧
      ∀ i, stretchFrame e σ ρ i x = ∑ j, A i j • e j x := by
  set v : ι → ℝ := fun i => frameDeriv e i σ x
  refine ⟨Matrix.of fun i j => (if i = j then 1 else 0) + (ρ (σ x) - 1) * (v i * v j),
    fun t ht => ?_, fun i => ?_⟩
  · have h2 : (1 - t) • (1 : Matrix ι ι ℝ) +
        t • (Matrix.of fun i j => (if i = j then 1 else 0) + (ρ (σ x) - 1) * (v i * v j)) =
        1 + Matrix.replicateCol Unit ((t * (ρ (σ x) - 1)) • v) * Matrix.replicateRow Unit v := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        smul_eq_mul, Finset.univ_unique, Finset.sum_singleton]
      split_ifs <;> ring
    rw [h2, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
    rcases h1 with h | h
    · rw [h]
      norm_num
    · rw [show v ⬝ᵥ v = 1 from h]
      nlinarith [ht.1, ht.2, mul_nonneg ht.1 h0.le]
  · simp only [stretchFrame, frameGradient, Matrix.of_apply, add_smul, ite_smul, one_smul,
      zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum, smul_smul, mul_assoc, v]

variable [IsManifold I ∞ M]

/-- **A stretched frame is a frame.** -/
theorem isLocalFrameOn_stretchFrame (he : IsLocalFrameOn I E ∞ e univ)
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hρ : ContMDiff I 𝓘(ℝ) ∞ fun x => ρ (σ x))
    (h0 : ∀ x, 0 < ρ (σ x))
    (h1 : ∀ x, ρ (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1) :
    IsLocalFrameOn I E ∞ (stretchFrame e σ ρ) univ := by
  classical
  choose A hA₁ hA' using fun x => exists_matrix_stretchFrame (h0 x) (h1 x)
  have hA (x : M) : 0 < (A x).det := by simpa using hA₁ x 1 ⟨zero_le_one, le_rfl⟩
  have hS : ∀ x, (fun i => stretchFrame e σ ρ i x) = fun i => ∑ j, A x i j • e j x :=
    fun x => funext fun i => hA' x i
  have hd : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e k σ) := fun k =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hσ
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i => ?_⟩
  · show LinearIndependent ℝ fun i => stretchFrame e σ ρ i x
    rw [hS]
    exact (isLocalFrameOn_matrix_smul he (hA x).ne'.isUnit).linearIndependent hx
  · show ⊤ ≤ Submodule.span ℝ (range fun i => stretchFrame e σ ρ i x)
    rw [hS]
    exact (isLocalFrameOn_matrix_smul he (hA x).ne'.isUnit).generating hx
  · refine (he.contMDiffOn i).add_section (((hρ.sub contMDiff_const).mul
      (hd i)).contMDiffOn.smul_section ?_)
    exact ContMDiffOn.sum_section fun k _ => (hd k).contMDiffOn.smul_section (he.contMDiffOn k)

end FurtherProofs.PropertyP
