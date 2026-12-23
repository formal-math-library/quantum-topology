/-
Diffeomorphisms of space up to paths that keep the image of the unit ball fixed.
-/
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant

/-!
# Markings of balls in space

A marking of a ball `B` in `ℂ × ℝ` is an orientation-preserving diffeomorphism of space which
carries the closed unit ball onto `B`. Two markings are equivalent when a smooth path of
diffeomorphisms, all with the image `B` of the unit ball, joins maps which agree with them on the
unit ball. Smooth paths of balls carry classes of markings along, in exactly one way.

## Main definitions and results

* `HandleCalculus.Gamma4.unitBall`, `HandleCalculus.Gamma4.IsDiffeoPath`
* `HandleCalculus.Gamma4.IsPositive`, `HandleCalculus.Gamma4.IsBall`
* `HandleCalculus.Gamma4.MarkingEquiv`: the equivalence.
* `HandleCalculus.Gamma4.markingEquiv_of_paths`: two paths of markings of the same balls which
  start equivalent end equivalent.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

/-- The closed round unit ball of `ℂ × ℝ`. -/
def unitBall : Set (ℂ × ℝ) := {p | sqNorm p ≤ 1}

/-- A smooth path of diffeomorphisms of space, with smooth inverses. -/
structure IsDiffeoPath (Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => Φ q.1 q.2
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (Φ q.1).symm q.2

namespace IsDiffeoPath

variable {Φ Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A constant path. -/
theorem const (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : IsDiffeoPath fun _ => φ :=
  ⟨φ.contDiff.comp contDiff_snd, φ.symm.contDiff.comp contDiff_snd⟩

/-- Composites, time by time. -/
theorem trans (hΦ : IsDiffeoPath Φ) (hΨ : IsDiffeoPath Ψ) :
    IsDiffeoPath fun t => (Φ t).trans (Ψ t) :=
  ⟨hΨ.contDiff.comp (contDiff_fst.prodMk hΦ.contDiff),
    hΦ.contDiff_symm.comp (contDiff_fst.prodMk hΨ.contDiff_symm)⟩

/-- Inverses, time by time. -/
theorem symm (hΦ : IsDiffeoPath Φ) : IsDiffeoPath fun t => (Φ t).symm :=
  ⟨hΦ.contDiff_symm, hΦ.contDiff⟩

/-- A change of time. -/
theorem reparam (hΦ : IsDiffeoPath Φ) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    IsDiffeoPath fun t => Φ (s t) :=
  ⟨hΦ.contDiff.comp ((hs.comp contDiff_fst).prodMk contDiff_snd),
    hΦ.contDiff_symm.comp ((hs.comp contDiff_fst).prodMk contDiff_snd)⟩

/-- A path followed by a fixed diffeomorphism. -/
theorem trans_const (hΦ : IsDiffeoPath Φ) (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    IsDiffeoPath fun t => (Φ t).trans φ :=
  hΦ.trans (const φ)

/-- A path after a fixed diffeomorphism. -/
theorem const_trans (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (hΦ : IsDiffeoPath Φ) :
    IsDiffeoPath fun t => φ.trans (Φ t) :=
  (const φ).trans hΦ

end IsDiffeoPath

/-- A diffeomorphism of space preserves the orientation. -/
def IsPositive (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∀ x, 0 < LinearMap.det ((fderiv ℝ φ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)

/-- The set has a marking: it is a smooth closed ball. -/
def IsBall (B : Set (ℂ × ℝ)) : Prop :=
  ∃ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive φ ∧ φ '' unitBall = B

/-- Two markings of one ball are joined by a path of its markings, up to their values outside
the unit ball. -/
def MarkingEquiv (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ (∀ t, Φ t '' unitBall = φ '' unitBall) ∧
    EqOn (Φ 0) φ unitBall ∧ EqOn (Φ 1) φ' unitBall

/-- The image of the unit ball under a composite. -/
theorem image_trans (φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (s : Set (ℂ × ℝ)) :
    φ.trans ψ '' s = ψ '' (φ '' s) := by
  rw [Diffeomorph.coe_trans, image_comp]

/-- The image under the inverse. -/
theorem symm_image_image (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (s : Set (ℂ × ℝ)) :
    φ.symm '' (φ '' s) = s :=
  φ.toEquiv.symm_image_image s

namespace MarkingEquiv

variable {φ φ' φ'' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Equivalent markings mark the same ball. -/
theorem image_eq (h : MarkingEquiv φ φ') : φ '' unitBall = φ' '' unitBall := by
  obtain ⟨Φ, -, himg, -, h1⟩ := h
  rw [← himg 1, h1.image_eq]

/-- Markings that agree on the unit ball are equivalent. -/
theorem of_eqOn (h : EqOn φ φ' unitBall) : MarkingEquiv φ φ' :=
  ⟨fun _ => φ, .const φ, fun _ => rfl, fun _ _ => rfl, h⟩

/-- Reflexivity. -/
theorem refl (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : MarkingEquiv φ φ :=
  of_eqOn fun _ _ => rfl

/-- Symmetry. -/
theorem symm (h : MarkingEquiv φ φ') : MarkingEquiv φ' φ := by
  obtain ⟨Φ, hΦ, himg, h0, h1⟩ := id h
  exact ⟨fun t => Φ (1 - t), hΦ.reparam (contDiff_const.sub contDiff_id),
    fun t => by rw [himg, h.image_eq], by simpa using h1, by simpa using h0⟩

/-- Transitivity: the paths are composed time by time, without being run one after the other. -/
theorem trans (h : MarkingEquiv φ φ') (h' : MarkingEquiv φ' φ'') : MarkingEquiv φ φ'' := by
  obtain ⟨Φ, hΦ, himg, h0, h1⟩ := id h
  obtain ⟨Ψ, hΨ, himg', h0', h1'⟩ := h'
  refine ⟨fun t => ((Φ t).trans (Ψ 0).symm).trans (Ψ t),
    (hΦ.trans_const _).trans hΨ, fun t => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [image_trans, himg, h.image_eq]
    rw [← himg' 0, symm_image_image, himg', himg' 0]
  · change Ψ 0 ((Ψ 0).symm (Φ 0 p)) = φ p
    rw [Diffeomorph.apply_symm_apply, h0 hp]
  · change Ψ 1 ((Ψ 0).symm (Φ 1 p)) = φ'' p
    rw [h1 hp, ← h0' hp, Diffeomorph.symm_apply_apply, h1' hp]

/-- Equivalence is kept by a diffeomorphism applied afterwards. -/
theorem comp_left (h : MarkingEquiv φ φ') (Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    MarkingEquiv (φ.trans Q) (φ'.trans Q) := by
  obtain ⟨Φ, hΦ, himg, h0, h1⟩ := h
  exact ⟨fun t => (Φ t).trans Q, hΦ.trans_const Q, fun t => by simp only [image_trans, himg],
    fun p hp => congrArg Q (h0 hp), fun p hp => congrArg Q (h1 hp)⟩

/-- Equivalence is kept by a diffeomorphism of the unit ball applied first. -/
theorem comp_right (h : MarkingEquiv φ φ') {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hk : k '' unitBall = unitBall) : MarkingEquiv (k.trans φ) (k.trans φ') := by
  obtain ⟨Φ, hΦ, himg, h0, h1⟩ := h
  exact ⟨fun t => k.trans (Φ t), hΦ.const_trans k, fun t => by simp only [image_trans, hk, himg],
    fun p hp => h0 (hk ▸ mem_image_of_mem k hp), fun p hp => h1 (hk ▸ mem_image_of_mem k hp)⟩

/-- Markings of one ball joined by a path of its markings. -/
theorem of_path {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (himg : ∀ t ∈ Icc (0 : ℝ) 1, Φ t '' unitBall = Φ 0 '' unitBall) :
    MarkingEquiv (Φ 0) (Φ 1) := by
  refine ⟨fun t => Φ (Real.smoothTransition t), hΦ.reparam Real.smoothTransition.contDiff,
    fun t => himg _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, ?_, ?_⟩ <;>
    simp [EqOn]

end MarkingEquiv

/-- **Transport is well defined.** If two paths of diffeomorphisms give the same path of balls
and start as equivalent markings, they end as equivalent markings. -/
theorem markingEquiv_of_paths {Φ Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hΨ : IsDiffeoPath Ψ) (himg : ∀ t ∈ Icc (0 : ℝ) 1, Φ t '' unitBall = Ψ t '' unitBall)
    (h : MarkingEquiv (Φ 0) (Ψ 0)) : MarkingEquiv (Φ 1) (Ψ 1) := by
  set k : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Φ t).trans (Ψ t).symm
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, k t '' unitBall = unitBall := fun t ht => by
    rw [image_trans, himg t ht, symm_image_image]
  have h01 : MarkingEquiv (k 0) (k 1) := .of_path (hΦ.trans hΨ.symm) fun t ht => by
    rw [hk t ht, hk 0 ⟨le_rfl, zero_le_one⟩]
  have h0 : MarkingEquiv (k 0) (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) :=
    (h.comp_left (Ψ 0).symm).trans (.of_eqOn fun p _ => (Ψ 0).symm_apply_apply p)
  have h1 := ((h01.symm.trans h0).comp_left (Ψ 1))
  exact ((MarkingEquiv.of_eqOn fun p _ => ((Ψ 1).apply_symm_apply (Φ 1 p)).symm).trans h1).trans
    (.of_eqOn fun _ _ => rfl)

end HandleCalculus.Gamma4

end
