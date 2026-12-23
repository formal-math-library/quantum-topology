/-
The Pontryagin number of a continuous framing of a closed three-manifold.
-/
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.FramingNumberDiffeomorph
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberUnique
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# The Pontryagin number of a continuous framing

A framing of a closed connected oriented three-manifold is homotopic to a smooth one, and
homotopic smooth framings have one Pontryagin number; this is the number of the framing.  It is an
invariant of the homotopy class, and of framed manifolds under diffeomorphisms which preserve
orientation.  A change of frame moves the numbers of all framings by the same amount.

## Main results

* `FurtherProofs.KuperbergFramed.exists_hasFramingNumber`,
  `FurtherProofs.KuperbergFramed.HasFramingNumber.unique`: every framing has one number.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.congr`: homotopic framings have the same.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.map_diffeomorph`: diffeomorphisms keep it.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.sub_eq_sub`: the number of a change of frame.
-/

open Set Filter Module Manifold Manifold3.KKT Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The number `p` is the Pontryagin number of a smooth framing homotopic to `F`. -/
def HasFramingNumber (o : Manifold.Orientation (𝓡 3) M)
    (F : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (p : ℝ) : Prop :=
  ∃ τ, FramingHomotopic o F τ ∧ IsFramingNumber o τ p

variable {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {A B : M → EndThree} {p p' q q' : ℝ}

/-- **Homotopic framings have the same numbers.** -/
theorem HasFramingNumber.congr (hp : HasFramingNumber o F p) (h : FramingHomotopic o F F') :
    HasFramingNumber o F' p := by
  obtain ⟨τ, hτ, hn⟩ := hp
  exact ⟨τ, h.symm.trans hτ, hn⟩

/-- A smooth framing has its Pontryagin number. -/
theorem hasFramingNumber_of_isFramingNumber (hp : IsFramingNumber o F p) :
    HasFramingNumber o F p :=
  ⟨F, FramingHomotopic.refl hp.1, hp⟩

/-- A framing with a number is a framing. -/
theorem HasFramingNumber.isFraming (hp : HasFramingNumber o F p) : IsFraming o F := by
  obtain ⟨τ, hτ, -⟩ := hp
  exact hτ.isFraming_left

/-- **The number is natural**: a diffeomorphism which preserves orientation keeps it. -/
theorem HasFramingNumber.map_diffeomorph {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {o' : Manifold.Orientation (𝓡 3) N} (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hφ : o.Preserves o' φ)
    {G : (x : N) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hG : ∀ x v, G (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (F x v)) (hp : HasFramingNumber o F p) :
    HasFramingNumber o' G p := by
  obtain ⟨τ, hτ, hn⟩ := hp
  exact ⟨mapFraming φ (by simp) τ,
    hτ.map_diffeomorph φ hφ hG fun x v => mapFraming_apply .., hn.mapFraming hφ⟩

variable [CompactSpace M]

/-- **Every framing has a number.** -/
theorem exists_hasFramingNumber [PreconnectedSpace M] (hF : IsFraming o F) :
    ∃ p, HasFramingNumber o F p := by
  obtain ⟨τ, hτ, hs⟩ := exists_smooth_framingHomotopic hF
  obtain ⟨p, hp⟩ := exists_isFramingNumber hτ.isFraming_right hs
  exact ⟨p, τ, hτ, hp⟩

/-- **A framing has at most one number.** -/
theorem HasFramingNumber.unique [Nonempty M] (hp : HasFramingNumber o F p)
    (hq : HasFramingNumber o F q) : p = q := by
  obtain ⟨τ, hτ, hn⟩ := hp
  obtain ⟨τ', hτ', hn'⟩ := hq
  exact (isFramingNumber_of_framingHomotopic (hτ.symm.trans hτ') hn'.2.1 hn).unique hn'

/-- **The number of a framing changed by a smooth map.** -/
theorem HasFramingNumber.change (hp : HasFramingNumber o F p)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ A) (hdet : ∀ x, 0 < (A x).det) :
    HasFramingNumber o (frameMul F A)
      (p - 1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeTraceForm A)) := by
  obtain ⟨τ, hτ, hn⟩ := hp
  exact ⟨frameMul τ A, framingHomotopic_frameMul_const hτ hA.continuous hdet,
    isFramingNumber_frameMul hA hdet hn⟩

/-- **A change of frame moves the numbers of all framings by the same amount.** -/
theorem HasFramingNumber.sub_eq_sub [Nonempty M] (hA : Continuous A) (hdet : ∀ x, 0 < (A x).det)
    (hp : HasFramingNumber o F p) (hq : HasFramingNumber o (frameMul F A) q)
    (hp' : HasFramingNumber o F' p') (hq' : HasFramingNumber o (frameMul F' A) q') :
    q - p = q' - p' := by
  obtain ⟨h, hh, -, hseg⟩ := exists_smooth_segment hA (isCompact_range hA) mem_range_self (by
      rintro _ ⟨x, rfl⟩
      exact hdet x) isClosed_empty (mem_nhdsSet_empty (s := ∅)) contMDiffOn_empty
  have hd := det_pos_of_segment hseg
  have h1 := (hq.congr (framingHomotopic_frameMul_segment hp.isFraming hA hh.continuous
    hseg)).unique (hp.change hh hd)
  have h2 := (hq'.congr (framingHomotopic_frameMul_segment hp'.isFraming hA hh.continuous
    hseg)).unique (hp'.change hh hd)
  rw [h1, h2]
  ring

end FurtherProofs.KuperbergFramed

end
