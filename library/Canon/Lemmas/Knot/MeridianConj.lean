/-
Two meridians of one component of a link are conjugate.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.TubeChange

/-!
# Conjugacy of meridians

Loops that run once along one periodic curve are conjugate in the fundamental group, whatever
the paths that carry them to the base point; so any two meridians of one component of a link of
the 3-sphere are conjugate.

## Main results

* `FundamentalGroup.exists_conj_of_periodic`: the loops that run once along a periodic curve,
  carried to one base point along any paths, are conjugate.
* `Knot.Link.IsMeridian.exists_conj`: two meridians of one component of a link are conjugate.
-/

open scoped Manifold
open Metric unitInterval FundamentalGroup

namespace FundamentalGroup

variable {S : Type*} [TopologicalSpace S]

/-- **Loops along a periodic curve are conjugate.**  The loops that run once along a periodic
curve from two of its points, carried to one base point along any two paths, are conjugate in
the fundamental group. -/
theorem exists_conj_of_periodic {c : ℝ → S} (hc : Continuous c) {T : ℝ}
    (hT : Function.Periodic c T) {t t' : ℝ} {x : S} (p : Path (c t) (c t))
    (p' : Path (c t') (c t')) (hp : ∀ s : I, p s = c (t + T * s))
    (hp' : ∀ s : I, p' s = c (t' + T * s)) (δ : Path (c t) x) (δ' : Path (c t') x) :
    ∃ u : FundamentalGroup S x,
      fundamentalGroupMulEquivOfPath δ' (fromPath (Path.Homotopic.Quotient.mk p')) =
        u * fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk p)) * u⁻¹ := by
  let K : C(I × I, S) :=
    ⟨fun q => c ((1 - (q.1 : ℝ)) * t + q.1 * t' + T * q.2), hc.comp (by fun_prop)⟩
  let η : Path (c t) (c t') :=
    { toFun := fun r => c ((1 - (r : ℝ)) * t + r * t')
      continuous_toFun := hc.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  have h1 : fundamentalGroupMulEquivOfPath η (fromPath (Path.Homotopic.Quotient.mk p)) =
      fromPath (Path.Homotopic.Quotient.mk p') := by
    refine transport_of_freeHomotopy K (fun r => ?_) p p' η (fun s => ?_) (fun s => ?_)
      fun r => ?_
    · simpa [K] using (hT _).symm
    · simp [K, hp]
    · simp [K, hp']
    · simp [K, η]
  refine ⟨fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans (η.trans δ'))), ?_⟩
  rw [← MulAut.conj_apply, ← fundamentalGroupMulEquivOfPath_loop,
    fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
    fundamentalGroupMulEquivOfPath_trans, h1]

end FundamentalGroup

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The meridians of one component are conjugate.**  Any two meridians of the same component
of a link of the 3-sphere, at the same base point, are conjugate in the group of the link. -/
theorem IsMeridian.exists_conj {i : Fin n} {x : L.complement}
    {g g' : FundamentalGroup L.complement x} (h : L.IsMeridian i g) (h' : L.IsMeridian i g') :
    ∃ u : FundamentalGroup L.complement x, g' = u * g * u⁻¹ := by
  obtain ⟨T, hT, γ, rfl⟩ := h
  obtain ⟨T', hT', γ', rfl⟩ := h'
  have hl : ∀ (S : Tube L) (s : I), ((S.torusLoop i 1 0 s : L.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      S i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro S s
    show S i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  have hl' : ∀ (S : Tube L) (s : I), ((S.torusLoop i 0 1 s : L.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = S i (2 * Real.pi * s, 1) := by
    intro S s
    show S i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  obtain ⟨-, δ, hδ, -⟩ := T'.exists_path_meridian_parallel T hT' hT i (T'.torusLoop i 1 0)
    (T'.torusLoop i 0 1) (T.torusLoop i 1 0) (T.torusLoop i 0 1) (hl T') (hl' T') (hl T)
    (hl' T)
  refine ⟨fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans (δ.trans γ'))), ?_⟩
  rw [← MulAut.conj_apply, ← fundamentalGroupMulEquivOfPath_loop,
    fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
    fundamentalGroupMulEquivOfPath_trans]
  exact congrArg (fundamentalGroupMulEquivOfPath γ') hδ.symm

end Knot.Link
