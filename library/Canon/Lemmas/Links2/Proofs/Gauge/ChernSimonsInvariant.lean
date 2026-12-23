import Canon.Bridge.Proofs.Gauge.ChernSimons
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The Chern–Simons invariant of a connection

`Canon.IsChernSimonsInvariant o A s` says that the matrix `A` of one-forms on an oriented
three-manifold is an `SU(n)`-connection, with `2 ≤ n`, and that the integral of its Chern–Simons
form in positive parametrisations, divided by `8 π²`, is the real number `s`. On a closed
three-manifold it holds exactly when `s` is the functional `Gauge.chernSimons` of this connection.

## Main result

* `Published2.Links.Gauge.isChernSimonsInvariant_iff`
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Published2.Links.Gauge

/-- **The Chern–Simons invariants agree.** Let `N` be a closed three-manifold with an orientation
`o`, let `A` be a one-form on `N` with values in the complex `n × n` matrices and `s` a real number.
Then `s` is the Chern–Simons invariant of `A` in the sense of `Canon.IsChernSimonsInvariant` exactly
when `2 ≤ n` and `A` is the form of an `SU(n)`-connection whose functional `Gauge.chernSimons` has
the value `s`. -/
theorem isChernSimonsInvariant_iff {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (o : Manifold.Orientation (𝓡 3) N) (A : Canon.MatrixOneForm (𝓡 3) N n) (s : ℝ) :
    Canon.IsChernSimonsInvariant o.toOther A s ↔
      2 ≤ n ∧ ∃ B : _root_.Gauge.Connection (𝓡 3) N (Matrix.specialUnitaryGroup (Fin n) ℂ),
        (∀ x v, B x ![v] = A x v) ∧ _root_.Gauge.chernSimons o B = s := by
  let Ψ := Diffeomorph.refl (𝓡 3) N ∞
  have hΨ : o.Preserves (Manifold.Orientation.ofOther o.toOther) Ψ :=
    Manifold.Orientation.Preserves.id o
  have hv : ∀ (x : N) (v : TangentSpace (𝓡 3) x), mfderiv (𝓡 3) (𝓡 3) Ψ x v = v := fun x v =>
    DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) v
  constructor
  · intro h
    obtain ⟨B, hB⟩ := _root_.Gauge.exists_connection_of_other Ψ h.2.1
    exact ⟨h.1, B, fun x v => (hB x v).trans (congrArg (A x) (hv x v)),
      _root_.Gauge.chernSimons_eq_of_other Ψ hΨ hB h⟩
  · rintro ⟨hn, B, hB, hs⟩
    obtain ⟨A', hA', hB'⟩ := _root_.Gauge.exists_other_of_connection Ψ B
    have hA : A' = A := funext fun x => LinearMap.ext fun v =>
      ((congrArg (A' x) (hv x v)).symm.trans (hB' x v).symm).trans (hB x v)
    subst hA
    obtain ⟨t, ht, -⟩ := Canon.existsUnique_isChernSimonsInvariant o.toOther
      finrank_euclideanSpace_fin hn hA'
    have := _root_.Gauge.chernSimons_eq_of_other Ψ hΨ hB' ht
    rw [hs, Complex.ofReal_inj] at this
    exact this ▸ ht

end Published2.Links.Gauge
