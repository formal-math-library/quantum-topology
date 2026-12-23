/-
The Chern–Simons invariant of an `SU(2)`-representation is unique and changes sign with the
orientation.
-/
import Canon.Gauge.ChernSimonsInvariantOfRepresentation
import Canon.Lemmas.Gauge.ChernSimons.GaugeInteger
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# The Chern–Simons invariant of a representation

Two flat connections on a closed connected manifold with conjugate holonomy representations are
gauge equivalent, as every class of loops has a smooth loop; so their functionals differ by an
integer and a representation in `SU(2)` has one invariant.  It changes sign with the orientation.

## Main results

* `Gauge.existsUnique_isChernSimonsInvariant_su2`: exactly one class is the invariant.
* `Gauge.exists_int_chernSimons_of_hasHolonomy_same`: independence of the connection.
* `Gauge.isChernSimonsInvariant_neg_orientation_iff`: the invariant for the opposite orientation.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- A holonomy representation of a flat connection, given on smooth loops only, is that of its
transport on every class. -/
theorem IsTransport.holonomyHom_eq_hasHolonomy (hA : A.IsFlat) (hτ : IsTransport A τ) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : A.HasHolonomy x₀ ρ) :
    τ.holonomyHom x₀ = ρ := by
  refine MonoidHom.ext fun c => inv_injective ?_
  obtain ⟨δ, hδ, rfl⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := I) c
  rw [← map_inv, ← map_inv]
  exact Subtype.ext ((hτ.hasHolonomy hA x₀ δ hδ).unique (hρ δ hδ))

end Transport

section Closed

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **Independence of the connection.**  Flat connections on a closed connected three-manifold
with conjugate holonomy representations have functionals which differ by an integer. -/
theorem exists_int_chernSimons_of_hasHolonomy_same (o : Manifold.Orientation (𝓡 3) N)
    {A A' : Connection (𝓡 3) N (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat) (hA' : A'.IsFlat)
    {x₀ : N} {ρ : FundamentalGroup N x₀ →* specialUnitaryGroup (Fin 2) ℂ}
    {g g' : specialUnitaryGroup (Fin 2) ℂ}
    (hρ : A.HasHolonomy x₀ ((MulAut.conj g).toMonoidHom.comp ρ))
    (hρ' : A'.HasHolonomy x₀ ((MulAut.conj g').toMonoidHom.comp ρ)) :
    ∃ d : ℤ, chernSimons o A' = chernSimons o A + d := by
  have : PathConnectedSpace N := pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  obtain ⟨τ', hτ'⟩ := exists_isTransport A' hA'
  obtain ⟨k, hk, -⟩ := hτ.exists_carries_of_conj hA hA' hτ' x₀ (g * g'⁻¹) fun c => by
    rw [hτ.holonomyHom_eq_hasHolonomy hA hρ, hτ'.holonomyHom_eq_hasHolonomy hA' hρ']
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  exact exists_int_chernSimons_of_carries specialUnitaryGroup_le_mker_det o hA hA' k hk

/-- **One invariant.**  A representation of a closed connected three-manifold in `SU(2)` has
exactly one Chern–Simons invariant. -/
theorem existsUnique_isChernSimonsInvariant_su2 (o : Manifold.Orientation (𝓡 3) N) {x₀ : N}
    (ρ : FundamentalGroup N x₀ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃! c, IsChernSimonsInvariant o ρ c := by
  have h1 : (MulAut.conj (1 : specialUnitaryGroup (Fin 2) ℂ)).toMonoidHom.comp ρ = ρ :=
    MonoidHom.ext fun c => by simp
  obtain ⟨A, τ, hA, hτ, hρ⟩ := exists_isFlat_holonomyHom_eq (I := 𝓡 3) (by simp) x₀ ρ
  refine ⟨_, ⟨A, 1, hA, ?_, rfl⟩, ?_⟩
  · rw [h1, ← hρ]
    exact hτ.hasHolonomy hA x₀
  · rintro c ⟨A', g, hA', hg, rfl⟩
    obtain ⟨d, hd⟩ := exists_int_chernSimons_of_hasHolonomy_same o hA hA' (g := 1) (by
      rw [h1, ← hρ]
      exact hτ.hasHolonomy hA x₀) hg
    rw [hd, Complex.add_re, AddCircle.coe_add, Complex.intCast_re]
    simp

end Closed

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The functional changes sign with the orientation. -/
theorem chernSimons_reverse_orientation (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimons (-o) A = -chernSimons o A := by
  have h : Manifold.integral I (-o) (chernSimons.form A) =
      -Manifold.integral I o (chernSimons.form A) := by
    unfold Manifold.integral
    split_ifs with h3
    · exact Manifold.chartSum_neg_orientation I o _ h3 (Module.finBasis ℝ E)
        (Module.finBasis ℝ E).addHaar (fun c => ⇑((Manifold.chartPartition I M).1 c)) id
    · rw [neg_zero]
  unfold chernSimons
  rw [h, mul_neg]

/-- The invariants for the opposite orientation are the negatives. -/
theorem isChernSimonsInvariant_neg_orientation_iff (o : Manifold.Orientation I M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin n) ℂ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant (-o) ρ c ↔ IsChernSimonsInvariant o ρ (-c) := by
  refine exists_congr fun A => exists_congr fun g =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [chernSimons_reverse_orientation, Complex.neg_re, AddCircle.coe_neg, neg_eq_iff_eq_neg]

end Reverse

end

end Gauge
