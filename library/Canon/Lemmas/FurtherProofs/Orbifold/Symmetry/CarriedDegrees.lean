/-
Automorphisms of a slice keep the degrees of the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LabelParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitParities
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LimitAction
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSums

/-!
# Automorphisms of a slice and degrees

The degrees of the critical connections of a slice are determined by the linearised equations over
its cylinder up to a common summand.  Beside the critical connections these have complex linear
limits, which are of one degree.  An automorphism acts on the limits of both kinds, so it keeps the
degrees.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsFreeSymmetry.degree_eq`
-/

open scoped Quaternion
open FurtherProofs.InstantonKnot (carried corner_carried isInvertible_carried)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}

/-- **Automorphisms keep the degrees** of the critical connections. -/
theorem IsFreeSymmetry.degree_eq (hs : N.IsFreeSymmetry h) (hN : N.term.IsRegular) (v : N.UnitForm)
    {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    {x y : N.CriticalClass} (hxy : Carries h x y) : d x = d y := by
  obtain ⟨a, b, hab⟩ := exists_isCylinderAction h
  obtain ⟨g, h0, h0', -, h3⟩ := hab.exists_labels h hs v
  obtain ⟨e, h1, h2, h4⟩ := exists_labelDegree hN v (hasParity_limitLines hN hd)
  obtain ⟨A, B, rfl, rfl, hAB⟩ := hxy
  obtain ⟨β⟩ := (inferInstance : Nonempty (ComplexTerm v))
  obtain ⟨β', hβ'⟩ := h0' β
  obtain ⟨hB, hB'⟩ := h0 A
  obtain ⟨p, q, S, hS, i⟩ :=
    (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 (.inl A) (.inl A)
      (.inr β : Label v)).second.exists_isInvertible
  have h5 := h4 (g (.inl A)) (g (.inr β)) (S := carried a b S)
    (by rw [corner_carried]; exact h3 _ _ _ _ hS) (isInvertible_carried i)
  rw [h4 (.inl A) (.inr β) hS i, hβ', h2 β' β] at h5
  have h6 := add_right_cancel h5
  rw [hB', h1, h1] at h6
  exact h6.trans (congrArg d (congrArg _ (Subtype.ext hAB)))

end FurtherProofs.Orbifold.SliceDatum
