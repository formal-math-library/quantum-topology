/-
The cylinder over one of several slices cut along the boundary of a tube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CollaredPart
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Tube

/-!
# Cylinders over slices without tubes

A closed three-orbifold consists of several slices, and a collar of a closed two-orbifold lies in
one of them.  The cylinder over this slice is cut along the boundary of the tube.

## Main results

* `FurtherProofs.Orbifold.Join.exists_lateSliceTube`,
  `FurtherProofs.Orbifold.Join.exists_earlySliceTube`: the tube as the second part or as the first
  one.
-/

open scoped Manifold Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y : Type} [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2} {G : QuaternionBundle TS}
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι : Type} {N : ι → 𝒮}
  {y : ∀ i, (datum (N i)).Slice → Y} {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {i₀ : ι}
  [Nonempty (datum (N i₀)).Slice] {w : OpenPartialHomeomorph (ℝ × S) Y} [CompactSpace S]
  [Nonempty S] {η : Type} [Finite η] {K : η → 𝒮} [∀ j, Nonempty (datum (K j)).Slice]
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  [T2Space Y] {X : Bordism (fun _ : Unit => N i₀) fun _ : Unit => N i₀}

/-- **The cylinder over a slice is cut along a tube**, which is the second part. -/
theorem exists_lateSliceTube (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hX : X.IsCylinder)
    (hy : IsDivision N F y m) (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hwy : ∀ p, ∃ x, y i₀ x = w p)
    (hk : IsRing K G k n) :
    ∃ (Z : Bordism (Sum.elim (fun _ : Unit => N i₀) noSlice)
        (Sum.elim (fun _ : Unit => N i₀) noSlice))
      (L : Bordism (Sum.elim (fun _ : Unit => N i₀) noSlice) (Sum.elim (fun _ : Unit => N i₀) K))
      (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (left : _) (right : _) (c : _) (c' : _) (j : _) (U : _) (a : _) (V : _),
      Z.IsComposite L C left right c c' ∧
        (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism X j U ∧
        L.IsPart F.cylinder {q | (∃ x, y i₀ x = q.2) ∧ ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun _ p => (p.1 - far, y i₀ p.2)) fun i => i.elim)
          (Sum.rec (fun _ p => (p.1 + far, y i₀ p.2))
            fun j p => tube w (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun _ p => m i₀ p.2) fun i => i.elim)
          (Sum.rec (fun _ p => m i₀ p.2) fun j p => n j p.2) a V := by
  obtain ⟨O, b, z, v, hO, hvs, hv, hz, hb, hbs, hbz, hbt, hbO⟩ := exists_collaredPart
    (f := fun _ : Unit => i₀) (injective_of_subsingleton _) hy hs hw fun p => ⟨(), hwy p⟩
  obtain ⟨Z, L, C, left, right, c, c', i, U, a, V, h1, h2, h3⟩ :=
    exists_lateTube (z := z ()) (hY.openPart O) hX hz hvs hv hk
  exact ⟨Z, L, C, left, right, c, c', i, U, _, _, h1, h2, (h3.trans hb.isPositive
    (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) hb.isCovered fun q _ => hbs.ge trivial).congr
      (hbO.trans (by simp)) (Sum.rec (fun _ p _ => hbz _ _ _) fun i => i.elim)
      (Sum.rec (fun _ p _ => hbz _ _ _) fun j p _ => hbt _)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)⟩

/-- **The cylinder over a slice is cut along a tube**, which is the first part. -/
theorem exists_earlySliceTube (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hX : X.IsCylinder)
    (hy : IsDivision N F y m) (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hwy : ∀ p, ∃ x, y i₀ x = w p)
    (hk : IsRing K G k n) :
    ∃ (Z : Bordism (Sum.elim noSlice fun _ : Unit => N i₀)
        (Sum.elim noSlice fun _ : Unit => N i₀))
      (C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K))
      (R : Bordism (Sum.elim (fun _ : Unit => N i₀) K) (Sum.elim (fun _ : Unit => N i₀) noSlice))
      (left : _) (right : _) (c : _) (c' : _) (j : _) (U : _) (a : _) (V : _),
      Z.IsComposite C R left right c c' ∧
        (Z.reindex (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism X j U ∧
        R.IsPart F.cylinder {q | (∃ x, y i₀ x = q.2) ∧ ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun _ p => (p.1 - far, y i₀ p.2))
            fun j p => tube w (polar true (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun _ p => (p.1 + far, y i₀ p.2)) fun i => i.elim)
          (Sum.rec (fun _ p => m i₀ p.2) fun j p => n j p.2)
          (Sum.rec (fun _ p => m i₀ p.2) fun i => i.elim) a V := by
  obtain ⟨O, b, z, v, hO, hvs, hv, hz, hb, hbs, hbz, hbt, hbO⟩ := exists_collaredPart
    (f := fun _ : Unit => i₀) (injective_of_subsingleton _) hy hs hw fun p => ⟨(), hwy p⟩
  obtain ⟨Z, C, R, left, right, c, c', i, U, a, V, h1, h2, h3⟩ :=
    exists_earlyTube (z := z ()) (hY.openPart O) hX hz hvs hv hk
  exact ⟨Z, C, R, left, right, c, c', i, U, _, _, h1, h2, (h3.trans hb.isPositive
    (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) hb.isCovered fun q _ => hbs.ge trivial).congr
      (hbO.trans (by simp)) (Sum.rec (fun _ p _ => hbz _ _ _) fun j p _ => hbt _)
      (Sum.rec (fun _ p _ => hbz _ _ _) fun i => i.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun i => i.elim)⟩

end FurtherProofs.Orbifold.Join
