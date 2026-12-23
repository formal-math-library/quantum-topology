/-
Connections which are changed on a closed set so that little energy is left there, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform

/-!
# Cutting energy off over orbifolds

A connection `A` is changed to `A'`, up to a gauge transformation only on a closed set `Z`, so that
little energy is left on `Z` and the error `Φ A` of an equation grows only little.  The exponent
`12 / 5` is one for which the estimates in a slice for the gauge group work; the exponent `5 / 2`
gives continuous gauges.

On the ends of a manifold a connection which tends to a critical point of a perturbed function has
infinite energy.  So the energy is the integral of any density `D A` which is at most that of the
full energy and is invariant under gauge transformations.

## Main definitions

* `FurtherProofs.Orbifold.errorExponents`: the exponents of the norms of the error.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEnergyPart F D`: the density `D` of a part of
  the energy.
* `FurtherProofs.Orbifold.QuaternionBundle.IsCut F D Φ A A' Z η`: the change from `A` to `A'`
  on the set `Z`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsCut.trans`: changes one after the other.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- The exponents of the norms in which the error of an equation is measured. -/
def errorExponents : Set ℝ≥0∞ := {2, 12 / 5, 5 / 2}

theorem finite_errorExponents : errorExponents.Finite := by simp [errorExponents]

theorem one_le_and_ne_top {p : ℝ≥0∞} (hp : p ∈ errorExponents) : 1 ≤ p ∧ p ≠ ⊤ := by
  have h {a b : ℕ} (hb : b ≠ 0) (hab : b ≤ a) : 1 ≤ (a / b : ℝ≥0∞) ∧ (a / b : ℝ≥0∞) ≠ ⊤ :=
    ⟨(ENNReal.le_div_iff_mul_le (.inl (by simpa using hb)) (.inl (by simp))).2 (by simpa using hab),
      (ENNReal.div_lt_top (by simp) (by simpa using hb)).ne⟩
  rcases hp with rfl | rfl | rfl
  · exact ⟨one_le_two, ENNReal.ofNat_ne_top⟩
  · exact_mod_cast h (a := 12) (b := 5) (by norm_num) (by norm_num)
  · exact_mod_cast h (a := 5) (b := 2) (by norm_num) (by norm_num)

theorem le_of_mem_errorExponents {p : ℝ≥0∞} (hp : p ∈ errorExponents) : p ≤ 5 / 2 := by
  refine (ENNReal.toReal_le_toReal (one_le_and_ne_top hp).2 (by finiteness)).1 ?_
  rcases hp with rfl | rfl | rfl <;> norm_num [ENNReal.toReal_div]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A A' A'' : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] {D : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → ℝ≥0∞}
  {Φ : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → V} {Z Z' : Set M} {η η' : ℝ≥0∞}

/-- The density of a part of the energy of connections, which is invariant under gauge
transformations. -/
structure IsEnergyPart (F : QuaternionBundle T)
    (D : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → ℝ≥0∞) : Prop where
  le (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : D A x ≤ ENNReal.ofReal (F.energyDensity A x)
  eq_of_curvature_eq {A A' : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M} {v : ℍ[ℝ]} : ‖v‖ = 1 →
    (∀ i j, F.curvature A' i j x = v⁻¹ * F.curvature A i j x * v) → D A' x = D A x

/-- The connection `A'` is a transform of `A` off the closed set `Z`, it has energy at most `η` on
`Z`, and the error `Φ` of the equation on any set is at most the old one off `Z` plus `η`. -/
structure IsCut (F : QuaternionBundle T) (D : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → ℝ≥0∞)
    (Φ : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → V) (A A' : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (Z : Set M) (η : ℝ≥0∞) : Prop where
  isConnection : F.IsConnection A'
  isClosed : IsClosed Z
  exists_gauge : ∃ u : M → ℍ[ℝ], ∀ x ∉ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧
    A' x = F.gaugeTransform u A x
  lintegral_le : ∫⁻ x in Z, D A' x ∂T.volume ≤ η
  eLpNorm_restrict_le : ∀ p ∈ errorExponents, ∀ S : Set M,
    eLpNorm (Φ A') p (T.volume.restrict S) ≤ eLpNorm (Φ A) p (T.volume.restrict (S \ Z)) + η

namespace IsCut

theorem refl (hA : F.IsConnection A) : F.IsCut D Φ A A ∅ 0 where
  isConnection := hA
  isClosed := isClosed_empty
  exists_gauge := ⟨1, fun x _ => ⟨⟨isSmooth_one.isSmoothAt x, norm_one⟩,
    by rw [gaugeTransform_one]⟩⟩
  lintegral_le := by simp
  eLpNorm_restrict_le _ _ _ := by rw [sdiff_empty, add_zero]

theorem mono (h : F.IsCut D Φ A A' Z η) (hη : η ≤ η') : F.IsCut D Φ A A' Z η' :=
  { h with
    lintegral_le := h.lintegral_le.trans hη
    eLpNorm_restrict_le := fun p hp S =>
      (h.eLpNorm_restrict_le p hp S).trans (add_le_add le_rfl hη) }

/-- The curvature off the set. -/
theorem exists_curvature_eq [I.Boundaryless] (h : F.IsCut D Φ A A' Z η) (hA : F.IsConnection A)
    {x : M}
    (hx : x ∉ Z) :
    ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ ∀ i j, F.curvature A' i j x = v⁻¹ * F.curvature A i j x * v := by
  obtain ⟨u, hu⟩ := h.exists_gauge
  refine ⟨u x, (hu x hx).1.2, fun i j => ?_⟩
  rw [curvature_congr (B := F.gaugeTransform u A) (eventually_of_mem
    (h.isClosed.isOpen_compl.mem_nhds hx) fun y hy => (hu y hy).2), curvature_gaugeTransform
      (hA.1.isDiffAt x) (hu x hx).1.1 (norm_ne_zero_iff.1 (by simp [(hu x hx).1.2]))]

theorem norm_selfDualCurvature_eq [I.Boundaryless] (h : F.IsCut D Φ A A' Z η)
    (hA : F.IsConnection A) {x : M}
    (hx : x ∉ Z) (i : Fin 3) : ‖F.selfDualCurvature A' i x‖ = ‖F.selfDualCurvature A i x‖ := by
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
  simp [selfDualCurvature, PropertyP.selfDual, h1, ← add_mul, ← mul_add, hv]

/-- **Changes one after the other.** -/
theorem trans [I.Boundaryless] (hD : F.IsEnergyPart D) (h : F.IsCut D Φ A A' Z η)
    (h' : F.IsCut D Φ A' A'' Z' η') :
    F.IsCut D Φ A A'' (Z ∪ Z') (η + η') where
  isConnection := h'.isConnection
  isClosed := h.isClosed.union h'.isClosed
  exists_gauge := by
    obtain ⟨u, hu⟩ := h.exists_gauge
    obtain ⟨v, hv⟩ := h'.exists_gauge
    refine ⟨u * v, fun x hx => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu x fun hx' => hx (.inl hx')
    obtain ⟨⟨h4, h5⟩, h6⟩ := hv x fun hx' => hx (.inr hx')
    refine ⟨⟨isSmoothAt_mul h1 h4, by rw [Pi.mul_apply, norm_mul, h2, h5, one_mul]⟩, ?_⟩
    rw [gaugeTransform_mul_apply h1.isDiffAt h4.isDiffAt
      (norm_ne_zero_iff.1 (h2 ▸ one_ne_zero)), h6, gaugeTransform, gaugeTransform, h3]
  lintegral_le := by
    have hA' := h.isConnection
    rw [union_comm, ← union_sdiff_self]
    refine (lintegral_union_le _ _ _).trans ((add_le_add h'.lintegral_le ?_).trans_eq
      (add_comm η' η))
    rw [setLIntegral_congr_fun (h.isClosed.measurableSet.diff h'.isClosed.measurableSet)
      fun x hx => (h'.exists_curvature_eq hA' hx.2).elim fun v hv =>
        hD.eq_of_curvature_eq hv.1 hv.2]
    exact (lintegral_mono_set sdiff_subset).trans h.lintegral_le
  eLpNorm_restrict_le p hp S := (h'.eLpNorm_restrict_le p hp S).trans
    ((add_le_add (h.eLpNorm_restrict_le p hp _) le_rfl).trans_eq
      (by rw [sdiff_sdiff, union_comm, add_assoc]))

end IsCut

end QuaternionBundle

end FurtherProofs.Orbifold
