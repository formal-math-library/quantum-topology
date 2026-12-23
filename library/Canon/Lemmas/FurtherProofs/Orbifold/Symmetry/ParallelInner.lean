/-
Automorphisms of bundles over orbifolds which are conjugations with parallel sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations

/-!
# Conjugation with parallel sections

Conjugation with unit sections which are parallel for a connection is an automorphism of the
connection.  The sections need only be given up to their sign.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_carry_eq_of_covForm`
* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_innerOver_carry_eq`: imaginary sections over
  an open and closed set.
-/

open scoped Manifold Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [CompactSpace X] {n : ℕ}
  {T : MetricFrame I X n} {F : QuaternionBundle T} {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Conjugations with parallel sections**, which are given near each point, are an automorphism
which keeps the connection. -/
theorem exists_carry_eq_of_covForm {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : ∀ x, ∃ v : X → ℍ[ℝ], ∀ᶠ y in 𝓝 x, F.IsSmoothAt v y ∧ ‖v y‖ = 1 ∧
      (∀ q, U y q = v y * q * (v y)⁻¹) ∧ F.covForm a v y = 0) :
    U ∈ F.automorphisms ∧ ∃ b, ∃ h : F.IsTurn F U b, h.carry a = a := by
  have h0 {v : ℍ[ℝ]} (hv : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  have hU : U ∈ F.automorphisms := exists_isBundleMap_of_conj fun x => (h x).imp fun v hv =>
    hv.mono fun y hy => ⟨hy.1, h0 hy.2.1, hy.2.2.1⟩
  obtain ⟨b, hb⟩ := exists_isTurn hU
  refine ⟨hU, b, hb, funext fun x => ?_⟩
  obtain ⟨v, hv⟩ := h x
  rw [hb.carry_eq_gaugeTransform (hv.mono fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)]
  obtain ⟨-, h1, -, h2⟩ := hv.self_of_nhds
  refine PiLp.ext fun i => ?_
  have h3 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h2
  rw [covForm_apply, Ring.lie_def] at h3
  have h4 : a x i * v x + F.deriv i v x = v x * a x i := by
    rw [add_comm]
    exact sub_eq_zero.1 ((add_sub_assoc _ _ _).trans h3)
  rw [gaugeTransform_apply, mul_assoc, ← mul_add, h4, inv_mul_cancel_left₀ (h0 h1)]

/-- **Parallel sections up to the sign** with imaginary values over an open and closed set give an
automorphism which keeps the connection. -/
theorem exists_mem_innerOver_carry_eq {C R : Set X} (hC : IsClopen C) {v : X → ℍ[ℝ]}
    (hv : ∀ x ∈ C, ∃ f : X → ℍ[ℝ], ∀ᶠ y in 𝓝 x, F.IsSmoothAt f y ∧ ‖f y‖ = 1 ∧ (f y).re = 0 ∧
      F.covForm a f y = 0 ∧ (v y = f y ∨ v y = -f y)) (hR : ∀ x ∈ C ∩ R, F.IsSmoothAt v x) {x : X}
    (hx : x ∈ C) : ∃ u ∈ F.innerOver R, u x ≠ 1 ∧ ∃ b, ∃ h : F.IsTurn F u b, h.carry a = a := by
  classical
  have hv' (x) (hx : x ∈ C) : ‖v x‖ = 1 ∧ (v x).re = 0 := by
    obtain ⟨f, hf⟩ := hv x hx
    obtain ⟨-, h1, h2, -, h3 | h3⟩ := hf.self_of_nhds <;> simp [h1, h2, h3]
  let w : X → ℍ[ℝ] := C.piecewise v 1
  have hw (x) (hx : x ∈ C) : w =ᶠ[𝓝 x] v := by
    filter_upwards [hC.isOpen.mem_nhds hx] with y hy using piecewise_eq_of_mem _ _ _ hy
  have hw' (x) (hx : x ∉ C) : w =ᶠ[𝓝 x] 1 := by
    filter_upwards [hC.compl.isOpen.mem_nhds hx] with y hy using piecewise_eq_of_notMem _ _ _ hy
  have hw₁ (x) : ‖w x‖ = 1 := by
    by_cases hx : x ∈ C
    · rw [(hw x hx).self_of_nhds, (hv' x hx).1]
    · rw [(hw' x hx).self_of_nhds, Pi.one_apply, norm_one]
  choose u hu using fun x => exists_forall_eq_mul_mul_inv (hw₁ x)
  obtain ⟨h1, h2⟩ := exists_carry_eq_of_covForm (F := F) (U := u) (a := a) fun x => by
    by_cases hx : x ∈ C
    · obtain ⟨f, hf⟩ := hv x hx
      refine ⟨f, (hf.and (hw x hx)).mono fun y ⟨⟨h1, h2, _, h3, h4⟩, h5⟩ =>
        ⟨h1, h2, fun q => ?_, h3⟩⟩
      rw [hu, h5]
      rcases h4 with h4 | h4 <;> simp [h4]
    · refine ⟨1, (hw' x hx).mono fun y hy => ⟨isSmooth_one.isSmoothAt y, norm_one, fun q => ?_, ?_⟩⟩
      · rw [hu, hy]
      · refine PiLp.ext fun i => ?_
        have h : F.deriv i (1 : X → ℍ[ℝ]) y = 0 := deriv_one
        rw [covForm_apply, h, Pi.one_apply, Ring.lie_def, mul_one, one_mul, sub_self, add_zero]
        rfl
  refine ⟨u, ⟨h1, w, fun x hx => ⟨?_, hw₁ x, hu x⟩⟩, fun h3 => ?_, h2⟩
  · by_cases hxC : x ∈ C
    · exact (hR x ⟨hxC, hx⟩).congr_of_eventuallyEq (hw x hxC)
    · exact (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq (hw' x hxC)
  · obtain ⟨f, hf⟩ := hv x hx
    obtain ⟨h4, h5, h6, -, h7⟩ := hf.self_of_nhds
    obtain ⟨ζ, hζ⟩ := exists_units_smul_eq (F := F) (u := f) (v := 1) isPreconnected_singleton
      (fun y hy => hy ▸ ⟨h4, h5⟩) (fun y hy => ⟨isSmooth_one.isSmoothAt y, norm_one⟩)
        fun y hy q => by
          obtain rfl := hy
          have h8 : u y q = q := by rw [h3]; rfl
          rw [hu, (hw y hx).self_of_nhds] at h8
          rcases h7 with h7 | h7 <;> simpa [h7] using h8
    have h8 := hζ x rfl
    rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp [h8] at h6

end FurtherProofs.Orbifold.QuaternionBundle
