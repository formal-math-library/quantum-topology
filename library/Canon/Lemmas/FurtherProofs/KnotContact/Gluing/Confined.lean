/-
Discs stay in the ball outside which the structure is standard.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MaximumPrinciple
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps

/-!
# Confined discs

The discs of a setting of compactness whose targets are standard outside a ball are in this ball.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.of_standard`: one disc.
* `KnotContact.Compactness.IsSetting.isConfined`: all discs of a setting.
-/

open Set Filter Topology Bornology

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- A disc is in a ball that contains the boundary and the cylinders and outside which the target is
standard. -/
theorem HasCylinderEnds.of_standard {T : Target} {R' : ℝ} {Z : Finset ℝ} {c : ι} {e : ℝ → ι}
    {w : ℂ → Phase} (hw : HasCylinderEnds T L R' V Z c e w) (hR : 0 ≤ R) (hL : ∀ x ∈ L, ‖x.1‖ ≤ R)
    (hV : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → ‖(V.map i z).1‖ ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      T.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) : HasCylinderEnds T L R V Z c e w := by
  -- near an end the disc is near a cylinder, which is in the ball
  have key {i : ι} {s : ℝ} {a : ℂ} {l : Filter ℂ} (hl : ∀ᶠ z in l, z - a ∈ upperHalf ∧ z ≠ a)
      (h1 : Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a)))) l (𝓝 0)) {ε : ℝ}
      (hε : 0 < ε) : ∀ᶠ z in l, ‖(w z).1‖ ≤ R + ε := by
    filter_upwards [h1.eventually_lt_const hε, hl] with z h3 ⟨h4, h5⟩
    have h6 : ‖(V.map i (z - a)).1‖ ≤ R := hV i _ h4 (sub_ne_zero.2 h5)
    have h7 : ‖(w z).1 - (V.map i (z - a)).1‖ ≤ ε :=
      (le_add_of_nonneg_right (by positivity)).trans h3.le
    linarith [norm_sub_norm_le (w z).1 (V.map i (z - a)).1]
  refine { hw with norm_le := fun z hz => ?_ }
  refine norm_le_of_standard hR hL hstd hw.toIsCurve (fun ε hε => ?_) (fun a ha ε hε => ?_) z hz.2
    hz.1
  · obtain ⟨s, -, h1⟩ := hw.top
    refine key (a := 0) ?_ (by simpa using h1) hε
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z h1 h2
    exact ⟨by simpa using h1, h2⟩
  · obtain ⟨s, -, h1⟩ := hw.ends a ha
    refine key ?_ h1 hε
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨by simpa [upperHalf] using hz.1, hz.2⟩

/-- **Discs are confined** to a ball that contains the boundary and outside which all targets are
standard. -/
theorem IsSetting.isConfined (h : IsSetting 𝒯 L R V) (hR : 0 ≤ R) (hL : ∀ x ∈ L, ‖x.1‖ ≤ R)
    (hstd : ∀ T ∈ 𝒯, ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      T.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) : IsConfined 𝒯 L R V :=
  fun T hT _ _ _ _ hw z hz hzZ => (hw.of_standard hR hL (fun i z hz h0 => by
    obtain ⟨T', -, h1, -⟩ := h.isBoundedCurve i
    exact h1.norm_le z ⟨h0, hz⟩) (hstd T hT)).norm_le z ⟨hzZ, hz⟩

end KnotContact.Compactness
