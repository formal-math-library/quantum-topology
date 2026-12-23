/-
Borders with one more unknown.
-/
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# Borders with one more unknown

A border gets one more unknown together with an equation that determines it.

* `SingularInstanton.Border.stabilise`: the larger border.
* `SingularInstanton.Border.IsFraming.stabilise`: framings stay framings.
-/

namespace SingularInstanton

universe u v

namespace Border

variable {U : Type u} {T : Type v}

/-- The border `b` with one more unknown, which one more equation determines. -/
def stabilise [AddCommGroup T] (b : Border U T) : Border U T :=
  ⟨b.m + 1, b.n + 1, b.padψ (b.m + 1), b.padQ (b.n + 1), b.padM (b.m + 1) (b.n + 1)⟩

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b : Border U T}

/-- Adding an unknown with its equation to a framing gives a framing. -/
theorem IsFraming.stabilise (hQ : (fun _ => 0) ∈ Q0) (hb : b.IsFraming D U0 T0 Q0) :
    b.stabilise.IsFraming D U0 T0 Q0 := by
  have h := hb.isUniquelySolvable_pad 1 rfl rfl
  refine ⟨h.mem, fun i => ?_, fun u hu w hw => h.isLinearMap.map_add ⟨u, hu⟩ ⟨w, hw⟩,
    fun c u hu => h.isLinearMap.map_smul c ⟨u, hu⟩, h.existsUnique⟩
  change (fun u => b.padQ (b.n + 1) u i) ∈ Q0
  by_cases hi : (i : ℕ) < b.n
  · simpa [padQ, hi] using hb.2.1 ⟨i, hi⟩
  · simpa [padQ, hi] using hQ

end Border

end SingularInstanton
