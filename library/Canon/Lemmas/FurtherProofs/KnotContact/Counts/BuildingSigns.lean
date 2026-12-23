/-
The signs and the neighbourhoods of buildings of counted discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology

/-!
# Signs and neighbourhoods of buildings

The signs of the buildings of counted discs are products of signs, so they are `1` or `-1`.  Their
neighbourhoods shrink.

## Main results

* `KnotContact.DiscKind.Count.hangingSign_eq_or`, `KnotContact.DiscKind.Count.coveredSign_eq_or`
* `KnotContact.DiscKind.Count.hangingNhd_mono`, `KnotContact.DiscKind.Count.coveredNhd_mono`
-/

namespace KnotContact.DiscKind.Count

variable {X Y X' : Type} {𝒟 : DiscKind X Y} {F : 𝒟.Count} {w : ChordWord Y} {m : ℤ} {ε ε' : ℝ}

section Hanging

variable {𝒟₀ : DiscKind Y Y} {C₀ : 𝒟₀.Count} {a : X} (t : F.Hanging C₀ a w m)

theorem hangingSign_eq_or (deg : Y → ℕ) : hangingSign deg t = 1 ∨ hangingSign deg t = -1 :=
  Int.isUnit_iff.1 (((isUnit_one.neg.pow _).mul (Units.isUnit _)).mul (Units.isUnit _))

theorem hangingNhd_mono (hε : 0 < ε) (h : ε ≤ ε') : hangingNhd t ε ⊆ hangingNhd t ε' :=
  buildingNhd_mono subset_rfl
    (fun _ hc => ⟨hc.1, fun h0 => (inv_anti₀ hε h).trans_lt (hc.2 h0)⟩) hε h

end Hanging

section Covered

variable {𝒟₁ : DiscKind X' X} {C₁ : 𝒟₁.Count} {a : X'} (t : C₁.Covered F a w m)

theorem coveredSign_eq_or : coveredSign t = 1 ∨ coveredSign t = -1 := by
  rw [coveredSign, ← Units.coe_prod]
  exact Int.isUnit_iff.1 ((Units.isUnit _).mul (Units.isUnit _))

theorem coveredNhd_mono {𝒟' : DiscKind X' Y} (back : HalfMap → HalfMap) (hε : 0 < ε)
    (h : ε ≤ ε') : (coveredNhd back t ε : Set (𝒟'.Moduli a w m)) ⊆ coveredNhd back t ε' :=
  buildingNhd_mono (fun _ hc => ⟨hc.1, hc.2.trans_le h⟩) subset_rfl hε h

end Covered

end KnotContact.DiscKind.Count
