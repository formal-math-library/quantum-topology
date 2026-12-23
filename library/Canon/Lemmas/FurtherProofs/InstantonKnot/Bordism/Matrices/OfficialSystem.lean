/-
Orientations over all cylinders which are the official ones and extend to all bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OfficialLines

/-!
# Official orientations

The linearised equations over the cylinder of each slice have coherent orientations in normal form.
Up to one sign for each generator they are those of the instanton complex, and orientations in
normal form extend to all bordisms.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isOfficial`: one slice.
* `FurtherProofs.InstantonKnot.exists_isOfficial`: **official orientations** for all slices.
-/

open Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Orientations multiplied by two signs. -/
theorem Orientation.mul_smul {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (e e' : ℤˣ)
    (o : Orientation D) : (e * e') • o = e • e' • o := by
  show Orientation.mk _ _ _ _ = Orientation.mk _ _ _ _
  congr 1
  funext z p q S
  rw [Units.val_mul, mul_assoc]
  rfl

/-- **Official orientations** over the cylinder of a slice come from orientations in normal form by
one sign for each generator. -/
theorem FloerSlice.exists_isOfficial (N : FloerSlice) :
    ∃ (σ : N.LabelSigns) (o : N.datum.Signs) (ρ : N.datum.CriticalClass → ℤˣ), N.IsNormal o σ ∧
      N.IsOfficial (SliceDatum.twist (N := N.datum) ρ o) ∧
        ∃ η d τ, N.HasOfficialSigns η d (SliceDatum.twist (N := N.datum) ρ o) ∧
          Official.IsCarried N.orientation d τ := by
  obtain ⟨σ, o, h, hc⟩ := N.exists_isNormal
  obtain ⟨e⟩ := N.nonempty_orientedFrame
  obtain ⟨d, τ, hd, hd'⟩ :=
    Official.exists_isCarried N.marked.isTransverseCurve N.orientation N.reference
  obtain ⟨ρ, hρ⟩ := exists_hasOfficialSigns hd' hd.field_eq h
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : N.datum.CriticalClass → ℤˣ,
      N.HasOfficialSigns (-lineSign) d (SliceDatum.twist (N := N.datum) ρ' o) := by
    rcases lineSign_eq_one_or with h1 | h1
    · refine ⟨fun s => (-1) ^ N.degree s * ρ s, ?_⟩
      convert hρ.twist (hd.isParity_eq ▸ N.isParity) using 1
      · rw [h1]
      · exact funext fun x => (congrArg (· • o x) (mul_mul_mul_comm _ _ _ _)).trans
          (Orientation.mul_smul _ _ _)
    · exact ⟨ρ, by rwa [h1, neg_neg]⟩
  exact ⟨σ, o, ρ', h, hρ'.isOfficial e hd (hc.twist ρ'), _, d, τ, hρ', hd⟩

/-- **Official orientations** over all cylinders, which extend to all bordisms. -/
theorem exists_isOfficial : ∃ o₀ : ∀ N : FloerSlice, N.datum.Signs,
    (∀ N : FloerSlice, N.IsOfficial (o₀ N)) ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
      {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
      ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r')) ∧
    ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ := by
  choose σ o ρ h h1 h2 using FloerSlice.exists_isOfficial
  refine ⟨fun N => SliceDatum.twist (N := N.datum) (ρ N) (o N), h1, ?_, h2⟩
  intro ι κ _ _ N N' X m r r' hr hr' Q
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨S⟩ := Bordism.nonempty_signSystem m.ends Q (fun N => ⟨σ N, h N⟩) hr hr'
  exact ⟨S.twist fun e => ρ (Sum.elim N N' e)⟩

end FurtherProofs.InstantonKnot
