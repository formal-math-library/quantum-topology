/-
Families of perturbations without points, on other bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions

/-!
# Families without points on related bundles

A family of perturbations over a four-orbifold, and the same one without some points, are carried to
other bundles which are the same near the perturbations.  There they are again the same off a
neighbourhood of the points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isWithin_carryFamily_of_isWithin`: where a
  carried family lies.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.carryFamily`: **carried families
  without the points**.
-/

open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M'] [T2Space M']
  [MeasurableSpace M'] [BorelSpace M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T T₁ : MetricFrame I M 4} {T' T₁' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {p : Ends.Puncture W' W j q K} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ} {C : Set M}
  {C' : Set M'}

omit [OrbifoldSpace I M'] [T2Space M'] [MeasurableSpace M'] [BorelSpace M'] in
/-- A family which is carried from another bundle lies in the same sets. -/
theorem IsRelative.isWithin_carryFamily_of_isWithin (h : F₁.IsRelative F C) (hC : IsClosed C)
    (hP : P.IsWithin C) {S : Set M} (hS : P.IsWithin S) : (h.carryFamily hC hP).IsWithin S := by
  classical
  have h1 {R : Perturbation F} (hR : R.IsWithin C) (hS : R.IsWithin S) :
      (h.carryTerm hC hR).IsWithin S := by
    refine ⟨(h.support_carryTerm hC hR).trans_subset hS.support_subset, fun {f g} hfg x hx => ?_⟩
    have h2 := hS.eqOn (f := C.indicator f) (g := C.indicator g)
      (fun y hy => by simp only [indicator_apply, hfg hy]) hx
    simp only [h.majorant_carryTerm, indicator_apply, h2]
  exact ⟨h1 hP.fixedTerm hS.fixedTerm, fun m => h1 (hP.localTerm m) (hS.localTerm m)⟩

/-- **Carried families** are the same without the points. -/
theorem Ends.Puncture.IsPulled.carryFamily (hP : p.IsPulled P' P) (hC : IsClosed C) (hCK : Disjoint C K)
    (hPC : P.IsWithin C) (hC' : IsClosed C') (hCC : j ⁻¹' C ⊆ C')
    (hP' : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) (h : F₁.IsRelative F C) (h' : F₁'.IsRelative F' C')
    (p₁ : Ends.Puncture W₁' W₁ j q K) :
    p₁.IsPulled (h'.carryFamily hC' (hP' C' hCC)) (h.carryFamily hC hPC) where
  metric_eq_one := hP.metric_eq_one
  metric_eq := hP.metric_eq
  term_eq_zero l A _ hx := (h.isWithin_carryFamily hC hPC).term_eq_zero
    (fun hxC => disjoint_left.1 hCK hxC hx) l A
  term_eq l A A' hA hA' hAA' y := by
    obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC hA
    obtain ⟨B', hB', hBA'⟩ := h'.exists_eqOn hC' hA'
    rw [h.term_carryFamily hC hPC hB hA hBA, h'.term_carryFamily hC' (hP' C' hCC) hB' hA' hBA',
      (hP' _ subset_rfl).term_eq hB' (p.isConnection_pull hB) fun z hz => ?_]
    · exact hP.term_eq l hB (p.isConnection_pull hB) (fun _ => p.pull_eq) y
    · have hz' := disjoint_left.1 hCK hz
      rw [hBA' (hCC hz), hAA' z hz', p.pull_eq hz', hBA hz]

end FurtherProofs.Orbifold.QuaternionBundle
