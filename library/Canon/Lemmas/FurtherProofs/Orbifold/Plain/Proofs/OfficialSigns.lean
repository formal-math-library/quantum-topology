/-
Official orientations in normal form over the cylinders of all closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedLabels

/-!
# Official orientations in normal form

The official orientations over the cylinders of closed three-manifolds come from orientations in
normal form by one sign for each generator.  So they are in normal form themselves.

## Main definitions

* `FurtherProofs.InstantonKnot.officialSigns N`: the official orientations.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.IsNormal.exists_twist`: other signs of the generators.
* `FurtherProofs.InstantonKnot.exists_isOfficial_isNormal`: **official orientations** in normal
  form exist.
-/

open Function Set Filter InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Orientations in normal form** remain so if the generators have other signs. -/
theorem FloerSlice.IsNormal.exists_twist {N : FloerSlice} {o : N.datum.Signs} {σ}
    (h : N.IsNormal o σ) (ρ : N.datum.CriticalClass → ℤˣ) :
    ∃ σ', N.IsNormal (SliceDatum.twist (N := N.datum) ρ o) σ' := by
  let ς : SliceDatum.Label N.unitForm → ℤ := Sum.elim (fun B => ρ ⟦B⟧) fun _ => 1
  have h1 (s) : ς s * ς s = 1 := by
    rcases s with B | β
    · exact Int.isUnit_mul_self (ρ ⟦B⟧).isUnit
    · rfl
  have h2 (g : N.datum.bundle.gaugeGroup) (s) : ς (g • s) = ς s := by
    rcases s with B | β
    · have h3 : N.datum.bundle.IsGaugeEquivalent B.1 (g • B).1 := ⟨_, (g⁻¹).2, rfl⟩
      exact congrArg (fun s => (ρ s : ℤ)) (Quotient.sound h3).symm
    · rfl
  refine ⟨twistedSigns ς σ, h.isNormalLine.twist h1 (fun r s t => .of_forall fun a =>
    SliceDatum.isGlueing_lines (β := SliceDatum.Label.term) (by norm_num)
      (SliceDatum.Label.isInvertible_line N.isRegular) a r s t) ?_ h2, fun s t => ?_,
    fun B B' A hA hB p q S hS i => ?_⟩
  · rintro _ ⟨β, rfl⟩
    rfl
  · exact (h.orients s t).of_isMultiple (c := ς s * ς t) (fun _ _ _ _ _ => rfl)
      (by rw [mul_mul_mul_comm, h1, h1, one_mul])
  · refine (congrArg (((ρ ⟦B⟧ * ρ ⟦B'⟧ : ℤˣ) : ℤ) * ·) (h.sign_eq B B' hA hB hS i)).trans ?_
    rw [mul_comm (ρ ⟦B⟧), Units.val_mul]
    rfl

/-- **Official orientations** over all cylinders, which extend to all bordisms and which are in
normal form. -/
theorem exists_isOfficial_isNormal : ∃ o₀ : ∀ N : FloerSlice, N.datum.Signs,
    (∀ N : FloerSlice, N.IsOfficial (o₀ N)) ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
      {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
      ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r')) ∧
    (∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ) ∧
    ∀ N : FloerSlice, ∃ σ, N.IsNormal (o₀ N) σ := by
  choose σ o ρ h h1 h2 using FloerSlice.exists_isOfficial
  refine ⟨fun N => SliceDatum.twist (N := N.datum) (ρ N) (o N), h1, ?_, h2,
    fun N => (h N).exists_twist (ρ N)⟩
  intro ι κ _ _ N N' X m r r' hr hr' Q
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨S⟩ := Bordism.nonempty_signSystem m.ends Q (fun N => ⟨σ N, h N⟩) hr hr'
  exact ⟨S.twist fun e => ρ (Sum.elim N N' e)⟩

/-- **Official orientations** in normal form over the cylinders of all closed three-manifolds. -/
def officialSigns : ∀ N : FloerSlice, N.datum.Signs := exists_isOfficial_isNormal.choose

theorem isOfficial_officialSigns (N : FloerSlice) : N.IsOfficial (officialSigns N) :=
  exists_isOfficial_isNormal.choose_spec.1 N

theorem exists_isNormal_officialSigns (N : FloerSlice) : ∃ σ, N.IsNormal (officialSigns N) σ :=
  exists_isOfficial_isNormal.choose_spec.2.2.2 N

theorem nonempty_signSystem_officialSigns {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}
    (hr : Injective r) (hr' : Injective r') (Q : Perturbation m.bundle) :
    Nonempty (Bordism.SignSystem m.ends Q officialSigns r r') :=
  exists_isOfficial_isNormal.choose_spec.2.1 m hr hr' Q

theorem exists_hasOfficialSigns_officialSigns (N : FloerSlice) : ∃ η d τ,
    N.HasOfficialSigns η d (officialSigns N) ∧ Official.IsCarried N.orientation d τ :=
  exists_isOfficial_isNormal.choose_spec.2.2.1 N

end FurtherProofs.InstantonKnot
