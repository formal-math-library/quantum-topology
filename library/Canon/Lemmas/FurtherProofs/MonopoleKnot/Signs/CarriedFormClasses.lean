/-
Operators on forms with given limits at the ends are carried along equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedWhole
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedFormEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PulledFormTerms

/-!
# Forms with given limits and equivalences

Let an equivalence of two manifolds with ends be the product of the line with identifications of the
slices far out on the ends.  It carries operators on one-forms with given limits at the ends to
operators with the corresponding limits.  So the signs of such operators correspond up to one factor.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.comp_comp_mem_formClass`: **the
  operators**.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_formSigns`: signs exist for all limits.
* `FurtherProofs.MonopoleKnot.FormSigns.exists_agreesAlong_of_formClass`: **the factor**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs

open InstantonKnot MonopoleKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Fintype κ] {T : MetricFrame I M 4}
  {τ : M → ℝ} {Φ : κ → T.End J} (hΦ : IsEndSystem τ Φ)

include hΦ in
/-- **Signs of operators on forms** exist for all limits at the ends. -/
theorem InstantonKnot.IsEndSystem.exists_formSigns (ρ : ∀ k, (Φ k).frame.FormTerm) :
    ∃ o : FormSigns T, o.operators = hΦ.formClass ρ := by
  classical
  have h1 := hΦ.hasEnds_isMoving_forms.2 ρ
  obtain ⟨_, _, S, hS, hi⟩ := (h1.isOperatorClass 1).exists_isInvertible
  obtain ⟨σ, hσ, -⟩ := (h1.isOperatorClass 1).exists_orients hS hi (one_mul 1)
  obtain ⟨σ', hσ', -⟩ := h1.exists_orientsMoving hσ
  exact ⟨⟨_, σ', hσ'⟩, rfl⟩

/-- The signs times a constant. -/
instance : SMul ℤˣ (FormSigns T) where
  smul c o :=
    { operators := o.operators
      sign := fun G => ⟨fun S => c * o.sign G S⟩
      orientsMoving :=
        { o.orientsMoving.toIsMoving with
          orients := fun G => (o.orientsMoving.orients G).of_isMultiple (c := c)
            (fun _ _ _ _ _ => rfl) (by simp [← Units.val_mul])
          eventually_eq := fun hS hi => (o.orientsMoving.eventually_eq hS hi).mono fun _ h1 =>
            congrArg ((c : ℤ) * ·) h1 } }

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {T' : MetricFrame I' N 4} {j : OpenPartialHomeomorph N M}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] in
/-- Constants multiply the factor. -/
theorem MonopoleKnot.FormSigns.AgreesAlong.smul {o : FormSigns T} {o' : FormSigns T'} {c : ℤˣ}
    (h : o.AgreesAlong o' j c) (u : ℤˣ) : o.AgreesAlong (u • o') j (u * c) where
  exists_isEquivalence := h.exists_isEquivalence
  comp_comp_mem := h.comp_comp_mem
  isMultiple hG hab _ _ S hS hi := by
    rw [Units.val_mul, mul_assoc, ← h.isMultiple hG hab S hS hi]
    rfl

variable {K : Set N} (h : (trivial T' ℝ).IsEquivalence (trivial T ℝ) j (fun _ => .refl ℝ ℝ) K)
  {τ' : N → ℝ} {Φ' : κ → T'.End J} (hΦ' : IsEndSystem τ' Φ')
  {σ : ∀ k, OpenPartialHomeomorph (Φ' k).Slice (Φ k).Slice}
  (hσ : ∀ k, (Φ' k).frame.IsIdentification (Φ k).frame (σ k)) (hs : ∀ k, (σ k).source = univ)
  (ht : ∀ k, (σ k).target = univ) (hsign : ∀ k, (Φ' k).sign = (Φ k).sign) {R : ℝ}
  (hR : ∀ k p, R < (Φ k).sign * p.1 → j ((Φ' k).map p) = (Φ k).map (p.1, σ k p.2))
include h hsign hR

/-- **Operators on forms with given limits at the ends** are carried along. -/
theorem InstantonKnot.MetricBundle.IsEquivalence.comp_comp_mem_formClass {G : T.Metric} {a b}
    (hab : CarriesForms a b j (fun _ => .refl ℝ ℝ) G (h.comap G))
    (ρ : ∀ k, (Φ k).frame.FormTerm) {D} (hD : D ∈ hΦ.formClass ρ G) :
    b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈
      hΦ'.formClass (fun k => (ρ k).pull (hσ k) (hs k) (ht k)) (h.comap G) := by
  obtain ⟨R', hR'⟩ := h.exists_formMap_eq_id hΦ' G
  have hs' (k) : ((OpenPartialHomeomorph.refl ℝ).prod (σ k)).source = univ := by simp [hs]
  have ht' (k) : ((OpenPartialHomeomorph.refl ℝ).prod (σ k)).target = univ := by simp [ht]
  have h1 : (fun k => ((ρ k).pull (hσ k) (hs k) (ht k)).operator) = _ := funext fun k =>
    MetricFrame.FormTerm.operator_pull (hσ k) (hs k) (ht k) (hs' k) (ht' k) (ρ k)
  rw [IsEndSystem.formClass, h1]
  exact IsCarriedAlong.comp_comp_mem_endClass hΦ hΦ'
    (fun k => (Φ k).frame.isIdentification_lineForms)
    (fun k => (Φ k).isIdentification.trivial.forms)
    (fun k => (Φ' k).frame.isIdentification_lineForms)
    (fun k => (Φ' k).isIdentification.trivial.forms) (σ := fun k => σ k)
    (A₀ := fun _ _ => .id ℝ _) (B₀ := fun _ _ => .id ℝ _) hab
    (fun k => (hσ k).lineForms.isCarriedAlong (hs' k) (ht' k) _)
    (fun x y hxy => j.injOn (h.source_eq ▸ mem_univ x) (h.source_eq ▸ mem_univ y) hxy)
    (fun k y => ⟨(σ k).symm y, (σ k).right_inv (ht k ▸ mem_univ y)⟩) hsign (R := max R R')
    (fun k p hp => ⟨hR k p ((le_max_left _ _).trans_lt hp),
      hR' k p (hsign k ▸ (le_max_right _ _).trans_lt hp)⟩)
    (h.isCompactOperator_sub hab formSymbol_eq) hD

/-- **Signs of operators with corresponding limits** agree up to one factor. -/
theorem MonopoleKnot.FormSigns.exists_agreesAlong_of_formClass {o : FormSigns T}
    {o' : FormSigns T'} {ρ : ∀ k, (Φ k).frame.FormTerm} (ho : o.operators = hΦ.formClass ρ)
    (ho' : o'.operators = hΦ'.formClass fun k => (ρ k).pull (hσ k) (hs k) (ht k)) :
    ∃ c : ℤˣ, o.AgreesAlong o' j c :=
  FormSigns.exists_agreesAlong h fun hab _ hD => ho' ▸
    h.comp_comp_mem_formClass hΦ hΦ' hσ hs ht hsign hR hab ρ (ho ▸ hD)

end FurtherProofs
