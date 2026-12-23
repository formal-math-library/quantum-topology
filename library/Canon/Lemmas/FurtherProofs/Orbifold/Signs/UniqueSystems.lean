/-
Systems of signs over four-orbifolds with ends are unique.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueFamilySigns

/-!
# Systems of signs are unique

Two systems of signs orient the linearised equations of the same families of metrics and
perturbations over a four-orbifold with ends.  They differ by one sign, which is the same for all
families.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.exists_isMultiple`: **systems of signs
  are unique** up to one sign.
-/

open scoped ContDiff
open Set
open FurtherProofs.InstantonKnot (exists_corner_eq)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

omit [I.Boundaryless] [T2Space M] [Finite κ] in
/-- Data of two families are joined by a path. -/
private theorem exists_path {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Family F Λ} {P' : Family F Λ'}
    (hP : P.IsOver W Q) (hP' : P'.IsOver W Q) (l : Λ) (l' : Λ') :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ R.AgreesAt 0 P l ∧ R.AgreesAt 1 P' l' := by
  have h0 : Q.IsPathClosed univ := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  have h1 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q)
      (l : Λ) : (P.comp (f := fun _ : Unit => l) contDiff_const).IsIn W Q univ :=
    ⟨hP.comp _, fun _ => trivial⟩
  obtain ⟨R, hR, -, hR'⟩ := Family.exists_homotopy h0 (h1 hP l) (h1 hP' l') le_rfl
    fun u hu => by simp at hu
  have hf : ContDiff ℝ ∞ fun s : ℝ => ((), s - 1 / 2) := by fun_prop
  exact ⟨R.comp hf, (hR.comp hf).toIsOver,
    (R.agreesAt_comp hf 0).trans (((hR' () (0 - 1 / 2)).1 (.inl (by norm_num))).trans ⟨rfl, rfl⟩),
    (R.agreesAt_comp hf 1).trans (((hR' () (1 - 1 / 2)).2 (.inl (by norm_num))).trans ⟨rfl, rfl⟩)⟩

/-- **Systems of signs are unique** up to one sign, which is the same for all families. -/
theorem exists_isMultiple (σ τ : W.SignSystem Q r d o₀) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ e : ℤˣ, ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : Family F Λ} (hP : P.IsOver W Q) x, (σ.signs hP x).IsMultiple e (τ.signs hP x) := by
  have := Fintype.ofFinite κ
  by_cases h : ∃ P : Family F Unit, P.IsOver W Q
  swap
  · exact ⟨1, fun {Λ _ _ _ P} hP => (h ⟨P.comp (f := fun _ => 0) contDiff_const, hP.comp _⟩).elim⟩
  obtain ⟨P₀, h₀⟩ := h
  have h1 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : Family F Λ} (hP : P.IsOver W Q) :=
    (σ.isCoherent hP).exists_isMultiple_family (τ.isCoherent hP) hP.toIsCylindrical hN
  obtain ⟨e, he⟩ := h1 h₀
  refine ⟨e, fun {Λ _ _ _ P} hP x => ?_⟩
  obtain ⟨R, hR, k₀, k₁⟩ := exists_path h₀ hP () 0
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨c, hc⟩ := h1 hR
  obtain ⟨c', hc'⟩ := h1 hP
  -- a connection with these limits, whose operator has signs for all metrics
  obtain ⟨B, rfl⟩ : ∃ B : ∀ k, {B // (N k).term.IsCritical B}, (fun k => ⟦B k⟧) = x :=
    ⟨fun k => (x k).out, funext fun k => (x k).out_eq⟩
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  have hx := W.near_subset B (constant_subset_near hA)
  have h2 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : Family F Λ} (hP : P.IsOver W Q) {l : Λ} {s : ℝ} (k : R.AgreesAt s P l) {a : ℤˣ}
      (ha : ∀ x, (σ.signs hP x).IsMultiple a (τ.signs hP x)) : c = a := by
    obtain ⟨p, q, S, hS, i⟩ := exists_corner_eq (isFredholm_operator (l := s) hR.toIsCylindrical hN
      (hR.isStraight s) (isField_of_mem_constant hA) (constant_subset_near hA))
    have h3 := hc _ ⟨(s, A), hx⟩ hS i
    rw [σ.sign_eq hR hP k _ hx S, τ.sign_eq hR hP k _ hx S] at h3
    have hS' := hS.trans (k.coincidesAt.operator_eq hC A)
    have h4 := ha _ ⟨(l, A), hx⟩ hS' i
    have h5 := (σ.signs hP fun k => ⟦B k⟧).sign_eq_one_or (z := ⟨(l, A), hx⟩) hS' i
    exact Units.ext (mul_right_cancel₀ (Int.isUnit_iff.2 h5).ne_zero (h3.symm.trans h4))
  exact (h2 hP k₁ hc').symm.trans (h2 h₀ k₀ he) ▸ hc' _

end FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem
