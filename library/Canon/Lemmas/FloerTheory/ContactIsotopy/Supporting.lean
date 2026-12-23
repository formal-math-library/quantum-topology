/-
Isotopic contact structures have the same supporting open books and the same contact classes.
-/
import Canon.HeegaardFloer.ContactClass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of contact structures and supporting open books

Isotopy of contact structures is symmetric and transitive.  An open book supports a structure
through some isotopic adapted form, so isotopic structures have the same supporting open books,
the same contact diagrams and the same predicates of contact classes.  Over the integers two
classes of isotopic structures in one signed system agree up to sign.

## Main results

* `FloerTheory.ContactIsotopy.isContactIsotopic_trans`.
* `FloerTheory.ContactIsotopy.isSupportingOpenBook_iff`.
* `FloerTheory.ContactIsotopy.isContactClass_iff`.
* `FloerTheory.ContactIsotopy.eq_or_eq_neg_of_isIntegralContactClass`.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContactIsotopy

section Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A family of forms that is smooth in the time and the point stays so after a smooth change of
time. -/
theorem contDiffOn_comp_time {A : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {x₀ : M} (hA : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ (A p.1) p.2)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ (A (g p.1)) p.2)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
  hA.comp ((hg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨mem_univ _, hp.2⟩

/-- Isotopy of contact structures is symmetric. -/
theorem isContactIsotopic_symm (h : IsContactIsotopic o α β) : IsContactIsotopic o β α := by
  obtain ⟨hc, ht, A, hA, hf, h0, h1⟩ := h
  exact ⟨hc, ht, fun t => A (1 - t),
    fun x₀ => contDiffOn_comp_time (hA x₀) (contDiff_const.sub contDiff_id), fun t => hf _,
    by simpa using h1, by simpa using h0⟩

/-- Isotopy of contact structures is transitive: two families are run one after the other, each
resting near its ends. -/
theorem isContactIsotopic_trans (h : IsContactIsotopic o α β) (h' : IsContactIsotopic o β γ) :
    IsContactIsotopic o α γ := by
  obtain ⟨hc, ht, A, hA, hfA, hA0, hA1⟩ := h
  obtain ⟨-, -, B, hB, hfB, hB0, hB1⟩ := h'
  let a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hlo : ∀ t, t ≤ 2 / 3 → b t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hhi : ∀ t, 1 / 3 ≤ t → a t = 1 := fun t h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  let C := fun t : ℝ => if t ≤ 1 / 2 then A (a t) else B (b t)
  have hCA : ∀ t, t < 2 / 3 → C t = A (a t) := by
    intro t ht'
    by_cases h : t ≤ 1 / 2
    · exact if_pos h
    · simp [C, hlo t ht'.le, hhi t (by linarith), hA1, hB0]
  have hCB : ∀ t, 1 / 3 < t → C t = B (b t) := by
    intro t ht'
    by_cases h : t ≤ 1 / 2
    · simp [C, hhi t ht'.le, hlo t (by linarith), hA1, hB0]
    · exact if_neg h
  refine ⟨hc, ht, C, fun x₀ => ?_, fun t => ?_, ?_, ?_⟩
  · intro p hp
    rcases lt_or_ge p.1 (2 / 3) with h | h
    · refine (contDiffOn_comp_time (hA x₀) ha p hp).congr_of_eventuallyEq ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        exact (continuous_fst.continuousAt.eventually_lt continuousAt_const h).mono
          fun q hq => by simp only [hCA q.1 hq]
      · simp only [hCA p.1 h]
    · have h' : 1 / 3 < p.1 := by linarith
      refine (contDiffOn_comp_time (hB x₀) hb p hp).congr_of_eventuallyEq ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        exact (continuousAt_const.eventually_lt continuous_fst.continuousAt h').mono
          fun q hq => by simp only [hCB q.1 hq]
      · simp only [hCB p.1 h']
  · by_cases h : t ≤ 1 / 2
    · rw [show C t = A (a t) from if_pos h]
      exact hfA (a t)
    · rw [show C t = B (b t) from if_neg h]
      exact hfB (b t)
  · rw [hCA 0 (by norm_num)]
    simp [a, hA0, Real.smoothTransition.zero_of_nonpos]
  · rw [hCB 1 (by norm_num)]
    simp [b, hB1, show (3 : ℝ) - 2 = 1 by norm_num, Real.smoothTransition.one_of_one_le]

/-- Isotopic contact structures have the same supporting open books. -/
theorem isSupportingOpenBook_iff (h : IsContactIsotopic o α β) {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) :
    IsSupportingOpenBook o α L π ↔ IsSupportingOpenBook o β L π :=
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_left fun _ =>
    ⟨isContactIsotopic_trans (isContactIsotopic_symm h), isContactIsotopic_trans h⟩

/-- Isotopic contact structures have the same contact diagrams and distinguished generators. -/
theorem isContactDiagram_iff [T2Space M] (h : IsContactIsotopic o α β)
    (D : AnalyticDiagram (-o)) (x : D.Generator) :
    IsContactDiagram o α D x ↔ IsContactDiagram o β D x :=
  exists_congr fun _ => exists_congr fun L => exists_congr fun π =>
    and_congr_left fun _ => isSupportingOpenBook_iff h L π

end Forms

section Classes

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
  {α β : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The contact class depends on the isotopy class of the structure alone. -/
theorem isContactClass_iff (h : IsContactIsotopic o α β)
    (c : totalModule (reversedBased o w) Flavour.hat) :
    IsContactClass o w α c ↔ IsContactClass o w β c := by
  simp only [IsContactClass, IsContactClass.model, isContactDiagram_iff h]

variable
  {or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations}
  {Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
  {c c' : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}

/-- The contact class up to sign depends on the isotopy class of the structure alone. -/
theorem isIntegralContactClass_iff (h : IsContactIsotopic o α β) :
    IsIntegralContactClass o w α or Ψ c ↔ IsIntegralContactClass o w β or Ψ c := by
  simp only [IsIntegralContactClass, IsIntegralContactClass.model, IsContactClass.model,
    isContactDiagram_iff h]

/-- In one signed system the classes of isotopic structures agree up to sign at every vertex. -/
theorem eq_or_eq_neg_of_isIntegralContactClass (h : IsContactIsotopic o α β)
    (hc : IsIntegralContactClass o w α or Ψ c) (hc' : IsIntegralContactClass o w β or Ψ c')
    (s : (reversedBased o w).SpinClass) (m : FloerVertex (reversedBased o w) Flavour.hat s) :
    c s m = c' s m ∨ c s m = -c' s m := by
  obtain ⟨-, hΨ, hcl, hsupp⟩ := hc
  obtain ⟨-, hΨ', hcl', hsupp'⟩ := (isIntegralContactClass_iff h).2 hc'
  by_cases hv : ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s
  · obtain ⟨n, x, hx, hG⟩ := hv
    have hn : c s n = c' s n ∨ c s n = -c' s n := by
      rcases (hcl s n x hx).1 hG with ⟨_, e⟩ | ⟨_, e⟩ <;>
        rcases (hcl' s n x hx).1 hG with ⟨_, e'⟩ | ⟨_, e'⟩
      · exact Or.inl (e.symm.trans e')
      · exact Or.inr (e.symm.trans e')
      · exact Or.inr (neg_eq_iff_eq_neg.1 (e.symm.trans e'))
      · exact Or.inl (neg_injective (e.symm.trans e'))
    have hi : Ψ s n m (c s n) = Ψ s n m (c' s n) ∨ Ψ s n m (c s n) = -Ψ s n m (c' s n) :=
      hn.imp (congrArg _) fun e => (congrArg (Ψ s n m) e).trans (map_neg _ _)
    have ha : c s m = Ψ s n m (c s n) ∨ c s m = -Ψ s n m (c s n) :=
      (hΨ s n m).imp Eq.symm fun e => (neg_eq_iff_eq_neg.2 e).symm
    have hb : c' s m = Ψ s n m (c' s n) ∨ c' s m = -Ψ s n m (c' s n) :=
      (hΨ' s n m).imp Eq.symm fun e => (neg_eq_iff_eq_neg.2 e).symm
    rcases ha with a | a <;> rcases hb with b | b <;> rcases hi with e | e <;>
      simp [a, b, e]
  · have hz : c s m = 0 := by
      by_contra hne
      exact hv (hsupp s m hne)
    have hz' : c' s m = 0 := by
      by_contra hne
      exact hv (hsupp' s m hne)
    exact Or.inl (hz.trans hz'.symm)

end Classes

end FloerTheory.ContactIsotopy

end
