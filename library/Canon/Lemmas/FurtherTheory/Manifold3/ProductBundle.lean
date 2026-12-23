/-
The product of a surface and an interval as an interval bundle.
-/
import Canon.Lemmas.Manifold3.CharacteristicPairExamples

/-!
# Products as interval bundles

In the product of a surface and an interval, the part over a compact set is swept by segments that
start at its two ends and meet half way.

## Main result

* `FurtherTheory.exists_intervalBundle_over`.
-/

open Set Topology Manifold3

namespace FurtherTheory

theorem mem_Icc_mid (e t : unitInterval) : (1 + (2 * (e : ℝ) - 1) * t) / 2 ∈ Icc (0 : ℝ) 1 := by
  have := e.2.1; have := e.2.2; have := t.2.1; have := t.2.2
  constructor <;> nlinarith

/-- The product over a compact set is swept by segments from its ends, which meet in pairs. -/
theorem exists_intervalBundle_over {F : Type*} [TopologicalSpace F] [T2Space F] {A : Set F}
    (hA : IsCompact A) {E : Set (F × unitInterval)}
    (hE : E = {p | p.1 ∈ A} ∩ {p | p.2 = 0 ∨ p.2 = 1}) :
    ∃ (τ : ↥E → ↥E) (h : ↥E × unitInterval → F × unitInterval),
      Continuous τ ∧ (∀ x, τ x ≠ x) ∧ Continuous h ∧ IsClosedMap h ∧ (∀ x, h (x, 1) = x) ∧
      (∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) ∧
      range h = {p | p.1 ∈ A} := by
  subst hE
  set E : Set (F × unitInterval) := {p | p.1 ∈ A} ∩ {p | p.2 = 0 ∨ p.2 = 1} with hE
  have hco : IsCompact E := by
    refine IsCompact.inter_right ?_ (CharacteristicPairExamples.isClosed_ends F)
    convert hA.prod (isCompact_univ : IsCompact (univ : Set unitInterval)) using 1
    ext
    simp
  have : CompactSpace ↥E := isCompact_iff_compactSpace.1 hco
  have hend : ∀ x : ↥E, ((x.1.2 : unitInterval) : ℝ) = 0 ∨ ((x.1.2 : unitInterval) : ℝ) = 1 :=
    fun x => x.2.2.imp (by simp +contextual) (by simp +contextual)
  let τ : ↥E → ↥E := fun x => ⟨(x.1.1, unitInterval.symm x.1.2), x.2.1,
    x.2.2.symm.imp (fun h => by simp [h]) (fun h => by simp [h])⟩
  let h : ↥E × unitInterval → F × unitInterval := fun p => (p.1.1.1, ⟨_, mem_Icc_mid p.1.1.2 p.2⟩)
  have hτ : Continuous τ :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_subtype_val))) _
  have hh : Continuous h :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
  refine ⟨τ, h, hτ, fun x hx => ?_, hh, hh.isClosedMap, fun x => ?_, fun x y s t => ?_, ?_⟩
  · have := congrArg (fun z : ↥E => ((z.1.2 : unitInterval) : ℝ)) hx
    simp [τ] at this
    rcases hend x with e | e <;> rw [e] at this <;> norm_num at this
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (1 + (2 * (x.1.2 : ℝ) - 1) * ((1 : unitInterval) : ℝ)) / 2 = x.1.2
    simp
  · constructor
    · intro e
      have e₁ : x.1.1 = y.1.1 := show (h (x, s)).1 = (h (y, t)).1 from congrArg Prod.fst e
      have e₂ : (1 + (2 * (x.1.2 : ℝ) - 1) * s) / 2 = (1 + (2 * (y.1.2 : ℝ) - 1) * t) / 2 :=
        congrArg (fun z : F × unitInterval => (z.2 : ℝ)) e
      have := s.2.1; have := t.2.1
      rcases hend x with a | a <;> rcases hend y with b | b <;> rw [a, b] at e₂
      all_goals have hst : s = t := Subtype.ext (by linarith)
      · exact ⟨hst, Or.inl (Subtype.ext (Prod.ext e₁ (Subtype.ext (a.trans b.symm))))⟩
      · exact ⟨hst, Or.inr ⟨Subtype.ext (by show (s : ℝ) = 0; linarith),
          Subtype.ext (Prod.ext e₁.symm (Subtype.ext (by simp [τ, a, b])))⟩⟩
      · exact ⟨hst, Or.inr ⟨Subtype.ext (by show (s : ℝ) = 0; linarith),
          Subtype.ext (Prod.ext e₁.symm (Subtype.ext (by simp [τ, a, b])))⟩⟩
      · exact ⟨hst, Or.inl (Subtype.ext (Prod.ext e₁ (Subtype.ext (a.trans b.symm))))⟩
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · exact Prod.ext rfl (Subtype.ext (by simp [h]))
  · refine Subset.antisymm (range_subset_iff.2 fun p => p.1.2.1) fun p hp => ?_
    have := p.2.2.1; have := p.2.2.2
    rcases le_total (p.2 : ℝ) (1 / 2) with e | e
    · exact ⟨(⟨(p.1, 0), hp, Or.inl rfl⟩, ⟨1 - 2 * p.2, by constructor <;> linarith⟩),
        Prod.ext rfl (Subtype.ext (by simp [h]))⟩
    · exact ⟨(⟨(p.1, 1), hp, Or.inr rfl⟩, ⟨2 * p.2 - 1, by constructor <;> linarith⟩),
        Prod.ext rfl (Subtype.ext (by simp [h]; ring))⟩

end FurtherTheory
