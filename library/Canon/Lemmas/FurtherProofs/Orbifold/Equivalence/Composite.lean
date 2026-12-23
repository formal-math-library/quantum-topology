/-
Composites of equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic

/-!
# Composites of equivalences

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.trans`
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X'']
  {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {i : OpenPartialHomeomorph X'' X'} {V : X'' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {L : Set X''}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X'}

/-- **Composites of equivalences** are equivalences. -/
theorem IsEquivalence.trans [T2Space X'] [T2Space X''] (h : F''.IsEquivalence F' i V L)
    (h' : F'.IsEquivalence F j U K) :
    F''.IsEquivalence F (i.trans j) (fun x => (V x).trans (U (i x))) (L ∪ i ⁻¹' K) where
  source_eq := by
    rw [OpenPartialHomeomorph.trans_source, h.source_eq, h'.source_eq, preimage_univ, univ_inter]
  target_eq := by
    rw [OpenPartialHomeomorph.trans_target, h.target_eq, h'.target_eq, preimage_univ, univ_inter]
  isPositive := h.isPositive.trans h'.isPositive
  isCovered := h.isCovered.trans h'.isCovered
  map_mul x p q := (congrArg (U (i x)) (h.map_mul x p q)).trans (h'.map_mul _ _ _)
  isCompact := h.isCompact.union (h.homeomorph.isCompact_preimage.2 h'.isCompact)
  isIdentification := (h.isIdentification.trans h'.isIdentification).of_eqOnSource <| by
    have h1 : IsClosed (L ∪ i ⁻¹' K) :=
      (h.isCompact.union (h.homeomorph.isCompact_preimage.2 h'.isCompact)).isClosed
    refine ⟨ext fun x => ?_, fun _ _ => rfl⟩
    simp only [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.trans_source,
      h.isCompact.isClosed.isOpen_compl.interior_eq, h'.isCompact.isClosed.isOpen_compl.interior_eq,
      h1.isOpen_compl.interior_eq]
    refine ⟨fun ⟨⟨h2, h3⟩, h4⟩ => ⟨⟨h2, fun h5 => h4 (.inl h5)⟩, h3, fun h5 => h4 (.inr h5)⟩,
      fun ⟨⟨h2, h4⟩, h3, h5⟩ => ⟨⟨h2, h3⟩, fun h6 => h6.elim h4 h5⟩⟩
  lift_eq {x} hx := by
    rw [h.lift_eq fun h1 => hx (.inl h1), h'.lift_eq fun h1 => hx (.inr h1)]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle
