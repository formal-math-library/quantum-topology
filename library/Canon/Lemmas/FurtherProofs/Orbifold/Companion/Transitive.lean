/-
Bundles over an orbifold which are related by a third one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular

/-!
# Three related bundles

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.trans`: a bundle which is the same as
  another one near a closed set is related to all bundles to which that one is related.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.symm`: the other direction.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.equation_carryFamily_carryFamily`: equations
  which are carried over in two steps.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsRelative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {C C' : Set M}

/-- **Related bundles of related bundles.** -/
theorem trans (h : F''.IsRelative F' C') (h' : F'.IsRelative F C) (hC : C ⊆ C') :
    F''.IsRelative F C where
  isIdentification_frame := by
    simpa using h.isIdentification_frame.trans h'.isIdentification_frame
  exists_isIdentification := by
    obtain ⟨K, hK, hKc, hKC, e⟩ := h.exists_isIdentification
    obtain ⟨K', hK', hKc', hKC', e'⟩ := h'.exists_isIdentification
    refine ⟨K ∪ K', hK.union hK', hKc.union hKc', disjoint_union_left.2
      ⟨hKC.mono_right hC, hKC'⟩, (e.trans e').of_eqOnSource ⟨?_, fun _ _ => rfl⟩⟩
    ext x
    simp
  exists_isBundleMap x := by
    obtain ⟨O, hO, U, b, hx, hU⟩ := h.exists_isBundleMap x
    obtain ⟨O', hO', U', b', hx', hU'⟩ := h'.exists_isBundleMap x
    exact ⟨O ∩ O', hO.inter hO', _, _, ⟨hx, hx'⟩, by
      simpa [OpenPartialHomeomorph.ofSet_trans_ofSet] using hU.trans hU'⟩

variable [I.Boundaryless]

/-- **Related bundles** are related in both directions. -/
theorem symm (h : F'.IsRelative F C) : F.IsRelative F' C where
  isIdentification_frame := h.isIdentification_frame.symm
  exists_isIdentification := by
    obtain ⟨K, hK, hKc, hKC, e⟩ := h.exists_isIdentification
    exact ⟨K, hK, hKc, hKC, e.symm⟩
  exists_isBundleMap x := by
    obtain ⟨O, hO, U, b, hx, hU⟩ := h.exists_isBundleMap x
    exact ⟨O, hO, _, _, hx, by simpa using hU.symm hU.isPositive⟩

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **Equations which are carried over in two steps.** -/
theorem equation_carryFamily_carryFamily (h : F''.IsRelative F' C') (h' : F'.IsRelative F C)
    (hCC : C ⊆ C') (hC' : IsClosed C') (hC : IsClosed C) (hP : P.IsWithin C)
    (hP' : (h'.carryFamily hC hP).IsWithin C') (Z : Λ → (M → FormSpace) → Φ)
    {A : M → FormSpace} (hA : F''.IsConnection A) (l : Λ) :
    ((h.carryFamily hC' hP').problem Z).equation (l, A) =
      (((h.trans h' hCC).carryFamily hC hP).problem Z).equation (l, A) := by
  obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC' hA
  obtain ⟨B', hB', hBB⟩ := h'.exists_eqOn hC hB
  have h1 : (h.carryFamily hC' hP').term l A =
      ((h.trans h' hCC).carryFamily hC hP).term l A := by
    rw [h.term_carryFamily hC' hP' hB hA hBA, h'.term_carryFamily hC hP hB' hB hBB,
      (h.trans h' hCC).term_carryFamily hC hP hB' hA (hBB.trans (hBA.mono hCC))]
  exact congrArg (F''.theory.equation (((h.trans h' hCC).carryFamily hC hP).metric l) A + ·) h1

end FurtherProofs.Orbifold.QuaternionBundle.IsRelative
