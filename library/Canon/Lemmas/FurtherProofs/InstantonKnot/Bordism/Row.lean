/-
Three bordisms which follow each other, with necks between them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FourthNeck

/-!
# Three bordisms in a row

Three parts of a four-manifold follow each other.  Metrics and connections on them which are
products on the ends give such metrics and connections on the union of the first two, on that of the
last two and on that of all three, with four necks which fit together.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_isRow`
-/

open scoped ContDiff
open FurtherProofs.InstantonKnot.Join FurtherProofs.InstantonKnot.LongNeck

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ η η' : Type} {N : ι → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {N' : κ → FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : Bordism N K} {B : Bordism K K'} {C : Bordism K' N'} {Z : Bordism N K'} {Z' : Bordism K N'}
  {X : Bordism N N'} {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}
  {c₁ : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}
  {c₂ : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) M} {U₁ U₂ U₃ U₁₂ U₂₃ U : Set M}
  {j₁ : OpenPartialHomeomorph A.Space M} {j₂ : OpenPartialHomeomorph B.Space M}
  {j₃ : OpenPartialHomeomorph C.Space M} {j₁₂ : OpenPartialHomeomorph Z.Space M}
  {j₂₃ : OpenPartialHomeomorph Z'.Space M} {j : OpenPartialHomeomorph X.Space M}

/-- **Three bordisms in a row.**  The bordisms `A`, `B`, `C` are parts of a four-manifold which
follow each other, `Z` is the union of `A` and `B`, `Z'` is that of `B` and `C`, and `X` is that of
all three.  For all metrics and connections on the parts there are such on the unions, with necks of
the lengths `2 a` and `2 b` between the parts. -/
theorem exists_isRow [Nonempty A.Space] [Nonempty B.Space] [Nonempty C.Space]
    (hA : A.IsEmbedded F U₁ e (fun k => lateEnd (c₁ k)) j₁)
    (hB : B.IsEmbedded F U₂ (fun k => earlyEnd (c₁ k)) (fun k => lateEnd (c₂ k)) j₂)
    (hC : C.IsEmbedded F U₃ (fun k => earlyEnd (c₂ k)) e' j₃)
    (hZ : Z.IsEmbedded F U₁₂ e (fun k => lateEnd (c₂ k)) j₁₂)
    (hZ' : Z'.IsEmbedded F U₂₃ (fun k => earlyEnd (c₁ k)) e' j₂₃) (hX : X.IsEmbedded F U e e' j)
    (hAB : AreAdjacent F c₁ U₁ U₂ U₁₂) (hBC : AreAdjacent F c₂ U₂ U₃ U₂₃)
    (hZC : AreAdjacent F c₂ U₁₂ U₃ U) (m₁ : A.Model) (m₂ : B.Model) (m₃ : C.Model)
    {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ} {s₃ : C.Space → ℝ}
    (h₁ : IsEndTime (fun k => (m₁.ends.outgoing.toEnd (.inl k)).toEnd) s₁)
    (h₂ : IsEndTime (fun k => (m₂.ends.outgoing.swap.toEnd (.inl k)).toEnd) s₂)
    (h₂' : IsEndTime (fun k => (m₂.ends.outgoing.toEnd (.inl k)).toEnd) t₂)
    (h₃ : IsEndTime (fun k => (m₃.ends.outgoing.swap.toEnd (.inl k)).toEnd) s₃) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ (m₁₂ : Z.Model) (m₂₃ : Z'.Model) (m : X.Model) (u : Z.Space → ℝ) (v : Z'.Space → ℝ)
      (nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b)
      (nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a)
      (nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a)
      (nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b),
      nA.JoinsEnds m.bundle m₁₂.ends.outgoing m₃.ends.outgoing.swap ∧
      nA.HasOuterEnds m₁₂.ends.outgoing m₃.ends.outgoing.swap m.ends.outgoing.swap ∧
      nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap ∧
      nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap ∧
      nC.JoinsEnds m.bundle m₁.ends.outgoing m₂₃.ends.outgoing.swap ∧
      nC.HasOuterEnds m₁.ends.outgoing m₂₃.ends.outgoing.swap m.ends.outgoing.swap ∧
      nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap ∧
      nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap ∧
      IsRow nA nB nC nD ∧
      (∀ x ∉ ⋃ k, (m₁₂.ends.endAt (.inr k)).map.target, j (nA.left x) = j₁₂ x) ∧
      (∀ x ∉ ⋃ k, (m₃.ends.endAt (.inl k)).map.target, j (nA.right x) = j₃ x) ∧
      (∀ x ∉ ⋃ k, (m₁.ends.endAt (.inr k)).map.target, j₁₂ (nB.left x) = j₁ x) ∧
        ∀ x ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target, j₁₂ (nB.right x) = j₂ x := by
  obtain ⟨m₁₂, nB, hB₁, hB₂, hB₃, hB₄⟩ := hZ.exists_joinsEnds hA hB hAB m₁ m₂ h₁ h₂ ha
  obtain ⟨m₂₃, nD, hD₁, hD₂, -, -⟩ := hZ'.exists_joinsEnds hB hC hBC m₂ m₃ h₂' h₃ hb
  have : Nonempty Z.Space := ⟨nB.left (Classical.arbitrary A.Space)⟩
  obtain ⟨u, hu⟩ := m₁₂.ends.outgoing.isEndSystem.exists_isEndTime .inl
  obtain ⟨v, hv⟩ := m₂₃.ends.outgoing.swap.isEndSystem.exists_isEndTime .inl
  obtain ⟨m, nA, hA₁, hA₂, hA₃, hA₄⟩ := hX.exists_joinsEnds hZ hC hZC m₁₂ m₃ hu h₃ hb
  obtain ⟨nC, hC₁, hC₂, hrow⟩ := LongNeck.exists_isRow hA₁ hA₂ hB₁ hB₂ hD₁ hD₂ hv
  exact ⟨m₁₂, m₂₃, m, u, v, nA, nB, nC, nD, hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hD₁, hD₂, hrow, hA₃, hA₄,
    hB₃, hB₄⟩

end FurtherProofs.InstantonKnot.Bordism
