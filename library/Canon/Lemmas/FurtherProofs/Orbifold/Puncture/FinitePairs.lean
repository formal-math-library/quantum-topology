/-
Finitely many pairs of solutions on the halves of a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FiniteSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterPairs

/-!
# Finitely many pairs of solutions

There are finitely many pairs of solutions on the halves of a neck if there are finitely many
solutions on each of them.  This is so on the parts of an orbifold with conical points, without the
points, for each numbering of the ends.

## Main results

* `FurtherProofs.Orbifold.LongNeck.finite_orbitPairs`: pairs of solutions.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.finite_quotient_of_isReindexed`: solutions without
  the conical points.
-/

open scoped Manifold Quaternion
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle QuaternionBundle.Ends

section Reindexed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}

/-- Terms which are given slice by slice, for another numbering of the ends. -/
theorem QuaternionBundle.Ends.IsReindexed.isSlicewise (h : W'.IsReindexed W e)
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, HEq (G' k) (G (e k)))
    {Q : (M → FormSpace) → M → FormSpace} (hQ : W.IsSlicewise G Q) : W'.IsSlicewise G' Q := by
  refine h.elim (motive := fun {N' ε'} W' =>
    ∀ G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ k, HEq (G' k) (G (e k))) →
      W'.IsSlicewise G' Q) (fun G' hG => ?_) G' hG
  obtain rfl : G' = fun k => G (e k) := funext fun k => eq_of_heq (hG k)
  exact ⟨hQ.eq_zero, fun k => hQ.exists_eq (e k)⟩

/-- Finitely many solutions of dimension zero, for another numbering of the ends. -/
theorem QuaternionBundle.Ends.IsReindexed.finite_quotient [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] (h : W'.IsReindexed W e)
    {P : Family F Unit} (hf : ∀ x, Finite (Quotient ((P.problem fun _ _ => ()).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 0)))) (x) :
    Finite (Quotient ((P.problem fun _ _ => ()).setoid
      (W'.ofDimension (P.problem fun _ _ => ()) x 0))) := by
  have h1 : W'.ofDimension (P.problem fun _ _ => ()) x 0 =
      W.ofDimension (P.problem fun _ _ => ()) (h.limits x) 0 := by
    simp only [ofDimension, h.withLimits_eq (h.heq_limits x)]
  exact h1 ▸ hf _

end Reindexed

section Conical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ₁ ι : Type} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}
  {N₁ : κ₁ → ModTwoSlice} {ε₁ : κ₁ → ℝ}
  {G₁ : ∀ k, Subgroup ((N₁ k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {U : F.Ends (fun k => (N₁ k).datum) ε₁} {σ : κ ≃ κ₁} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {j : OpenPartialHomeomorph O M} {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
  {V : F'.Ends (Sum.elim N fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}

/-- **Finitely many solutions** without the conical points, for another numbering of the ends. -/
theorem ModTwoSlice.IsConical.finite_quotient_of_isReindexed [Finite κ] [Finite ι]
    (h : ModTwoSlice.IsConical F U G₁ N₀ q c r O C ν) (hU : W.IsReindexed U σ) (hν : 0 < ν)
    {p : Puncture V W j q K} (hj : ∀ y, j y = y) (hCK : Disjoint C K) {P : Family F Unit}
    (hP : P.IsCylindrical W) (hPr : P.IsRegularBelow W C univ 0) {P' : Family F' Unit}
    (hP' : p.IsPulled P' P) (hPc : P'.IsCylindrical V) (hPC : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S)
    (x) : Finite (Quotient ((P'.problem fun _ _ => ()).setoid
      (V.ofDimension (P'.problem fun _ _ => ()) x 0))) := by
  obtain ⟨h1, h2, h3, -⟩ := hU
  obtain rfl : N = fun k => (N₁ (σ k)).datum := funext h1
  obtain rfl : ε = fun k => ε₁ (σ k) := funext h2
  exact (h.of_isReindexed h3).finite_quotient_outer hν hj hCK hP hPr hP' hPc hPC x

end Conical

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {L R : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L]
  [BorelSpace L] [TopologicalSpace R] [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} [Finite κ] [Finite κ']
  {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {T : MetricFrame I L 4} {S : MetricFrame I R 4} {F : QuaternionBundle T} {F' : QuaternionBundle S}

omit [Finite κ'] in
/-- Finitely many solutions modulo automorphisms. -/
private theorem finite_setOf_mk {W : F.Ends N ε} {Q : Family F Unit}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hN : ∀ k, (N k).IsMorse)
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (h : ∀ x, Finite (Quotient ((Q.problem fun _ _ => ()).setoid
      (W.ofDimension (Q.problem fun _ _ => ()) x 0)))) :
    {z | ∃ x A, (Q.problem fun _ _ => ()).IsSolution ((), A) ∧ A ∈ W.withLimits x ∧
      (Q.problem fun _ _ => ()).IsRegular ((), A) ∧
        Quot.mk (F.AreSymmetric (W.symmetries G)) A = z}.Finite := by
  have := fun k => (hN k).finite
  let f (i : Σ x, Quotient ((Q.problem fun _ _ => ()).setoid
      (W.ofDimension (Q.problem fun _ _ => ()) x 0))) : Quot (F.AreSymmetric (W.symmetries G)) :=
    Quotient.lift (fun z => Quot.mk _ z.1.2) (fun z z' (hz : _ ∧ _) => Quot.sound
      (areSymmetric_of_isGaugeEquivalent (innerAutomorphisms_le_symmetries hG) z.2.1.isField
        z'.2.1.isField hz.2)) i.2
  refine (finite_range f).subset ?_
  rintro _ ⟨x, A, h1, h2, h3, rfl⟩
  exact ⟨⟨x, Quotient.mk _ ⟨((), A), h1, h2, h3.hasDimension⟩⟩, rfl⟩

/-- **Finitely many pairs of solutions** if there are finitely many solutions on both halves. -/
theorem finite_orbitPairs {W : F.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
    {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
    {Q : Family F Unit} {Q' : Family F' Unit} {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hGK : K.bundle.innerAutomorphisms ≤ GK) (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hG' : ∀ k, (N' k).bundle.innerAutomorphisms ≤ G' k)
    (h : ∀ x, Finite (Quotient ((Q.problem fun _ _ => ()).setoid
      (W.ofDimension (Q.problem fun _ _ => ()) x 0))))
    (h' : ∀ x, Finite (Quotient ((Q'.problem fun _ _ => ()).setoid
      (W'.ofDimension (Q'.problem fun _ _ => ()) x 0)))) (s t) :
    (orbitPairs W W' Q Q' GK G G' s t).Finite := by
  have h1 := finite_setOf_mk (G := Sum.rec (fun _ => GK) G) (Sum.rec (fun _ => hK) hN)
    (Sum.rec (fun _ => hGK) hG) h
  have h2 := finite_setOf_mk (G := Sum.rec (fun _ => GK) G') (Sum.rec (fun _ => hK) hN')
    (Sum.rec (fun _ => hGK) hG') h'
  refine (h1.prod h2).subset ?_
  rintro _ ⟨x, y, u, A, B, -, -, hp, rfl⟩
  exact ⟨⟨_, A, hp.mem_left.1, hp.mem_left.2.1, hp.isRegular_left, rfl⟩,
    _, B, hp.mem_right.1, hp.mem_right.2.1, hp.isRegular_right, rfl⟩

end LongNeck

end FurtherProofs.Orbifold
