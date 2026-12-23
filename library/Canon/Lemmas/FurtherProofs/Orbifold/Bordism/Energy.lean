/-
Energy and dimension on a bordism over orbifolds from a slice to itself.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitEnergies
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SignSystem

/-!
# Energy and dimension on a bordism over orbifolds

On a bordism from a three-orbifold to itself the energy of a solution from the generator `x` to the
generator `y` is given by its dimension and by a function `e x - e y` of the generators.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_limitEnergy_eq`: **the energy of solutions**.
-/

open Module

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The numbers of an orbifold with ends are determined. -/
private theorem hasIndices_unique {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {c c' : (∀ k, (N k).CriticalClass) → ℝ}
    (h : W.HasIndices P c) (h' : W.HasIndices P c') : c = c' := by
  funext x
  obtain ⟨A, hA, hAx⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (Quotient.out (x k)).2.1
  have h1 (k : κ) : (W.toEnd k).IsConstantAfter A (x k) 1 :=
    ⟨Quotient.out (x k), Quotient.out_eq (x k), hAx k⟩
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have h2 := h hA (W.exists_norm_le hA h1) hC h1
  rw [h' hA (W.exists_norm_le hA h1) hC h1] at h2
  linarith

/-- **Energy and dimension.**  On a bordism from `N` to `N` the energy of a solution from `x` to `y`
is given by its dimension and by `e x - e y`. -/
theorem exists_limitEnergy_eq {N : FloerSlice}
    (W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit))
    {Q : Perturbation F} (hQ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R) :
    ∃ (c : ℝ) (e : N.Generator → ℝ), ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
      [FiniteDimensional ℝ Λ] {P : Family F Λ} {z} {x y : N.Generator} {d : ℤ}, P.IsOver W Q →
        z ∈ (P.problem fun _ _ => ()).solutions
            {z | z.2 ∈ W.withLimits (limits (fun _ => x) fun _ => y)} →
          (P.problem fun _ _ => ()).HasDimension z d →
            W.limitEnergy (limits (fun _ => x) fun _ => y) (F.charge z.2) =
              Real.pi ^ 2 / 4 * (d - finrank ℝ Λ) + c + (e x - e y) := by
  have hN (k) : (slice (fun _ : Unit => N) (fun _ : Unit => N) k).term.IsRegular := by
    rcases k with k | k <;> exact N.isRegular
  have hS (k) : ConnectedSpace (slice (fun _ : Unit => N) (fun _ : Unit => N) k).Slice := by
    rcases k with k | k <;> exact N.connectedSpace
  obtain ⟨c₀, c, h₀, hc, hadd, hc₀⟩ := W.exists_hasIndices hN hQ
    (Q := fun k => (slice (fun _ : Unit => N) (fun _ : Unit => N) k).perturbation)
    fun k => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  have hcc (s t) : c (.inl ()) s t = c (.inr ()) s t := congrFun
    (hasIndices_unique (hc (.inl ())) (hc (.inr ()))) (SliceDatum.limits (N := N.datum) s t)
  rcases isEmpty_or_nonempty N.Generator with h0 | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun _ => 0, fun {_ _ _ _ _ _ x} => h0.elim x⟩
  refine ⟨-(Real.pi ^ 2 / 4 * c₀ (limits (fun _ => x₀) fun _ => x₀)),
    fun x => Real.pi ^ 2 / 4 * c (.inr ()) x₀ x + N.datum.value x,
    fun {Λ _ _ _ P z x y d} hP hz hd => ?_⟩
  have h1 : (d : ℝ) = 4 * F.charge z.2 + c₀ (limits (fun _ => x) fun _ => y) + finrank ℝ Λ := by
    obtain ⟨d', ⟨L', hL', -, rfl⟩, h1⟩ := (hP.fixedTerm_eq.symm ▸ h₀).exists_hasDimension hN
      hP.isAdapted (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP.isStraight z.1)
        hz.1.isField hz.1.equation_eq_zero hz.2
    obtain ⟨L, hL, -, rfl⟩ := hd
    rw [hL.eq hL', h1, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero]
  have h2 : c₀ (limits (fun _ => x) fun _ => y) =
      c₀ (limits (fun _ => x₀) fun _ => x₀) + (c (.inl ()) x x₀ + c (.inr ()) x₀ y) := by
    rw [hc₀ (limits (fun _ => x₀) fun _ => x₀), finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_unique, if_neg (by simp [endSign]),
      if_pos (by simp [endSign])]
    rfl
  have h3 : W.limitEnergy (limits (fun _ => x) fun _ => y) (F.charge z.2) =
      Real.pi ^ 2 * F.charge z.2 - (-1 * N.datum.value x + 1 * N.datum.value y) := by
    rw [QuaternionBundle.Ends.limitEnergy, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_unique]
    rfl
  have h4 : c (.inr ()) x x₀ + c (.inr ()) x₀ x = c (.inr ()) x x := hadd (.inr ()) x x₀ x
  have h5 : c (.inr ()) x x + c (.inr ()) x x = c (.inr ()) x x := hadd (.inr ()) x x x
  have h6 : c (.inl ()) x x₀ = c (.inr ()) x x₀ := hcc x x₀
  rw [h3, h1]
  linear_combination -(Real.pi ^ 2 / 4) * (h2 + h4 + h5 + h6)

end FurtherProofs.Orbifold.Bordism
