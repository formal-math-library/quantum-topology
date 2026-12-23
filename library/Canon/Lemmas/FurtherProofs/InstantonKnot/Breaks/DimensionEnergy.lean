/-
The energies of solutions on cobordisms from a slice to itself.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TailEnergy

/-!
# Energies and dimensions

On a cobordism from a closed three-manifold with a perturbation to itself the dimension of a solution
gives its energy, up to the difference of a function at the two limits.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Cobordism.exists_limitEnergy_eq`: the theorem.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The numbers of a manifold are determined. -/
private theorem QuaternionBundle.Ends.HasIndices.eq {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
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

variable {N : SliceDatum J} [ConnectedSpace N.Slice]

/-- **Energy and dimension.**  On a cobordism from `N` to `N` the energy of a solution from `x` to
`y` is given by its dimension and by `e x - e y`. -/
theorem QuaternionBundle.Cobordism.exists_limitEnergy_eq (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N)
    (hN : N.term.IsRegular) {Q : Perturbation F}
    (hQ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R) :
    ∃ (c : ℝ) (e : N.CriticalClass → ℝ), ∀ {Λ : Type u} {Φ : Type v} [NormedAddCommGroup Λ]
      [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
      [FiniteDimensional ℝ Φ] {P : Family F Λ} {f : Λ → (M → FormSpace) → Φ}
      {z : Λ × (M → FormSpace)} {x y : N.CriticalClass} {d : ℤ}, P.fixedTerm = Q →
        (∀ p, ((P.metric z.1).toFun p).PosDef) → F.theory.IsCondition f → F.theory.IsField z.2 →
          (P.problem f).equation z = 0 → z.2 ∈ W.between (fun _ => x) (fun _ => y) →
            (P.problem f).HasDimension z d →
              Tendsto (W.energy z.2) atTop (𝓝 (Real.pi ^ 2 / 4 * (d + finrank ℝ Φ - finrank ℝ Λ) +
                c + (e x - e y))) := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hS (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨c₀, c, h₀, hc, hadd, hc₀⟩ := W.exists_hasIndices hE hE' hN' hQ
    (Q := fun k => (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).perturbation)
    fun k => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  have hcc : ∀ s t, c (.inl 0) s t = c (.inr 0) s t := fun s t =>
    congrFun ((hc (.inl 0)).eq (hc (.inr 0))) (SliceDatum.limits (N := N) s t)
  rcases isEmpty_or_nonempty N.CriticalClass with h0 | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun _ => 0, fun {_ _ _ _ _ _ _ _ _ _ _ x} => h0.elim x⟩
  refine ⟨-(Real.pi ^ 2 / 4 * c₀ (SliceDatum.limits x₀ x₀)),
    fun x => Real.pi ^ 2 / 4 * c (.inr 0) x₀ x + N.value x,
    fun {Λ Φ _ _ _ _ _ _ P f z x y d} hPQ hp hf hA he hx hd => ?_⟩
  subst hPQ
  replace hx : z.2 ∈ Ends.withLimits W (SliceDatum.limits x y) := by
    convert hx using 1
    refine congrArg (Ends.withLimits W) (funext fun k => ?_)
    rcases k with k | k <;> rfl
  have h1 : (d : ℝ) = 8 * F.charge z.2 + c₀ (SliceDatum.limits x y) + finrank ℝ Λ - finrank ℝ Φ := by
    obtain ⟨d', ⟨L', hL', -, rfl⟩, h1⟩ := h₀.exists_hasDimension hN' hQ hf hp hA he hx
    obtain ⟨L, hL, -, rfl⟩ := hd
    rwa [hL.eq hL']
  have h2 : c₀ (SliceDatum.limits x y) =
      c₀ (SliceDatum.limits x₀ x₀) + (c (.inl 0) x x₀ + c (.inr 0) x₀ y) := by
    rw [hc₀ (SliceDatum.limits x₀ x₀), finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one, if_neg (by simp), if_pos (by simp)]
    rfl
  have h3 : W.limitEnergy (SliceDatum.limits x y) (F.charge z.2) =
      2 * Real.pi ^ 2 * F.charge z.2 - (-1 * N.value x + 1 * N.value y) := by
    rw [Ends.limitEnergy, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have hs := Family.IsAdapted.exists_isSolutionAfter (P := P) hQ hA.1 he
  convert W.tendsto_energy hA.1 hx hs (Ends.integrable_chargeDensity hN' hA.1 hx hs) using 2
  have h4 : c (.inr 0) x x₀ + c (.inr 0) x₀ x = c (.inr 0) x x := hadd (.inr 0) x x₀ x
  have h5 : c (.inr 0) x x + c (.inr 0) x x = c (.inr 0) x x := hadd (.inr 0) x x x
  have h6 : c (.inl 0) x x₀ = c (.inr 0) x x₀ := hcc x x₀
  rw [h3, h1]
  linear_combination Real.pi ^ 2 / 4 * (h2 + h4 + h5 + h6)

end FurtherProofs.InstantonKnot
