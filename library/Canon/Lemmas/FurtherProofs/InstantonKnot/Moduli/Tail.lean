/-
Integrals of forms over the solutions whose energy is far from given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FewSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LoudWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallTangent

/-!
# Solutions with energy far away

A form on the connections over a four-manifold with ends sees a compact set and the slices at given
times.  Its integral over the solutions which have much energy far from there is small, since these
solutions have a unit tangent vector which is small where the form sees it.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.loudWindows W e A`: the windows with much
  energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.nearTimes W r R`: the compact part and the
  slices near the times `r`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsFormBound.enorm_le_exp`: the form at a solution with
  a unit tangent vector which is small where the form sees it.
* `FurtherProofs.InstantonKnot.Perturbation.IsFormBound.lintegral_le_placesTail`: the integral
  over such solutions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_lintegral_far_le`:
  the integral over the solutions with energy far away.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

section FormBound

variable [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] {P : Perturbation F} {K : Set (M → FormSpace)} {U : ℕ → Set M} {B : ℝ≥0}
  {k : ℕ} {Ω : SectionForm M FormSpace k}

/-- **Forms are exponentially small** at solutions with a unit tangent vector which is small where
the form sees it. -/
theorem Perturbation.IsFormBound.enorm_le_exp (hΩ : P.IsFormBound K U B Ω) {C₀ : ℝ≥0}
    (hC₀ : F.imaginaryForms.IsEmbedded C₀) {A : M → FormSpace} (hAK : A ∈ K)
    (hA : F.theory.IsField A) (hL : P.IsRegularPoint k A) {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0}
    {D₀ d : ℕ} (h : 2 * D₀ < d → ∃ V, (∀ n, n + 1 < d / 2 → Disjoint (U n) V) ∧
      P.HasTangentNear A V (ENNReal.ofReal (C * Real.exp (-δ * (d / 2 : ℕ))))) :
    ‖Ω A fun i x => toForm ((P.problem.frameAt ((), A) k i).2.1 x)‖ₑ ≤
      B * ENNReal.ofReal ((C + 1) * Real.exp (D₀ + 2) * Real.exp (-(min δ 1 / 2) * d)) := by
  have hδ0 : 0 < min δ 1 / 2 := half_pos (lt_min hδ one_pos)
  have hδ1 : min δ 1 / 2 ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hδ2 : 2 * (min δ 1 / 2) ≤ δ := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _)
  set δ' := min δ 1 / 2
  obtain ⟨h4, h5⟩ := hΩ.enorm_le hAK (hL.isFrameAt hA hC₀)
  have hC1 : (1 : ℝ) ≤ C + 1 := le_add_of_nonneg_left C.2
  rw [mul_assoc, ← Real.exp_add]
  rcases lt_or_ge d (2 * D₀ + 1) with hd0 | hd0
  · refine h4.trans (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 ?_))
    refine one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp ?_)
    have : (d : ℝ) ≤ 2 * D₀ := by exact_mod_cast Nat.lt_succ_iff.1 hd0
    nlinarith
  have h6 : (d : ℝ) ≤ 2 * (d / 2 : ℕ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * (d / 2) + 1)
  obtain ⟨V, hV, w, hw, hw1, hw2⟩ := h hd0
  refine (h5 w hw hw1).trans (mul_le_mul_right ((T.fadingNorm_le (m := (d / 2 : ℕ) - 1)
    (ε := ENNReal.ofReal (C * Real.exp (-δ * (d / 2 : ℕ)))) fun n hn => ?_).trans
      (max_le (ENNReal.ofReal_le_ofReal ?_) ?_)) _)
  · exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hV n (by
      exact_mod_cast lt_sub_iff_add_lt.1 hn)).subset_compl_right le_rfl)).trans hw2
  · refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
    have h8 : 2 * δ' * (d / 2 : ℕ) ≤ δ * (d / 2 : ℕ) :=
      mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg _)
    nlinarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)]
  · rw [hw1, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hC1)
    nlinarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)]

/-- **Integrals over solutions with energy far away.**  The energy of a solution `A` sits at the
places `p A`.  If one of them is far from the times `0` and `r`, then `A` has a unit tangent vector
which is small where the form sees it. -/
theorem Perturbation.IsFormBound.lintegral_le_placesTail (hΩ : P.IsFormBound K U B Ω) {C₀ : ℝ≥0}
    (hC₀ : F.imaginaryForms.IsEmbedded C₀) {S : Set (Unit × (M → FormSpace))}
    [P.problem.IsInvariant S]
    (hS : ∀ z : P.problem.SolutionSpace S, z.field ∈ K ∧ P.IsRegularPoint k z.field)
    {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace S))} {ρ V : ℝ≥0}
    (hρ : 0 < ρ) (hV : ∀ q, μ {q' | edist q' q < ρ} ≤ V) {κ : Type*} [Finite κ]
    {p : (M → FormSpace) → Finset (κ × ℕ)} {m n D₀ : ℕ} (hm : ∀ A ∈ K, (p A).card ≤ m)
    (hn : ∀ C : Finset (M → FormSpace), ↑C ⊆ K → (∀ A ∈ C, ∀ B ∈ C, p A = p B) →
      (C : Set (M → FormSpace)).Pairwise (fun A B => ¬F.IsQuiet {B} A univ (ρ / 2)) → C.card ≤ n)
    (r : κ → ℝ) {δ : ℝ} {C : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ A ∈ K, P.IsRegularPoint k A → ∀ i ∈ p A, ∀ d : ℕ, D₀ ≤ d → 2 * d ≤ i.2 →
      2 * d ≤ |i.2 - r i.1| → ∃ V, (∀ n, n + 1 < d → Disjoint (U n) V) ∧
        P.HasTangentNear A V (ENNReal.ofReal (C * Real.exp (-δ * d)))) (D : ℕ) :
    ∫⁻ q in {q | D = 0 ∨ ∃ i ∈ p q.exists_mk_eq.choose.field, D ≤ i.2 ∧ (D : ℝ) ≤ |i.2 - r i.1|},
      ‖Ω q.exists_mk_eq.choose.field fun i x =>
        toForm ((P.problem.frameAt ((), q.exists_mk_eq.choose.field) k i).2.1 x)‖ₑ ∂μ ≤
          B * placesTail (n * V * ((C + 1) * Real.exp (D₀ + 2))) (min δ 1 / 2) m (4 * Nat.card κ)
            D := by
  let φ (q : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace S)) : M → FormSpace :=
    q.exists_mk_eq.choose.field
  have hφ (q) : φ q ∈ K := (hS _).1
  set G : ℝ≥0 := ⟨(C + 1) * Real.exp (D₀ + 2), by positivity⟩
  refine lintegral_le_placesTail_of_far (μ := μ) (p := fun q => p (φ q)) (G := G)
    (f := fun q => ‖Ω (φ q) fun i x => toForm ((P.problem.frameAt ((), φ q) k i).2.1 x)‖ₑ)
    (fun q => hm _ (hφ q)) hρ hV (fun C hC hC' => ?_) r (fun q d hd => ?_) D
  · obtain rfl | ⟨q₀, hq₀⟩ := C.eq_empty_or_nonempty
    · exact Nat.zero_le n
    · exact Problem.SolutionSpace.card_le hρ (s := {A | A ∈ K ∧ p A = p (φ q₀)}) (fun C' hC1 =>
        hn C' (fun A hA => (hC1 hA).1) fun A hA B hB => (hC1 hA).2.trans (hC1 hB).2.symm)
          (fun q hq => ⟨hφ q, hC q hq q₀ hq₀⟩) hC'
  · refine hΩ.enorm_le_exp hC₀ (hφ q) q.exists_mk_eq.choose.isSolution.isField (hS _).2 hδ
      fun hd0 => ?_
    obtain ⟨i, hi, hdi, hdr⟩ := hd.resolve_left (by omega)
    have h7 : 2 * (d / 2 : ℕ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
    exact h (φ q) (hφ q) (hS _).2 i hi (d / 2) (by omega) (by omega) (h7.trans hdr)

end FormBound

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The points with times at most `R`, and those on the ends `k` with times near `r k`. -/
def nearTimes (W : F.Ends N ε) (r : κ → ℝ) (R : ℝ) : Set M :=
  {x | W.time x ≤ R} ∪ ⋃ k, W.piece k (Icc (r k - R) (r k + R))

variable [MeasurableSpace M] [BorelSpace M]

/-- The windows of length one in which the connection `A` has more energy than `e`. -/
def loudWindows (W : F.Ends N ε) (e : ℝ≥0∞) (A : M → FormSpace) : Set (κ × ℕ) :=
  {i | e < ∫⁻ x in W.piece i.1 (Ico i.2 (i.2 + 1)), F.endDensity W.time A x ∂T.volume}

variable [J.Boundaryless] [Finite κ] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {W : F.Ends N ε} {P : Perturbation F} {R : ℝ} {K : Set (M → FormSpace)}

/-- **Integrals over solutions with energy far away.** -/
theorem HasRegularLimits.exists_lintegral_far_le (hR : 0 ≤ R)
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) (hK : W.HasRegularLimits P K)
    {S : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant S] {k : ℕ}
    (hS : ∀ z : P.problem.SolutionSpace S, z.field ∈ K ∧ P.IsRegularPoint k z.field)
    {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace S))} {ρ V : ℝ≥0}
    (hρ : 0 < ρ) (hV : ∀ q, μ {q' | edist q' q < ρ} ≤ V) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ e' ≤ e, 0 < e' → ∃ δ > 0, ∃ (G : ℝ) (m : ℕ),
      ∀ (r : κ → ℝ) (Ω : SectionForm M FormSpace k) (B : ℝ≥0),
        P.IsFormBound K (fun n => W.nearTimes r n) B Ω → ∀ D : ℕ,
          ∫⁻ q in {q | D = 0 ∨ ∃ i ∈ W.loudWindows e' q.exists_mk_eq.choose.field,
            D ≤ i.2 ∧ (D : ℝ) ≤ |i.2 - r i.1|}, ‖Ω q.exists_mk_eq.choose.field fun i x =>
              toForm ((P.problem.frameAt ((), q.exists_mk_eq.choose.field) k i).2.1 x)‖ₑ ∂μ ≤
                B * placesTail G δ m (4 * Nat.card κ) D := by
  have hW := W.isEndSystem
  obtain ⟨C₀, hC₀⟩ := hW.exists_isSobolevPiece_univ
  obtain ⟨e₁, he₁, h₁⟩ := hK.exists_hasTangentNear hR hP hN hc
  obtain ⟨e₂, he₂, h₂⟩ := hK.exists_card_le hP hN hc
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun e hee he => ?_⟩
  obtain ⟨m, hm⟩ := hK.exists_isQuietOff he
  obtain ⟨δ, hδ, C, hC, D₀, h₁⟩ := h₁ e (hee.trans (min_le_left _ _)) he m
  obtain ⟨n, hn⟩ := h₂ m (ρ / 2) (by positivity)
  choose! p hpm hpe hp using hm
  lift C to ℝ≥0 using hC.le
  refine ⟨_, half_pos (lt_min hδ one_pos), n * V * ((C + 1) * Real.exp ((D₀ + 1 : ℕ) + 2)), m,
    fun r Ω B hΩ D => ?_⟩
  have hloud (z : P.problem.SolutionSpace S) (i : κ × ℕ) :
      i ∈ W.loudWindows e z.field ↔ i ∈ p z.field := by
    refine ⟨fun h => ?_, hp _ (hS z).1 i⟩
    by_contra h'
    exact (hpe _ (hS z).1 i.1 i.2 h').not_gt h
  simp only [hloud]
  refine hΩ.lintegral_le_placesTail (F.imaginaryForms.isEmbedded hC₀) hS hρ hV hpm
    (fun C' hC1 hC2 => ?_) r hδ (fun A hA hL i hi d hd hdi hdr => ?_) D
  · obtain rfl | ⟨A₀, hA₀⟩ := C'.eq_empty_or_nonempty
    · exact fun _ => Nat.zero_le n
    · exact hn (p A₀) C' (hpm _ (hC1 hA₀)) hC1 fun A hA l j hj =>
        (hpe _ (hC1 hA) l j (hC2 A hA A₀ hA₀ ▸ hj)).trans (hee.trans (min_le_right _ _))
  have hdi' : (2 * d : ℝ) ≤ i.2 := by exact_mod_cast hdi
  refine ⟨_, fun j hj => disjoint_left.2 fun x hx hxi => ?_, h₁ A hA (hL.imp fun L hL => hL.1) (p A)
    (hpe _ hA) (hpm _ hA) i.1 i.2 d (by omega) (by omega) (hp _ hA _ hi)⟩
  obtain ⟨hxl, hx1, hx2⟩ := hxi
  have hj' : (j + 1 : ℝ) < d := by exact_mod_cast hj
  rcases hx with hx | hx
  · have : W.time x ≤ j := hx
    linarith
  · obtain ⟨l', hxl', hx3, hx4⟩ := mem_iUnion.1 hx
    obtain rfl : l' = i.1 := by
      by_contra h
      exact disjoint_left.1 (hW.disjoint h) hxl' hxl
    rcases le_abs.1 hdr with h | h <;> linarith

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
