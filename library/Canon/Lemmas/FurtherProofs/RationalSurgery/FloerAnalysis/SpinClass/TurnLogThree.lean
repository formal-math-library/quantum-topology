/-
A logarithm of the turning functions of three systems of circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnLog

/-!
# Turning functions of three systems

On the level let an integer function, constant near every point off three systems of circles of
which no three meet, jump across the first as its turning functions do and across the other two
as the negatives of theirs do, as the domain of a triangle does.  Then the quotient of the
exponentials of the turning functions has a logarithm off the points.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_log_turns_three`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' w'' : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {G : LowerFlow w' g} {H : LowerFlow w'' g}
  {L L' L'' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [T2Space M] in
/-- The turning functions of two tuples change sign when the tuples are interchanged. -/
theorem turn_swap (B : Bands F L) (θp θq : Fin g → ℝ) (x : M) :
    B.turn θq θp x = -B.turn θp θq x := by
  classical
  rw [turn, turn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · obtain ⟨p, hp, rfl⟩ := h
    show B.descend j _ (B.param j p) = -B.descend j _ (B.param j p)
    rw [B.descend_param j (periodic_bandTurn _ _ _ _) hp,
      B.descend_param j (periodic_bandTurn _ _ _ _) hp]
    simp only [bandTurn, crossCount]
    push_cast
    ring
  · simp

/-- **A logarithm for three systems.** -/
theorem exists_log_turns_three (B : Bands F L) (B' : Bands G L') (B'' : Bands H L'')
    (hlev : G.level = F.level) (hlev' : H.level = F.level)
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (hC' : ∀ j, IsCompact (G.circle j)) (hne' : ∀ j, (G.circle j).Nonempty)
    (hC'' : ∀ k, IsCompact (H.circle k)) (hne'' : ∀ k, (H.circle k).Nonempty)
    (hfin : ∀ i j, (F.circle i ∩ G.circle j).Finite)
    (hfin' : ∀ i k, (F.circle i ∩ H.circle k).Finite)
    (hfin'' : ∀ j k, (G.circle j ∩ H.circle k).Finite)
    (hno : ∀ i j k, ∀ x ∈ F.circle i, x ∈ G.circle j → x ∉ H.circle k)
    (θp θq θp' θq' θp'' θq'' : Fin g → ℝ) {N : M → ℤ} {c : ℤ}
    (hN : ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ ⋃ k, H.circle k)),
      ∀ᶠ y in 𝓝[F.level] x, N y = N x)
    (hjump : ∀ i θ, ¬IsAngle (θp i) θ → ¬IsAngle (θq i) θ → (∀ j, B.param i (0, θ) ∉ G.circle j) →
      (∀ k, B.param i (0, θ) ∉ H.circle k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
        B.o i * crossCount θ (θp i) (θq i))
    (hjump' : ∀ j θ, ¬IsAngle (θp' j) θ → ¬IsAngle (θq' j) θ →
      (∀ i, B'.param j (0, θ) ∉ F.circle i) → (∀ k, B'.param j (0, θ) ∉ H.circle k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B'.param j (δ, θ)) - N (B'.param j (-δ, θ))) =
        -(B'.o j * crossCount θ (θp' j) (θq' j)))
    (hjump'' : ∀ k θ, ¬IsAngle (θp'' k) θ → ¬IsAngle (θq'' k) θ →
      (∀ i, B''.param k (0, θ) ∉ F.circle i) → (∀ j, B''.param k (0, θ) ∉ G.circle j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B''.param k (δ, θ)) - N (B''.param k (-δ, θ))) =
        -(B''.o k * crossCount θ (θp'' k) (θq'' k)))
    {η : ℝ} (hη0 : 0 < η) (hη : η < π) {P : Set M} (hP : P ⊆ F.level)
    (hPB : ∀ x ∈ P, ∀ i, x ∉ B.openRect i (θp i) η ∧ x ∉ B.openRect i (θq i) η)
    (hPB' : ∀ x ∈ P, ∀ j, x ∉ B'.openRect j (θp' j) η ∧ x ∉ B'.openRect j (θq' j) η)
    (hPB'' : ∀ x ∈ P, ∀ k, x ∉ B''.openRect k (θp'' k) η ∧ x ∉ B''.openRect k (θq'' k) η) :
    ∃ Λ : M → ℂ, ContinuousOn Λ P ∧ ∀ x ∈ P, Complex.exp (Λ x) =
      Complex.exp (2 * π * Complex.I * B.turn θp θq x) /
        (Complex.exp (2 * π * Complex.I * B'.turn θp' θq' x) *
          Complex.exp (2 * π * Complex.I * B''.turn θp'' θq'' x)) := by
  classical
  set CF := ⋃ i, F.circle i
  set CG := ⋃ j, G.circle j
  set CH := ⋃ k, H.circle k
  set A := F.level \ (CF ∪ (CG ∪ CH))
  set D : M → ℝ := fun x =>
    B.turn θp θq x - B'.turn θp' θq' x - B''.turn θp'' θq'' x - ((c * N x : ℤ) : ℝ) with hD
  have hclF : IsClosed CF := isClosed_iUnion_of_finite fun i => (hC i).isClosed
  have hclG : IsClosed CG := isClosed_iUnion_of_finite fun j => (hC' j).isClosed
  have hclH : IsClosed CH := isClosed_iUnion_of_finite fun k => (hC'' k).isClosed
  have hmain : ∀ x ∈ P, x ∈ closure A ∧ ∃ y, Tendsto D (𝓝[A] x) (𝓝 y) := by
    intro x hx
    have hmem : ∀ {C : Fin g → Set M} {y : M}, y ∉ ⋃ i, C i → ∀ i, y ∉ C i := fun h i hi =>
      h (mem_iUnion.2 ⟨i, hi⟩)
    have hA : A ⊆ F.level := sdiff_subset
    by_cases hH : x ∈ CH
    swap
    · -- away from the third system
      obtain ⟨h1, y, hy⟩ := B.exists_tendsto_turns B' hlev hC hne hC' hne' hfin θp θq θp' θq'
        hclH (N := N) (c := c) hN (fun i θ ha hb hG hH => hjump i θ ha hb hG (hmem hH))
        (fun j θ ha hb hF hH => hjump' j θ ha hb hF (hmem hH)) hη0 hη hP hPB hPB' x hx hH
      have hT : ContinuousWithinAt (B''.turn θp'' θq'') F.level x := hlev' ▸
        B''.continuousWithinAt_turn_of_notMem hC'' hne'' hη0 θp'' θq'' (hmem hH) (hPB'' x hx)
      refine ⟨h1, _, (hy.sub (hT.mono hA).tendsto).congr fun z => ?_⟩
      simp only [hD]
      ring
    by_cases hG : x ∈ CG
    swap
    · -- on the third system, away from the second
      have hcomm : CF ∪ (CH ∪ CG) = CF ∪ (CG ∪ CH) := by rw [union_comm CH]
      obtain ⟨h1, y, hy⟩ := B.exists_tendsto_turns B'' hlev' hC hne hC'' hne'' hfin' θp θq θp'' θq''
        hclG (N := N) (c := c) (by rw [hcomm]; exact hN)
        (fun i θ ha hb hH hG => hjump i θ ha hb (hmem hG) hH)
        (fun k θ ha hb hF hG => hjump'' k θ ha hb hF (hmem hG)) hη0 hη hP hPB hPB'' x hx hG
      rw [hcomm] at h1 hy
      have hT : ContinuousWithinAt (B'.turn θp' θq') F.level x := hlev ▸
        B'.continuousWithinAt_turn_of_notMem hC' hne' hη0 θp' θq' (hmem hG) (hPB' x hx)
      refine ⟨h1, _, (hy.sub (hT.mono hA).tendsto).congr fun z => ?_⟩
      simp only [hD]
      ring
    -- on the second and the third
    have hF : x ∉ CF := fun hF => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hF
      obtain ⟨j, hj⟩ := mem_iUnion.1 hG
      obtain ⟨k, hk⟩ := mem_iUnion.1 hH
      exact hno i j k x hi hj hk
    have hcomm : G.level \ (CG ∪ (CH ∪ CF)) = A := by
      rw [hlev, ← union_assoc, union_comm]
    obtain ⟨h1, y, hy⟩ := B'.exists_tendsto_turns B'' (hlev'.trans hlev.symm) hC' hne' hC'' hne''
      hfin'' θp' θq' θq'' θp'' hclF (N := N) (c := -c)
      (fun z hz => hlev.symm ▸ hN z (hcomm ▸ hz))
      (fun j θ ha hb hH hF => (hjump' j θ ha hb (hmem hF) hH).mono fun δ hδ => by
        rw [neg_mul, hδ, neg_neg])
      (fun k θ ha hb hG hF => (hjump'' k θ hb ha (hmem hF) hG).mono fun δ hδ => by
        rw [neg_mul, hδ, crossCount, crossCount]
        ring)
      hη0 hη (fun z hz => hlev.ge (hP hz)) hPB' (fun z hz k => (hPB'' z hz k).symm) x hx hF
    rw [hcomm] at h1 hy
    have hT : ContinuousWithinAt (B.turn θp θq) F.level x :=
      B.continuousWithinAt_turn_of_notMem hC hne hη0 θp θq (hmem hF) (hPB x hx)
    refine ⟨h1, _, ((hT.mono hA).tendsto.sub hy).congr fun z => ?_⟩
    simp only [hD, B''.turn_swap θp'' θq'']
    push_cast
    ring
  refine ⟨fun x => 2 * π * Complex.I * (extendFrom A D x : ℝ), continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_extendFrom
      (fun x hx => (hmain x hx).1) fun x hx => (hmain x hx).2)), fun x hx => ?_⟩
  obtain ⟨hcl, y, hy⟩ := hmain x hx
  show Complex.exp (2 * π * Complex.I * (extendFrom A D x : ℝ)) = _
  rw [extendFrom_eq hcl hy]
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hE := (B.continuousWithinAt_exp_turn hC hne hη0 θp θq (hPB x hx)).div
    ((hlev ▸ B'.continuousWithinAt_exp_turn hC' hne' hη0 θp' θq' (hPB' x hx)).mul
      (hlev' ▸ B''.continuousWithinAt_exp_turn hC'' hne'' hη0 θp'' θq'' (hPB'' x hx)))
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  refine tendsto_nhds_unique ?_ (hE.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset) :
    Tendsto _ (𝓝[A] x) _)
  refine Tendsto.congr' ?_ (((show Continuous fun r : ℝ => Complex.exp (2 * π * Complex.I * r) by
    fun_prop).tendsto y).comp hy)
  refine Eventually.of_forall fun z => ?_
  show Complex.exp (2 * π * Complex.I * D z) = _ / (_ * _)
  rw [← Complex.exp_add, ← Complex.exp_sub]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(c * N z), ?_⟩
  simp only [hD]
  push_cast
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
