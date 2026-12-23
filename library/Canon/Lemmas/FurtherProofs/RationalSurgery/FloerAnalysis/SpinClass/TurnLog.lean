/-
A logarithm of the difference of the turning functions of the two sides.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnJumps

/-!
# Turning functions and a function on the regions

On the level let an integer function, constant near every point off the circles of both sides,
jump across the circles of either side as the turning functions of that side do, with opposite
signs on the two sides.  Then the difference of the turning functions less that integer function
extends continuously over the circles.  So its exponential has a logarithm.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_tendsto_turns`: off a further closed set the
  difference less the integer function has limits.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_log_turns`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- An integer valued function with a limit is eventually that integer. -/
theorem exists_int_of_tendsto {X : Type*} {l : Filter X} [l.NeBot] {K : X → ℝ} {y : ℝ}
    (hK : ∀ᶠ x in l, ∃ n : ℤ, K x = n) (h : Tendsto K l (𝓝 y)) :
    ∃ n : ℤ, ∀ᶠ x in l, K x = n := by
  have hev : ∀ᶠ x in l, |K x - y| < 1 / 2 := by
    filter_upwards [h.eventually (Metric.ball_mem_nhds y one_half_pos)] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨x₀, ⟨n, hn⟩, hx₀⟩ := (hK.and hev).exists
  refine ⟨n, ?_⟩
  filter_upwards [hK, hev] with x hx hxy
  obtain ⟨m, hm⟩ := hx
  have hlt : |((m - n : ℤ) : ℝ)| < 1 := by
    rw [abs_lt] at hxy hx₀ ⊢
    push_cast
    constructor <;> linarith
  rw [hm, show m = n by linarith [Int.abs_lt_one_iff.1 (show |m - n| < 1 by exact_mod_cast hlt)]]

/-- An integer function constant near every point of a preconnected set is constant on it. -/
theorem eq_of_locallyConstant {X : Type*} [TopologicalSpace X] {S : Set X} {N : X → ℤ}
    (hS : IsPreconnected S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, N y = N x) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : N x = N y :=
  hS.constant (fun x hx => tendsto_nhds_of_eventually_eq (h x hx)) hx hy

namespace LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {G : LowerFlow w' g} {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- A point of the level is a parameter point of a circle exactly when it is on the circle. -/
theorem mem_circle_iff_param (B : Bands F L) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {i : Fin g} {q : M} :
    q ∈ F.circle i ↔ ∃ θ, B.param i (0, θ) = q :=
  mem_circle_iff (B.isRadius i) (hC i) (hne i)

variable [CompactSpace M]

omit [CompactSpace M] in
/-- **Beside one circle.**  Where only one circle passes, the difference has a limit. -/
theorem exists_tendsto_beside (B : Bands F L) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) (θp θq : Fin g → ℝ) {C' : Set M} (hC' : IsClosed C')
    {T' : M → ℝ} {N : M → ℤ} {c : ℤ}
    (hN : ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ C'), ∀ᶠ y in 𝓝[F.level] x, N y = N x)
    {i : Fin g} {θ : ℝ} (ha : ¬IsAngle (θp i) θ) (hb : ¬IsAngle (θq i) θ)
    (hq : B.param i (0, θ) ∉ C')
    (hT' : ContinuousWithinAt T' F.level (B.param i (0, θ)))
    (hjump : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
      B.o i * crossCount θ (θp i) (θq i)) :
    B.param i (0, θ) ∈ closure (F.level \ ((⋃ i, F.circle i) ∪ C')) ∧
      ∃ y, Tendsto (fun x => B.turn θp θq x - T' x - ((c * N x : ℤ) : ℝ))
        (𝓝[F.level \ ((⋃ i, F.circle i) ∪ C')] B.param i (0, θ)) (𝓝 y) := by
  set q := B.param i (0, θ) with hqdef
  have hqi : q ∈ F.circle i := (B.mem_circle_iff_param hC hne).2 ⟨θ, rfl⟩
  have hcd : ∀ {j}, q ∈ F.circle j → j = i := fun {j} hj =>
    F.injective (tendsto_nhds_unique hj.2 hqi.2)
  set W := (C' ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin g)), F.circle j)ᶜ
  have hWo : IsOpen W := (hC'.union ((Set.toFinite _).isClosed_biUnion
    fun j _ => (hC j).isClosed)).isOpen_compl
  obtain ⟨U, P, N', G, hU, hqU, hUW, hP, hN', hPd, -, hPN, -, hev, hGc, hTP, hTN⟩ :=
    B.exists_square θp θq i ha hb hWo fun h => h.elim hq fun h => by
      obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
      exact hj (hcd hj')
  set A := F.level \ ((⋃ i, F.circle i) ∪ C')
  have hPA : ∀ x ∈ P ∪ N', x ∈ A := fun x hx => by
    rw [hPN] at hx
    obtain ⟨hxU, hxc⟩ := hx
    refine ⟨hxU.2, fun h => h.elim (fun h => ?_) fun h => hUW hxU (Or.inl h)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases e : j = i
    · exact hxc ((B.mem_circle_iff_param hC hne).1 (e ▸ hj))
    · exact hUW hxU (Or.inr (mem_iUnion₂.2 ⟨j, e, hj⟩))
  have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B.param i (δ, θ) ∈ P ∧ B.param i (-δ, θ) ∈ N' := hev
  have hql : q ∈ F.level := hqi.1
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun δ => B.param i (δ, θ)) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
      have hc : ContinuousAt (fun δ : ℝ => B.param i (δ, θ)) 0 :=
        ((B.continuousOn_param i).continuousAt
          (prod_mem_nhds (Icc_mem_nhds (by linarith [B.ε_pos i])
          (B.ε_pos i)) univ_mem)).comp (f := fun δ : ℝ => (δ, θ)) (x := 0) (by fun_prop)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht (hev'.mono fun δ h => hPA _ (Or.inl h.1))
  obtain ⟨δ₀, ⟨hδP, hδN⟩, hδj⟩ := (hev'.and hjump).exists
  have hNc : ∀ X : Set M, IsPreconnected X → X ⊆ P ∪ N' → ∀ x ∈ X, ∀ y ∈ X, N x = N y :=
    fun X hX hsub x hx y hy => eq_of_locallyConstant hX (fun a ha =>
      (hN a (hPA a (hsub ha))).filter_mono
      (nhdsWithin_mono _ fun z hz => (hPA z (hsub hz)).1)) hx hy
  set K : ℝ := ((c * N (B.param i (-δ₀, θ)) : ℤ) : ℝ)
  refine ⟨G q - T' q - K, ?_⟩
  have hmem : ∀ᶠ x in 𝓝[A] q, x ∈ U ∩ A :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU)) self_mem_nhdsWithin
  have hlim : Tendsto (fun x => G x - T' x - K) (𝓝[A] q) (𝓝 (G q - T' q - K)) := by
    refine ((Tendsto.sub ?_ ?_).sub tendsto_const_nhds)
    · refine (hGc q ⟨hqU, hql⟩).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      exact hmem.mono fun x hx => ⟨hx.1, hx.2.1⟩
    · exact hT'.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  refine hlim.congr' ?_
  filter_upwards [hmem] with x hx
  have hxPN : x ∈ P ∪ N' := by
    rw [hPN]
    exact ⟨⟨hx.1, hx.2.1⟩, fun ⟨t, ht⟩ => hx.2.2
      (Or.inl (mem_iUnion.2 ⟨i, (B.mem_circle_iff_param hC hne).2 ⟨t, ht⟩⟩))⟩
  rcases hxPN with hxP | hxN
  · rw [hTP x hxP, hNc P hP subset_union_left x hxP _ hδP, ← hδj]
    simp only [K]
    push_cast
    ring
  · rw [hTN x ⟨⟨hx.1, hx.2.1⟩, fun hP' => disjoint_left.1 hPd hP' hxN⟩,
      hNc N' hN' subset_union_right x hxN _ hδN]

omit [CompactSpace M] [T2Space M] in
/-- A parameter point of a circle outside the rectangles is off the angles. -/
theorem not_isAngle_of_notMem (B : Bands F L) {η : ℝ} (hη0 : 0 < η) {a b : Fin g → ℝ} {i : Fin g}
    {t : ℝ} (ha : B.param i (0, t) ∉ B.openRect i (a i) η)
    (hb : B.param i (0, t) ∉ B.openRect i (b i) η) : ¬IsAngle (a i) t ∧ ¬IsAngle (b i) t :=
  (B.edge_or_not_isAngle i (p := (0, t)) hη0
    ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩ ha hb).resolve_left
      (by simpa using (B.ε_pos i).ne)

omit [CompactSpace M] in
/-- Off the circles and the rectangles the turning function is continuous along the level. -/
theorem continuousWithinAt_turn_of_notMem (B : Bands F L) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {η : ℝ} (hη0 : 0 < η) (θp θq : Fin g → ℝ) {x : M}
    (hx : ∀ i, x ∉ F.circle i)
    (h : ∀ i, x ∉ B.openRect i (θp i) η ∧ x ∉ B.openRect i (θq i) η) :
    ContinuousWithinAt (B.turn θp θq) F.level x :=
  B.continuousWithinAt_turn_level θp θq
    (fun i t e => hx i ((B.mem_circle_iff_param hC hne).2 ⟨t, e⟩)) fun i _ hp e =>
    B.edge_or_not_isAngle i hη0 hp (e ▸ (h i).1) (e ▸ (h i).2)

omit [CompactSpace M] in
/-- Outside the rectangles the exponential of the turning function is continuous along the whole
level. -/
theorem continuousWithinAt_exp_turn (B : Bands F L) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {η : ℝ} (hη0 : 0 < η) (θp θq : Fin g → ℝ) {x : M}
    (h : ∀ i, x ∉ B.openRect i (θp i) η ∧ x ∉ B.openRect i (θq i) η) :
    ContinuousWithinAt (fun y => Complex.exp (2 * π * Complex.I * B.turn θp θq y)) F.level x := by
  have hcexp : Continuous fun r : ℝ => Complex.exp (2 * π * Complex.I * r) := by fun_prop
  by_cases hx : ∀ i, x ∉ F.circle i
  · exact hcexp.continuousAt.comp_continuousWithinAt
      (B.continuousWithinAt_turn_of_notMem hC hne hη0 θp θq hx h)
  simp only [not_forall, not_not] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hi
  obtain ⟨ha, hb⟩ := B.not_isAngle_of_notMem hη0 (h i).1 (h i).2
  obtain ⟨U, P, N, G, hU, hqU, -, -, -, -, -, -, -, -, hGc, hTP, hTN⟩ :=
    B.exists_square θp θq i ha hb isOpen_univ (mem_univ _)
  have hev : ∀ y ∈ U ∩ F.level, Complex.exp (2 * π * Complex.I * B.turn θp θq y) =
      Complex.exp (2 * π * Complex.I * G y) := fun y hy => by
    by_cases hyP : y ∈ P
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨B.o i * crossCount θ (θp i) (θq i), ?_⟩
      rw [hTP y hyP]
      push_cast
      ring
    · rw [hTN y ⟨hy, hyP⟩]
  refine (hcexp.continuousAt.comp_continuousWithinAt ((hGc _ ⟨hqU, hi.1⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU))
      self_mem_nhdsWithin))).congr_of_eventuallyEq
    ?_ (hev _ ⟨hqU, hi.1⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU), self_mem_nhdsWithin] with y h1 h2
  exact hev y ⟨h1, h2⟩

omit [CompactSpace M] in
/-- **The limits of the difference.**  Off a further closed set, over the circles of both sides
the difference of the turning functions less the integer function has limits. -/
theorem exists_tendsto_turns (B : Bands F L) (B' : Bands G L') (hlev : G.level = F.level)
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (hC' : ∀ j, IsCompact (G.circle j)) (hne' : ∀ j, (G.circle j).Nonempty)
    (hfin : ∀ i j, (F.circle i ∩ G.circle j).Finite) (θp θq θp' θq' : Fin g → ℝ) {Z : Set M}
    (hZ : IsClosed Z) {N : M → ℤ} {c : ℤ}
    (hN : ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ Z)),
      ∀ᶠ y in 𝓝[F.level] x, N y = N x)
    (hjump : ∀ i θ, ¬IsAngle (θp i) θ → ¬IsAngle (θq i) θ → (∀ j, B.param i (0, θ) ∉ G.circle j) →
      B.param i (0, θ) ∉ Z →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
        B.o i * crossCount θ (θp i) (θq i))
    (hjump' : ∀ j θ, ¬IsAngle (θp' j) θ → ¬IsAngle (θq' j) θ →
      (∀ i, B'.param j (0, θ) ∉ F.circle i) → B'.param j (0, θ) ∉ Z →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B'.param j (δ, θ)) - N (B'.param j (-δ, θ))) =
        -(B'.o j * crossCount θ (θp' j) (θq' j)))
    {η : ℝ} (hη0 : 0 < η) (hη : η < π) {P : Set M} (hP : P ⊆ F.level)
    (hPB : ∀ x ∈ P, ∀ i, x ∉ B.openRect i (θp i) η ∧ x ∉ B.openRect i (θq i) η)
    (hPB' : ∀ x ∈ P, ∀ j, x ∉ B'.openRect j (θp' j) η ∧ x ∉ B'.openRect j (θq' j) η) :
    ∀ x ∈ P, x ∉ Z → x ∈ closure (F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ Z))) ∧
      ∃ y, Tendsto (fun x => B.turn θp θq x - B'.turn θp' θq' x - ((c * N x : ℤ) : ℝ))
        (𝓝[F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ Z))] x) (𝓝 y) := by
  classical
  set C := (⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ Z) with hCdef
  set A := F.level \ C
  set D : M → ℝ := fun x => B.turn θp θq x - B'.turn θp' θq' x - ((c * N x : ℤ) : ℝ) with hD
  have hclF : IsClosed (⋃ i, F.circle i) := isClosed_iUnion_of_finite fun i => (hC i).isClosed
  have hclG : IsClosed (⋃ j, G.circle j) := isClosed_iUnion_of_finite fun j => (hC' j).isClosed
  have hAsymm : F.level \ C = G.level \ ((⋃ j, G.circle j) ∪ ((⋃ i, F.circle i) ∪ Z)) := by
    rw [hlev, hCdef, union_left_comm]
  -- where one circle passes, or none
  have hone : ∀ e, 0 < e → ∀ x ∈ F.level,
      (∀ i, x ∉ B.openRect i (θp i) e ∧ x ∉ B.openRect i (θq i) e) →
      (∀ j, x ∉ B'.openRect j (θp' j) e ∧ x ∉ B'.openRect j (θq' j) e) →
      ((∀ i, x ∉ F.circle i) ∨ ∀ j, x ∉ G.circle j) → x ∉ Z →
      x ∈ closure A ∧ ∃ y, Tendsto D (𝓝[A] x) (𝓝 y) := by
    intro e he x hxl hB hB' hor hxZ
    have cT := fun h => B.continuousWithinAt_turn_of_notMem hC hne he θp θq (x := x) h hB
    have cT' := fun h => hlev ▸ B'.continuousWithinAt_turn_of_notMem hC' hne' he θp' θq'
      (x := x) h hB'
    by_cases hxF : ∃ i, x ∈ F.circle i
    · obtain ⟨i, hi⟩ := hxF
      obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hi
      have hxG := hor.resolve_left fun h => h i hi
      obtain ⟨ha, hb⟩ := B.not_isAngle_of_notMem he (hB i).1 (hB i).2
      exact B.exists_tendsto_beside hC hne θp θq (hclG.union hZ) hN ha hb
        (fun h' => h'.elim (fun h' => (mem_iUnion.1 h').elim hxG) hxZ) (cT' hxG)
        (hjump i θ ha hb hxG hxZ)
    simp only [not_exists] at hxF
    by_cases hxG : ∃ j, x ∈ G.circle j
    · obtain ⟨j, hj⟩ := hxG
      obtain ⟨θ, rfl⟩ := (B'.mem_circle_iff_param hC' hne').1 hj
      obtain ⟨ha, hb⟩ := B'.not_isAngle_of_notMem he (hB' j).1 (hB' j).2
      obtain ⟨h1, y, hy⟩ := B'.exists_tendsto_beside hC' hne' θp' θq' (C' := (⋃ i, F.circle i) ∪ Z)
        (hclF.union hZ)
        (T' := B.turn θp θq) (N := N) (c := -c) (hAsymm ▸ hlev.symm ▸ hN) ha hb
        (fun h' => h'.elim (fun h' => (mem_iUnion.1 h').elim hxF) hxZ) (hlev.symm ▸ cT hxF)
        ((hjump' j θ ha hb hxF hxZ).mono fun δ hδ => by rw [neg_mul, hδ, neg_neg])
      rw [← hAsymm] at h1 hy
      refine ⟨h1, -y, hy.neg.congr fun z => ?_⟩
      simp only [hD]
      push_cast
      ring
    simp only [not_exists] at hxG
    have hxA : x ∈ A := ⟨hxl, fun h => h.elim (fun h => (mem_iUnion.1 h).elim hxF)
      fun h => h.elim (fun h => (mem_iUnion.1 h).elim hxG) hxZ⟩
    refine ⟨subset_closure hxA, D x, ((((cT hxF).mono sdiff_subset).sub
      ((cT' hxG).mono sdiff_subset)).sub ?_).tendsto⟩
    refine continuousWithinAt_const.congr_of_eventuallyEq
      (f := fun _ => ((c * N x : ℤ) : ℝ)) ?_ rfl
    filter_upwards [(hN x hxA).filter_mono (nhdsWithin_mono _ sdiff_subset)] with y hy
    rw [hy]
  -- every point of P
  intro x hx hxZ
  by_cases hor : (∀ i, x ∉ F.circle i) ∨ ∀ j, x ∉ G.circle j
  · exact hone η hη0 x (hP hx) (hPB x hx) (hPB' x hx) hor hxZ
  simp only [not_or, not_forall, not_not] at hor
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hor
  obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hi
  obtain ⟨θ', hθ'⟩ := (B'.mem_circle_iff_param hC' hne').1 hj
  obtain ⟨ha, hb⟩ := B.not_isAngle_of_notMem hη0 (hPB _ hx i).1 (hPB _ hx i).2
  have hPx : ∀ j, B'.param j (0, θ') = B.param i (0, θ) →
      B'.param j (0, θ') ∉ B'.openRect j (θp' j) η ∧ B'.param j (0, θ') ∉ B'.openRect j (θq' j) η :=
    fun j e => e ▸ hPB' _ hx j
  obtain ⟨ha', hb'⟩ := B'.not_isAngle_of_notMem hη0 (hPx j hθ').1 (hPx j hθ').2
  have hgood : ∀ᶠ y in 𝓝 (B.param i (0, θ)),
      (∀ k, y ∉ B.openRect k (θp k) (η / 2) ∧ y ∉ B.openRect k (θq k) (η / 2)) ∧
      ∀ k, y ∉ B'.openRect k (θp' k) (η / 2) ∧ y ∉ B'.openRect k (θq' k) (η / 2) := by
    have h1 := B.eventually_notMem_openRect hη0 hη θp i (hPB _ hx i).1
    have h2 := B.eventually_notMem_openRect hη0 hη θq i (hPB _ hx i).2
    have h3 := B'.eventually_notMem_openRect hη0 hη θp' j (hPx j hθ').1
    have h4 := B'.eventually_notMem_openRect hη0 hη θq' j (hPx j hθ').2
    rw [hθ'] at h3 h4
    filter_upwards [h1, h2, h3, h4] with y a b c d
    exact ⟨fun k => ⟨a k, b k⟩, fun k => ⟨c k, d k⟩⟩
  obtain ⟨V, hVg, hV, hqV⟩ := eventually_nhds_iff.1 hgood
  set q := B.param i (0, θ) with hqdef
  -- a square at the crossing
  set Fin₀ : Set M := (⋃ (i') (j'), F.circle i' ∩ G.circle j') \ {q}
  have hFin₀ : IsClosed Fin₀ :=
    ((Set.finite_iUnion fun i' => Set.finite_iUnion fun j' => hfin i' j').sdiff).isClosed
  obtain ⟨U', P', N'', G', hU', hqU', -, -, -, -, -, hPN', -, -, hGc', hTP', hTN'⟩ :=
    B'.exists_square θp' θq' j ha' hb' hV (hθ'.symm ▸ hqV)
  rw [hθ'] at hqU'
  obtain ⟨U, P₀, N₀, G₀, hU, hqU, hUW, -, -, -, hpunct, hPN, hsegU, -, hGc, hTP, hTN⟩ :=
    B.exists_square θp θq i ha hb (((hV.inter hU').inter hFin₀.isOpen_compl).inter hZ.isOpen_compl)
      ⟨⟨⟨hqV, hqU'⟩, fun h => h.2 rfl⟩, hxZ⟩
  set X := (U ∩ F.level) \ {q}
  set KK : M → ℝ := fun y => D y - (G₀ y - G' y)
  have hUU' : ∀ y ∈ U ∩ F.level, y ∈ U' ∩ G.level := fun y hy => ⟨(hUW hy).1.1.2, hlev.ge hy.2⟩
  have hint : ∀ y ∈ U ∩ A, ∃ n : ℤ, KK y = n := by
    intro y hy
    have hy1 : y ∈ U ∩ F.level := ⟨hy.1, hy.2.1⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, B.turn θp θq y = G₀ y + a := by
      by_cases h : y ∈ P₀
      exacts [⟨_, hTP y h⟩, ⟨0, by rw [hTN y ⟨hy1, h⟩]; simp⟩]
    obtain ⟨b, hb⟩ : ∃ b : ℤ, B'.turn θp' θq' y = G' y + b := by
      by_cases h : y ∈ P'
      exacts [⟨_, hTP' y h⟩, ⟨0, by rw [hTN' y ⟨hUU' y hy1, h⟩]; simp⟩]
    refine ⟨a - b - c * N y, ?_⟩
    simp only [KK, hD, ha, hb]
    push_cast
    ring
  -- the value near each other point of the square
  have hloc : ∀ y ∈ X, y ∈ closure A ∧ ∃ n : ℤ, ∀ᶠ z in 𝓝[A] y, KK z = n := by
    intro y hy
    obtain ⟨⟨⟨hyV, -⟩, hyF⟩, hyZ⟩ := hUW hy.1
    obtain ⟨hcl, l, hl⟩ := hone (η / 2) (half_pos hη0) y hy.1.2 (hVg y hyV).1 (hVg y hyV).2
      (or_iff_not_imp_left.2 fun h => by
        simp only [not_forall, not_not] at h
        obtain ⟨i', hi'⟩ := h
        exact fun j' hj' => hyF ⟨mem_iUnion₂.2 ⟨i', j', hi', hj'⟩, hy.2⟩) hyZ
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine ⟨hcl, exists_int_of_tendsto (y := l - (G₀ y - G' y)) ?_ (hl.sub ?_)⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.1.1), self_mem_nhdsWithin]
        with z hz hzA using hint z ⟨hz, hzA⟩
    · have hmono : 𝓝[A] y ≤ 𝓝[U ∩ F.level] y := nhdsWithin_le_iff.2 (inter_mem
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.1.1))
        (mem_of_superset self_mem_nhdsWithin sdiff_subset))
      exact (((hGc y hy.1).sub ((hGc'.mono fun z hz => hUU' z hz) y hy.1)).tendsto).mono_left hmono
  choose! hclA n hn using hloc
  have hconst : ∀ y ∈ X, ∀ᶠ z in 𝓝[X] y, n z = n y := by
    intro y hy
    obtain ⟨O, hO, hyO, hOn⟩ := mem_nhdsWithin.1 (hn y hy)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO), self_mem_nhdsWithin] with z hzO hz
    have := mem_closure_iff_nhdsWithin_neBot.1 (hclA z hz)
    obtain ⟨r, h1, h2, h3⟩ := ((hn z hz).and
      (eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO))
        self_mem_nhdsWithin) fun r hr => hr)).exists
    exact_mod_cast h1.symm.trans (hOn ⟨h2, h3⟩)
  have hqX : q ∈ closure X := by
    have ht : Tendsto (fun t => B.param i (0, t)) (𝓝[≠] θ) (𝓝 q) := by
      have hc : ContinuousAt (fun t : ℝ => B.param i (0, t)) θ :=
        ((B.continuousOn_param i).comp_continuous (continuous_const.prodMk continuous_id)
          fun t => ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩).continuousAt
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hsegU, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds θ Real.pi_pos)] with t htU htne htd
    refine ⟨⟨htU, ((B.mem_circle_iff_param hC hne).2 ⟨t, rfl⟩).1⟩, fun e => ?_⟩
    obtain ⟨-, m, hm⟩ := B.eq_of_param i (p := (0, θ)) (p' := (0, t))
      ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
      ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩ e.symm
    simp only at hm
    rw [Metric.mem_ball, Real.dist_eq, hm, add_sub_cancel_left, abs_mul,
      abs_of_pos Real.two_pi_pos] at htd
    have hm0 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rw [Int.abs_lt_one_iff.1 (show |m| < 1 by exact_mod_cast hm0)] at hm
    exact htne (by simp [hm])
  obtain ⟨y₀, hy₀⟩ := closure_nonempty_iff.1 ⟨q, hqX⟩
  have hqA : q ∈ closure A := closure_minimal (fun y hy => hclA y hy) isClosed_closure hqX
  refine ⟨hqA, G₀ q - G' q + n y₀, ?_⟩
  have hmem : ∀ᶠ y in 𝓝[A] q, y ∈ U ∩ A :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU)) self_mem_nhdsWithin
  have hlim : Tendsto (fun y => G₀ y - G' y + (n y₀ : ℝ)) (𝓝[A] q) (𝓝 (G₀ q - G' q + n y₀)) :=
    ((((hGc q ⟨hqU, hi.1⟩).sub ((hGc'.mono fun z hz => hUU' z hz) q ⟨hqU, hi.1⟩)).tendsto.mono_left
      (nhdsWithin_le_iff.2 (hmem.mono fun y hy => ⟨hy.1, hy.2.1⟩)))).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hmem] with y hy
  have hyX : y ∈ X := ⟨⟨hy.1, hy.2.1⟩, fun e =>
    hy.2.2 (Or.inl (mem_iUnion.2 ⟨i, (show y = q from e) ▸ hi⟩))⟩
  rw [eq_of_locallyConstant hpunct hconst hy₀ hyX, ← (hn y hyX).self_of_nhdsWithin hy.2]
  simp only [KK]
  ring

omit [CompactSpace M] in
/-- **A logarithm of the difference.** -/
theorem exists_log_turns (B : Bands F L) (B' : Bands G L') (hlev : G.level = F.level)
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (hC' : ∀ j, IsCompact (G.circle j)) (hne' : ∀ j, (G.circle j).Nonempty)
    (hfin : ∀ i j, (F.circle i ∩ G.circle j).Finite) (θp θq θp' θq' : Fin g → ℝ) {N : M → ℤ}
    {c : ℤ}
    (hN : ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ ⋃ j, G.circle j),
      ∀ᶠ y in 𝓝[F.level] x, N y = N x)
    (hjump : ∀ i θ, ¬IsAngle (θp i) θ → ¬IsAngle (θq i) θ → (∀ j, B.param i (0, θ) ∉ G.circle j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
        B.o i * crossCount θ (θp i) (θq i))
    (hjump' : ∀ j θ, ¬IsAngle (θp' j) θ → ¬IsAngle (θq' j) θ →
      (∀ i, B'.param j (0, θ) ∉ F.circle i) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B'.param j (δ, θ)) - N (B'.param j (-δ, θ))) =
        -(B'.o j * crossCount θ (θp' j) (θq' j)))
    {η : ℝ} (hη0 : 0 < η) (hη : η < π) {P : Set M} (hP : P ⊆ F.level)
    (hPB : ∀ x ∈ P, ∀ i, x ∉ B.openRect i (θp i) η ∧ x ∉ B.openRect i (θq i) η)
    (hPB' : ∀ x ∈ P, ∀ j, x ∉ B'.openRect j (θp' j) η ∧ x ∉ B'.openRect j (θq' j) η) :
    ∃ Λ : M → ℂ, ContinuousOn Λ P ∧ ∀ x ∈ P, Complex.exp (Λ x) =
      Complex.exp (2 * π * Complex.I * B.turn θp θq x) /
        Complex.exp (2 * π * Complex.I * B'.turn θp' θq' x) := by
  set A := F.level \ ((⋃ i, F.circle i) ∪ ⋃ j, G.circle j)
  set D : M → ℝ := fun x => B.turn θp θq x - B'.turn θp' θq' x - ((c * N x : ℤ) : ℝ) with hD
  have hmain : ∀ x ∈ P, x ∈ closure A ∧ ∃ y, Tendsto D (𝓝[A] x) (𝓝 y) := fun x hx => by
    have h := B.exists_tendsto_turns B' hlev hC hne hC' hne' hfin θp θq θp' θq' (Z := ∅)
      isClosed_empty (N := N) (c := c) (by rw [union_empty]; exact hN)
      (fun i θ ha hb hG _ => hjump i θ ha hb hG) (fun j θ ha hb hF _ => hjump' j θ ha hb hF)
      hη0 hη hP hPB hPB' x hx (notMem_empty x)
    rw [union_empty] at h
    exact h
  refine ⟨fun x => 2 * π * Complex.I * (extendFrom A D x : ℝ), continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_extendFrom (fun x hx =>
      (hmain x hx).1)
      fun x hx => (hmain x hx).2)), fun x hx => ?_⟩
  obtain ⟨hcl, y, hy⟩ := hmain x hx
  show Complex.exp (2 * π * Complex.I * (extendFrom A D x : ℝ)) = _
  rw [extendFrom_eq hcl hy]
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hE := (B.continuousWithinAt_exp_turn hC hne hη0 θp θq (hPB x hx)).div
    (hlev ▸ B'.continuousWithinAt_exp_turn hC' hne' hη0 θp' θq' (hPB' x hx))
    (Complex.exp_ne_zero _)
  refine tendsto_nhds_unique ?_ (hE.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset) :
    Tendsto _ (𝓝[A] x) _)
  refine Tendsto.congr' ?_ (((show Continuous fun r : ℝ => Complex.exp (2 * π * Complex.I * r) by
    fun_prop).tendsto y).comp hy)
  refine Eventually.of_forall fun z => ?_
  show Complex.exp (2 * π * Complex.I * D z) = _ / _
  rw [← Complex.exp_sub]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(c * N z), ?_⟩
  simp only [hD]
  push_cast
  ring

end LowerFlow.Bands

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
