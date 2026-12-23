/-
The pieces of tubes across a birth on one side of the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.KeptNode
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.LinearIndex
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Moving

/-!
# Births on one side of the level

A birth of a pair of indices zero and one below the level, or of indices three and four above an
upper cut, keeps the level, the side and, up to shrinking, the tubes.  The corner keeps its side and
gets a new upper cut with the new zeros on the right side of it, so some pieces of the tubes after
the birth are carried from those before it.

## Main results

* `HandleCalculus.Trisect.IsTubedTriple.exists_shrink`: shrunk tubes.
* `HandleCalculus.Trisect.IsTubedTriple.exists_of_upper`: a field with the same corner.
* `HandleCalculus.Trisect.IsTubedTriple.exists_birth_side`: the births of indices zero and three.
-/

noncomputable section

open Set Filter Function Metric Canon Bridge.HeegaardStable HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {X Y : M → EuclideanSpace ℝ (Fin 4)}
  {φ χ : ℝ → M → M} {f g : M → ℝ} {N : Node M} {T : Fin 3 → Set M}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The tubes of a node may be shrunk. -/
theorem IsTubedTriple.exists_shrink (hN : IsFieldNode X φ N)
    (hT : IsTubedTriple X φ N.cut N.tube T) {l : ℝ} (hl : 0 < l) (h : l ≤ 1)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ T', IsTubedTriple X φ N.cut (N.shrink l).tube T' ∧ IsCarried o T T' := by
  obtain ⟨-, N', κ, S, g, U, ν, v, -, -, -, -, -, -, hb, -⟩ := id hT
  have hA := hb.1
  set ρ : ℝ → ℝ := fun u => 1 - (1 - l) * Real.smoothTransition u
  have hρ : ∀ u, 0 < ρ u ∧ ρ u ≤ 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [ρ] <;> nlinarith
  have hρs : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  set H : ℝ → Fin N.count → ℝ × ℂ → M := fun u i p => N.tube i (p.1, shrinkDisc (ρ u) p.2)
  have hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2 := fun i => by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℝ × ℂ => shrinkDisc (ρ q.1) q.2.2 := fun q =>
      (contDiffAt_shrinkDisc (q := (ρ q.1, q.2.2))
        (pow_le_one₀ (hρ q.1).1.le (hρ q.1).2)).contMDiffAt.comp q
          ((hρs.contMDiff.comp contMDiff_fst).prodMk_space
            (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
    exact (hN.isTubeSystem.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk h2)
  have hHt : ∀ u, IsTubeSystem {x | N.cut x = 0} (H u) := fun u =>
    hN.isTubeSystem.comp_normal (contDiff_shrinkDisc (hρ u).1.le (hρ u).2)
      (shrinkDisc_injective (hρ u).1 (hρ u).2) (fderiv_shrinkDisc_injective (hρ u).1 (hρ u).2)
  have e0 : H 0 = N.tube := by
    funext i p
    simp [H, ρ, shrinkDisc_one]
  have e1 : H 1 = (N.shrink l).tube := by
    funext i p
    simp [H, ρ, Node.shrink]
  obtain ⟨T', hT', hc⟩ := IsTubedTriple.exists_moving (W := fun _ => X) (φ := fun _ => φ)
    (h := N.cut) (k := v) ((hA.flow ()).contMDiff_field.comp contMDiff_snd)
    (fun _ _ => hA.flow ()) (fun _ _ => hA.cut_level.isFlowCut ())
    (fun _ _ => hA.cut_top.isFlowCut ()) (fun _ _ _ _ => Iff.rfl)
    (fun p i hp => ⟨hA.level_neg_iff () p i hp, hA.top_neg_iff () p i hp⟩) hH hHt
    (fun u _ x hx => by
      obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (twoSet_subset_core hN hx)
      obtain rfl : w = 0 := hw
      exact mem_iUnion.2 ⟨i, (s, 0), ⟨trivial, mem_ball_self (by norm_num)⟩,
        by simp [H, shrinkDisc]⟩) (T := T) (by rw [e0]; exact hT) o
  exact ⟨T', e1 ▸ hT', hc⟩

/-- Pieces of tubes are carried to those of another field with a node with these tubes, if for
each corner some upper cut serves both fields. -/
theorem IsTubedTriple.exists_of_upper {Q : Node M}
    (hT : IsTubedTriple X φ Q.cut Q.tube T) (hQ : IsFieldNode Y χ Q)
    (hflow : IsConvergentFlow Y χ)
    (hupper : ∀ A : Corner M, A.IsOf X φ → A.level = Q.cut → ∃ w,
      (Corner.mk A.level A.side w).IsOf X φ ∧ IsFlowCut Y w ∧
        ∀ p i, IsLinearZero Y p i → (w p < 0 ↔ i ≤ 2)) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ T', IsTubedTriple Y χ Q.cut Q.tube T' ∧ IsCarried o T T' := by
  obtain ⟨-, N', κ, S, g, U, ν, v, hN', hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  obtain ⟨w, hw, hwY, hwneg⟩ := hupper _ hb.1 rfl
  have hw' : (Corner.mk Q.cut ν w).IsOf Y χ :=
    { flow := fun _ => hflow
      cut_level := isCutFamily_const hflow.contMDiff_field hQ.isFlowCut
      rated_side := isRatedFamily_const hflow.contMDiff_field (hb.1.rated_side.contMDiff ())
      cut_top := isCutFamily_const hflow.contMDiff_field hwY
      level_neg_iff := fun _ => hQ.neg_iff
      top_neg_iff := fun _ => hwneg
      indep := hb.1.indep
      top_pos := hw.top_pos }
  obtain ⟨δ₀, hδ₀, hex⟩ := hw.exists_isBuilt
  obtain ⟨η, -, hX⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
  obtain ⟨δ₁, hδ₁, hex'⟩ := hw'.exists_isBuilt
  obtain ⟨η', -, hY⟩ := hex' δ₁ ⟨hδ₁, le_rfl⟩
  refine ⟨_, ⟨fun x hx => ?_, N', κ, S, g, U, ν, w, hN', hκ, hS, hSt, hg, hU, hY, hν⟩,
    (hb.isCarried_upper hX o).trans (hX.isCarried_fields hY o)⟩
  obtain ⟨i, ⟨s, u⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 (twoSet_subset_core hQ hx)
  obtain rfl : u = 0 := hu
  exact mem_iUnion.2 ⟨i, (s, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, rfl⟩

variable {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
  (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g) (hX : IsPseudoGradient f X)
  (hY : IsPseudoGradient g Y) (hb : IsBirth (n := 3) f g j a c ψ)
  (hlX : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hlY : ∀ p, Y p = 0 → ∃ i, IsLinearZero Y p i)
  (hout : ∀ x ∉ ψ.source, Y x = X x)

include hf hg hX hY hb hlX hlY hout in
omit [CompactSpace M] in
/-- Off the chart of a birth the zeros keep their indices. -/
theorem isLinearZero_iff_of_notMem {p : M} (hp : p ∉ ψ.source) (i : ℕ) :
    IsLinearZero Y p i ↔ IsLinearZero X p i := by
  have e := chartHessian_congr (n := 3) (hb.eventuallyEq_of_notMem hp)
  have key : ∀ {i' i'' : ℕ}, IsLinearZero X p i' → IsLinearZero Y p i'' → i'' = i' := by
    intro i' i'' hi' hi''
    obtain ⟨k, A, hk, rfl, hA⟩ := exists_index_eq hf hX hi'
    exact index_eq_of_chartHessian hg.1 hY hi'' hk fun v => by rw [e, hA]
  constructor
  · intro hi
    obtain ⟨i', hi'⟩ := hlX p (by rw [← hout p hp]; exact hi.field_eq_zero)
    exact key hi' hi ▸ hi'
  · intro hi
    obtain ⟨i'', hi''⟩ := hlY p (by rw [hout p hp]; exact hi.field_eq_zero)
    exact key hi hi'' ▸ hi''

include hg hY hb in
omit [CompactSpace M] [T2Space M] in
/-- The indices in the chart of a birth are those of the pair. -/
theorem index_of_mem_source {p : M} (hp : p ∈ ψ.source) {i : ℕ} (hi : IsLinearZero Y p i) :
    i = j ∨ i = j + 1 := by
  have hu : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ p = ψ.symm (BirthModel.axisPoint 3 u) := by
    rcases (hb.isCriticalPoint_iff hg.1 hp).1
      (isCriticalPoint_of_field_eq_zero hY hi.field_eq_zero) with e | e
    · exact ⟨1, .inl rfl, by rw [← e, ψ.left_inv hp]⟩
    · exact ⟨-1, .inr rfl, by rw [← e, ψ.left_inv hp]⟩
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨-, A, hA⟩ := hb.exists_chartHessian_eq hg.1 hu
  have := hb.le
  have h := index_eq_of_chartHessian hg.1 hY hi (by split_ifs <;> omega) hA
  split_ifs at h
  exacts [.inl h, .inr h]

include hf hg hX hY hb hout in
/-- **Births of indices zero and three.**  Some pieces of the tubes of a node after a birth below
its level, or above it and an upper cut, are carried from those of the tubes before it. -/
theorem IsTubedTriple.exists_birth_side (hN : IsFieldNode X φ N) (hYg : IsGenericField Y)
    (hside : (j = 0 ∧ closure ψ.source ⊆ N.low) ∨ (j = 3 ∧ ∃ k, IsFlowCut X k ∧
      (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧
      closure ψ.source ⊆ {x | 0 < N.cut x ∧ 0 < k x}))
    (hcut : IsFlowCut Y N.cut) (hneg : ∀ p i, IsLinearZero Y p i → (N.cut p < 0 ↔ i ≤ 1))
    (hT : IsTubedTriple X φ N.cut N.tube T) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ φY NY, IsFieldNode Y φY NY ∧
      ∃ TY, IsTubedTriple Y φY NY.cut NY.tube TY ∧ IsCarried o T TY := by
  obtain ⟨-, χ, Q, hQ⟩ := hYg
  have hlX := hN.isLinearZero
  have hlY := hQ.isLinearZero
  have hold : ∀ {p : M}, p ∉ ψ.source → ∀ i, IsLinearZero Y p i ↔ IsLinearZero X p i :=
    fun hp => isLinearZero_iff_of_notMem hf hg hX hY hb hlX hlY hout hp
  have hflow := isConvergentFlow_of_isPseudoGradient hg hY hQ.isFlow hlY
  have hcl : ∀ {x : M}, x ∈ ψ.source → x ∈ closure ψ.source := fun hx => subset_closure hx
  rcases hside with ⟨rfl, hlow⟩ | ⟨rfl, k, hk, hkneg, hhigh⟩
  · -- below the level
    have hoff : ∀ {x : M}, 0 ≤ N.cut x → x ∉ ψ.source := fun {x} hx hxs =>
      (hlow (hcl hxs)).not_ge hx
    have h2 : ∀ p, IsLinearZero Y p 2 ↔ IsLinearZero X p 2 := fun p => by
      by_cases hp : p ∈ ψ.source
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · exact absurd ((hneg p 2 h).1 (hlow (hcl hp))) (by norm_num)
        · exact absurd ((hN.neg_iff p 2 h).1 (hlow (hcl hp))) (by norm_num)
      · exact hold hp 2
    obtain ⟨l, hl, hl1, hR⟩ := hN.exists_shrink_of_eqOn hQ.isFlow hQ.contMDiff_field hlY hcut hneg
      hQ.noConnection h2 (isOpen_lt continuous_const hN.isFlowCut.contMDiff.continuous)
      (fun q hq => (hN.isFlowCut.ne_zero_of_field_eq_zero hq.field_eq_zero).lt_or_gt.resolve_left
        fun h => absurd ((hN.neg_iff q 2 hq).1 h) (by norm_num))
      (fun x (hx : 0 < N.cut x) => ⟨hx, hout x (hoff hx.le)⟩)
      fun x _ t _ ht => hout _ (hoff ht)
    obtain ⟨T₁, hT₁, hc₁⟩ := hT.exists_shrink hN hl hl1.le o
    suffices hupper : ∀ A : Corner M, A.IsOf X φ → A.level = N.cut → ∃ w,
        (Corner.mk A.level A.side w).IsOf X φ ∧ IsFlowCut Y w ∧
          ∀ p i, IsLinearZero Y p i → (w p < 0 ↔ i ≤ 2) by
      obtain ⟨T₂, hT₂, hc₂⟩ :=
        IsTubedTriple.exists_of_upper (Q := N.shrink l) hT₁ hR hflow hupper o
      exact ⟨χ, _, hR, T₂, hT₂, hc₁.trans hc₂⟩
    intro A hA hAh
    obtain ⟨e, he, hle⟩ : ∃ e, 0 < e ∧ ∀ x ∈ closure ψ.source, N.cut x + e < 0 := by
      rcases (closure ψ.source).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, by simp [h0]⟩
      · obtain ⟨x₀, hx₀, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn h0
          hN.isFlowCut.contMDiff.continuous.continuousOn
        refine ⟨-N.cut x₀ / 2, by linarith [show N.cut x₀ < 0 from hlow hx₀], fun x hx => ?_⟩
        linarith [show N.cut x ≤ N.cut x₀ from hmax hx, show N.cut x₀ < 0 from hlow hx₀]
    have hf' := hA.flow ()
    obtain ⟨b, hb0, hbe, hb'⟩ : ∃ b, 0 < b ∧ b < e ∧ IsFlowCut X (fun x => A.level x + b * 1) ∧
        ∀ x, X x = 0 → (A.level x + b * 1 < 0 ↔ A.level x < 0) := by
      obtain ⟨b, hb, hbI⟩ := (((hA.cut_level.eventually_add_mul
        (isRatedFamily_const hf'.contMDiff_field (u := fun _ => 1) contMDiff_const)
        fun _ => hf'.isFlow).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT he)).exists
      exact ⟨b, hbI.1, hbI.2, hb ()⟩
    obtain ⟨η, hη, hηI⟩ := (((hA.cut_top).eventually_roundMin
      (isCutFamily_const hf'.contMDiff_field hb'.1) fun _ => hf'.isFlow).and
        (Ioo_mem_nhdsGT hb0)).exists
    obtain ⟨hwX, hwz⟩ := hη ()
    have hwneg : ∀ {x : M}, x ∈ ψ.source → roundMin η (A.upper x) (A.level x + b * 1) < 0 :=
      fun {x} hx => (roundMin_le_right hηI.1).trans_lt (by
        have := hle x (hcl hx)
        rw [hAh, mul_one]
        exact lt_trans (by show N.cut x + b < N.cut x + e; linarith) this)
    have hwn : ∀ p i, IsLinearZero X p i →
        (roundMin η (A.upper p) (A.level p + b * 1) < 0 ↔ i ≤ 2) := fun p i hp => by
      rw [hwz p hp.field_eq_zero, hA.top_neg_iff () p i hp, hb'.2 p hp.field_eq_zero,
        hA.level_neg_iff () p i hp]
      omega
    refine ⟨fun x => roundMin η (A.upper x) (A.level x + b * 1),
      { flow := hA.flow
        cut_level := hA.cut_level
        rated_side := hA.rated_side
        cut_top := isCutFamily_const hf'.contMDiff_field hwX
        level_neg_iff := hA.level_neg_iff
        top_neg_iff := fun _ => hwn
        indep := hA.indep
        top_pos := fun _ x hx hx' => roundMin_pos_left hηI.1 (hA.top_pos () x hx hx')
          (by show η < A.level x + b * 1; rw [show A.level x = 0 from hx]; linarith [hηI.2]) },
      ⟨hwX.contMDiff, fun x hx => ?_⟩, fun p i hp => ?_⟩
    · rw [hout x fun hxs => (hwneg hxs).ne hx]
      exact hwX.pos x hx
    · by_cases hps : p ∈ ψ.source
      · refine iff_of_true (hwneg hps) ?_
        exact ((hneg p i hp).1 (hlow (hcl hps))).trans one_le_two
      · exact hwn p i ((hold hps i).1 hp)
  · -- above an upper cut
    have hoff : ∀ {x : M}, k x ≤ 0 → x ∉ ψ.source := fun {x} hx hxs =>
      (hhigh (hcl hxs)).2.not_ge hx
    have hnew : ∀ {p : M}, p ∈ ψ.source → ∀ i, IsLinearZero Y p i → 3 ≤ i := fun hp i hi => by
      rcases index_of_mem_source hg hY hb hp hi with rfl | rfl <;> norm_num
    have h2 : ∀ p, IsLinearZero Y p 2 ↔ IsLinearZero X p 2 := fun p => by
      by_cases hp : p ∈ ψ.source
      · exact iff_of_false (fun h => absurd (hnew hp 2 h) (by norm_num)) fun h =>
          hoff ((hkneg p 2 h).2 le_rfl).le hp
      · exact hold hp 2
    have hmono : ∀ x, k x < 0 → ∀ t ≤ 0, k (φ t x) < 0 := fun x hx t ht => by
      by_contra hn
      rcases ht.eq_or_lt with rfl | ht
      · rw [hN.isFlow.map_zero] at hn
        exact hn hx
      · have := hk.pos_of_lt hN.isFlow (not_lt.1 hn) ht
        rw [hN.isFlow.map_zero] at this
        exact hx.not_gt this
    obtain ⟨l, hl, hl1, hR⟩ := hN.exists_shrink_of_eqOn hQ.isFlow hQ.contMDiff_field hlY hcut hneg
      hQ.noConnection h2 ((isOpen_lt continuous_const hN.isFlowCut.contMDiff.continuous).inter
        (isOpen_lt hk.contMDiff.continuous continuous_const))
      (fun q hq => ⟨(hN.isFlowCut.ne_zero_of_field_eq_zero hq.field_eq_zero).lt_or_gt.resolve_left
        fun h => absurd ((hN.neg_iff q 2 hq).1 h) (by norm_num), (hkneg q 2 hq).2 le_rfl⟩)
      (fun x hx => ⟨hx.1, hout x (hoff (le_of_lt hx.2))⟩)
      fun x hx t ht _ => hout _ (hoff (hmono x hx.2 t ht).le)
    obtain ⟨T₁, hT₁, hc₁⟩ := hT.exists_shrink hN hl hl1.le o
    suffices hupper : ∀ A : Corner M, A.IsOf X φ → A.level = N.cut → ∃ w,
        (Corner.mk A.level A.side w).IsOf X φ ∧ IsFlowCut Y w ∧
          ∀ p i, IsLinearZero Y p i → (w p < 0 ↔ i ≤ 2) by
      obtain ⟨T₂, hT₂, hc₂⟩ :=
        IsTubedTriple.exists_of_upper (Q := N.shrink l) hT₁ hR hflow hupper o
      exact ⟨χ, _, hR, T₂, hT₂, hc₁.trans hc₂⟩
    intro A hA hAh
    have hf' := hA.flow ()
    obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Unit) hf' hA.cut_level hA.rated_side
      hA.level_neg_iff hk hkneg hA.indep fun _ y q hy hq ht => hA.side_neg hy hq ht
    have hS' := hS (max S 0) (le_max_left _ _)
    refine ⟨fun x => k (φ (max S 0) x), hS', ?_, fun p i hp => ?_⟩
    all_goals
      have hwpos : ∀ {x : M}, x ∈ ψ.source → 0 < k (φ (max S 0) x) := fun {x} hx => by
        have h0 : 0 < k x := (hhigh (hcl hx)).2
        rcases (le_max_right S 0).eq_or_lt with e | e
        · rwa [← e, hf'.isFlow.map_zero]
        · exact hk.pos_of_lt hf'.isFlow (s := 0) (by rw [hf'.isFlow.map_zero]; exact h0.le) e
    · have hw := hS'.cut_top.isFlowCut ()
      refine ⟨hw.contMDiff, fun x hx => ?_⟩
      rw [hout x fun hxs => (hwpos hxs).ne' hx]
      exact hw.pos x hx
    · by_cases hps : p ∈ ψ.source
      · exact iff_of_false (hwpos hps).not_gt (by have := hnew hps i hp; omega)
      · exact hS'.top_neg_iff () p i ((hold hps i).1 hp)

end HandleCalculus.Trisect

end
