/-
The value of a capped ball through the exchange of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Motions
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Stages
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Crossing

/-!
# A capped ball through the exchange

The value of a capped ball is carried to the exchanged one. First the first saddle is cancelled
against the cap; without it the middle level may be dropped, and the supports move down and the
second saddle up. With the middle level back the cancellation is undone and, with a level below
the middle instead, the cap is raised to its place. The motion so composed differs from a shift
exchanging the saddles by vertical diffeomorphisms keeping the ball.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsCappedBall.isValue_exchange`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- A path of changes of a ball through admissible balls, straight in one width, carries values. -/
theorem IsValue.transport_of_width {A : Finset ℝ} {B : Set (ℂ × ℝ)}
    {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ : φ '' unitBall = B) {W : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hW : IsDiffeoPath W) {r : ℝ} (hr : 0 < r)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsAdmissible A (W u '' B) ∧
      ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
        ((x, z) ∈ frontier (W u '' B) ↔ (x, a) ∈ frontier (W u '' B)))
    (h : IsValue A (W 0 '' B) (φ.trans (W 0))) : IsValue A (W 1 '' B) (φ.trans (W 1)) := by
  have e : ∀ u, φ.trans (W u) '' unitBall = W u '' B := fun u => by rw [image_trans, hφ]
  have := IsValue.transport (Φ := fun u => φ.trans (W u)) (hW.const_trans φ)
    ⟨fun u hu => (e u).symm ▸ (hgood u hu).1, r, hr, fun u hu => (e u).symm ▸ (hgood u hu).2⟩
    ((e 0).symm ▸ h)
  rwa [e] at this

namespace SaddlePair

variable {X : SaddlePair} {c : Cut} {P : Set (ℂ × ℝ)}

/-- A tangency of a ball moved by a translation near a point comes from one there. -/
theorem isTangency_of_translate {B : Set (ℂ × ℝ)} {ψ M : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {q v : ℂ × ℝ}
    {τ : ℝ} (hψ : ψ '' unitBall = B) (hM : ∀ᶠ p in 𝓝 q, M p = p + v)
    (ht : IsTangency (M '' B) (M q) τ) : IsTangency B q τ := by
  subst hψ
  exact (isTangency_image_translate hM).1 (hM.self_of_nhds ▸ ht)

/-- **The value of a capped ball is carried through the exchange.** -/
theorem IsCappedBall.isValue_exchange (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P)
    (hL : X.IsLoop c.chart) {K : Set ℂ} {C : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hC : X.IsCancellation c P K C) {A : Finset ℝ} (hlev : X.levels ⊆ A)
    (hA : ∀ a ∈ A, a ∈ X.levels ∨ 3 < |(a - X.level) / X.unit|) (hs : IsStraight A P)
    (ha : IsAdmissible A P) {V : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hV : X.IsExchangeShift V)
    {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsValue A P φ) :
    IsValue A (V 1 '' P) (φ.trans (V 1)) := by
  set σ := c.scale / X.unit
  have hσ0 : 0 < σ := hP.scale_pos
  have hσ1 : σ ≤ 1 / 20 := hP.scale_le
  have hu : 0 < |X.unit| := abs_pos.2 X.unit_ne_zero
  obtain ⟨φn, hφn⟩ := isValue_iff.1 h
  have hφ : φ '' unitBall = P := hφn.image_eq
  have hBall : ∀ W : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsBall (W '' P) := fun W => by
    rw [← hφ, ← image_trans]
    exact isBall_image _
  obtain ⟨w, hw, hwP⟩ := hs
  set r := min w (σ / 8 * |X.unit|)
  have hr : 0 < r := lt_min hw (by positivity)
  have hrP : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier P ↔ (x, a) ∈ frontier P) := fun a haA x z hz =>
    hwP a haA x z (hz.trans (min_le_left _ _))
  -- the levels used
  set m := X.level + X.unit * (-1 / 2) with hm
  set A₀ := A.erase X.level
  set A₂ := insert m A
  set A₁ := A₂.erase X.level
  have hrel0 : X.relHeight (0, X.level) = 0 := by simp [relHeight]
  have hrelm : X.relHeight (0, m) = -1 / 2 := by simp [relHeight, hm, X.unit_ne_zero]
  have hfar : ∀ z, 3 * |X.unit| ≤ |z - X.level| → z ≠ X.level ∧ z ≠ m := fun z hz => by
    have h3 := (X.le_abs_sub_level_iff (p := ((0 : ℂ), z))).1 hz
    exact ⟨fun e => by rw [e, hrel0] at h3; norm_num at h3,
      fun e => by rw [e, hrelm] at h3; norm_num at h3⟩
  have hband : ∀ a ∈ A, |X.relHeight (0, a)| < 3 → a = X.level := fun a haA hab => by
    rcases hA a haA with h | h
    · simp only [levels, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd hab (by simp [relHeight, X.unit_ne_zero, neg_div])
      · rfl
      · exact absurd hab (by simp [relHeight, X.unit_ne_zero])
    · exact absurd hab (not_lt.2 h.le)
  have hlevel : X.level ∈ A := hlev (by simp [levels])
  have hmA : m ∉ A := fun h => by
    have := hband m h (by rw [hrelm]; norm_num)
    rw [this] at hrelm
    norm_num [hrel0] at hrelm
  have hsame : ∀ A' ∈ [A, A₀, A₁, A₂], ∀ z, 3 * |X.unit| ≤ |z - X.level| → (z ∈ A' ↔ z ∈ A) := by
    intro A' hA' z hz
    obtain ⟨h1, h2⟩ := hfar z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA'
    rcases hA' with rfl | rfl | rfl | rfl <;> simp [A₀, A₁, A₂, h1, h2]
  have hgood := @X.good_of_sign
  obtain ⟨M, G, ⟨hM, hM0, hMv, hMf⟩, ⟨hG, hG0, hGv, hGf⟩, hMK, hMy, hGr, hGc⟩ :=
    X.exists_motions hC.isCompact hC.disjoint (σ := σ) ⟨hσ0, hσ1⟩
  have hCf : ∀ u p, 3 - σ / 8 ≤ |X.relHeight p| → C u p = p := fun u p hp =>
    hC.eq_self u p fun h => by
      have := abs_of_nonneg (a := X.relHeight p) (by linarith [h.2.1])
      linarith [h.2.2]
  have hcl : IsClosed (X.cancelPieces c K) :=
    (X.isClosed_piece hC.isCompact.isClosed _ _).union
      (X.isClosed_piece ((isCompact_closedBall _ _).image (X.chart 1).continuous).isClosed _ _)
  have hψ : ∀ u, φ.trans (C u) '' unitBall = C u '' P := fun u => by rw [image_trans, hφ]
  -- the cancellation
  have st1 : ∀ u ∈ Icc (0 : ℝ) 1, IsAdmissible A (C u '' P) ∧ ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ),
      |z - a| ≤ r → ((x, z) ∈ frontier (C u '' P) ↔ (x, a) ∈ frontier (C u '' P)) := by
    intro u hu'
    refine hgood (σ := σ) hlev ha ⟨hσ0, by linarith⟩ hr (min_le_right _ _) hrP (hCf u) hcl
      (hC.isConstantOn hP u) (fun z _ => Iff.rfl) (fun a haA hab p hp => ?_)
      fun y τ y' τ' hy hy' ht ht' _ _ hsh => ?_
    · rw [hband a haA hab, hrel0, sub_zero]
      rcases hp with hp | hp
      · exact le_abs.2 (.inl (by linarith [hp.2.1]))
      · exact le_abs.2 (.inr (by linarith [hp.2.2]))
    · rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      · exact mul_pos_of_mul_pos (hC.sign_first hP hu' ht hy).1 (hC.sign_first hP hu' ht' hy').1
      · refine absurd ?_ (fun hm => notMem_uIcc_of_mem_sheet hsh hm hlevel)
        have := mem_uIcc_of_relHeight (X := X) (p := y') (p' := y) (k := 0)
          (by linarith [hy'.2.2]) (by linarith [hy.2.1])
        rwa [mul_zero, add_zero, uIcc_comm] at this
      · refine absurd ?_ (fun hm => notMem_uIcc_of_mem_sheet hsh hm hlevel)
        have := mem_uIcc_of_relHeight (X := X) (p := y) (p' := y') (k := 0)
          (by linarith [hy.2.2]) (by linarith [hy'.2.1])
        rwa [mul_zero, add_zero] at this
      · exact mul_pos_of_mul_pos
          (s := -(X.side * X.unit)) (by linarith [hC.sign_second hP ht hy])
          (by linarith [hC.sign_second hP ht' hy'])
  -- the shift without the middle level
  have st2 : ∀ t ∈ Icc (0 : ℝ) 1, IsAdmissible A₀ ((C 1).trans (M t) '' P) ∧ ∀ a ∈ A₀,
      ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r → ((x, z) ∈ frontier ((C 1).trans (M t) '' P) ↔
        (x, a) ∈ frontier ((C 1).trans (M t) '' P)) := by
    intro t ht
    refine hgood (σ := σ) hlev ha ⟨hσ0, by linarith⟩ hr (min_le_right _ _) hrP
      (fun p hp => by show M t (C 1 p) = p; rw [hCf 1 p hp, hMf t p hp])
      (R := M t '' X.cancelPieces c K) ((M t).toHomeomorph.isClosedMap _ hcl)
      (image_trans _ _ P ▸ X.isConstantOn_image (by linarith) (hMf t) (hMv t)
        (hC.isConstantOn hP 1))
      (hsame A₀ (by simp)) (fun a haA hab => ?_) fun y τ y' τ' hy hy' hty hty' _ _ _ => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 haA
      exact absurd (hband a h2 hab) h1
    · rw [image_trans] at hty hty'
      have key : ∀ {p : ℂ × ℝ} {υ : ℝ}, p ∈ M t '' X.cancelPieces c K →
          IsTangency (M t '' (C 1 '' P)) p υ → X.side * X.unit * υ < 0 := by
        rintro _ υ ⟨q, hq | hq, rfl⟩ hp
        · exact absurd rfl (hC.sign_first hP ⟨zero_le_one, le_rfl⟩
            (isTangency_of_translate (hψ 1) (hMK t ht q hq) hp) hq).2
        · exact hC.sign_second hP (isTangency_of_translate (hψ 1) (hMy t ht q hq) hp) hq
      exact mul_pos_of_mul_pos (s := -(X.side * X.unit)) (by linarith [key hy hty])
        (by linarith [key hy' hty'])
  -- the cancellation undone below
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have st3 : ∀ u ∈ Icc (0 : ℝ) 1, IsAdmissible A ((C u).trans (M 1) '' P) ∧ ∀ a ∈ A,
      ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r → ((x, z) ∈ frontier ((C u).trans (M 1) '' P) ↔
        (x, a) ∈ frontier ((C u).trans (M 1) '' P)) := by
    intro u hu'
    refine hgood (σ := σ) hlev ha ⟨hσ0, by linarith⟩ hr (min_le_right _ _) hrP
      (fun p hp => by show M 1 (C u p) = p; rw [hCf u p hp, hMf 1 p hp])
      (R := M 1 '' X.cancelPieces c K) ((M 1).toHomeomorph.isClosedMap _ hcl)
      (image_trans _ _ P ▸ X.isConstantOn_image (by linarith) (hMf 1) (hMv 1)
        (hC.isConstantOn hP u))
      (fun z _ => Iff.rfl) (fun a haA hab => ?_) fun y τ y' τ' hy hy' hty hty' _ _ hsh => ?_
    · rw [hband a haA hab, hrel0]
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [(hMK 1 h1 q hq).self_of_nhds, X.relHeight_add, sub_zero]
        exact le_abs.2 (.inr (by linarith [hq.2.2]))
      · rw [(hMy 1 h1 q hq).self_of_nhds, X.relHeight_add, sub_zero]
        exact le_abs.2 (.inl (by linarith [hq.2.1]))
    · rw [image_trans] at hty hty'
      have key : ∀ {p : ℂ × ℝ} {υ : ℝ}, p ∈ M 1 '' X.cancelPieces c K →
          IsTangency (M 1 '' (C u '' P)) p υ → (0 < X.side * X.unit * υ ∧ X.relHeight p ≤ 0) ∨
            X.side * X.unit * υ < 0 ∧ 0 ≤ X.relHeight p := by
        rintro _ υ ⟨q, hq | hq, rfl⟩ hp
        · refine .inl ⟨(hC.sign_first hP hu'
            (isTangency_of_translate (hψ u) (hMK 1 h1 q hq) hp) hq).1, ?_⟩
          rw [(hMK 1 h1 q hq).self_of_nhds, X.relHeight_add]
          linarith [hq.2.2]
        · refine .inr ⟨hC.sign_second hP
            (isTangency_of_translate (hψ u) (hMy 1 h1 q hq) hp) hq, ?_⟩
          rw [(hMy 1 h1 q hq).self_of_nhds, X.relHeight_add]
          linarith [hq.2.1]
      rcases key hy hty with ⟨s1, l1⟩ | ⟨s1, l1⟩ <;> rcases key hy' hty' with ⟨s2, l2⟩ | ⟨s2, l2⟩
      · exact mul_pos_of_mul_pos s1 s2
      · refine absurd ?_ (fun hm => notMem_uIcc_of_mem_sheet hsh hm hlevel)
        simpa using mem_uIcc_of_relHeight (X := X) l1 l2
      · refine absurd ?_ (fun hm => notMem_uIcc_of_mem_sheet hsh hm hlevel)
        rw [uIcc_comm]
        simpa using mem_uIcc_of_relHeight (X := X) l2 l1
      · exact mul_pos_of_mul_pos (s := -(X.side * X.unit)) (by linarith) (by linarith)
  -- the cap raised
  set W : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => (M 1).trans (G u) with hW
  have hWv : ∀ u, IsVertical (W u) := fun u => (hMv 1).trans (hGv u)
  have hWf : ∀ u p, 3 - σ / 8 ≤ |X.relHeight p| → W u p = p := fun u p hp => by
    show G u (M 1 p) = p
    rw [hMf 1 p hp, hGf u p hp]
  have hWx : ∀ u, ∀ q ∈ X.piece (X.chart 0 '' closedBall 0 1) 1 2,
      ∀ᶠ p in 𝓝 q, W u p = p + (0, X.unit * -3) := fun u q hq => by
    have hg := hGr u (q + (0, X.unit * (1 * -3)))
      (.inl (by rw [X.relHeight_add]; linarith [hq.2.2]))
    have := eventually_trans_translate (G := G u) (v' := 0)
      (hMK 1 h1 q ⟨hC.box_subset hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      (by simpa using hg)
    simpa [hW] using this
  have hWy : ∀ u, ∀ q ∈ X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1),
      ∀ᶠ p in 𝓝 q, W u p = p + (0, X.unit * 3) := fun u q hq => by
    have hg := hGr u (q + (0, X.unit * (1 * 3))) (.inr (by simpa using hq.1))
    have := eventually_trans_translate (G := G u) (v' := 0) (hMy 1 h1 q hq)
      (by simpa using hg)
    simpa [hW] using this
  have hWc : ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ X.piece (c.chart '' closedBall 0 1) (3 - 2 * σ) (3 - σ),
        ∀ᶠ p in 𝓝 q, W u p = p + (0, X.unit * (-3 + u * 3)) := fun u hu' q hq => by
    have hq' : q ∈ X.piece K (3 / 5) (3 - σ / 2) :=
      ⟨hC.disc_subset hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have := eventually_trans_translate (hMK 1 h1 q hq') (hGc u hu' (q + (0, X.unit * (1 * -3)))
      ⟨by simpa using hC.disc_subset hq.1, by rw [X.relHeight_add]; linarith [hq.2.1],
        by rw [X.relHeight_add]; linarith [hq.2.2]⟩)
    simpa [hW, mul_add] using this
  have hcl' : IsClosed (X.changes c) :=
    (((X.isClosed_piece ((isCompact_closedBall _ _).image (X.chart 0).continuous).isClosed
      _ _).union (X.isClosed_piece ((isCompact_closedBall _ _).image c.chart.continuous).isClosed
      _ _))).union
      (X.isClosed_piece ((isCompact_closedBall _ _).image (X.chart 1).continuous).isClosed _ _)
  have st4 : ∀ A' ∈ [A, A₁, A₂], ∀ u ∈ Icc (0 : ℝ) 1, (X.level ∈ A' → u = 0 ∨ u = 1) →
      IsAdmissible A' (W u '' P) ∧ ∀ a ∈ A', ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
        ((x, z) ∈ frontier (W u '' P) ↔ (x, a) ∈ frontier (W u '' P)) := by
    intro A' hA' u hu' hcap
    have hsub : ∀ a ∈ A', a = m ∨ a ∈ A := fun a haA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA'
      rcases hA' with rfl | rfl | rfl
      · exact .inr haA
      · exact (Finset.mem_insert.1 (Finset.mem_of_mem_erase haA))
      · exact Finset.mem_insert.1 haA
    have hmid : X.level ∈ A' ∨ m ∈ A' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA'
      rcases hA' with rfl | rfl | rfl
      · exact .inl hlevel
      · exact .inr (Finset.mem_erase.2 ⟨fun e => hmA (e.symm ▸ hlevel), Finset.mem_insert_self _ _⟩)
      · exact .inr (Finset.mem_insert_self _ _)
    have hsameA : ∀ z, 3 * |X.unit| ≤ |z - X.level| → (z ∈ A' ↔ z ∈ A) := hsame A' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA' ⊢
      tauto)
    refine hgood (σ := σ) hlev ha ⟨hσ0, by linarith⟩ hr (min_le_right _ _) hrP (hWf u)
      (R := W u '' X.changes c) ((W u).toHomeomorph.isClosedMap _ hcl')
      (X.isConstantOn_image (by linarith) (hWf u) (hWv u) hP.isConstantOn)
      hsameA (fun a haA hab => ?_) fun y τ y' τ' hy hy' hty hty' hyb hyb' hsh => ?_
    · rcases hsub a haA with rfl | h
      · rw [hrelm]
        rintro _ ⟨q, (hq | hq) | hq, rfl⟩
        · rw [(hWx u q hq).self_of_nhds, X.relHeight_add]
          exact le_abs.2 (.inr (by linarith [hq.2.2]))
        · rw [(hWc u hu' q hq).self_of_nhds, X.relHeight_add]
          exact le_abs.2 (.inl (by linarith [hq.2.1, hu'.1]))
        · rw [(hWy u q hq).self_of_nhds, X.relHeight_add]
          exact le_abs.2 (.inl (by linarith [hq.2.1]))
      · rw [hband a h hab, hrel0]
        rintro _ ⟨q, (hq | hq) | hq, rfl⟩
        · rw [(hWx u q hq).self_of_nhds, X.relHeight_add]
          exact le_abs.2 (.inr (by linarith [hq.2.2]))
        · rw [(hWc u hu' q hq).self_of_nhds, X.relHeight_add]
          rcases hcap (hband a h hab ▸ haA) with rfl | rfl
          · exact le_abs.2 (.inr (by linarith [hq.2.2]))
          · exact le_abs.2 (.inl (by linarith [hq.2.1]))
        · rw [(hWy u q hq).self_of_nhds, X.relHeight_add]
          exact le_abs.2 (.inl (by linarith [hq.2.1]))
    · have hP0 : C 0 '' P = P := by rw [funext hC.zero, image_id']
      have hplus : ∀ {q : ℂ × ℝ} {υ : ℝ}, IsTangency P q υ →
          q ∈ X.piece K (3 / 5) (3 - σ / 2) → 0 < X.side * X.unit * υ := fun hq hqK =>
        (hC.sign_first hP ⟨le_rfl, zero_le_one⟩ (hP0.symm ▸ hq) hqK).1
      -- each tangency is on the side of the first saddle, of the cap or of the second saddle
      have key : ∀ {p : ℂ × ℝ} {υ : ℝ}, p ∈ W u '' X.changes c → IsTangency (W u '' P) p υ →
          (0 < X.side * X.unit * υ ∧ (X.relHeight p ≤ -1 ∨ p.1 ∈ c.chart '' closedBall 0 1)) ∨
            X.side * X.unit * υ < 0 ∧ 1 ≤ X.relHeight p ∧
              p.1 ∈ X.chart 1 '' closedBall 0 1 := by
        rintro _ υ ⟨q, (hq | hq) | hq, rfl⟩ hp
        · refine .inl ⟨hplus (isTangency_of_translate hφ (hWx u q hq) hp)
            ⟨hC.box_subset hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, .inl ?_⟩
          rw [(hWx u q hq).self_of_nhds, X.relHeight_add]
          linarith [hq.2.2]
        · refine .inl ⟨hplus (isTangency_of_translate hφ (hWc u hu' q hq) hp)
            ⟨hC.disc_subset hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, .inr ?_⟩
          rw [(hWv u).1]
          exact hq.1
        · refine .inr ⟨hP.sign_second (hC.disjoint.mono_left hC.disc_subset)
            (isTangency_of_translate hφ (hWy u q hq) hp) hq, ?_, ?_⟩
          · rw [(hWy u q hq).self_of_nhds, X.relHeight_add]
            linarith [hq.2.1]
          · rw [(hWv u).1]
            exact hq.1
      -- a tangency of the first kind shares no sheet with one of the second
      have sep : ∀ {p p' : ℂ × ℝ}, |X.relHeight p'| < 3 →
          (X.relHeight p ≤ -1 ∨ p.1 ∈ c.chart '' closedBall 0 1) → 1 ≤ X.relHeight p' →
          p'.1 ∈ X.chart 1 '' closedBall 0 1 → p ∉ sheet A' (W u '' P) p' := by
        intro p p' hp' hp h1' hb hsp
        rcases hp with hp | hp
        · rcases hmid with hl | hl
          · refine notMem_uIcc_of_mem_sheet hsp ?_ hl
            rw [uIcc_comm]
            simpa using mem_uIcc_of_relHeight (X := X) (k := 0) (hp.trans (by norm_num))
              (le_trans (by norm_num) h1')
          · refine notMem_uIcc_of_mem_sheet hsp ?_ hl
            rw [uIcc_comm]
            exact mem_uIcc_of_relHeight (hp.trans (by norm_num)) (le_trans (by norm_num) h1')
        · exact hP.notMem_sheet_cap hL (hWv u) (fun q hq => hWf u q (by linarith))
            (fun q hq => (hWx u q hq).self_of_nhds) hlev hsameA hmid hp hb (by linarith)
            (abs_lt.1 hp').2 hsp
      rcases key hy hty with ⟨s1, l1⟩ | ⟨s1, l1, b1⟩ <;>
        rcases key hy' hty' with ⟨s2, l2⟩ | ⟨s2, l2, b2⟩
      · exact mul_pos_of_mul_pos s1 s2
      · refine absurd ?_ (sep hyb' l1 l2 b2)
        rw [sheet, ← connectedComponentIn_eq hsh]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y', hsh⟩)
      · exact absurd hsh (sep hyb l2 l1 b1)
      · exact mul_pos_of_mul_pos (s := -(X.side * X.unit)) (by linarith) (by linarith)
  -- the values along the stages
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hst : ∀ {A' : Finset ℝ} {S : Set (ℂ × ℝ)}, (∀ a ∈ A', ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier S ↔ (x, a) ∈ frontier S)) → IsStraight A' S := fun hg => ⟨r, hr, hg⟩
  have e0 : φ.trans (C 0) = φ := Diffeomorph.ext fun p => hC.zero (φ p)
  have v1 : IsValue A (C 1 '' P) (φ.trans (C 1)) :=
    IsValue.transport_of_width hφ hC.isDiffeoPath hr st1
      (by rw [e0, funext hC.zero, image_id']; exact h)
  have eM : (C 1).trans (M 0) = C 1 := Diffeomorph.ext fun p => hM0 (C 1 p)
  have v2 : IsValue A₀ (C 1 '' P) (φ.trans (C 1)) :=
    v1.change_levels (hBall _) Finset.Subset.rfl (Finset.erase_subset _ _) (hst (st1 1 h1).2)
      (st1 1 h1).1 (eM ▸ (st2 0 h0).1) (st1 1 h1).1
  have v3 : IsValue A₀ ((C 1).trans (M 1) '' P) (φ.trans ((C 1).trans (M 1))) :=
    IsValue.transport_of_width hφ (W := fun t => (C 1).trans (M t)) (hM.const_trans (C 1)) hr st2
      (by show IsValue A₀ ((C 1).trans (M 0) '' P) (φ.trans ((C 1).trans (M 0))); rwa [eM])
  have v4 : IsValue A ((C 1).trans (M 1) '' P) (φ.trans ((C 1).trans (M 1))) :=
    v3.change_levels (hBall _) (Finset.erase_subset _ _) Finset.Subset.rfl (hst (st3 1 h1).2)
      (st2 1 h1).1 (st3 1 h1).1 (st3 1 h1).1
  have v5 : IsValue A ((C (1 - 1)).trans (M 1) '' P) (φ.trans ((C (1 - 1)).trans (M 1))) :=
    IsValue.transport_of_width hφ (W := fun u => (C (1 - u)).trans (M 1))
      ((hC.isDiffeoPath.reparam (contDiff_const.sub contDiff_id)).trans_const _) hr
      (fun u hu' => st3 (1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)
      (by simpa using v4)
  have eW : (C (1 - 1)).trans (M 1) = W 0 := Diffeomorph.ext fun p => by
    show M 1 (C (1 - 1) p) = G 0 (M 1 p)
    rw [sub_self, hC.zero, hG0]
  rw [eW] at v5
  have v6 : IsValue A₁ (W 0 '' P) (φ.trans (W 0)) :=
    v5.change_levels (hBall _) (Finset.subset_insert m A) (Finset.erase_subset _ _)
      (hst (st4 A₂ (by simp) 0 h0 fun _ => .inl rfl).2)
      (st4 A (by simp) 0 h0 fun _ => .inl rfl).1 (st4 A₁ (by simp) 0 h0 fun _ => .inl rfl).1
      (st4 A₂ (by simp) 0 h0 fun _ => .inl rfl).1
  have v7 : IsValue A₁ (W 1 '' P) (φ.trans (W 1)) :=
    IsValue.transport_of_width hφ (W := W) (hG.const_trans (M 1)) hr
      (fun u hu' => st4 A₁ (by simp) u hu' fun hl => absurd rfl (Finset.mem_erase.1 hl).1) v6
  have v8 : IsValue A (W 1 '' P) (φ.trans (W 1)) :=
    v7.change_levels (hBall _) (Finset.erase_subset _ _) (Finset.subset_insert m A)
      (hst (st4 A₂ (by simp) 1 h1 fun _ => .inr rfl).2)
      (st4 A₁ (by simp) 1 h1 fun _ => .inr rfl).1 (st4 A (by simp) 1 h1 fun _ => .inr rfl).1
      (st4 A₂ (by simp) 1 h1 fun _ => .inr rfl).1
  -- the composed motion and the shift
  have hVv : IsVertical (V 1) := ⟨hV.fst_eq 1, hV.strictMono 1⟩
  have hVf : ∀ p, 14 / 5 ≤ |X.relHeight p| → V 1 p = p := fun p hp => hV.eq_self 1 p (.inr hp)
  have hVs : ∀ {p : ℂ × ℝ}, p = (p.1, X.level + X.unit * X.relHeight p) := fun {p} => by
    refine Prod.ext rfl ?_
    show p.2 = _
    rw [relHeight, mul_div_cancel₀ _ X.unit_ne_zero]
    ring
  have hWV : ∀ p ∈ X.changes c, W 1 p = V 1 p := by
    rintro p ((hp | hp) | hp)
    · rw [(hWx 1 p hp).self_of_nhds]
      conv_rhs => rw [hVs (p := p), hV.shift_first 1 h1 p.1 hp.1 _ hp.2]
      conv_lhs => rw [hVs (p := p)]
      ext <;> simp
      ring
    · rw [(hWc 1 h1 p hp).self_of_nhds, hVf p (le_abs.2 (.inl (by linarith [hp.2.1])))]
      simp
    · rw [(hWy 1 p hp).self_of_nhds]
      conv_rhs => rw [hVs (p := p), hV.shift_second 1 h1 p.1 hp.1 _ hp.2]
      conv_lhs => rw [hVs (p := p)]
      ext <;> simp
      ring
  have hout : ∀ p : ℂ × ℝ, p.2 ∉ {z | |(z - X.level) / X.unit| < 7 / 2} →
      (W 1).trans (V 1).symm p = p := fun p hp => by
    have hp' : 7 / 2 ≤ |X.relHeight p| := not_lt.1 hp
    show (V 1).symm (W 1 p) = p
    rw [hWf 1 p (by linarith)]
    conv_lhs => rw [← hVf p (by linarith)]
    exact (V 1).symm_apply_apply p
  have hfix : ∀ p ∈ X.changes c, (W 1).trans (V 1).symm p = p := fun p hp => by
    show (V 1).symm (W 1 p) = p
    rw [hWV p hp, (V 1).symm_apply_apply]
  have hord : ({z | |(z - X.level) / X.unit| < 7 / 2} : Set ℝ).OrdConnected :=
    ⟨fun a ha b hb z hz => by
      show |X.relHeight ((0 : ℂ), z)| < 7 / 2
      refine abs_lt.2 ?_
      have := X.relHeight_mem_uIcc (v := 0) (Icc_subset_uIcc hz)
      obtain ⟨h1', h2'⟩ := abs_lt.1 (show |X.relHeight ((0 : ℂ), a)| < 7 / 2 from ha)
      obtain ⟨h3', h4'⟩ := abs_lt.1 (show |X.relHeight ((0 : ℂ), b)| < 7 / 2 from hb)
      rcases mem_uIcc.1 this with h | h <;> constructor <;> linarith [h.1, h.2]⟩
  have hm' : MarkingEquiv φ (φ.trans ((W 1).trans (V 1).symm)) :=
    IsConstantOn.markingEquiv_trans hφ hord hP.isConstantOn ((hWv 1).trans hVv.symm) hout hfix
  have hm'' : MarkingEquiv (φ.trans (W 1)) (φ.trans (V 1)) :=
    (MarkingEquiv.of_eqOn fun p _ => ((V 1).apply_symm_apply (W 1 (φ p))).symm).trans
      (hm'.comp_left (V 1)).symm
  have himg : W 1 '' P = V 1 '' P := by
    rw [← hφ, ← image_trans, ← image_trans]
    exact hm''.image_eq
  rw [himg] at v8
  exact v8.congr hm''

end SaddlePair

end HandleCalculus.Gamma4

end
