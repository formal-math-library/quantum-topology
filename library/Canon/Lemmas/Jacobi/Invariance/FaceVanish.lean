/-
Faces of the compactified configurations on which the form vanishes.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceEdge
import Canon.Lemmas.Jacobi.Invariance.FaceKernel
import Canon.Lemmas.Jacobi.Invariance.PairForm

/-!
# Faces on which the form vanishes

The form on a face vanishes where a direction of the face moves the differences of the ends of
the edges inside the collision only along themselves, as when these edges leave the colliding
vertices disconnected or one of the trivalent vertices meets at most one of them, and when two
edges have the same ends.

## Main results

* `Jacobi.Invariance.Face.density_eq_zero_of_kernel`
* `Jacobi.Invariance.Face.density_eq_zero_of_closed`
* `Jacobi.Invariance.Face.density_eq_zero_of_two_outer`
* `Jacobi.Invariance.Face.density_eq_zero_of_double`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

namespace Face

variable (F : Face t s) (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))

theorem edgeDiff_pair (h : HalfEdge (Fin t) (Fin s)) (q : ℝ × Config t s) :
    F.edgeDiff V D (D.pair h) q = -F.edgeDiff V D h q := by
  simp only [edgeDiff, D.pair_pair]
  by_cases hA : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
  · rw [if_pos hA, if_pos ⟨hA.2, hA.1⟩, ← map_neg, neg_sub]
  · rw [if_neg hA, if_neg fun h' => hA ⟨h'.2, h'.1⟩, neg_sub]

theorem fderiv_edgeDiff_pair (h : HalfEdge (Fin t) (Fin s)) (q : ℝ × Config t s) :
    fderiv ℝ (F.edgeDiff V D (D.pair h)) q = -fderiv ℝ (F.edgeDiff V D h) q := by
  rw [funext (F.edgeDiff_pair V D h)]
  exact fderiv_neg

/-- The difference of the ends of an edge at the centre of the variation. -/
theorem edgeDiff_center (h : HalfEdge (Fin t) (Fin s)) (c : Config t s) :
    F.edgeDiff V D h (u₀, c) = F.restDiff (Γ.curve u₀) D h c := by
  have hm : V.move u₀ = id := funext V.move_center
  by_cases hI : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
  · simp [edgeDiff, restDiff, Inside, hm, hI.1, hI.2]
  · simp [edgeDiff, restDiff, Inside, hm, hI]

variable {F}

theorem baseParam_of_scale_eq {c c' : Config t s} (h : F.scale 0 c' = F.scale 0 c) :
    F.baseParam c' = F.baseParam c := by
  rw [← F.baseParam_scale 0 c', h, baseParam_scale]

theorem collapsed_of_scale_eq (γ : ℝ → Space) {c c' : Config t s} (h : F.scale 0 c' = F.scale 0 c)
    (v : Fin t ⊕ Fin s) : F.collapsed γ c' v = F.collapsed γ c v := by
  rw [← F.collapsed_scale γ 0 c', h, collapsed_scale]

variable {ρ : Config t s → ℝ}

variable {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)

/-- The form vanishes where a motion keeps the gauge and moves every difference of the ends of
an edge along itself. -/
theorem density_eq_zero_of_motion {K : Config t s} (hK : K ≠ 0) {c : Config t s}
    (hρK : fderiv ℝ ρ c K = 0)
    (hmove : ∀ h, ∃ κ : ℝ, HasDerivAt (fun r : ℝ => F.edgeDiff V D h (u₀, c + r • K))
      (κ • F.edgeDiff V D h (u₀, c)) 0) :
    F.density V D hT ρ c = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, configBasis.repr K a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK (configBasis.repr.map_eq_zero_iff.1 (Finsupp.ext hall))
  refine mul_eq_zero_of_right _
    (Convergence.pairForm_eq_zero_of_radial _ _ _ _ _ (fun b => configBasis.repr K b) ha
      fun h _ => ?_)
  have hsum : ∑ b, configBasis.repr K b • (fderiv ℝ ρ c (configBasis b), configBasis b) =
      ((0 : ℝ), K) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, ← hρK]
      conv_rhs => rw [← configBasis.sum_repr K]
      simp only [map_sum, map_smul, Prod.smul_fst]
    · rw [Prod.snd_sum]
      exact configBasis.sum_repr K
  rw [hsum]
  obtain ⟨κ, hκ⟩ := hmove h
  have h1 : HasDerivAt (fun r : ℝ => ((u₀, c) : ℝ × Config t s) + r • ((0 : ℝ), K))
      ((0 : ℝ), K) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), K)).const_add
      ((u₀, c) : ℝ × Config t s)
  have h2 := ((F.contDiff_edgeDiff (V := V) (D := D) h).differentiable (by simp)
    (u₀, c)).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun r : ℝ => ((u₀, c) : ℝ × Config t s) + r • ((0 : ℝ), K)) (0 : ℝ) h1 (by simp)
  exact ⟨κ, h2.unique (hκ.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp))⟩

/-- **The form vanishes where the screen has a motion, other than scaling, that moves the
differences inside the collision only along themselves.** -/
theorem density_eq_zero_of_kernel (hρ : F.IsGauge (Γ.curve u₀) ρ) {c : Config t s}
    (hc : c ∈ F.domain (Γ.curve u₀)) {c' : Config t s} (hsame : F.scale 0 c' = F.scale 0 c)
    (hne : ∀ μ : ℝ, c' ≠ F.scale μ c)
    (hin : ∀ h, Diagram.vertexOf h ∈ F.A → Diagram.vertexOf (D.pair h) ∈ F.A →
      ∃ κ : ℝ, F.screen (Γ.curve u₀) c' (Diagram.vertexOf (D.pair h)) -
          F.screen (Γ.curve u₀) c' (Diagram.vertexOf h) =
        κ • (F.screen (Γ.curve u₀) c (Diagram.vertexOf (D.pair h)) -
          F.screen (Γ.curve u₀) c (Diagram.vertexOf h))) :
    F.density V D hT ρ c = 0 := by
  set k := fderiv ℝ ρ c (c' - F.scale 0 c)
  set K : Config t s := (c' - F.scale 0 c) - k • (c - F.scale 0 c) with hKdef
  have hρK : fderiv ℝ ρ c K = 0 := by
    rw [hKdef, map_sub, map_smul, show fderiv ℝ ρ c (c - F.scale 0 c) = 1 from
        IsGauge.fderiv_euler F hρ hc, smul_eq_mul, mul_one, sub_self]
  have hK : K ≠ 0 := fun h0 => hne k (by
    rw [hKdef, sub_eq_zero, sub_eq_iff_eq_add] at h0
    rw [h0]
    refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
    · by_cases h : Sum.inr l ∈ F.moving <;> simp [scale, h]
    · by_cases h : Sum.inl i ∈ F.moving <;> simp [scale, h])
  have hline : ∀ r : ℝ, F.scale 0 (c + r • K) = F.scale 0 c := fun r => by
    simp only [← scaleMap_apply, hKdef, map_add, map_smul, map_sub]
    simp [scaleMap_apply, scale_scale, hsame]
  have hscr : ∀ (r : ℝ) v, F.screen (Γ.curve u₀) (c + r • K) v =
      F.screen (Γ.curve u₀) c v + r • (F.screen (Γ.curve u₀) c' v -
        k • F.screen (Γ.curve u₀) c v) := fun r v => by
    have hb := baseParam_of_scale_eq (hline r)
    have hb' := baseParam_of_scale_eq hsame
    by_cases hv : v ∈ F.moving
    · simp only [screen, if_pos hv, hb, hb']
      rcases v with i | l
      · simp [hKdef, scale, hv]
      · simp [hKdef, scale, hv, add_smul, sub_smul, mul_smul, smul_sub]
    · simp [screen, hv]
  refine density_eq_zero_of_motion V D hT hK hρK fun h => ?_
  by_cases hA : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
  · have hI : F.Inside D h := hA
    obtain ⟨κ, hκ⟩ := hin h hA.1 hA.2
    have h3 : HasDerivAt (fun r : ℝ => (1 + r * (κ - k)) • F.edgeDiff V D h (u₀, c))
        ((κ - k) • F.edgeDiff V D h (u₀, c)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (κ - k)).const_add 1).smul_const
        (F.edgeDiff V D h (u₀, c)))
    refine ⟨κ - k, h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)⟩
    simp only [edgeDiff_center, restDiff, if_pos hI, hscr]
    linear_combination (norm := module) r • hκ
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    refine (hasDerivAt_const (0 : ℝ) (F.edgeDiff V D h (u₀, c))).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    simp only [edgeDiff_center, restDiff, if_neg (show ¬F.Inside D h from hA),
      collapsed_of_scale_eq (Γ.curve u₀) (hline r)]

/-- A translation of a part of the collision. -/
theorem exists_translate (c : Config t s) {C : Finset (Fin t ⊕ Fin s)} (hC : C ⊆ F.moving)
    {τ : ℝ} {X : Space} (hX : ∀ l, Sum.inr l ∈ C → τ • deriv (Γ.curve u₀) (F.baseParam c) = X) :
    ∃ c', F.scale 0 c' = F.scale 0 c ∧ ∀ v,
      F.screen (Γ.curve u₀) c' v = F.screen (Γ.curve u₀) c v + if v ∈ C then X else 0 := by
  refine ⟨(fun l => if Sum.inr l ∈ C then c.1 l + τ else c.1 l,
    fun i => if Sum.inl i ∈ C then c.2 i + X else c.2 i), ?_, ?_⟩
  · refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
    · by_cases h : Sum.inr l ∈ F.moving
      · simp [scale, h]
      · simp [scale, h, mt (@hC (Sum.inr l)) h]
    · by_cases h : Sum.inl i ∈ F.moving
      · simp [scale, h]
      · simp [scale, h, mt (@hC (Sum.inl i)) h]
  intro v
  have hb : F.baseParam (fun l => if Sum.inr l ∈ C then c.1 l + τ else c.1 l,
      fun i => if Sum.inl i ∈ C then c.2 i + X else c.2 i) = F.baseParam c := by
    have := F.anchor_not_moving
    rcases ha : F.a with i | l <;> rw [ha] at this <;>
      simp [baseParam, ha, mt (@hC _) this]
  by_cases hv : v ∈ F.moving
  · simp only [screen, if_pos hv, hb]
    rcases v with i | l
    · simp only [Sum.elim_inl]
      split_ifs <;> simp
    · simp only [Sum.elim_inr]
      split_ifs with h
      · rw [add_smul, hX l h]
      · simp
  · simp [screen, hv, mt (@hC v) hv]

theorem screen_ne_zero {γ : ℝ → Space} {c : Config t s} (hc : c ∈ F.domain γ)
    {v : Fin t ⊕ Fin s} (hv : v ∈ F.moving) : F.screen γ c v ≠ 0 := by
  obtain ⟨hA, hne⟩ := F.mem_moving.1 hv
  intro h
  refine hne (hc.1 hA F.a_mem (h.trans ?_))
  simp [screen, F.anchor_not_moving]

variable (hρ : F.IsGauge (Γ.curve u₀) ρ) {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀))
include hρ hc

/-- **The edges inside the collision leave it disconnected.** -/
theorem density_eq_zero_of_closed {C : Finset (Fin t ⊕ Fin s)} (hC : C ⊆ F.A) (hne : C.Nonempty)
    (hproper : C ≠ F.A)
    (hclosed : ∀ h, Diagram.vertexOf h ∈ C → Diagram.vertexOf (D.pair h) ∈ F.A →
      Diagram.vertexOf (D.pair h) ∈ C)
    (hbig : 3 ≤ F.A.card ∨ ∃ i, Sum.inl i ∈ F.A) :
    F.density V D hT ρ c = 0 := by
  wlog ha : F.a ∉ C generalizing C
  · refine this (Finset.sdiff_subset (s := F.A) (t := C)) ?_ ?_ ?_ ?_
    · rw [Finset.sdiff_nonempty]
      exact fun h => hproper (hC.antisymm h)
    · obtain ⟨v, hv⟩ := hne
      exact fun h => (Finset.mem_sdiff.1 (h.symm ▸ hC hv : v ∈ F.A \ C)).2 hv
    · intro h h1 h2
      obtain ⟨h1, h1'⟩ := Finset.mem_sdiff.1 h1
      refine Finset.mem_sdiff.2 ⟨h2, fun h3 => h1' ?_⟩
      simpa using hclosed (D.pair h) h3 (by simpa using h1)
    · simp [not_not.1 ha]
  have hCm : C ⊆ F.moving := fun v hv => F.mem_moving.2 ⟨hC hv, fun e => ha (e ▸ hv)⟩
  set γ := Γ.curve u₀
  obtain ⟨v₀, hv₀⟩ := hne
  have hgo : ∀ (τ : ℝ) (X : Space), (∀ l, Sum.inr l ∈ C → τ • deriv γ (F.baseParam c) = X) →
      (∀ μ : ℝ, ¬∀ v, F.screen γ c v + (if v ∈ C then X else 0) = μ • F.screen γ c v) →
      F.density V D hT ρ c = 0 := fun τ X hX hnot => by
    obtain ⟨c', hsame, hscr⟩ := exists_translate c hCm hX
    refine density_eq_zero_of_kernel V D hT hρ hc hsame
      (fun μ e => hnot μ fun v => ?_) fun h h1 h2 => ⟨1, ?_⟩
    · rw [← hscr, e, screen_scale]
    · have hiff : Diagram.vertexOf h ∈ C ↔ Diagram.vertexOf (D.pair h) ∈ C :=
        ⟨fun h3 => hclosed h h3 h2, fun h3 => by
          simpa using hclosed (D.pair h) h3 (by simpa using h1)⟩
      simp only [one_smul, hscr, hiff, add_sub_add_right_eq_sub]
  by_cases hleg : ∃ l, Sum.inr l ∈ C
  · obtain ⟨l, hl⟩ := hleg
    obtain ⟨w, hw, hwl⟩ : ∃ w ∈ F.moving, w ≠ Sum.inr l := by
      rcases hbig with h | ⟨i, hi⟩
      · refine Finset.exists_mem_ne ?_ _
        rw [moving, Finset.card_erase_of_mem F.a_mem]
        omega
      · obtain ⟨l', hl'⟩ := F.anchor_leg l (hC hl)
        exact ⟨Sum.inl i, F.mem_moving.2 ⟨hi, by simp [hl']⟩, by simp⟩
    refine hgo 1 (deriv γ (F.baseParam c)) (fun _ _ => one_smul _ _) fun μ hall => ?_
    have h1 := hall (Sum.inr l)
    have h2 := hall w
    rw [if_pos hl] at h1
    have hμ : μ = 1 := by
      by_cases h : w ∈ C
      · rw [if_pos h] at h2
        have hz : (1 - μ) • (F.screen γ c (Sum.inr l) - F.screen γ c w) = 0 := by
          linear_combination (norm := module) h1 - h2
        exact (sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right (sub_ne_zero.2 fun e =>
          hwl (hc.1 (F.mem_moving.1 hw).1 (hC hl) e.symm)))).symm
      · rw [if_neg h, add_zero] at h2
        have hz : (μ - 1) • F.screen γ c w = 0 := by linear_combination (norm := module) -h2
        exact sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right (screen_ne_zero hc hw))
    rw [hμ, one_smul, add_eq_left] at h1
    exact Γ.immersion u₀ _ h1
  · push Not at hleg
    obtain ⟨X, hX⟩ : ∃ X, X ∉ Submodule.span ℝ {F.screen γ c v₀} := by
      refine SetLike.exists_not_mem_of_ne_top _ fun h => ?_
      have := finrank_span_singleton (K := ℝ) (screen_ne_zero hc (hCm hv₀))
      rw [h, finrank_top, finrank_euclideanSpace_fin] at this
      omega
    refine hgo 0 X (fun l hl => absurd hl (hleg l)) fun μ hall => hX ?_
    have h1 := hall v₀
    rw [if_pos hv₀] at h1
    exact Submodule.mem_span_singleton.2 ⟨μ - 1, by linear_combination (norm := module) -h1⟩

/-- **A trivalent vertex of a collision of at least three meets at most one edge inside it.** -/
theorem density_eq_zero_of_two_outer (h3 : 3 ≤ F.A.card) {i : Fin t} (hi : Sum.inl i ∈ F.A)
    (hout : 2 ≤ (Finset.univ.filter fun j : Fin 3 =>
      Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ F.A).card) :
    F.density V D hT ρ c = 0 := by
  set γ := Γ.curve u₀
  have hone : ∀ j j' : Fin 3, Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∈ F.A →
      Diagram.vertexOf (D.pair (Sum.inl (i, j'))) ∈ F.A → j = j' := by
    intro j j' hj hj'
    by_contra hne
    have hsub : (Finset.univ.filter fun j : Fin 3 =>
        Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ F.A) ⊆ ({j, j'} : Finset (Fin 3))ᶜ := by
      intro k hk
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> simp_all
    have := hout.trans (Finset.card_le_card hsub)
    rw [Finset.card_compl, Finset.card_pair hne, Fintype.card_fin] at this
    omega
  have hat : ∀ h : HalfEdge (Fin t) (Fin s), Diagram.vertexOf h = Sum.inl i →
      ∃ j, h = Sum.inl (i, j) := by
    rintro (⟨k, j⟩ | l) h
    · obtain rfl : k = i := by simpa [Diagram.vertexOf] using h
      exact ⟨j, rfl⟩
    · simp [Diagram.vertexOf] at h
  by_cases hw : ∀ j : Fin 3, Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ F.A
  · refine density_eq_zero_of_closed V D hT hρ hc (C := {Sum.inl i})
      (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty _) ?_ ?_ (Or.inl h3)
    · exact fun h => by simp [← h] at h3
    · intro h h1 h2
      obtain ⟨j, rfl⟩ := hat h (Finset.mem_singleton.1 h1)
      exact absurd h2 (hw j)
  push Not at hw
  obtain ⟨j₀, hj₀⟩ := hw
  set w := Diagram.vertexOf (D.pair (Sum.inl (i, j₀))) with hwdef
  have hwi : w ≠ Sum.inl i := fun e => by
    obtain ⟨j, hj⟩ := hat _ e
    have hj' : Diagram.vertexOf (D.pair (Sum.inl (i, j))) = Sum.inl i := by
      rw [← hj, D.pair_pair]
      rfl
    exact D.pair_ne _ (hj.trans (by rw [hone j j₀ (hj'.symm ▸ hi) hj₀]))
  have hedge : ∀ h, Diagram.vertexOf h ∈ F.A → Diagram.vertexOf (D.pair h) ∈ F.A →
      (Diagram.vertexOf h ≠ Sum.inl i ∧ Diagram.vertexOf (D.pair h) ≠ Sum.inl i) ∨
      (Diagram.vertexOf h = Sum.inl i ∧ Diagram.vertexOf (D.pair h) = w) ∨
      (Diagram.vertexOf h = w ∧ Diagram.vertexOf (D.pair h) = Sum.inl i) := by
    intro h h1 h2
    by_cases e1 : Diagram.vertexOf h = Sum.inl i
    · obtain ⟨j, rfl⟩ := hat h e1
      exact Or.inr (Or.inl ⟨e1, by rw [hwdef, hone j j₀ h2 hj₀]⟩)
    by_cases e2 : Diagram.vertexOf (D.pair h) = Sum.inl i
    · obtain ⟨j, hj⟩ := hat _ e2
      have hh : h = D.pair (Sum.inl (i, j)) := by rw [← hj, D.pair_pair]
      refine Or.inr (Or.inr ⟨?_, e2⟩)
      rw [hh] at h1
      rw [hh, hwdef, hone j j₀ h1 hj₀]
    exact Or.inl ⟨e1, e2⟩
  have hcard : ∀ y, ∃ x ∈ F.moving, x ≠ y := fun y => by
    refine Finset.exists_mem_ne ?_ y
    rw [moving, Finset.card_erase_of_mem F.a_mem]
    omega
  by_cases ha : F.a = Sum.inl i
  · have hX : ∀ l, Sum.inr l ∈ F.moving →
        (0 : ℝ) • deriv γ (F.baseParam c) = F.screen γ c w := fun l hl => by
      obtain ⟨l', hl'⟩ := F.anchor_leg l (F.mem_moving.1 hl).1
      simp [ha] at hl'
    obtain ⟨c', hsame, hscr⟩ := exists_translate c (Finset.Subset.refl _) hX
    have hwm : w ∈ F.moving := F.mem_moving.2 ⟨hj₀, ha ▸ hwi⟩
    have hanchor : Sum.inl i ∉ F.moving := ha ▸ F.anchor_not_moving
    refine density_eq_zero_of_kernel V D hT hρ hc hsame (fun μ e => ?_) fun h h1 h2 => ?_
    · obtain ⟨x, hx, hxw⟩ := hcard w
      have e1 := hscr w
      have e2 := hscr x
      rw [e, screen_scale, if_pos hwm] at e1
      rw [e, screen_scale, if_pos hx] at e2
      have hz : (μ - 2) • F.screen γ c w = 0 := by linear_combination (norm := module) e1
      obtain rfl : μ = 2 :=
        sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right (screen_ne_zero hc hwm))
      exact hxw (hc.1 (F.mem_moving.1 hx).1 hj₀ (by linear_combination (norm := module) e2))
    · have h0 : F.screen γ c (Sum.inl i) = 0 := by simp [screen, hanchor]
      rcases hedge h h1 h2 with ⟨n1, n2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨1, ?_⟩
        rw [one_smul, hscr, hscr, if_pos (F.mem_moving.2 ⟨h1, ha ▸ n1⟩),
          if_pos (F.mem_moving.2 ⟨h2, ha ▸ n2⟩), add_sub_add_right_eq_sub]
      · refine ⟨2, ?_⟩
        rw [e1, e2, hscr, hscr, if_pos hwm, if_neg hanchor, h0]
        module
      · refine ⟨2, ?_⟩
        rw [e1, e2, hscr, hscr, if_pos hwm, if_neg hanchor, h0]
        module
  · have hvm : Sum.inl i ∈ F.moving := F.mem_moving.2 ⟨hi, Ne.symm ha⟩
    obtain ⟨c', hsame, hscr⟩ := exists_translate (τ := 0) c
      (C := {Sum.inl i}) (Finset.singleton_subset_iff.2 hvm)
      (X := F.screen γ c (Sum.inl i) - F.screen γ c w) (fun l hl => by simp at hl)
    refine density_eq_zero_of_kernel V D hT hρ hc hsame (fun μ e => ?_) fun h h1 h2 => ?_
    · obtain ⟨x, hx, hxi⟩ := hcard (Sum.inl i)
      have e1 := hscr (Sum.inl i)
      have e2 := hscr x
      rw [e, screen_scale, if_pos (Finset.mem_singleton_self _)] at e1
      rw [e, screen_scale, if_neg (by simpa using hxi), add_zero] at e2
      have hz : (μ - 1) • F.screen γ c x = 0 := by linear_combination (norm := module) e2
      obtain rfl : μ = 1 :=
        sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right (screen_ne_zero hc hx))
      exact hwi (hc.1 hj₀ hi (by linear_combination (norm := module) e1))
    · rcases hedge h h1 h2 with ⟨n1, n2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨1, ?_⟩
        rw [one_smul, hscr, hscr, if_neg (by simpa using n2), if_neg (by simpa using n1),
          add_zero, add_zero]
      · refine ⟨2, ?_⟩
        rw [e1, e2, hscr, hscr, if_pos (Finset.mem_singleton_self _),
          if_neg (by simpa using hwi)]
        module
      · refine ⟨2, ?_⟩
        rw [e1, e2, hscr, hscr, if_pos (Finset.mem_singleton_self _),
          if_neg (by simpa using hwi)]
        module

omit hρ hc in
/-- **Two edges have the same ends.** -/
theorem density_eq_zero_of_double (hD : D.IsLoopFree) {h₀ h₁ : HalfEdge (Fin t) (Fin s)}
    (hne : h₀ ≠ h₁) (hv : Diagram.vertexOf h₀ = Diagram.vertexOf h₁)
    (hw : Diagram.vertexOf (D.pair h₀) = Diagram.vertexOf (D.pair h₁)) :
    F.density V D hT ρ c = 0 := by
  have hcross : h₁ ≠ D.pair h₀ := fun e => hD h₀ ((congrArg Diagram.vertexOf e).symm.trans hv.symm)
  have hsame : F.edgeDiff V D h₁ = F.edgeDiff V D h₀ := by
    funext q
    simp only [edgeDiff, hv, hw]
  refine mul_eq_zero_of_right _ (Convergence.pairForm_eq_zero_of_rank
    (Q := fun h => h ∈ ({h₀, h₁, D.pair h₀, D.pair h₁} : Finset (HalfEdge (Fin t) (Fin s))))
    _ _ _ _ _ ?_ (fderiv ℝ (F.edgeDiff V D h₀) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space) ?_ ?_)
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl | rfl <;> simp
  · rw [finrank_euclideanSpace_fin, Fintype.card_coe]
    have h4 : ({h₀, h₁, D.pair h₀, D.pair h₁} : Finset (HalfEdge (Fin t) (Fin s))).card = 4 := by
      have hcross' : h₀ ≠ D.pair h₁ := fun e => hcross (D.pair_eq_iff.2 e).symm
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair (D.pair.injective.ne hne)]
      · simp [hcross, (D.pair_ne h₁).symm]
      · simp [hne, (D.pair_ne h₀).symm, hcross']
    omega
  · intro h _ hh x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;>
      simp_all [fderiv_edgeDiff_pair]

end Face

end Jacobi.Invariance
