/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlugRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowBase
import Canon.Lemmas.Skein.SLnCut.MixedExchange
import Canon.Lemmas.Skein.SLnCut.PlugCongr

/-!
# The exchange of two neighbouring ends at a wall

Two neighbouring ends of a web at a wall may exchange their heights.  If the lower one has the last
state, this multiplies the class of the web by a unit, whatever the directions of the ends are: the
web is a web with level legs, and the other terms of the relation for these legs vanish.

## Main results

* `FurtherTheorems.SLnInjective.exists_mk_plug_exchange`: the exchange of two level legs.
* `FurtherTheorems.SLnInjective.HasLegs.exchange`: the exchange of two neighbouring ends.
-/

open Set Skein Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {ι : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {W : FramedWeb (𝓡∂ 2) S n} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- Two numbers in order are different. -/
theorem injective_of_lt {α : Type*} [Preorder α] {a : Fin 2 → α} (h : a 0 < a 1) :
    Function.Injective a := fun i j hij => by
  fin_cases i <;> fin_cases j
  exacts [rfl, absurd hij h.ne, absurd hij h.ne', rfl]

/-- **The exchange of two level legs.**  If the lower end has the last state, the web with the
heights exchanged has the same class up to a unit. -/
theorem exists_mk_plug_exchange {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {loc : Fin 2 → Fin nE × Bool}
    {δ line a g : Fin 2 → ℝ} {R : Type*} [CommRing R] (v : Rˣ)
    (hB : IsBase o ψ f n c e loc δ line) (S₀ : Fin nE → Bool → Fin n) {st : Fin 2 → Fin n}
    (hst : (st 0 : ℕ) + 1 = n) (hl : ∀ i, |line i| ≤ 2) (ha : ∀ i, |a i| ≤ 3) (hg : ∀ i, |g i| ≤ 3)
    (hij : line 0 < line 1) (hlt : g 0 < g 1)
    (h₀ : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line a g st))
    (h₁ : IsTangle (fun i => (loc i).2) line
      (levelTangle (fun i => (loc i).2) line a (g ∘ Equiv.swap 0 1) st)) :
    ∃ u : Rˣ, StatedSLnSkein.mk o R v (hB.plug S₀ h₀) =
      u • StatedSLnSkein.mk o R v (hB.plug S₀ h₁) := by
  have hlast : ∀ b, ¬ st 0 < b := fun b hb => by
    have h1 : (st 0 : ℕ) < b := hb
    omega
  have hstay : ∀ b, SLnSkein.negStay v (st 0) b = 0 := fun b => by
    rw [SLnSkein.negStay, if_neg (hlast b), mul_zero]
  have hswap : ∀ b, ∃ u : Rˣ, (u : R) = SLnSkein.negSwap v (st 0) b := fun b =>
    ⟨v ^ 2 * if st 0 = b then (SLnSkein.qParam n v)⁻¹ else 1, by
      rw [SLnSkein.negSwap, Units.val_mul]
      split_ifs <;> rfl⟩
  have hl3 : ∀ i, |line i| ≤ 3 := fun i => (hl i).trans (by norm_num)
  have hT : ∀ h : Fin 2 → ℝ, (∀ i, |h i| ≤ 3) → Function.Injective h → ∀ st : Fin 2 → Fin n,
      IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line a h st) :=
    fun h hh hi st => isTangle_level hl3 (injective_of_lt hij) ha hh hi
  have hi := injective_of_lt hlt
  have hi' : Function.Injective (g ∘ Equiv.swap 0 1) := hi.comp (Equiv.injective _)
  by_cases hside : (loc 0).2 = (loc 1).2
  · obtain ⟨u, hu⟩ := hswap (st 1)
    refine ⟨u, (hB.mk_plug_level_neg S₀ hl3 (injective_of_lt hij) ha hg hi hij hside hlt
      (fun l h0 h1 => ?_) h₀ (hT _ (fun i => hg _) hi' _) h₁).trans ?_⟩
    · fin_cases l <;> simp at h0 h1
    · rw [hstay, zero_smul, zero_add, ← hu]
      rfl
  · obtain ⟨u, hu⟩ := hswap (Fin.rev (st 1))
    have hs : (g ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = g := funext fun i => by simp
    have hmix := hB.mk_plug_level_mixed (R := R) (v := v) S₀ (i := 0) (j := 1) hl ha
      (fun i => hg _) hij hside (by simpa using hlt) h₁ fun st => hT _ (fun i => hg _)
        (hi'.comp (Equiv.injective _)) st
    have hcongr : ∀ (h : Fin 2 → ℝ) (hh : IsTangle (fun i => (loc i).2) line
        (levelTangle (fun i => (loc i).2) line a h st)), h = g →
        StatedSLnSkein.mk o R v (hB.plug S₀ hh) = StatedSLnSkein.mk o R v (hB.plug S₀ h₀) := by
      rintro h hh rfl
      rfl
    refine ⟨u⁻¹, ?_⟩
    simp only [hstay, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] at hmix
    rw [hmix, hcongr _ _ hs, ← hu]
    exact (inv_smul_smul u _).symm

/-- **The exchange of two neighbouring ends.**  The web is changed near the wall only, and its class
is multiplied by a unit if the lower end has the last state. -/
theorem HasLegs.exchange [T2Space S] [DecidableEq ι] (hn : 2 ≤ n) {R : Type*} [CommRing R] (v : Rˣ)
    {p : Fin 2 ⊕ ι → S × ℝ} {d : Fin 2 ⊕ ι → Bool} (h : HasEnds W p d)
    (hL : HasLegs o W p d ψ f) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (p' : Fin 2 ⊕ ι → S × ℝ) (h' : HasEnds W' p' d),
      W'.vertices = W.vertices ∧
      W'.frames \ pairsOver (Prod.fst ⁻¹' range ψ) = W.frames \ pairsOver (Prod.fst ⁻¹' range ψ) ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w (r ∘ Equiv.swap (.inl 0) (.inl 1))) ∧
      ∀ s : Fin 2 ⊕ ι → Fin n, (s (.inl 0) : ℕ) + 1 = n →
        ∃ u : Rˣ, StatedSLnSkein.mk o R v (h.restate s) =
          u • StatedSLnSkein.mk o R v (h'.restate s) := by
  obtain ⟨ψ', f', nC, nE, c, e, loc, δ, x, hB, hψ, hfr, hvx, hinj, hr, hx, hp, heq⟩ :=
    hL.exists_isBase h
  have : NeZero n := ⟨by omega⟩
  have hl : ∀ i, |strandPos 2 i| ≤ 1 := fun i => (SLnTriangle.abs_strandPos_lt_one i).le
  have hl3 : ∀ i, |strandPos 2 i| ≤ 3 := fun i => (hl i).trans (by norm_num)
  set h₀ : Fin 2 → ℝ := fun i => 3 * strandPos 2 i with hh₀
  have hh : ∀ i, |h₀ i| ≤ 3 := fun i => by
    rw [hh₀, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [hl i]
  have hij : strandPos 2 0 < strandPos 2 1 := SLnTriangle.strandPos_lt Fin.zero_lt_one
  have hinj₀ := injective_of_lt hij
  have hlt : h₀ 0 < h₀ 1 := mul_lt_mul_of_pos_left hij three_pos
  have hinjh := injective_of_lt hlt
  set h₁ : Fin 2 → ℝ := h₀ ∘ Equiv.swap 0 1 with hh₁
  have hT₀ : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc i).2) (strandPos 2)
      (levelTangle (fun i => (loc i).2) (strandPos 2) (strandPos 2) h₀ st) := fun st =>
    isTangle_level hl3 hinj₀ hl3 hh hinjh
  have hT₁ : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc i).2) (strandPos 2)
      (levelTangle (fun i => (loc i).2) (strandPos 2) (strandPos 2) h₁ st) := fun st =>
    isTangle_level hl3 hinj₀ hl3 (fun i => hh _) (hinjh.comp (Equiv.injective _))
  obtain rfl : d = Sum.elim (fun i => !(loc i).2) fun i => !(x i).2 := funext fun i => by
    rcases i with i | i
    exacts [(hx (.inl i)).2, (hx (.inr i)).2]
  obtain ⟨f₀, v₀, -⟩ := hB.plug_eq_of_eqOn (s := fun _ _ => 0) (s' := fun _ _ => 0) (hT₀ 0)
    (heq 0) (fun _ => rfl) fun _ _ => rfl
  -- the ends of the legs and the other ends
  have hend : ∀ (g : Fin 2 → ℝ) (st : Fin 2 → Fin n) i, (levelTangle (fun i => (loc i).2)
      (strandPos 2) (strandPos 2) g st).endPos (.inl i, (loc i).2) =
      (!₂[0, strandPos 2 i], g i) := fun g st i => by
    show stagePoint (fun _ => strandPos 2 i) (fun _ => g i) (strandPos 2 i)
      (4 * depth (loc i).2 (endTime (loc i).2)) = _
    rw [depth_endTime, mul_zero, stagePoint, stageY_of_le zero_le_one, stageH_of_le (by norm_num)]
  have hy : ∀ (g : Fin 2 → ℝ) (st : Fin 2 → Fin n), range (fun i => (Sum.inl i, (loc i).2)) =
      {z | InnerEnd (fun i => (loc i).2) z ∧ ((levelTangle (fun i => (loc i).2) (strandPos 2)
        (strandPos 2) g st).endPos z).1 0 = 0} := fun g st => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨rfl, by rw [hend]; rfl⟩
    · rintro ⟨i | i, b⟩ ⟨hb, -⟩
      · obtain rfl : b = (loc i).2 := hb
        exact ⟨i, rfl⟩
      · exact i.elim0
  have hyi : Function.Injective fun i => ((Sum.inl i, (loc i).2) : (Fin 2 ⊕ Fin 0) × Bool) :=
    fun i i' h => Sum.inl_injective (Prod.ext_iff.1 h).1
  have hxi := hinj.comp Sum.inr_injective
  have hxr := range_eq_of_sumElim hinj hr
  have hP : ∀ (g : Fin 2 → ℝ) (st : Fin 2 → Fin n) i, plugEnds ψ' f' (levelTangle
      (fun i => (loc i).2) (strandPos 2) (strandPos 2) g st) (fun i => (Sum.inl i, (loc i).2)) e x
        i = Sum.elim (fun i => Prod.map ψ' f' (halfPoint 0 (strandPos 2 i), g i))
          (fun i => p (.inr i)) i := by
    rintro g st (i | i)
    · exact congrArg (fun q => Prod.map ψ' f' (modelPoint q)) (hend g st i)
    · exact (hx (.inr i)).1
  have h' := hasEnds_plug (s := fun _ _ => 0) hB hxr (hy h₁ 0) (hT₁ 0) hxi hyi
  refine ⟨_, _, h', ?_, ?_, fun w r hw => ?_, fun s hs => ?_⟩
  · rw [hvx, ← v₀, vertices_plug hB (hT₁ 0) vertices_staged,
      vertices_plug hB (hT₀ 0) vertices_staged]
  · rw [hfr, ← f₀, frames_plug_sdiff hB (hT₁ 0) hψ, frames_plug_sdiff hB (hT₀ 0) hψ]
  · set τ := Equiv.swap (Sum.inl 0 : Fin 2 ⊕ ι) (.inl 1)
    have hτ : ∀ i, τ (.inl i) = .inl (Equiv.swap 0 1 i) := fun i => by fin_cases i <;> simp [τ]
    have hτ' : ∀ i, τ (.inr i) = .inr i := fun i =>
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have hwall : ∀ i, w (.inl i) = connectedComponentIn ((𝓡∂ 2).boundary S) (ψ' 0) := fun i => by
      rw [← hw.1, hp]
      exact connectedComponentIn_wallChart hB.halfDisc (x := (!₂[0, strandPos 2 i], 0)) rfl
    have h2 : ∀ i, w (τ i) = w i := by
      rintro (i | i)
      · rw [hτ, hwall, hwall]
      · rw [hτ']
    have h3 : ∀ i, (Sum.elim (fun i => Prod.map ψ' f' (halfPoint 0 (strandPos 2 i), h₁ i))
        (fun i => p (.inr i)) i) = ((p i).1, (p (τ i)).2) := by
      rintro (i | i)
      · rw [hτ, hp, hp]
        rfl
      · rw [hτ']
        rfl
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [hP, h3]
      exact hw.1 i
    · rw [hP, hP, h3, h3]
      exact hw.2 _ _ (by rw [h2, h2, hij])
  · set st : Fin 2 → Fin n := fun i => s (.inl i)
    set S₁ : Fin nE → Bool → Fin n := fun j b =>
      Function.extend x (fun i => s (.inr i)) (fun _ => 0) (j, b)
    have hS : ∀ i, S₁ (x i).1 (x i).2 = s (.inr i) := fun i => hxi.extend_apply _ _ i
    have e₀ : h.restate s = hB.plug S₁ (hT₀ st) := by
      refine FramedWeb.ext (hfr.trans f₀.symm) (hvx.trans v₀.symm) ?_
      rw [states_plug hB hxr (hy h₀ st) (hT₀ st) (fun _ => rfl) hS, funext (hP h₀ st)]
      refine funext fun l => Set.ext fun q => exists_congr fun i => ?_
      rcases i with i | i
      exacts [and_congr_right fun _ => by rw [hp]; rfl, Iff.rfl]
    have e₁ : h'.restate s = hB.plug S₁ (hT₁ st) := FramedWeb.ext rfl rfl
      (states_plug hB hxr (hy h₁ st) (hT₁ st) (fun _ => rfl) hS).symm
    rw [e₀, e₁]
    exact exists_mk_plug_exchange v hB S₁ hs (fun i => (hl i).trans (by norm_num)) hl3 hh hij hlt
      (hT₀ st) (hT₁ st)

end FurtherTheorems.SLnInjective
