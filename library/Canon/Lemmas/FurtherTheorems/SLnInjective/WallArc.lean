/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlugRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowBase
import Canon.Lemmas.Skein.SLnCut.CapRemoval
import Canon.Lemmas.Skein.SLnCut.PlugCongr

/-!
# A trivial arc next to an end of a web

Next to an end of a web on a wall there is room for a trivial arc, whose ends have the next greater
heights.  The class of the web with the arc is that of the web, up to a unit, if the states of the
arc are opposite, and `0` otherwise.

## Main results

* `FurtherTheorems.SLnInjective.HasLegs.exists_arc`: the web with the arc.
-/

open Set Skein Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **A trivial arc next to an end of a web**, above it in the order of the heights.  The lower end
of the arc has the direction of the old end. -/
theorem HasLegs.exists_arc [T2Space S] {R : Type*} [CommRing R] {v : Rˣ}
    {W : FramedWeb (𝓡∂ 2) S n} {p : Fin 1 ⊕ κ → S × ℝ} {d : Fin 1 ⊕ κ → Bool}
    (hL : HasLegs o W p d ψ f) (h : HasEnds W p d) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (q : Fin 2 → S × ℝ)
      (h' : HasEnds W' (Sum.elim q p) (Sum.elim ![d (.inl 0), !(d (.inl 0))] d)),
      W.frames \ pairsOver (Prod.fst ⁻¹' range ψ) = W'.frames \ pairsOver (Prod.fst ⁻¹' range ψ) ∧
      W'.vertices = W.vertices ∧
      (∀ a, connectedComponentIn ((𝓡∂ 2).boundary S) (q a).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inl 0)).1) ∧
      (p (.inl 0)).2 < (q 0).2 ∧ (q 0).2 < (q 1).2 ∧
      (∀ j, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inr j)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inl 0)).1 →
          (p (.inr j)).2 < (p (.inl 0)).2 ∨ (q 1).2 < (p (.inr j)).2) ∧
      ∃ u : Fin n → Rˣ, ∀ s, StatedSLnSkein.mk o R v (h'.restate s) =
        if s (.inl 0) = (s (.inl 1)).rev then
          (u (s (.inl 0)) : R) • StatedSLnSkein.mk o R v (h.restate (s ∘ Sum.inr)) else 0 := by
  obtain ⟨ψ', f', nC, nE, c, e, loc, δ, x, hB, hψ, hfr, hvx, hinj, hr, hx, hp, heq⟩ :=
    hL.exists_isBase h
  obtain ⟨k₀⟩ : Nonempty (Fin n) := ⟨h.exists_restate_eq.choose (.inl 0)⟩
  have hxr := range_eq_of_sumElim hinj hr
  have hxi := hinj.comp Sum.inr_injective
  have hl0 : ∀ i, strandPos 1 i = 0 := fun i => by fin_cases i; norm_num [strandPos]
  set g : Fin 1 → ℝ := fun i => 3 * strandPos 1 i
  have hg0 : ∀ i, g i = 0 := fun i => (congrArg (3 * ·) (hl0 i)).trans (mul_zero 3)
  have hl3 : ∀ i, |strandPos 1 i| ≤ 3 := fun i => by rw [hl0]; norm_num
  have hg3 : ∀ i, |g i| ≤ 3 := fun i => by rw [hg0]; norm_num
  have hinj₁ : ∀ g : Fin 1 → ℝ, Function.Injective g := Function.injective_of_subsingleton
  -- the places and heights of the start and of the end of the arc
  set b : Bool := d (.inl 0)
  set A : ℝ := bif b then 1 else 2 with hA
  set B : ℝ := bif b then 2 else 1 with hB'
  have hA3 : |A| ≤ 3 := by rw [hA]; cases b <;> norm_num
  have hB3 : |B| ≤ 3 := by rw [hB']; cases b <;> norm_num
  have hne : A ≠ B := by rw [hA, hB']; cases b <;> norm_num
  have h0 : (0 : ℝ) ∉ uIcc A B := by rw [hA, hB']; cases b <;> simp [uIcc]
  have hgAB : Function.Injective (Fin.append g ![A, B]) := fun i j hij => by
    have h1 : ∀ i, Fin.append g ![A, B] i = ![0, A, B] i := fun i => by
      fin_cases i
      exacts [hg0 0, rfl, rfl]
    have hA0 : A ≠ 0 := fun h1 => h0 (h1 ▸ left_mem_uIcc)
    have hB0 : B ≠ 0 := fun h1 => h0 (h1 ▸ right_mem_uIcc)
    rw [h1, h1] at hij
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij hA0.symm, absurd hij hB0.symm, absurd hij hA0, rfl, absurd hij hne,
      absurd hij hB0, absurd hij hne.symm, rfl]
  set T : (Fin 1 → Fin n) → Fin n → Fin n → Data n 1 1 :=
    turnTangle (fun i => (loc i).2) (strandPos 1) g A B A B
  have hT : ∀ st sA sB, IsTangle (fun i => (loc i).2) (strandPos 1) (T st sA sB) := fun st sA sB =>
    isTangle_turn hl3 (hinj₁ _) hg3 hA3 hB3 hA3 hB3 hne (fun i => hl0 i ▸ h0) hgAB
  have hT₀ : ∀ st : Fin 1 → Fin n, IsTangle (fun i => (loc i).2) (strandPos 1)
      (levelTangle (fun i => (loc i).2) (strandPos 1) (strandPos 1) g st) := fun st =>
    isTangle_level hl3 (hinj₁ _) hl3 hg3 (hinj₁ _)
  obtain ⟨f₀, v₀, -⟩ := hB.plug_eq_of_eqOn (s := fun _ _ => k₀) (s' := fun _ _ => k₀)
    (hT₀ fun _ => k₀) (heq fun _ => k₀) (fun _ => rfl) fun _ _ => rfl
  -- the ends of the arc and of the leg
  set y : Fin 2 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) × Bool :=
    Sum.elim (fun a => (.inr 0, ![!b, b] a)) fun i => (.inl i, (loc i).2) with hydef
  set a : Fin 2 → ℝ := ![1, 2] with ha
  have hy₁ : ∀ st sA sB i, (T st sA sB).endPos (y (.inl i)) = (!₂[0, a i], a i) :=
    fun st sA sB i => (endPos_arc_inr 0 _).trans (by
      rw [turnPoint_start, turnPoint_end, hA, hB', ha]
      cases b <;> fin_cases i <;> rfl)
  have hy₂ : ∀ st sA sB i, (T st sA sB).endPos (y (.inr i)) = (!₂[0, strandPos 1 i], g i) :=
    fun st sA sB i => endPos_arc_inl i
  have hyi : Function.Injective y := by
    rintro (i | i) (j | j) hij
    · have h1 : ![!b, b] i = ![!b, b] j := congrArg Prod.snd hij
      revert h1
      cases b <;> fin_cases i <;> fin_cases j <;> simp
    · exact absurd (congrArg Prod.fst hij) Sum.inr_ne_inl
    · exact absurd (congrArg Prod.fst hij) Sum.inl_ne_inr
    · rw [Subsingleton.elim i j]
  have hyr : ∀ st sA sB, range y =
      {z | InnerEnd (fun i => (loc i).2) z ∧ ((T st sA sB).endPos z).1 0 = 0} := fun st sA sB => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i | i, rfl⟩
      · exact ⟨trivial, by rw [hy₁]; rfl⟩
      · exact ⟨rfl, by rw [hy₂]; rfl⟩
    · rintro ⟨i | i, b'⟩ ⟨hb', -⟩
      · obtain rfl : b' = (loc i).2 := hb'
        exact ⟨.inr i, rfl⟩
      · obtain ⟨a, rfl⟩ : ∃ a, ![!b, b] a = b' := by
          cases b <;> cases b'
          exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
        exact ⟨.inl a, by rw [Subsingleton.elim i 0]; rfl⟩
  set τ := Equiv.sumAssoc (Fin 2) (Fin 1) κ
  set q : Fin 2 → S × ℝ := fun i => Prod.map ψ' f' (halfPoint 0 (a i), a i)
  have hP : ∀ st sA sB, plugEnds ψ' f' (T st sA sB) y e x ∘ τ.symm = Sum.elim q p :=
    fun st sA sB => funext fun i => by
      rcases i with i | i | i
      · exact congrArg (fun q => Prod.map ψ' f' (modelPoint q)) (hy₁ st sA sB i)
      · rw [Sum.elim_inr, hp]
        exact congrArg (fun q => Prod.map ψ' f' (modelPoint q)) (hy₂ st sA sB i)
      · exact (hx (.inr i)).1
  have hD : (Sum.elim (fun i => !(y i).2) fun i => !(x i).2) ∘ τ.symm = Sum.elim ![b, !b] d :=
    funext fun i => by
      rcases i with i | i | i
      · show (!(![!b, b] i)) = ![b, !b] i
        fin_cases i <;> simp
      · exact (hx (.inl i)).2.symm
      · exact (hx (.inr i)).2.symm
  have h' := (hasEnds_plug (s := fun _ _ => k₀) hB hxr (hyr (fun _ => k₀) k₀ k₀) (hT _ _ _) hxi
    hyi).comp τ.symm
  rw [hP, hD] at h'
  have hmono := strictMono_of_deriv_pos hB.height.2
  have hp0 : (p (.inl 0)).2 = f' 0 := by
    rw [hp]
    exact congrArg f' (hg0 0)
  have hwall : ∀ r, connectedComponentIn ((𝓡∂ 2).boundary S) (ψ' (halfPoint 0 r)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ' 0) := fun r =>
    connectedComponentIn_wallChart hB.halfDisc (x := (!₂[0, r], 0)) rfl
  refine ⟨_, q, h', ?_, ?_, fun i => ?_, ?_, ?_, fun j hj => ?_, SLnSkein.wallConst v, fun s => ?_⟩
  · rw [hfr, ← f₀, frames_plug_sdiff hB (hT _ _ _) hψ, frames_plug_sdiff hB (hT₀ _) hψ]
  · rw [hvx, ← v₀, vertices_plug hB (hT _ _ _) vertices_turn,
      vertices_plug hB (hT₀ _) vertices_staged]
  · rw [hp]
    exact (hwall _).trans (hwall _).symm
  · rw [hp0]
    exact hmono (show (0 : ℝ) < 1 by norm_num)
  · exact hmono (show (1 : ℝ) < 2 by norm_num)
  · rw [hp0]
    by_contra! hne'
    obtain ⟨hz, hb⟩ := hxr.subset (mem_range_self j)
    have hxj : (endFrame e (x j)).proj = p (.inr j) := (hx (.inr j)).1
    refine hB.height_notMem (x j) hz hb ?_ (intermediate_value_Icc (by norm_num)
      hB.height.1.continuous.continuousOn ?_)
    · rw [hxj, hj, hp]
      exact hwall _
    · rw [hxj]
      exact ⟨(hmono (show (-3 : ℝ) < 0 by norm_num)).le.trans hne'.1,
        hne'.2.trans (hmono (show (2 : ℝ) < 3 by norm_num)).le⟩
  · set st : Fin 1 → Fin n := fun i => s (.inr (.inl i))
    set sA : Fin n := bif b then s (.inl 0) else s (.inl 1) with hsA
    set sB : Fin n := bif b then s (.inl 1) else s (.inl 0) with hsB
    set S₁ : Fin nE → Bool → Fin n := fun j b =>
      Function.extend (Sum.elim loc x) (s ∘ Sum.inr) (fun _ => k₀) (j, b)
    have hS : ∀ i, S₁ (Sum.elim loc x i).1 (Sum.elim loc x i).2 = s (.inr i) := fun i =>
      hinj.extend_apply _ _ i
    have e₁ : h'.restate s = hB.plug S₁ (hT st sA sB) := by
      refine FramedWeb.ext rfl rfl ?_
      rw [states_plug (st := s ∘ τ) hB hxr (hyr st sA sB) (hT st sA sB) ?_ fun i => hS (.inr i)]
      · refine funext fun l => Set.ext fun z => ((Equiv.exists_congr_left τ).trans
          (exists_congr fun i => and_congr ?_ ?_)).symm
        · rw [Function.comp_apply, τ.apply_symm_apply]
        · rw [← hP st sA sB]
          rfl
      · rintro (i | i)
        · show (bif ![!b, b] i then sB else sA) = s (.inl i)
          rw [hsA, hsB]
          cases b <;> fin_cases i <;> rfl
        · rfl
    have e₀ : h.restate (s ∘ Sum.inr) = hB.plug S₁ (hT₀ st) := by
      obtain ⟨f₁, v₁, s₁⟩ := hB.plug_eq_of_eqOn (hT₀ st) (heq st) (fun i => (hS (.inl i)).symm)
        fun _ _ => rfl
      refine FramedWeb.ext (hfr.trans f₁.symm) (hvx.trans v₁.symm) (Eq.trans ?_ s₁.symm)
      refine funext fun l => Set.ext fun z => ⟨?_, ?_⟩
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨h.fst_mem_boundary i, _, (hx i).1, hS i⟩
      · rintro ⟨hz, w, rfl, rfl⟩
        obtain ⟨i, rfl⟩ := hr.superset hz
        exact ⟨i, (hS i).symm, (hx i).1.symm⟩
    have hw : (if A < B then capWeight (R := R) v sA sB else capWeight v sB sA) =
        capWeight v (s (.inl 0)) (s (.inl 1)) := by
      rw [hA, hB', hsA, hsB]
      cases b <;> norm_num
    rw [e₀, e₁, hB.mk_plug_turn_neg S₁ hl3 (hinj₁ _) hg3 (hinj₁ _) hA3 hB3 hA3 hB3 hne hne Iff.rfl
      (fun i => hl0 i ▸ h0) (fun i => hg0 i ▸ h0) _ (hT₀ st), hw, capWeight, ite_smul, zero_smul]

end FurtherTheorems.SLnInjective
