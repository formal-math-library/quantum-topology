/-
Relative framed links pushed away from the boundary at their ends.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Depth
import Canon.Lemmas.FurtherNotions.TransverseEnds.Perturb
import Canon.Lemmas.Skein.Relative.FamilyTrans

/-!
# Relative framed links pushed away from the boundary at their ends

The rectangles of a relative framed link are pushed into the region for times that grow from `0` at
their ends.  For small times the result is a relative framed link, whose rectangles leave the
boundary strictly inwards.

## Main definitions

* `FurtherNotions.TransverseEnds.IsWeight μ`: functions on the rectangles, with parameter, which vanish
  at the ends.
* `FurtherNotions.TransverseEnds.pushArcs P w μ a`: the rectangles `a j`, pushed.

## Main results

* `FurtherNotions.TransverseEnds.IsInwardPush.exists_isRelFamily_pushArcs`: a family of relative framed
  links, pushed for small times, is a family of relative framed links.
* `FurtherNotions.TransverseEnds.IsInwardPush.leavesInwards_pushArcs`: the pushed rectangles leave the
  boundary strictly inwards.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {N K : Set W} {P : ℝ × W → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- The functions `μ u j` on the rectangle `[0, 1] × [-1, 1]`, smooth in `u` jointly with the
variables of the rectangle, are *weights*: they have values in `[0, 1]` and vanish at the two ends
of the rectangle. -/
structure IsWeight (μ : ℝ → Fin m → ℝ × ℝ → ℝ) : Prop where
  /-- The weights are smooth in all variables. -/
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => μ q.1 j q.2) (univ ×ˢ bandRect)
  /-- The weights have values in `[0, 1]`. -/
  mem_Icc : ∀ u j, ∀ p ∈ bandRect, μ u j p ∈ Icc (0 : ℝ) 1
  /-- The weights vanish at the ends. -/
  zero : ∀ u j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → μ u j p = 0

/-- The rectangles `a j`, pushed by `P` for the times `w * μ j p`. -/
def pushArcs (P : ℝ × W → W) (w : ℝ) (μ : Fin m → ℝ × ℝ → ℝ) (a : Fin m → ℝ × ℝ → W) (j : Fin m)
    (p : ℝ × ℝ) : W :=
  P (w * μ j p, a j p)

variable [IsManifold I ∞ W]

omit [IsManifold I ∞ W] in
/-- The pushed rectangles depend smoothly on all variables. -/
theorem IsInwardPush.contMDiffOn_pushArcs (hP : IsInwardPush I N K P) {a : ℝ → Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ bandRect)) {μ : ℝ → Fin m → ℝ × ℝ → ℝ} (hμ : IsWeight μ) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hγI : ∀ v, γ v ∈ Icc (0 : ℝ) 1) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => pushArcs P (γ x.1.1) (μ x.1.2) (a x.1.2) j x.2)
      (univ ×ˢ bandRect) := by
  have hρ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun x : (ℝ × ℝ) × (ℝ × ℝ) => ((x.1.2, x.2) : ℝ × ℝ × ℝ) :=
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => γ x.1.1 * μ x.1.2 j x.2) (univ ×ˢ bandRect) :=
    ((hγ.comp (contDiff_fst.comp contDiff_fst)).contMDiff.contMDiffOn).mul
      ((hμ.contDiffOn j).contMDiffOn.comp hρ.contMDiffOn fun x hx => ⟨mem_univ _, hx.2⟩)
  have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => a x.1.2 j x.2) (univ ×ˢ bandRect) :=
    (ha j).comp hρ.contMDiffOn fun x hx => ⟨mem_univ _, hx.2⟩
  exact hP.contMDiffOn.comp (h1.prodMk h2) fun x hx =>
    ⟨⟨mul_nonneg (hγI _).1 (hμ.mem_Icc _ _ _ hx.2).1,
      mul_le_one₀ (hγI _).2 (hμ.mem_Icc _ _ _ hx.2).1 (hμ.mem_Icc _ _ _ hx.2).2⟩, mem_univ _⟩

variable [T2Space W]

/-- **A family of relative framed links, pushed for small times,** is a family of relative framed
links. -/
theorem IsInwardPush.exists_isRelFamily_pushArcs (hP : IsInwardPush I N K P)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I N ξ b a)
    {μ : ℝ → Fin m → ℝ × ℝ → ℝ} (hμ : IsWeight μ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ w ∈ Icc 0 ε, IsRelFamily I N ξ b fun u => pushArcs P w (μ u) (a u) := by
  -- the time of the push as a function of a parameter on the line
  set ψ : ℝ → ℝ := fun w => w ^ 2 / (1 + w ^ 2) with hψ
  have hψd : ContDiff ℝ ∞ ψ := by
    refine (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun w => ?_
    positivity
  have hψI : ∀ w, ψ w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hsmooth := hP.contMDiffOn_pushArcs h.2.1 hμ hψd hψI
  have hzero : ∀ w (μ : Fin m → ℝ × ℝ → ℝ) (a : Fin m → ℝ × ℝ → W) j p, w * μ j p = 0 →
      pushArcs P w μ a j p = a j p := fun w μ a j p h0 => by
    rw [pushArcs, h0, hP.zero]
  obtain ⟨ε₀, hε₀, hlink⟩ := exists_pos_forall_isRelLinkParam (I := I) (N := N) (ξ := ξ)
    (A := fun w u => pushArcs P (ψ w) (μ u) (a u)) h.1 hsmooth (fun u hu => by
      have h1 : pushArcs P (ψ 0) (μ u) (a u) = a u := by
        funext j p
        exact hzero _ _ _ _ _ (by rw [hψ0, zero_mul])
      rw [h1]
      exact h.2.2 u hu) (fun w u j p hp hp1 => by
      rw [hzero _ _ _ _ _ (by rw [hμ.zero u j p hp hp1, mul_zero]),
        hzero _ _ _ _ _ (by rw [hμ.zero u j p hp hp1, mul_zero])]) one_pos
    fun w _ u hu j p hp => by
      obtain ⟨hpN, hpb⟩ := (h.2.2 u hu).2.2.2.2.2.2.1 j p hp
      have hμI := hμ.mem_Icc u j p hp
      have hτ : ψ w * μ u j p ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hψI w).1 hμI.1, mul_le_one₀ (hψI w).2 hμI.1 hμI.2⟩
      refine ⟨hP.mapsTo _ hτ _ hpN, fun hb => ?_⟩
      by_contra hp1
      exact hP.notMem _ hτ _ hpN (fun h => hp1 (hpb.1 h)) hb
  refine ⟨ψ ε₀, ⟨by positivity, (hψI _).2⟩, fun w hw => ?_⟩
  -- the parameter of the time `w`
  obtain ⟨v, hv, rfl⟩ : w ∈ ψ '' Icc 0 ε₀ := by
    have h1 := intermediate_value_Icc hε₀.le hψd.continuous.continuousOn
    rw [hψ0] at h1
    exact h1 hw
  refine ⟨h.1, fun j => ?_, fun u hu => hlink v hv u hu⟩
  have hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => (((v, q.1), q.2) : (ℝ × ℝ) × (ℝ × ℝ)) :=
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contMDiff
  exact (hsmooth j).comp hρ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

/-- **Pushed rectangles leave the boundary strictly inwards.**  If the functions `μ j` vanish at the
ends of the rectangles and grow from there with positive speed, then the rectangles, pushed for the
times `w * μ j p`, leave the boundary strictly inwards. -/
theorem IsInwardPush.leavesInwards_pushArcs (hP : IsInwardPush I N K P)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) {μ : Fin m → ℝ × ℝ → ℝ}
    (hμd : ∀ j, ContDiffOn ℝ ∞ (μ j) bandRect) (hμI : ∀ j, ∀ p ∈ bandRect, μ j p ∈ Icc (0 : ℝ) 1)
    (hμ0 : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → μ j p = 0)
    (hμ : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < derivWithin (fun s => endGerm (μ j) e (s, t)) (Icc 0 1) 0)
        {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    LeavesInwards I N (pushArcs P w μ a) := by
  intro j e t ht f hf
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hline : MapsTo (fun s : ℝ => endFlip e (s, t)) (Icc 0 1) bandRect := fun s hs =>
    endFlip_mem ⟨hs, ht⟩
  have hμe : ∀ s, endGerm (μ j) e (s, t) = μ j (endFlip e (s, t)) := fun s => by
    rw [endGerm_eq_comp_endFlip, Function.comp_apply]
  have hμe0 : endGerm (μ j) e (0, t) = 0 := by
    rw [hμe]
    refine hμ0 j _ (hline h0) ?_
    cases e <;> simp [endFlip]
  have hpush : ∀ s, endGerm (pushArcs P w μ a j) e (s, t) =
      P (w * endGerm (μ j) e (s, t), endGerm (a j) e (s, t)) := fun s => by
    rw [endGerm_eq_comp_endFlip, endGerm_eq_comp_endFlip, endGerm_eq_comp_endFlip]
    rfl
  have hp0 : endGerm (pushArcs P w μ a j) e (0, t) = endGerm (a j) e (0, t) := by
    rw [hpush, hμe0, mul_zero, hP.zero]
  rw [hp0] at hf
  obtain ⟨i, hi⟩ := h.exists_endGerm_zero_eq j e
  have hpK : endGerm (a j) e (0, t) ∈ K := by
    rw [hi t ht]
    exact hK i t ht
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s => endGerm (a j) e (s, t)) (Icc 0 1) :=
    (h.contMDiffOn_endGerm j e).comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun s hs => ⟨hs, ht⟩
  have hμs : DifferentiableWithinAt ℝ (fun s => endGerm (μ j) e (s, t)) (Icc 0 1) 0 := by
    have h1 : ContDiffOn ℝ ∞ (fun s => μ j (endFlip e (s, t))) (Icc 0 1) :=
      (hμd j).comp ((contDiff_endFlip e).comp (contDiff_id.prodMk contDiff_const)).contDiffOn hline
    exact ((h1 0 h0).differentiableWithinAt (by simp)).congr (fun s _ => hμe s) (hμe 0)
  simp only [hpush]
  refine hP.derivWithin_curve_pos hpK hf (hcurve 0 h0) rfl (fun s hs => ?_)
    (hμs.hasDerivWithinAt.const_mul w) (by rw [hμe0, mul_zero]) (fun s hs => ?_)
    (mul_pos hw.1 (hμ j e t ht))
  · rw [endGerm_eq_comp_endFlip]
    exact (h.2.2.2.2.2.2.1 j _ (hline hs)).1
  · rw [hμe]
    have h1 := hμI j _ (hline hs)
    exact ⟨mul_nonneg hw.1.le h1.1, mul_le_one₀ hw.2 h1.1 h1.2⟩

end FurtherNotions.TransverseEnds
