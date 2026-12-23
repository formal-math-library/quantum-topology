/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Lines

/-!
# Degrees of paths for an inserted coupon

A coupon divides an arc into two pieces.  The degrees of paths off the graph can be changed at the
points in front of these pieces and of the coupon and behind them, such that there are no new
degrees: every new half of an arc has those of the old one.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.IsAdapted`: such degrees of paths.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_isAdapted`: they exist.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.IsAdapted.deg_sheet`: the new halves of arcs.
-/

open Set RibbonGraphB DefectTQFT.SurgeryHQFT
open FieldTheoryResults.CutOpen (edge edge_mem edge_eq_one_or)
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

theorem outward_ne_zero (z : Bool) : outward z ≠ 0 := by
  cases z <;> norm_num [outward]

/-- A curve off the graph is a path. -/
theorem exists_curve {f : I → W.W} (hf : Continuous f) (h : ∀ r, f r ∉ Γ.support) :
    ∃ (w v : ↥Γ.supportᶜ) (c : Path w v), ∀ r, (c r : W.W) = f r :=
  ⟨⟨f 0, h 0⟩, ⟨f 1, h 1⟩, ⟨⟨fun r => ⟨f r, h r⟩, by fun_prop⟩, rfl, rfl⟩, fun _ => rfl⟩

/-- The front and the back of a sheet are off the graph. -/
theorem exists_outwardPath (a : Γ.Flank) (z : Bool) :
    ∃ (w v : ↥Γ.supportᶜ) (c : Path w v), ∀ r : I, (c r : W.W) = sheet a (1 - r, outward z) := by
  have hs : ∀ r : I, (1 - r : ℝ) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
  refine exists_curve ((continuousOn_sheet a).comp_continuous
    (f := fun r : I => (1 - (r : ℝ), outward z)) (by fun_prop) fun r => ⟨hs r, outward_mem z⟩)
      fun r => ?_
  have hm : ((0, outward z) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨by norm_num, outward_mem z⟩
  rw [sheet_outward]
  rcases block_mem_support a (hs r) with h | h
  · exact fun h' => outward_ne_zero z ((h _ hm).1 h')
  · exact fun h' => outward_ne_zero z (congrArg Prod.snd ((h _ hm).1 h'))

/-- The edge of a sheet over the middle of its arc is off the graph. -/
theorem exists_edgePath (a : Γ.Flank) :
    ∃ (w v : ↥Γ.supportᶜ) (c : Path w v), ∀ r : I, (c r : W.W) = sheet a (0, 2 * r - 1) := by
  have hs : ∀ r : I, (2 * r - 1 : ℝ) ∈ Icc (-1 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  refine exists_curve ((continuousOn_sheet a).comp_continuous
    (f := fun r : I => (0, 2 * (r : ℝ) - 1)) (by fun_prop) fun r => ⟨by norm_num, hs r⟩) fun r => ?_
  have h : sheet a (0, 2 * r - 1) = armBlock a (0, edge (2 * r - 1)) := by
    obtain ⟨a, o⟩ := a
    change block (a, o) (0, edge _) = _
    by_cases hl : ∃ l : Γ.Leg, l.tip = a
    · obtain ⟨l, rfl⟩ := hl
      rw [block_arm l o (by norm_num), mul_zero]
    · exact block_free hl _
  rw [h]
  refine Γ.arc_notMem _ (arm_mem_box a ⟨by norm_num, edge_mem (hs r)⟩) (by norm_num) fun h => ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only at h₁ h₂
  rcases edge_eq_one_or (2 * r - 1) with h | h
  · rw [h] at h₁
    revert h₁
    cases a.2 == a.1.2 <;> norm_num [outward]
  · norm_num [h₂] at h

namespace Insertion

variable (J : Γ.Insertion Γ') {G : Type*} [Group G]

/-- **The degrees of paths are adapted to an inserted coupon**: in front of the divided arc and
behind it, those from the middle of one piece to that of the other are `1`, and those from the
middle of the coupon are those of the half of the arc.  The edge of a sheet over the middle of the
arc has the degree `1`, too. -/
structure IsAdapted (ψ : PathDegree ↥Γ.supportᶜ G) : Prop where
  deg_piece (z : Bool) {w v : ↥Γ.supportᶜ} (p : Path w v) :
    (w : W.W) = Γ'.arc (J.piece false) (1 / 2, 1 / 2, outward z) →
    (v : W.W) = Γ.arc J.whole (1 / 2, 1 / 2, outward z) →
    (∀ s, (p s : W.W) ∈ Γ.arc J.whole '' lineAt (outward z)) → ψ.deg p = 1
  deg_coupon (z : Bool) {w v e : ↥Γ.supportᶜ} (p : Path w v) (c : Path e v) :
    (w : W.W) = Γ'.coupon (J.coupon none) (1 / 2, 1 / 2, outward z) →
    (∀ s, (p s : W.W) ∈ Γ.arc J.whole '' lineAt (outward z)) →
    (∀ r : I, (c r : W.W) = sheet ((J.whole, true), true) (1 - r, outward z)) →
      ψ.deg p = ψ.deg c
  deg_edge {w v : ↥Γ.supportᶜ} (p : Path w v) :
    (∀ r : I, (p r : W.W) = sheet ((J.whole, true), true) (0, 2 * r - 1)) → ψ.deg p = 1

variable (hm : ∀ z ∈ Icc (-1 : ℝ) 1,
  Γ'.arc (J.piece true) (1 / 2, 1 / 2, z) = Γ.arc J.whole (1 / 2, 1 / 2, z))

include hm

/-- The middles of the old strata are middles of new ones, if the divided arc has the middle of one
of its pieces. -/
theorem exists_stratum (e : Γ.Stratum) :
    ∃ e' : Γ'.Stratum, e' ≠ .inl (J.piece false) ∧ e' ≠ .inr (J.coupon none) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, Γ'.thick e' (1 / 2, 1 / 2, z) = Γ.thick e (1 / 2, 1 / 2, z) := by
  rcases e with r | c
  · obtain ⟨r, rfl⟩ := J.arc_surjective r
    by_cases hr : J.arc r = J.whole
    · rw [hr]
      exact ⟨.inl (J.piece true), by simp [J.piece_injective.eq_iff], by simp, hm⟩
    · refine ⟨.inl r, fun h => hr ?_, by simp, fun z hz => J.arc_eq_of_ne r hr
        ⟨by norm_num, by norm_num, hz⟩⟩
      rw [Sum.inl_injective h, J.arc_piece]
  · exact ⟨.inr (J.coupon (some c)), by simp, by simp, fun z hz => J.coupon_eq c
      ⟨by norm_num, by norm_num, hz⟩⟩

open scoped Classical in
/-- **Degrees of paths can be adapted to an inserted coupon** by changes away from the boundary and
from the copies of the strata. -/
theorem exists_isAdapted (ψ : PathDegree ↥Γ.supportᶜ G) : ∃ u : ↥Γ.supportᶜ → G,
    (∀ w : ↥Γ.supportᶜ, (w : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W ∨ w ∈ range Γ.copy → u w = 1) ∧
      J.IsAdapted (ψ.gauge u) := by
  choose U hU using fun z => Γ.exists_deg_line ψ J.whole (outward_mem z) (outward_ne_zero z)
  choose E m c hc using fun z => exists_outwardPath (Γ := Γ) ((J.whole, true), true) z
  obtain ⟨w₀, v₀, ρ, hρ⟩ := exists_edgePath (Γ := Γ) ((J.whole, true), true)
  let f : Γ'.Stratum × Bool → ↥Γ.supportᶜ := fun i => J.incl
    ⟨Γ'.thick i.1 (1 / 2, 1 / 2, outward i.2), Γ'.thick_notMem i.1 (centre_mem_box i.2)
      (outward_ne_zero _)⟩
  have hf : Function.Injective f := fun i j h =>
    Prod.ext_iff.2 (eq_of_thick_centre_eq (congrArg Subtype.val h))
  let m₀ : Bool → G := fun z => bif z then 1 else ψ.deg ρ
  let h : Γ'.Stratum × Bool → G := fun i =>
    if i.1 = .inl (J.piece false) then U i.2 (f i) * (U i.2 (m i.2))⁻¹ * m₀ i.2
    else if i.1 = .inr (J.coupon none) then U i.2 (f i) * (U i.2 (m i.2))⁻¹ * (ψ.deg (c i.2))⁻¹
    else if i.1 = .inl (J.piece true) then m₀ i.2 else 1
  let u := Function.extend f h 1
  have hu : ∀ i, u (f i) = h i := hf.extend_apply h 1
  have hb : ∀ w : ↥Γ.supportᶜ, (w : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W → u w = 1 := fun w hw =>
    Function.extend_apply' _ _ _ (by
      rintro ⟨i, rfl⟩
      exact thick_centre_notMem_boundary i.1 i.2 hw)
  have hM : ∀ {z} {v : ↥Γ.supportᶜ}, (v : W.W) = Γ.arc J.whole (1 / 2, 1 / 2, outward z) →
      v = m z ∧ u v = m₀ z := fun {z v} hv => by
    refine ⟨Subtype.ext (hv.trans (Eq.trans (sheet_arc ((J.whole, true), true) z).symm ?_)), ?_⟩
    · simpa using (hc z 1).symm
    · obtain rfl : v = f (.inl (J.piece true), z) :=
        Subtype.ext (hv.trans (hm _ (outward_mem z)).symm)
      rw [hu]
      simp [h, J.piece_injective.eq_iff]
  have hE : ∀ {z} {e : ↥Γ.supportᶜ}, (e : W.W) = sheet ((J.whole, true), true) (1, outward z) →
      u e = 1 := fun {z e} he => by
    by_cases hl : ∃ l : Γ.Leg, l.tip = (J.whole, true)
    · obtain ⟨l, hl⟩ := hl
      rw [← hl, sheet_coupon] at he
      obtain rfl : e = f (.inr (J.coupon (some l.1)), z) :=
        Subtype.ext (he.trans (J.coupon_eq l.1 (centre_mem_box z)).symm)
      rw [hu]
      simp [h]
    · exact hb e (he ▸ (sheet_mem_boundary_iff ⟨by norm_num, outward_mem z⟩).2 ⟨hl, rfl⟩)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rintro _ (hw | ⟨e, rfl⟩)
    · exact hb _ hw
    · obtain ⟨e', h₁, h₂, h₃⟩ := J.exists_stratum hm e
      rw [show Γ.copy e = f (e', true) from Subtype.ext (h₃ _ (outward_mem true)).symm, hu]
      simp [h, h₁, h₂, m₀]
  · intro z w v p hw hv hp
    obtain rfl : w = f (.inl (J.piece false), z) := Subtype.ext hw
    obtain ⟨rfl, hv'⟩ := hM hv
    rw [PathDegree.gauge_deg, hu, hv', hU z p hp]
    simp only [h, if_true]
    group
  · intro z w v e p c' hw hp hc'
    obtain rfl : w = f (.inr (J.coupon none), z) := Subtype.ext hw
    have hv := hc' 1
    have he := hc' 0
    rw [c'.target, Icc.coe_one, sub_self, sheet_arc] at hv
    rw [c'.source, Icc.coe_zero, sub_zero] at he
    rw [PathDegree.gauge_deg, PathDegree.gauge_deg, hu, hE he, hU z p hp,
      ψ.deg_eq_of_apply_eq c' (c z) fun r => Subtype.ext ((hc' r).trans (hc z r).symm), (hM hv).1]
    simp only [h, reduceCtorEq, if_false, if_true]
    group
  · intro w v p hp
    have hv := hp 1
    have hw := hp 0
    have h₁ : ((0, 2 * ((1 : I) : ℝ) - 1) : ℝ × ℝ) = (0, outward true) := by norm_num [outward]
    have h₀ : ((0, 2 * ((0 : I) : ℝ) - 1) : ℝ × ℝ) = (0, outward false) := by norm_num [outward]
    rw [p.target, h₁, sheet_arc] at hv
    rw [p.source, h₀, sheet_arc] at hw
    rw [PathDegree.gauge_deg, (hM hv).2, (hM hw).2,
      ψ.deg_eq_of_apply_eq p ρ fun r => Subtype.ext ((hp r).trans (hρ r).symm)]
    simp [m₀]

variable {J} {ψ : PathDegree ↥Γ.supportᶜ G} (hψ : J.IsAdapted ψ)

include hψ

/-- The degrees from the copies of the pieces of arcs to those of the arcs. -/
theorem IsAdapted.deg_place (r : Fin Γ'.arcs) :
    ψ.deg (Γ.copyPath (.inl (J.arc r)) (J.place r) centre) = 1 := by
  have hl := Γ.copyPath_mem_lineAt (J.arc r) (a := J.place r) rfl
  have hw : (Γ.copyPoint (.inl (J.arc r)) (J.place r) : W.W) = Γ'.arc r (1 / 2, 1 / 2, 1) :=
    (congrArg Subtype.val (J.incl_copy r)).symm
  by_cases hr : r = J.piece false
  · have ha := J.arc_piece false
    rw [← hr] at ha
    exact hψ.deg_piece true _ (hw.trans (by rw [hr]; rfl)) (by rw [← ha]; rfl) (by rwa [← ha])
  · obtain ⟨U, hU⟩ := Γ.exists_deg_line ψ (J.arc r) (z := 1) (by norm_num) one_ne_zero
    rw [hU _ hl, mul_inv_eq_one]
    refine congrArg U (Subtype.ext (hw.trans ?_))
    by_cases ha : J.arc r = J.whole
    · obtain ⟨e, rfl⟩ := J.eq_piece ha
      rw [ha, Bool.eq_true_of_not_eq_false fun he => hr (congrArg J.piece he)]
      exact hm 1 (by norm_num)
    · exact J.arc_eq_of_ne r ha ⟨by norm_num, by norm_num, by norm_num⟩

omit hm in
/-- The degree from the copy of the new coupon to that of the arc. -/
theorem IsAdapted.deg_newPlace {w v : ↥Γ.supportᶜ} {c : Path w v}
    (hc : ∀ r : I, (c r : W.W) = sheet ((J.whole, true), true) (1 - r, 1)) :
    ψ.deg (Γ.copyPath (.inl J.whole) J.newPlace centre) = ψ.deg c := by
  have hv : v = Γ.copy (.inl J.whole) := Subtype.ext (by
    have h := hc 1
    rw [c.target, Icc.coe_one, sub_self] at h
    exact h.trans (sheet_arc ((J.whole, true), true) true))
  subst hv
  exact hψ.deg_coupon true _ c (congrArg Subtype.val J.incl_new).symm
    (Γ.copyPath_mem_lineAt J.whole rfl) hc

/-- **The degrees in front of the new halves of arcs** and behind them are those of the divided
half. -/
theorem IsAdapted.deg_sheet {z : Bool} {e m : ↥Γ.supportᶜ} {c : Path e m}
    (hc : ∀ r : I, (c r : W.W) = sheet ((J.whole, true), true) (1 - r, outward z))
    {a : Fin Γ'.arcs × Bool}
    (ha : a ∈ ({(J.piece true, true), (J.piece false, false), (J.piece false, true)} :
      Set (Fin Γ'.arcs × Bool))) {w v : ↥Γ.supportᶜ} (p : Path w v)
    (hp : ∀ r : I, (p r : W.W) = sheet (a, true) (1 - r, outward z)) : ψ.deg p = ψ.deg c := by
  have hz := outward_mem z
  have hz₀ := outward_ne_zero z
  obtain ⟨u, hu⟩ := Γ.exists_deg_line ψ J.whole hz hz₀
  have hp' : ∀ r : I, (p r : W.W) = block (a, true) (1 - r, 0, outward z) := fun r =>
    (hp r).trans (sheet_outward _ _ z)
  have hw : (w : W.W) = sheet (a, true) (1, outward z) := by
    simpa using hp 0
  have hv : (v : W.W) = Γ'.arc a.1 (1 / 2, 1 / 2, outward z) := by
    refine Eq.trans ?_ (sheet_arc (a, true) z)
    simpa using hp 1
  have hm₀ : (m : W.W) = Γ.arc J.whole (1 / 2, 1 / 2, outward z) := by
    refine Eq.trans ?_ (sheet_arc ((J.whole, true), true) z)
    simpa using hc 1
  have hm₁ : (m : W.W) ∈ Γ.arc J.whole '' lineAt (outward z) :=
    hm₀ ▸ mem_image_of_mem _ ⟨rfl, by norm_num, rfl⟩
  have hl : ∀ e, a = (J.piece e, e) → ψ.deg p = u w * (u v)⁻¹ := fun e he => hu p fun r => by
    rw [hp', he]
    exact J.block_piece_mem e true ⟨by linarith [r.2.2], by linarith [r.2.1]⟩ hz
  have hn : a.1 = J.piece false → u v = u m := fun h => by
    have h₁ := J.arc_mem_lineAt (J.piece false) (t := 1 / 2) (by norm_num) hz
    rw [J.arc_piece, ← h, ← hv] at h₁
    obtain ⟨κ, hκ⟩ := Γ.exists_linePath J.whole hz hz₀ h₁ hm₁
    have h₂ := hψ.deg_piece z κ (hv.trans (by rw [h])) hm₀ hκ
    rwa [hu κ hκ, mul_inv_eq_one] at h₂
  have hk : ∀ e, a = (J.piece e, e) → u w * (u m)⁻¹ = ψ.deg c := fun e h => by
    have h₁ : (w : W.W) = Γ'.coupon (J.coupon none) (1 / 2, 1 / 2, outward z) := by
      rw [hw, h, ← J.tip_inner, sheet_coupon]
      rfl
    obtain ⟨t, ht, h₂⟩ := J.inserted (1 / 2) (by norm_num) _ hz
    obtain ⟨μ, hμ⟩ := Γ.exists_linePath J.whole hz hz₀ (w := w)
      (h₁ ▸ ⟨(1 / 2, t, outward z), ⟨rfl, ht, rfl⟩, h₂.symm⟩) hm₁
    rw [← hψ.deg_coupon z μ c h₁ hμ hc, hu μ hμ]
  rcases ha with rfl | rfl | rfl
  · obtain rfl : v = m := Subtype.ext (hv.trans ((hm _ hz).trans hm₀.symm))
    rw [hl true rfl, hk true rfl]
  · rw [hl false rfl, hn rfl, hk false rfl]
  · obtain ⟨t, ht, h, hl⟩ := J.exists_block_half (J.whole, true) true hz
    rw [J.half_whole] at h hl
    let τ : I := ⟨1 - t, by linarith [ht.2], by linarith [ht.1]⟩
    have hp₁ : ∀ r ≤ τ, p r = c r := fun r hr => Subtype.ext ((hp' r).trans ((h _
      ⟨by linarith [show (r : ℝ) ≤ 1 - t from hr], by linarith [r.2.1]⟩).trans
        ((hc r).trans (sheet_outward _ _ z)).symm))
    have hI : ∀ {t₀ t₁ : I}, t₀ ≤ t₁ → ∀ s, Icc.convexComb t₀ t₁ s ∈ Icc t₀ t₁ := fun h s =>
      uIcc_of_le h ▸ (Path.range_subpathAux _ _).le (mem_range_self s)
    have key : ∀ {v' w' : ↥Γ.supportᶜ} (q : Path w' v'),
        (∀ r ≥ τ, (q r : W.W) ∈ Γ.arc J.whole '' lineAt (outward z)) →
          ψ.deg q = ψ.deg (q.subpath 0 τ) * (u (q τ) * (u v')⁻¹) := fun q hq => by
      rw [← ψ.deg_subpath_zero_one, ψ.deg_subpath q 0 τ 1,
        hu (q.subpath τ 1) fun s => hq _ (hI unitInterval.le_one' s).1, q.target]
    have hs : ∀ r ≥ τ, (1 - r : ℝ) ∈ Icc 0 t := fun r hr =>
      ⟨by linarith [r.2.2], by linarith [show (1 - t : ℝ) ≤ r from hr]⟩
    rw [key p fun r hr => by rw [hp']; exact (hl _ (hs r hr)).1,
      key c fun r hr => by rw [hc, sheet_outward]; exact (hl _ (hs r hr)).2, hn rfl,
      ψ.deg_eq_of_apply_eq (p.subpath 0 τ) (c.subpath 0 τ)
        fun s => hp₁ _ (hI unitInterval.nonneg' s).2, hp₁ τ le_rfl]

end Insertion

end FurtherTheory.GraphHQFT.RibbonGraph

end
