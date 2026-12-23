/-
The symmetries of the discs of a setting with given ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NearSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps

/-!
# Symmetries of discs

Affine maps of the half plane, with scalings that keep the target, carry discs with given ends to
such discs; other symmetries do not.  Symmetries between near discs are near the identity.

## Main results

* `KnotContact.Gluing.eventually_near_cylinderMaps`: symmetries between near discs.
* `KnotContact.Gluing.move_mem_cylinderMaps`: affine maps and scalings.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν}
  {k : ℕ} {c : ν} {e : Fin k → ν} {T : Target} {S : Subgroup ℝˣ}

/-- **Symmetries of discs are near the identity** when they move discs little, and they fix
infinity.  No cylinder at a finite puncture looks from there like that at infinity. -/
theorem eventually_near_cylinderMaps (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (hne : S ≠ ⊥ → k = 1 → ∑ i, V.action (e i) < V.action c)
    (hturn : ∀ i, ∀ s : ℝ, 0 < s → ∃ z ∈ upperHalf, z ≠ 0 ∧
      V.map c z ≠ scaleFibre s (V.map (e i) (-z⁻¹))) :
    (∀ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ S → ∀ u ∈ cylinderMaps T L R V c e,
      HalfMap.move g s u ∈ cylinderMaps T L R V c e → g 1 0 = 0) ∧
    ∀ u ∈ cylinderMaps T L R V c e, ∀ ε > 0,
      ∀ᶠ q in 𝓝[cylinderMaps T L R V c e] u ×ˢ 𝓝[cylinderMaps T L R V c e] u,
        ∀ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ S → HalfMap.move g s q.1 = q.2 →
          ‖((g • I : ℍ) : ℂ) - Complex.I‖ < ε ∧ |(s : ℝ) - 1| < ε := by
  have hpos : ∀ s : ℝˣ, s ∈ S → 0 < (s : ℝ) := fun s hs => by
    obtain rfl | ⟨rfl, -⟩ := hS
    · rw [Subgroup.mem_bot.1 hs]
      exact one_pos
    · exact hs
  have h0 : ∀ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ S → ∀ u ∈ cylinderMaps T L R V c e,
      HalfMap.move g s u ∈ cylinderMaps T L R V c e → g 1 0 = 0 := by
    rintro g s hs u ⟨b, w, -, hw, huw⟩ ⟨b', w', -, hw', huw'⟩
    refine h.apply_eq_zero_of_move hw hw' hturn (hpos s hs) fun z => ?_
    rw [← huw', ← huw]
    rfl
  refine ⟨h0, fun u hu ε hε => ?_⟩
  by_contra hcon
  have hmem : ∀ᶠ q in 𝓝[cylinderMaps T L R V c e] u ×ˢ 𝓝[cylinderMaps T L R V c e] u,
      q.1 ∈ cylinderMaps T L R V c e ∧ q.2 ∈ cylinderMaps T L R V c e :=
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
  obtain ⟨q, hq, hqn⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hmem)
  simp only [not_forall, exists_prop] at hqn
  choose hqn hA using hqn
  choose g s hs hgs hfar using hqn
  obtain ⟨b, w, hb, hw, huw⟩ := hu
  choose a v ha hv hqv using fun n => (hA n).1
  have hg0 : ∀ n, g n 1 0 = 0 := fun n => h0 (g n) (s n) (hs n) _ (hA n).1 (hgs n ▸ (hA n).2)
  obtain ⟨hq1, hq2⟩ := tendsto_prod_iff'.1 hq
  replace hq1 := (tendsto_nhdsWithin_iff.1 hq1).1
  replace hq2 := (tendsto_nhdsWithin_iff.1 hq2).1
  -- the symmetries are affine
  let σ : ℕ → ℝ := fun n => (g n • I : ℍ).im
  let y : ℕ → ℝ := fun n => (g n • I : ℍ).re
  have hσ : ∀ n, 0 < σ n := fun n => (g n • I : ℍ).im_pos
  have hgz : ∀ n (z : ℍ), ((g n • z : ℍ) : ℂ) = y n + σ n * z := fun n z =>
    (coe_smul_of_apply_eq_zero (hg0 n) z).trans (add_comm _ _)
  have hconv : TendstoLocallyUniformlyOn v w atTop {z | 0 < z.im} := by
    have hc : ContinuousOn ofComplex {z | 0 < z.im} := ofComplex.continuousOn.mono
      fun z (hz : 0 < z.im) => ⟨⟨z, hz⟩, mem_univ _, rfl⟩
    have h1 := (tendstoLocallyUniformlyOn_univ.2
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hq1)).comp _ (mapsTo_univ _ _) hc
    refine (h1.congr fun n z (hz : 0 < z.im) => ?_).congr_right fun z (hz : 0 < z.im) => ?_
    · rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, hqv]
    · rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, huw]
  have hdisc := h.tendstoDisc (fun n => ⟨hT, hv n⟩) ⟨hT, hw⟩
    ⟨Compactness.tendstoSmoothlyOn_const _ _ _, Compactness.tendstoSmoothlyOn_const _ _ _⟩
    (fun n i j hij => ha n (hb.lt_iff_lt.1 hij)) hconv
  have hne' : (∀ n, (s n : ℝ) = 1) ∨ (∀ s : ℝ, 0 < s → (T.scale s).IsSame T) ∧
      (k = 1 → ∑ i, V.action (e i) < V.action c) := by
    by_cases hS0 : S = ⊥
    · subst hS0
      exact .inl fun n => by rw [Subgroup.mem_bot.1 (hs n), Units.val_one]
    · exact .inr ⟨(hS.resolve_left hS0).2, hne hS0⟩
  have hlim : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => scaleFibre (s n) (v n (y n + σ n * z))) atTop (𝓝 (w z)) := fun z hz => by
    have h1 := ((continuous_eval_const (⟨z, hz⟩ : ℍ)).tendsto u).comp hq2
    rw [huw] at h1
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, ← hgs n, ← hgz n ⟨z, hz⟩, ← hqv]
    rfl
  obtain ⟨φ, hφ, hφ'⟩ := h.exists_tendsto_one hT hw hdisc (y := y) (σ := σ) (s := fun n => s n)
    (fun n => ⟨hσ n, hpos _ (hs n)⟩) hne' hlim fun z hz => .of_forall fun n => by
      have h1 : 0 < (y n + σ n * z : ℂ).im := by simpa using mul_pos (hσ n) hz
      exact ⟨h1.le, fun i => Compactness.ne_ofReal_of_im_pos h1 _⟩
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 1, 1),
      ‖(p.1 + p.2.1 * Complex.I - Complex.I : ℂ)‖ < ε ∧ |p.2.2 - 1| < ε := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hε) |>.and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hε))
  obtain ⟨n, hn⟩ := (hφ'.eventually h1).exists
  refine hfar (φ n) ?_
  rw [hgz]
  exact hn

/-- Affine maps and scalings that keep the target carry discs to discs. -/
theorem move_mem_cylinderMaps (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {g : SL(2, ℝ)} (hg : g 1 0 = 0)
    {s : ℝ} (hs : 0 < s) (hsT : (T.scale s⁻¹).IsSame T) {u : HalfMap}
    (hu : u ∈ cylinderMaps T L R V c e) : HalfMap.move g s u ∈ cylinderMaps T L R V c e := by
  obtain ⟨b, w, hb, hw, huw⟩ := hu
  have hσ := (g • I : ℍ).im_pos
  refine ⟨_, _, fun i j hij => ?_, hsT.isEndDisc (hw.comp_affine h hT hσ (g • I : ℍ).re hs),
    fun z => ?_⟩
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (hb hij) _) hσ
  · have h1 := (coe_smul_of_apply_eq_zero hg z).trans (add_comm _ _)
    rw [coe_im, coe_re] at h1
    rw [← h1, ← huw]
    rfl

end KnotContact.Gluing
