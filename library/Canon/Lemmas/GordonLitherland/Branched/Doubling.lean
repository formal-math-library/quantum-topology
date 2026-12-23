/-
The two sheets over the two push-offs of a curve of the surface.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.GordonLitherland.Branched.DiscClass
import Canon.Lemmas.GordonLitherland.Branched.NormalLift
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.GordonLitherland.NormalAlong
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Doubling

Let `b` be a closed curve of the surface off its edge and `ν` a unit normal along it.  The chain
on the sheet `0` over `b(2t) + ε ν(2t)` less that on the sheet `1` over `b(2t) - ε ν(2t)` takes the
value of twice the two cones over `b` on the cocycles that vanish near the boundary of the cover.

## Main results

* `Knot.GordonLitherland.BranchFrame.linearCombination_sub_eq_lift`: the two push-offs of a family.
* `Knot.GordonLitherland.BranchFrame.linearCombination_sub_eq_two_mul_lift`: doubling.
* `Knot.GordonLitherland.BranchFrame.eventually_disc_sub_eq_two_mul_lift`: its form for loops.
-/

open scoped Manifold ContDiff Topology InnerProductSpace unitInterval
open Set Metric Filter AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.GordonLitherland.BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ}
  {π : M → EuclideanSpace ℝ (Fin 4)} (D : BranchFrame F C f π)

include D in
/-- A point of positive height over a point off the surface is in the cone domain. -/
theorem smul_mem_coneDomain {x : E3} (hx : x ∉ F) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ • (stereoInv x : EuclideanSpace ℝ (Fin 4)) ∈ coneDomain F f :=
  Or.inl ⟨mem_closedBall_zero_iff.2 ((norm_smul_stereoInv hρ.le x).trans_le hρ1),
    fun h => hx ((D.depth.smul_mem_cutSet_iff hρ).1 h).1⟩

/-- **The two push-offs of a family of points of the surface.**  On a cocycle that vanishes above
the level `r`, the first sheet over the push along the normal less the second over the opposite
push has the value of the two cones over the family. -/
theorem linearCombination_sub_eq_lift [CompactSpace M] {Y : Type} [TopologicalSpace Y]
    (q : C(Y, F)) (n : C(Y, E3)) (hq : ∀ y, (q y : E3) ∉ C) (hn : ∀ y, ‖n y‖ = 1)
    (hperp : ∀ y, ∀ w ∈ tangentConeAt ℝ F (q y : E3), ⟪n y, w⟫_ℝ = 0) {ε : ℝ}
    (hε : ε ∈ Ioo 0 D.δ) {ℓ : singularChain Y 1} (hℓ : singularChainBoundary Y 1 ℓ = 0)
    {Lp Lm : C(Y, coneDomain F f)}
    (hLp : ∀ y, (Lp y : EuclideanSpace ℝ (Fin 4)) = stereoInv ((q y : E3) + ε • n y))
    (hLm : ∀ y, (Lm y : EuclideanSpace ℝ (Fin 4)) = stereoInv ((q y : E3) - ε • n y))
    {cp cm c : singularChain (coneDomain F f) 2}
    (hcp : singularChainBoundary _ 2 cp = singularChainPush 1 Lp ℓ)
    (hcm : singularChainBoundary _ 2 cm = singularChainPush 1 Lm ℓ)
    (hc : singularChainBoundary _ 2 c = singularChainPush 1 D.pushMap (singularChainPush 1 q ℓ))
    {r : ℝ} (hr : r < 1) {α : singularCochain M ℤ 2}
    (hα : α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2) :
    Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 0) cp) -
        Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) cm) =
      Finsupp.linearCombination ℤ α (D.lift c) := by
  have hbd : ∀ w : singularChain M 3,
      Finsupp.linearCombination ℤ α (singularChainBoundary M 3 w) = 0 := fun w =>
    (linearCombination_eq_of_mem_relativeCocycles hα (Submodule.zero_mem _)
      (μ' := 0) (w := w) (by simp)).trans (map_zero _)
  let qE : C(Y, E3) := ⟨fun y => q y, continuous_subtype_val.comp q.continuous⟩
  -- the band from the pushed surface to the boundary
  let qZ : C((I × Icc (-1 : ℝ) 1) × Y, E3) := qE.comp ⟨Prod.snd, continuous_snd⟩
  let nZ : C((I × Icc (-1 : ℝ) 1) × Y, E3) := n.comp ⟨Prod.snd, continuous_snd⟩
  let uZ : C((I × Icc (-1 : ℝ) 1) × Y, ℝ) := ⟨fun z => ε * (z.1.2 : ℝ), by fun_prop⟩
  let aZ : C((I × Icc (-1 : ℝ) 1) × Y, ℝ) :=
    ⟨fun z => min 1 ((z.1.1 : ℝ) + |(z.1.2 : ℝ)|), by fun_prop⟩
  have hf : Continuous fun z : ((I × Icc (-1 : ℝ) 1) × Y) => f (qZ z) :=
    D.depth.continuous.comp qZ.continuous
  let ρZ : C((I × Icc (-1 : ℝ) 1) × Y, ℝ) := ⟨fun z => 1 - f (qZ z) + aZ z * f (qZ z),
    (continuous_const.sub hf).add (aZ.continuous.mul hf)⟩
  have hf0 : ∀ y, f (q y : E3) ∈ Ioo (0 : ℝ) 1 := fun y => D.depth.mem_Ioo _ ⟨(q y).2, hq y⟩
  have ha : ∀ z : ((I × Icc (-1 : ℝ) 1) × Y), aZ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_min zero_le_one (add_nonneg z.1.1.2.1 (abs_nonneg _)), min_le_left _ _⟩
  have hzero : ∀ z, ρZ z = 1 - f (qZ z) → uZ z = 0 := fun z h => by
    have h1 : aZ z = 0 := (mul_eq_zero.1 (add_eq_left.1 h)).resolve_right (hf0 z.2).1.ne'
    change min 1 _ = (0 : ℝ) at h1
    rcases min_choice (1 : ℝ) ((z.1.1 : ℝ) + |(z.1.2 : ℝ)|) with h2 | h2 <;> rw [h2] at h1
    · exact absurd h1 one_ne_zero
    · change ε * (z.1.2 : ℝ) = 0
      have := z.1.1.2.1
      rw [abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg (z.1.2 : ℝ))), mul_zero]
  obtain ⟨g, hg, hg0, hg1⟩ := D.exists_normalLift qZ nZ uZ ρZ (fun z => ⟨(q z.2).2, hq z.2⟩)
    (fun z => hn z.2) (fun z => hperp z.2)
    (fun z => by
      change |ε * (z.1.2 : ℝ)| < D.δ
      rw [abs_mul, abs_of_pos hε.1]
      exact (mul_le_of_le_one_right hε.1.le (abs_le.2 ⟨z.1.2.2.1, z.1.2.2.2⟩)).trans_lt hε.2)
    (fun z => le_add_of_nonneg_right (mul_nonneg (ha z).1 (hf0 z.2).1.le))
    (fun z => by
      change 1 - f (qZ z) + aZ z * f (qZ z) ≤ 1
      linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ f (qZ z) from (hf0 z.2).1.le) (ha z).2])
    hzero
  -- the prism over the family
  let ι : I → C(Y, I × Y) := fun a => ⟨fun y => (a, y), by fun_prop⟩
  obtain ⟨P, hP⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy (f := ι 0) (g := ι 1)
    { toFun := fun x => (x.1, x.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl } (n := 0) ℓ hℓ
  replace hP : singularChainBoundary (I × Y) 2 P =
      singularChainPush 1 (ι 1) ℓ - singularChainPush 1 (ι 0) ℓ := hP
  -- the edges of the band
  let sg : Fin 2 → ℝ := fun i => (-1 : ℝ) ^ (i : ℕ)
  have hσ : ∀ i, |sg i| = 1 := fun i => by simp [sg]
  have hσu : ∀ i (u : I), sg i * (u : ℝ) ∈ Icc (-1 : ℝ) 1 := fun i u => abs_le.1 <| by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg u.2.1]
    exact u.2.2
  let e₁ : Fin 2 → C(I × Y, (I × Icc (-1 : ℝ) 1) × Y) := fun i =>
    ⟨fun x => ((0, ⟨_, hσu i x.1⟩), x.2), by fun_prop⟩
  let e₂ : C(I × Y, (I × Icc (-1 : ℝ) 1) × Y) := ⟨fun x => ((x.1, ⟨0, by simp⟩), x.2), by fun_prop⟩
  let e₃ : Fin 2 → C(I × Y, (I × Icc (-1 : ℝ) 1) × Y) := fun i =>
    ⟨fun x => ((unitInterval.symm x.1, ⟨_, hσu i x.1⟩), x.2), by fun_prop⟩
  let O : C(Y, (I × Icc (-1 : ℝ) 1) × Y) := ⟨fun y => ((0, ⟨0, by simp⟩), y), by fun_prop⟩
  let sy : C((I × Icc (-1 : ℝ) 1) × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let ev : singularChain ((I × Icc (-1 : ℝ) 1) × Y) 2 →ₗ[ℤ] ℤ :=
    (Finsupp.linearCombination ℤ α).comp (singularChainPush 2 g)
  have hV : ∀ i, ev (singularChainPush 2 (e₃ i) P) = 0 := fun i => by
    refine linearCombination_eq_zero_of_mem_relativeCochains hα.1 ?_
    rw [← singularChainPush_comp]
    refine singularChainPush_mem_singularChainsIn_of_forall 2 _ (fun x => ?_) P
    have h1 : aZ (e₃ i x) = 1 := by
      change min 1 (((unitInterval.symm x.1 : I) : ℝ) + |sg i * (x.1 : ℝ)|) = 1
      rw [abs_mul, hσ, one_mul, abs_of_nonneg x.1.2.1, unitInterval.coe_symm_eq, sub_add_cancel,
        min_self]
    change r < ‖π (g (e₃ i x))‖
    have h2 : ρZ (e₃ i x) = 1 := by
      change 1 - f _ + aZ (e₃ i x) * f _ = 1
      rw [h1, one_mul, sub_add_cancel]
    rw [hg, h2, norm_smul_stereoInv zero_le_one]
    exact hr
  have hedge : ∀ i, ev (singularChainPush 2 (e₁ i) P) = ev (singularChainPush 2 e₂ P) -
      ev (singularChainPush 2 (O.comp ⟨Prod.snd, continuous_snd⟩) P) := fun i => by
    set z := singularChainPush 2 (e₁ i) P - singularChainPush 2 e₂ P - singularChainPush 2 (e₃ i) P
      with hz
    have hz0 : singularChainBoundary ((I × Icc (-1 : ℝ) 1) × Y) 2 z = 0 := by
      simp only [hz, map_sub, singularChainBoundary_singularChainPush, hP,
        ← singularChainPush_comp]
      have k1 : (e₁ i).comp (ι 0) = e₂.comp (ι 0) := ContinuousMap.ext fun y => by
        simp [e₁, e₂, ι]
      have k2 : (e₃ i).comp (ι 0) = e₂.comp (ι 1) := ContinuousMap.ext fun y => by
        simp [e₂, e₃, ι]
      have k3 : (e₁ i).comp (ι 1) = (e₃ i).comp (ι 1) := ContinuousMap.ext fun y => by
        simp [e₁, e₃, ι]
      rw [k1, k2, k3]
      abel
    obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
      (f := ContinuousMap.id ((I × Icc (-1 : ℝ) 1) × Y)) (g := O.comp sy)
      { toFun := fun x => ((⟨(1 - (x.1 : ℝ)) * (x.2.1.1 : ℝ),
            mul_nonneg (sub_nonneg.2 x.1.2.2) x.2.1.1.2.1,
            mul_le_one₀ (sub_le_self _ x.1.2.1) x.2.1.1.2.1 x.2.1.1.2.2⟩,
          ⟨(1 - (x.1 : ℝ)) * (x.2.1.2 : ℝ), abs_le.1 (by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 x.1.2.2)]
            exact mul_le_one₀ (sub_le_self _ x.1.2.1) (abs_nonneg _)
              (abs_le.2 ⟨x.2.1.2.2.1, x.2.1.2.2.2⟩))⟩), x.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun _ => by simp
        map_one_left := fun _ => by simp [O, sy] } (n := 1) z hz0
    replace hw : singularChainBoundary ((I × Icc (-1 : ℝ) 1) × Y) 3 w =
        singularChainPush 2 (O.comp sy) z - singularChainPush 2 (ContinuousMap.id _) z := hw
    have h3 := congrArg ev hw
    have e : ev (singularChainBoundary ((I × Icc (-1 : ℝ) 1) × Y) 3 w) = 0 := by
      change Finsupp.linearCombination ℤ α
        (singularChainPush 2 g (singularChainBoundary ((I × Icc (-1 : ℝ) 1) × Y) 3 w)) = 0
      rw [← singularChainBoundary_singularChainPush 3]
      exact hbd _
    have hpush : ∀ e : C(I × Y, (I × Icc (-1 : ℝ) 1) × Y), (∀ x, (e x).2 = x.2) →
        singularChainPush 2 (O.comp sy) (singularChainPush 2 e P) =
          singularChainPush 2 (O.comp ⟨Prod.snd, continuous_snd⟩) P := fun e he => by
      rw [← singularChainPush_comp]
      congr 2
      exact ContinuousMap.ext fun x => congrArg O (he x)
    have hid : ∀ e : C(I × Y, (I × Icc (-1 : ℝ) 1) × Y), singularChainPush 2 (ContinuousMap.id _)
        (singularChainPush 2 e P) = singularChainPush 2 e P := fun e => by
      rw [← singularChainPush_comp, ContinuousMap.id_comp]
    rw [e, hz] at h3
    simp only [map_sub, hpush (e₁ i) fun _ => rfl, hpush e₂ fun _ => rfl,
      hpush (e₃ i) fun _ => rfl, hid, hV i] at h3
    linarith
  -- each sheet
  have hsheet : ∀ (i : Fin 2) (L : C(Y, coneDomain F f)) (d : singularChain (coneDomain F f) 2),
      (∀ y, (L y : EuclideanSpace ℝ (Fin 4)) = stereoInv ((q y : E3) + (ε * sg i) • n y)) →
      singularChainBoundary _ 2 d = singularChainPush 1 L ℓ →
      Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) d) =
        Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) +
          ev (singularChainPush 2 (e₁ i) P) := by
    intro i L d hL hd
    have hmem : ∀ x : I × Y,
        ρZ (e₁ i x) •
          (stereoInv (qZ (e₁ i x) + uZ (e₁ i x) • nZ (e₁ i x)) : EuclideanSpace ℝ (Fin 4)) ∈
          coneDomain F f := fun x => by
      rcases eq_or_ne (uZ (e₁ i x)) 0 with h | h
      · have hx : (x.1 : ℝ) = 0 := by
          change ε * (sg i * (x.1 : ℝ)) = 0 at h
          rcases mul_eq_zero.1 h with h | h
          · exact absurd h hε.1.ne'
          · exact (mul_eq_zero.1 h).resolve_left fun h0 => by simpa [h0] using hσ i
        have h1 : ρZ (e₁ i x) = 1 - f (qZ (e₁ i x)) := by
          change 1 - f _ + min 1 (((0 : I) : ℝ) + |sg i * (x.1 : ℝ)|) * f _ = 1 - f _
          simp [hx]
        rw [h1, h, zero_smul, add_zero]
        exact push_mem_coneDomain (q x.2).2
      · refine D.smul_mem_coneDomain (D.normal_add_notMem (q x.2).2 (hn x.2) (hperp x.2) ?_ h)
          ?_ ?_
        · change |ε * (sg i * (x.1 : ℝ))| < D.δ
          rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε.1, abs_of_nonneg x.1.2.1]
          exact (mul_le_of_le_one_right hε.1.le x.1.2.2).trans_lt hε.2
        · exact lt_of_lt_of_le (sub_pos.2 (hf0 x.2).2)
            (le_add_of_nonneg_right (mul_nonneg (ha _).1 (hf0 x.2).1.le))
        · change 1 - f (q x.2 : E3) + aZ (e₁ i x) * f (q x.2 : E3) ≤ 1
          nlinarith [mul_le_of_le_one_left (hf0 x.2).1.le (ha (e₁ i x)).2]
    let H : C(I × Y, coneDomain F f) := ⟨fun x => ⟨_, hmem x⟩,
      ((ρZ.comp (e₁ i)).continuous.smul (continuous_subtype_val.comp (continuous_stereoInv.comp
        ((qZ.comp (e₁ i)).continuous.add
          ((uZ.comp (e₁ i)).continuous.smul (nZ.comp (e₁ i)).continuous))))).subtype_mk _⟩
    have hH : (D.sheetMap i).comp H = g.comp (e₁ i) := ContinuousMap.ext fun x => by
      change D.s i _ = g (e₁ i x)
      rcases x.1.2.1.eq_or_lt with hx | hx
      · have h1 : ρZ (e₁ i x) = 1 - f (qZ (e₁ i x)) := by
          change 1 - f _ + min 1 (((0 : I) : ℝ) + |sg i * (x.1 : ℝ)|) * f _ = 1 - f _
          simp [← hx]
        fin_cases i
        exacts [(hg0 _ (Or.inr h1)).symm, (hg1 _ (Or.inr h1)).symm]
      · fin_cases i
        · exact (hg0 _ (Or.inl (mul_pos hε.1 (by simpa [e₁, sg] using hx)))).symm
        · exact (hg1 _ (Or.inl (mul_neg_of_pos_of_neg hε.1 (by simpa [e₁, sg] using hx)))).symm
    have h0 : H.comp (ι 0) = D.pushMap.comp q := ContinuousMap.ext fun y => Subtype.ext <| by
      change (1 - f (q y : E3) + min 1 (((0 : I) : ℝ) + |sg i * ((0 : I) : ℝ)|) * f (q y : E3)) •
        (stereoInv ((q y : E3) + (ε * (sg i * ((0 : I) : ℝ))) • n y) : EuclideanSpace ℝ (Fin 4)) =
        (1 - f (q y : E3)) • (stereoInv (q y : E3) : EuclideanSpace ℝ (Fin 4))
      simp
    have h1 : H.comp (ι 1) = L := ContinuousMap.ext fun y => Subtype.ext <| by
      rw [hL]
      change (1 - f (q y : E3) + min 1 (((0 : I) : ℝ) + |sg i * ((1 : I) : ℝ)|) * f (q y : E3)) •
        (stereoInv ((q y : E3) + (ε * (sg i * ((1 : I) : ℝ))) • n y) : EuclideanSpace ℝ (Fin 4)) = _
      simp [hσ]
    obtain ⟨v, hv⟩ := D.exists_boundary_eq (k := 1) (z := d - c - singularChainPush 2 H P) (by
      rw [map_sub, map_sub, hd, hc, singularChainBoundary_singularChainPush, hP, map_sub,
        ← singularChainPush_comp, ← singularChainPush_comp, ← singularChainPush_comp, h0, h1]
      abel)
    have h := hbd (singularChainPush 3 (D.sheetMap i) v)
    rw [singularChainBoundary_singularChainPush, hv] at h
    simp only [map_sub, ← singularChainPush_comp, hH] at h
    change _ = _ + Finsupp.linearCombination ℤ α (singularChainPush 2 g (singularChainPush 2 _ P))
    rw [← singularChainPush_comp]
    linarith
  rw [hsheet 0 Lp cp (fun y => by simp [hLp, sg]) hcp,
    hsheet 1 Lm cm (fun y => by simp [hLm, sg, sub_eq_add_neg]) hcm, hedge 0, hedge 1, lift,
    map_sub]
  ring

/-- **Doubling.**  For small `ε` the sheet `0` over `b(2t) + ε ν(2t)` less the sheet `1` over
`b(2t) - ε ν(2t)` has on a cocycle vanishing above `r` twice the value of the cones over `b`. -/
theorem linearCombination_sub_eq_two_mul_lift [CompactSpace M] {b ν : ℝ → E3}
    (hb : Continuous b) (hbp : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F \ C)
    (hν : IsTransferLinkingNumber.IsNormalAlong F b ν) {ε : ℝ} (hε : ε ∈ Ioo 0 D.δ)
    {x₀ : F} {γ : Path x₀ x₀} (hγ : ∀ s : I, (γ s : E3) = b (2 * Real.pi * s))
    {c : singularChain (coneDomain F f) 2}
    (hc : singularChainBoundary _ 2 c =
      singularChainPush 1 D.pushMap (Finsupp.single (ofPath γ) 1))
    {zp zm : C(ℝ, E3)} (hzp : ∀ t, zp t = b (2 * t) + ε • ν (2 * t))
    (hzm : ∀ t, zm t = b (2 * t) - ε • ν (2 * t)) {cp cm : singularChain (coneDomain F f) 2}
    (hcp : IsDisc F f zp cp) (hcm : IsDisc F f zm cm)
    {r : ℝ} (hr : r < 1) {α : singularCochain M ℤ 2}
    (hα : α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2) :
    Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 0) cp) -
        Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) cm) =
      2 * Finsupp.linearCombination ℤ α (D.lift c) := by
  have hb2 : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun t => by
    show b (2 * (t + 2 * Real.pi)) = b (2 * t)
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring, hbp, hbp]
  have hν2 := hν.periodic_double D.isSurfaceAt D.isSurfaceWithEdgeAt (fun t => (hbF t).1) hbp
  have hcb : Continuous fun t => b (2 * t) := hb.comp (continuous_const.mul continuous_id)
  have hcν : Continuous fun t => ν (2 * t) :=
    hν.1.continuous.comp (continuous_const.mul continuous_id)
  set bC := curveLoop _ hcb hb2 with hbC
  set nC := curveLoop _ hcν hν2 with hnC
  have hbe : ∀ t, bC (Circle.exp t) = b (2 * t) := curveLoop_exp _ hcb hb2
  have hne : ∀ t, nC (Circle.exp t) = ν (2 * t) := curveLoop_exp _ hcν hν2
  have hmem : ∀ w, bC w ∈ F \ C := fun w => by
    obtain ⟨t, rfl⟩ := exists_exp_eq w
    exact (hbe t).symm ▸ hbF _
  have hn : ∀ w, ‖nC w‖ = 1 ∧ ∀ v ∈ tangentConeAt ℝ F (bC w), ⟪nC w, v⟫_ℝ = 0 := fun w => by
    obtain ⟨t, rfl⟩ := exists_exp_eq w
    rw [hbe, hne]
    exact hν.2 _
  let qC : C(Circle, F) := ⟨fun w => ⟨bC w, (hmem w).1⟩, bC.continuous.subtype_mk _⟩
  -- the curves over the two push-offs
  have hmemL : ∀ (s : ℝ), |s| < D.δ → s ≠ 0 → ∀ w,
      (stereoInv (bC w + s • nC w) : EuclideanSpace ℝ (Fin 4)) ∈ coneDomain F f :=
    fun s hs hs0 w => by
    simpa using D.smul_mem_coneDomain
      (D.normal_add_notMem (hmem w).1 (hn w).1 (hn w).2 hs hs0) one_pos le_rfl
  have hloop : ∀ (s : ℝ) (z : C(ℝ, E3)) (hs : |s| < D.δ) (hs0 : s ≠ 0),
      (∀ t, z t = b (2 * t) + s • ν (2 * t)) → ∀ d : singularChain (coneDomain F f) 1,
      singularChainPush 1 ((ContinuousMap.id (EuclideanSpace ℝ (Fin 4))).restrict (coneDomain F f))
        d = loopChain 1 z →
      d = singularChainPush 1 ⟨fun w => ⟨_, hmemL s hs hs0 w⟩, (continuous_subtype_val.comp
        (continuous_stereoInv.comp (bC.continuous.add (nC.continuous.const_smul s)))).subtype_mk _⟩
          (Finsupp.single (ofPath (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) 1) := by
    intro s z hs hs0 hz d hd
    refine singularChainPush_injective 1
      (f := (ContinuousMap.id (EuclideanSpace ℝ (Fin 4))).restrict (coneDomain F f))
      Subtype.val_injective ?_
    have hper : Function.Periodic z (2 * Real.pi) := fun t => by
      have h1 := hb2 t
      have h2 := hν2 t
      simp only at h1 h2
      rw [hz, hz, h1, h2]
    rw [hd, loopChain_eq_single_ofPath 1 hper, ← singularChainPush_comp, singularChainPush_single]
    congr 1
    refine ext_toMap fun x => ?_
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath,
      loopPath_apply, one_smul, hz]
    change _ = (stereoInv (bC (Circle.exp _) + s • nC (Circle.exp _)) : EuclideanSpace ℝ (Fin 4))
    rw [hbe, hne]
  have hεa : |ε| < D.δ := by rw [abs_of_pos hε.1]; exact hε.2
  set ℓ₀ := Finsupp.single (ofPath (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) (1 : ℤ)
    with hℓ₀
  have hℓc : singularChainBoundary Circle 1 ℓ₀ = 0 := by
    rw [hℓ₀, singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp
  obtain ⟨c₂, hc₂⟩ := D.exists_boundary_eq (k := 0)
    (z := singularChainPush 1 D.pushMap
      (singularChainPush 1 qC ℓ₀))
    (by rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
      hℓc, map_zero, map_zero])
  rw [D.linearCombination_sub_eq_lift qC nC (fun w => (hmem w).2) (fun w => (hn w).1)
    (fun w => (hn w).2) hε hℓc (fun w => rfl)
    (fun w => by
      change (stereoInv (bC w + (-ε) • nC w) : EuclideanSpace ℝ (Fin 4)) = _
      rw [neg_smul, ← sub_eq_add_neg]; rfl)
    (hloop ε zp hεa hε.1.ne' hzp _ hcp)
    (hloop (-ε) zm (by rwa [abs_neg]) (neg_ne_zero.2 hε.1.ne')
      (fun t => by rw [hzm, neg_smul, sub_eq_add_neg]) _ hcm) hc₂ hr hα]
  -- the loop run twice
  have hq2 : singularSimplexMap 1 qC (ofPath (FundamentalGroup.circleLoop
      (ContinuousMap.id Circle))) = ofPath (γ.trans γ) := by
    refine ext_toMap fun s => ?_
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    refine Subtype.ext ?_
    change bC (Circle.exp (2 * Real.pi * s 1)) = ((γ.trans γ) ⟨s 1, coord_one_mem s⟩ : E3)
    rw [hbe, Path.trans_apply]
    split_ifs with h
    · rw [hγ]
      congr 1
      change _ = 2 * Real.pi * (2 * s 1)
      ring
    · rw [hγ]
      change _ = b (2 * Real.pi * (2 * s 1 - 1))
      rw [← hbp.sub_eq (2 * (2 * Real.pi * s 1))]
      congr 1
      ring
  set T : singularChain F 2 :=
    Finsupp.single (Hurewicz.mapSimplex 2 (Hurewicz.transTriangle γ γ)) 1 with hT
  have hbT : singularChainBoundary F 2 T =
      2 • Finsupp.single (ofPath γ) 1 - Finsupp.single (ofPath (γ.trans γ)) 1 := by
    rw [hT, singularChainBoundary_single_succ, Fin.sum_univ_three, Hurewicz.δ_zero_transTriangle,
      Hurewicz.δ_one_transTriangle, Hurewicz.δ_two_transTriangle,
      Hurewicz.pathSimplex_eq_ofPath, Hurewicz.pathSimplex_eq_ofPath]
    simp [two_smul, sub_eq_add_neg, add_assoc, add_comm]
  obtain ⟨v, hv⟩ := D.exists_boundary_eq (k := 1)
    (z := c₂ - 2 • c + singularChainPush 2 D.pushMap T) (by
      rw [map_add, map_sub, map_nsmul, hc₂, hc, singularChainBoundary_singularChainPush, hbT,
        singularChainPush_single, hq2, map_sub, map_nsmul]
      abel)
  have hbd : ∀ i, Finsupp.linearCombination ℤ α
      (singularChainPush 2 (D.sheetMap i) (singularChainBoundary _ 3 v)) = 0 := fun i => by
    rw [← singularChainBoundary_singularChainPush 3]
    exact (linearCombination_eq_of_mem_relativeCocycles hα (Submodule.zero_mem _)
      (μ' := 0) (w := singularChainPush 3 (D.sheetMap i) v) (by simp)).trans (map_zero _)
  have h0 := hbd 0
  have h1 := hbd 1
  simp only [hv, map_add, map_sub, map_nsmul, ← singularChainPush_comp] at h0 h1
  rw [D.sheetMap_comp_pushMap] at h0
  simp only [lift, map_sub, nsmul_eq_mul, Nat.cast_ofNat] at h0 h1 ⊢
  linarith

/-- **Doubling**, for the loops of the form: for small `ε` the two push-offs are smooth closed
curves off the surface and their discs on the two sheets have twice the value of the cones. -/
theorem eventually_disc_sub_eq_two_mul_lift [CompactSpace M] {b : C(Circle, F)} {β : C(ℝ, E3)}
    (hβ : ∀ t, β t = b (Circle.exp t)) (hsm : ContDiff ℝ ∞ β) (hbC : ∀ w, (b w : E3) ∉ C)
    {ν : ℝ → E3} (hν : IsTransferLinkingNumber.IsNormalAlong F β ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ zp zm : C(ℝ, E3),
      (⇑zp = fun t => β (2 * t) + ε • ν (2 * t)) ∧ (⇑zm = fun t => β (2 * t) - ε • ν (2 * t)) ∧
      IsLoopIn Fᶜ zp ∧ IsLoopIn Fᶜ zm ∧
      ∀ r < (1 : ℝ), ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
        ∀ cp cm, IsDisc F f zp cp → IsDisc F f zm cm → ∀ (c : singularChain _ 2),
          singularChainBoundary (coneDomain F f) 2 c = singularChainPush 1 D.pushMap
            (Finsupp.single (ofPath (FundamentalGroup.circleLoop b)) 1) →
          Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 0) cp) -
              Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) cm) =
            2 * Finsupp.linearCombination ℤ α (D.lift c) := by
  have hbp : Function.Periodic β (2 * Real.pi) := fun t => by
    simp [hβ, Circle.exp_add, Circle.exp_two_pi]
  have hbF : ∀ t, β t ∈ F \ C := fun t => by
    rw [hβ]
    exact ⟨(b _).2, hbC _⟩
  have hb2 : Function.Periodic (fun t => β (2 * t)) (2 * Real.pi) := fun t => by
    show β (2 * (t + 2 * Real.pi)) = β (2 * t)
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring, hbp, hbp]
  have hν2 := hν.periodic_double D.isSurfaceAt D.isSurfaceWithEdgeAt (fun t => (hbF t).1) hbp
  filter_upwards [Ioo_mem_nhdsGT D.retraction.pos] with ε hε
  have hloop : ∀ s : ℝ, |s| = ε → IsLoopIn Fᶜ fun t => β (2 * t) + s • ν (2 * t) := fun s hs =>
    { contDiff := (hsm.comp (contDiff_const.mul contDiff_id)).add
        ((hν.1.comp (contDiff_const.mul contDiff_id)).const_smul s)
      periodic := fun t => by
        have h1 := hb2 t
        have h2 := hν2 t
        simp only at h1 h2 ⊢
        rw [h1, h2]
      mem := fun t => D.normal_add_notMem (hbF _).1 (hν.2 _).1 (hν.2 _).2 (hs ▸ hε.2)
        fun h0 => hε.1.ne (by rw [← hs, h0, abs_zero]) }
  have hp := hloop ε (abs_of_pos hε.1)
  have hm : IsLoopIn Fᶜ fun t => β (2 * t) - ε • ν (2 * t) := by
    simpa [sub_eq_add_neg] using hloop (-ε) (by rw [abs_neg, abs_of_pos hε.1])
  refine ⟨⟨_, hp.contDiff.continuous⟩, ⟨_, hm.contDiff.continuous⟩, rfl, rfl, hp, hm,
    fun r hr α hα cp cm hcp hcm c hc => ?_⟩
  exact D.linearCombination_sub_eq_two_mul_lift β.continuous hbp hbF hν hε
    (fun s => (hβ _).symm) hc (fun _ => rfl) (fun _ => rfl) hcp hcm hr hα

end Knot.GordonLitherland.BranchFrame
