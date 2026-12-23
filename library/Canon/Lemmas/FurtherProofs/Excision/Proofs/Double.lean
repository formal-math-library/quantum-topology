/-
The standard cobordism of an excision along tori and the one back make one manifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.FurtherProofs.Excision.Proofs.DoubleSpace

/-!
# The composite of two excision cobordisms

## Main results

* `FarTopology.Excision.TorusExcision.DoubleSpace.exists_half`: a standard cobordism as a part of
  the composite.
* `FarTopology.Excision.TorusExcision.nonempty_double`: the composite exists.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- Where the ring meets the line times `Y`. -/
theorem DoubleSpace.eq_of_body_eq_ring (P : D.DoubleSpace) {p : ℝ × X.Y} (hp : p ∈ D.unslit)
    {θ : Circle × Circle} {u : ℂ} (hu : u ≠ 0) (h : P.body p = P.ring (θ, u)) :
    p = ((doublePlane u).re, D.collar (if 1 < ‖u‖ then 0 else 1) (θ, (doublePlane u).im)) := by
  have h1 : ‖u‖ ≠ 1 := fun h1 => P.ring_notMem θ u h1 ⟨p, hp, h⟩
  rw [P.ring_eq θ u hu h1] at h
  exact P.injOn_body hp ((D.mem_unslit_iff _ _).2 fun h2 => h1 ((norm_eq_one_iff hu).2 h2)) h

/-- Where the neck of a standard cobordism meets the line times `Y`. -/
theorem StandardCobordism.eq_of_body_eq_neck (S : D.StandardCobordism) {p : ℝ × X.Y}
    (hp : p.2 ∉ D.tori) {θ : Circle × Circle} {z : ℂ} (h : S.body p = S.neck (θ, z)) :
    (z ^ 2).im ≠ 0 ∧
      p = ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) := by
  have h1 : (z ^ 2).im ≠ 0 := fun h1 => S.neck_notMem θ z h1 ⟨p, ⟨trivial, hp⟩, h⟩
  rw [S.neck_eq θ z h1] at h
  exact ⟨h1, S.injOn_body ⟨trivial, hp⟩ ⟨trivial, D.isCollarPair.notMem_coreTori _ _ h1⟩ h⟩

/-- A standard cobordism is a part of the composite, if the time and the plane of the neck change
accordingly. -/
theorem DoubleSpace.exists_half (P : D.DoubleSpace) {Z Z' : TwistedLink} {E : TorusExcision Z Z'}
    (S : E.StandardCobordism) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < deriv τ s)
    {h : Z.Y → X.Y} (hh : BijOn h E.toriᶜ D.toriᶜ)
    (hhd : ∀ y ∉ E.tori, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h y) {M : ℂ → ℂ}
    (hM : Function.Injective M) (hMd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ M)
    (hM0 : ∀ z, M z ≠ 0) (hMr : ∀ u ≠ 0, (doublePlane u).re ∈ range τ → u ∈ range M)
    (hMp : ∀ z, doublePlane (M z) = ⟨τ (z ^ 2).re, (z ^ 2).im⟩)
    (hglue : ∀ θ z, (z ^ 2).im ≠ 0 → h (E.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) =
      D.collar (if 1 < ‖M z‖ then 0 else 1) (θ, (z ^ 2).im)) :
    ∃ F : S.W → P.V, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F ∧ Function.Injective F ∧
      range F = {v | P.time v ∈ range τ} ∧
      (∀ s, ∀ y ∉ E.tori, F (S.body (s, y)) = P.body (τ s, h y)) ∧
      ∀ θ z, F (S.neck (θ, z)) = P.ring (θ, M z) := by
  have hm := strictMono_of_deriv_pos hd
  have hun {s : ℝ} {y : Z.Y} (hy : y ∉ E.tori) : (τ s, h y) ∈ D.unslit :=
    fun h1 => absurd h1 (hh.mapsTo hy)
  obtain ⟨F, hF, hF'⟩ := exists_desc S.injOn_body S.injective_neck.injOn
    (by rw [image_univ]; exact S.cover) (fun p => P.body (τ p.1, h p.2))
    (fun q => P.ring (q.1, M q.2)) (by
      rintro ⟨s, y⟩ ⟨-, hy⟩ ⟨θ, z⟩ - h1
      obtain ⟨h2, h3⟩ := S.eq_of_body_eq_neck hy h1
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
      have h4 : ‖M z‖ ≠ 1 := fun h4 => h2 (by
        have h5 := ((norm_eq_one_iff (hM0 z)).1 h4).1
        rwa [hMp] at h5)
      show P.body (_, h _) = P.ring (θ, M z)
      rw [P.ring_eq θ _ (hM0 z) h4, hMp, hglue θ z h2])
  replace hF (s : ℝ) {y : Z.Y} (hy : y ∉ E.tori) : F (S.body (s, y)) = P.body (τ s, h y) :=
    hF (s, y) ⟨trivial, hy⟩
  replace hF' (θ : Circle × Circle) (z : ℂ) : F (S.neck (θ, z)) = P.ring (θ, M z) :=
    hF' (θ, z) trivial
  have hcov (x : S.W) : (∃ s, ∃ y ∉ E.tori, S.body (s, y) = x) ∨ ∃ θ z, S.neck (θ, z) = x := by
    rcases S.cover.superset (mem_univ x) with ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩
    · exact .inl ⟨s, y, hy, rfl⟩
    · exact .inr ⟨θ, z, rfl⟩
  -- the two pieces
  have hmix {s : ℝ} {y : Z.Y} (hy : y ∉ E.tori) {θ : Circle × Circle} {z : ℂ}
      (h1 : P.body (τ s, h y) = P.ring (θ, M z)) : S.body (s, y) = S.neck (θ, z) := by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (P.eq_of_body_eq_ring (hun hy) (hM0 z) h1)
    rw [hMp] at h2 h3
    have h4 : (z ^ 2).im ≠ 0 := fun h4 => hh.mapsTo hy (by
      rw [show h y = _ from h3, h4]
      exact mem_iUnion.2 ⟨_, θ, rfl⟩)
    rw [S.neck_eq θ z h4, hm.injective h2]
    refine congrArg (fun y => S.body (_, y)) (hh.injOn hy
      (E.isCollarPair.notMem_coreTori _ _ h4) ?_)
    rw [hglue θ z h4]
    exact h3
  refine ⟨F, fun x => ?_, fun x x' hx => ?_, Subset.antisymm ?_ fun v ⟨s, hs⟩ => ?_,
    fun s y hy => hF s hy, hF'⟩
  · rcases hcov x with ⟨s, y, hy, rfl⟩ | ⟨θ, z, rfl⟩
    · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ s :=
        Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
          (Eventually.of_forall fun t => hτ.contDiffAt)
          (hτ.differentiable (by simp) s).hasDerivAt.hasFDerivAt
          ⟨fun a b hab => mul_right_cancel₀ (hd s).ne' hab,
            fun b => ⟨b / deriv τ s, div_mul_cancel₀ b (hd s).ne'⟩⟩
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (S.isLocalDiffeomorphOn_body ⟨(s, y), ⟨trivial, hy⟩⟩)
        ((h1.prodMap (hhd y hy)).comp _ _ (P.isLocalDiffeomorphOn_body ⟨_, hun hy⟩)) ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        ((isClosed_tori E).isOpen_compl.mem_nhds hy)] with q hq using hF q.1 hq
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (S.isLocalDiffeomorph_neck (θ, z))
        ((IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph θ)
          (hMd z)).comp _ _ (P.isLocalDiffeomorphOn_ring ⟨(θ, M z), hM0 z⟩))
        (Eventually.of_forall fun q => hF' q.1 q.2)
  · rcases hcov x with ⟨s, y, hy, rfl⟩ | ⟨θ, z, rfl⟩ <;>
      rcases hcov x' with ⟨s', y', hy', rfl⟩ | ⟨θ', z', rfl⟩
    · rw [hF s hy, hF s' hy'] at hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (P.injOn_body (hun hy) (hun hy') hx)
      rw [hm.injective h1, hh.injOn hy hy' h2]
    · rw [hF s hy, hF'] at hx
      exact hmix hy hx
    · rw [hF s' hy', hF'] at hx
      exact (hmix hy' hx.symm).symm
    · rw [hF', hF'] at hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (P.injOn_ring (hM0 z) (hM0 z') hx)
      rw [show θ = θ' from h1, hM h2]
  · rintro _ ⟨x, rfl⟩
    rcases hcov x with ⟨s, y, hy, rfl⟩ | ⟨θ, z, rfl⟩
    · rw [hF s hy, mem_ofPred_eq, P.time_body _ (hun hy)]
      exact ⟨s, rfl⟩
    · rw [hF', mem_ofPred_eq, P.time_ring _ _ (hM0 z), hMp]
      exact ⟨_, rfl⟩
  · rcases P.cover.superset (mem_univ v) with ⟨⟨t, y⟩, hp, rfl⟩ | ⟨⟨θ, u⟩, hu, rfl⟩
    · rw [P.time_body _ hp] at hs
      by_cases hy : y ∈ D.tori
      · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨u, hu, hu1, hut, huk⟩ := exists_doublePlane_eq (w := ⟨t, 0⟩)
          ((D.mem_unslit_iff k θ).1 hp) k
        obtain ⟨z, rfl⟩ := hMr u hu ⟨s, by rw [hut]; exact hs⟩
        refine ⟨S.neck (θ, z), ?_⟩
        rw [hF', P.ring_eq θ _ hu hu1, hut, huk]
      · obtain ⟨y', hy', rfl⟩ := hh.surjOn hy
        exact ⟨S.body (s, y'), by rw [hF s hy', hs]⟩
    · rw [P.time_ring θ u hu] at hs
      obtain ⟨z, rfl⟩ := hMr u hu ⟨s, hs⟩
      exact ⟨S.neck (θ, z), hF' θ z⟩

/-- **The composite exists.** -/
theorem nonempty_double (S : D.StandardCobordism) (S' : D.symm.StandardCobordism) :
    Nonempty (Double S S') := by
  obtain ⟨P⟩ := D.nonempty_doubleSpace
  obtain ⟨τ, hτ, hd, hr, h0, h1⟩ := exists_halfClock
  have hev : ∀ᶠ s in 𝓝 0, τ s = s - 1 := by
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs using
      h0 s hs.le
  have hsq (z : ℂ) : (z ^ 2).im = 2 * (z.re * z.im) := by
    rw [sq, Complex.mul_im]
    ring
  -- the early part
  obtain ⟨L, hL, hLr, hL'⟩ := exists_squareLift hτ hd hr hev
  have hL0 (z : ℂ) : L z ≠ 0 := fun h => by
    have h2 : (L z).re < 0 := hLr.subset ⟨z, rfl⟩
    simp [h] at h2
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := P.exists_half S hτ hd (bijOn_id _)
    (fun y _ => (Diffeomorph.refl (𝓡 3) X.Y ∞).isLocalDiffeomorph y) hL (fun z => (hL' z).2.1) hL0
    (fun u _ hu' => hLr.superset (re_doublePlane_neg_iff.1 (hr.subset hu')))
    (fun z => (hL' z).1) (fun θ z hz => by
      have h2 : 0 < z.im ↔ 1 < ‖L z‖ := by
        refine ⟨(hL' z).2.2.1, fun h2 => ?_⟩
        rcases lt_trichotomy z.im 0 with h3 | h3 | h3
        · exact absurd h2 ((hL' z).2.2.2 h3).not_gt
        · exact absurd (by rw [hsq, h3, mul_zero, mul_zero]) hz
        · exact h3
      simp only [h2, id_eq])
  -- the late part
  obtain ⟨M, hM, hMr, hM'⟩ := exists_squareLift_pos hτ hd hr hev
  have hM0 (z : ℂ) : M z ≠ 0 := fun h => by
    have h2 : 0 < (M z).re := hMr.subset ⟨z, rfl⟩
    simp [h] at h2
  have hd' (s : ℝ) : HasDerivAt (fun s => -τ (-s)) (deriv τ (-s)) s := by
    refine ((hτ.differentiable (by simp) (-s)).hasDerivAt.comp s
      (hasDerivAt_neg s)).fun_neg.congr_deriv ?_
    ring
  have hr' : range (fun s => -τ (-s)) = Ioi 0 := by
    refine Subset.antisymm ?_ fun b (hb : 0 < b) => ?_
    · rintro _ ⟨s, rfl⟩
      have h2 : τ (-s) < 0 := hr.subset ⟨-s, rfl⟩
      exact neg_pos.2 h2
    · obtain ⟨s, hs⟩ := hr.superset (neg_lt_zero.2 hb)
      exact ⟨-s, by simp only [neg_neg, hs]⟩
  have hopen : IsOpen D.symm.toriᶜ := (isClosed_tori D.symm).isOpen_compl
  obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := P.exists_half S' (τ := fun s => -τ (-s))
    (hτ.comp contDiff_neg).neg (fun s => by rw [(hd' s).deriv]; exact hd _) (h := D.uncut)
    ⟨D.mapsTo_uncut, fun y hy y' hy' h => by rw [← D.cut_uncut y hy, h, D.cut_uncut y' hy'],
      fun y hy => ⟨D.cut y, D.mapsTo_cut hy, D.uncut_cut y hy⟩⟩
    (fun y hy => (D.preserves_uncut y hy).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hopen.mem_nhds hy] with z hz using
        D.contMDiffOn_uncut.contMDiffAt (hopen.mem_nhds hz)))
    hM (fun z => (hM' z).2.1) hM0
    (fun u _ hu' => hMr.superset (by
      have h2 : 0 < (doublePlane u).re := hr'.subset hu'
      have h3 : (doublePlane (-u)).re < 0 := by
        rw [doublePlane_neg]
        exact neg_neg_iff_pos.2 h2
      have h4 := re_doublePlane_neg_iff.1 h3
      exact neg_neg_iff_pos.1 h4)) (fun z => (hM' z).1) (fun θ z hz => by
      rw [hsq] at hz ⊢
      have h2 := right_ne_zero_of_mul hz
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2) with h3 | h3 <;>
        rcases lt_or_gt_of_ne (right_ne_zero_of_mul h2) with h4 | h4
      · rw [if_neg h4.not_gt, if_pos ((hM' z).2.2.1 h3)]
        exact D.symm.cut_pos 1 θ _ (mul_pos two_pos (mul_pos_of_neg_of_neg h3 h4))
      · rw [if_pos h4, if_pos ((hM' z).2.2.1 h3)]
        exact D.symm.cut_neg 0 θ _ (mul_neg_of_pos_of_neg two_pos (mul_neg_of_neg_of_pos h3 h4))
      · rw [if_neg h4.not_gt, if_neg ((hM' z).2.2.2 h3).not_gt]
        exact D.symm.cut_neg 1 θ _ (mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg h3 h4))
      · rw [if_pos h4, if_neg ((hM' z).2.2.2 h3).not_gt]
        exact D.symm.cut_pos 0 θ _ (mul_pos two_pos (mul_pos h3 h4)))
  exact ⟨{ P with
    early := F
    late := G
    clock := τ
    strictMono_clock := strictMono_of_deriv_pos hd
    clock_of_nonpos := fun s hs => h0 s (hs.trans (by norm_num))
    clock_of_one_le := h1
    isLocalDiffeomorph_early := hF1
    injective_early := hF2
    range_early := by rw [hF3, hr]; rfl
    early_body := hF4
    early_neck := fun θ z => ⟨L z, hL0 z, hF5 θ z⟩
    isLocalDiffeomorph_late := hG1
    injective_late := hG2
    range_late := by rw [hG3, hr']; rfl
    late_body := hG4
    late_neck := fun θ z => ⟨M z, hM0 z, hG5 θ z⟩ }⟩

end FarTopology.Excision.TorusExcision
