/-
Every point at infinity of a reflection group with a finite-volume chamber is conical or parabolic.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CuspedPattern
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite
import Canon.Lemmas.Kleinian.ConicalCriterion

/-!
# Conical points of a cusped reflection group

Let the planes of a right-angled chamber form a cusped pattern, so that the chamber is a compact
set and small horoballs at its ideal vertices.  A curve tending to a point at infinity either comes
back again and again within a bounded distance of the orbit, or it eventually stays over one
horoball, and then its end is a translate of that vertex.  So every point at infinity is conical
or is fixed by a parabolic element.

## Main results

* `Hyperbolic.RightAngledWalls.IsCuspedPattern.near_orbit_or_eq_sphereMap`: the dichotomy for a
  curve.
* `Hyperbolic.RightAngledWalls.IsCuspedPattern.isConical_or_isParabolicFixedPoint`: the theorem.
-/

open Set Metric Filter Topology
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- A closed set near no point at infinity is compact. -/
theorem isCompact_of_forall_eventually_notMem {D : Set UpperHalfSpace} (hD : IsClosed D)
    (h : ∀ w, ∀ᶠ p in idealNhds w, p ∉ D) : IsCompact D := by
  have hinf : ∀ᶠ q in comap coords (cocompact (ℂ × ℝ)), q ∉ D :=
    ((tendsto_idealNhds_infty_iff (h := id)).2 tendsto_comap) (h ∞)
  obtain ⟨V, hV, hVD⟩ := mem_comap.1 hinf
  obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 hV
  have hsub : coords '' D ⊆ K := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra hn
    exact hVD (hKV hn) hp
  have hclos : IsCompact (closure (coords '' D)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  have hpos : closure (coords '' D) ⊆ {q | 0 < q.2} := by
    intro q hq
    have h0 : (0 : ℝ) ≤ q.2 := closure_minimal (by rintro _ ⟨p, -, rfl⟩; exact p.t_pos.le)
      (isClosed_le continuous_const continuous_snd) hq
    refine h0.lt_of_ne fun he => ?_
    obtain ⟨b, s⟩ := q
    obtain rfl : 0 = s := he
    have hb : ∀ᶠ p in comap coords (𝓝 ((b, 0) : ℂ × ℝ)), p ∉ D :=
      ((tendsto_idealNhds_coe_iff (h := id)).2 tendsto_comap) (h (b : OnePoint ℂ))
    obtain ⟨W, hW, hWD⟩ := mem_comap.1 hb
    obtain ⟨_, hqW, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hq W hW
    exact hWD hqW hp
  refine ((isOpenEmbedding_coords.isInducing.isCompact_preimage_iff fun q hq => by
    rw [range_coords]
    exact hpos hq).2 hclos).of_isClosed_subset hD ?_
  exact fun p hp => subset_closure (mem_image_of_mem _ hp)

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- Products of reflections in planes through a point at infinity fix it and preserve its
horoballs. -/
theorem sphereMap_and_horofunction_of_mem_closure {x : OnePoint ℂ} {S : Set ι}
    (hS : ∀ i ∈ S, (P.wall i).idealValue x = 0) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ Subgroup.closure ((fun i => (P.wall i).refl) '' S)) :
    sphereMap g x = x ∧ ∀ p, horofunction x (g p) = horofunction x p := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨Wall.sphereMap_refl_eq_self (hS i hi), horofunction_refl (hS i hi)⟩
  | one => exact ⟨sphereMap_one x, fun p => rfl⟩
  | mul g h _ _ ihg ihh =>
    exact ⟨by rw [sphereMap_mul, ihh.1, ihg.1],
      fun p => by rw [IsometryEquiv.mul_apply, ihg.2, ihh.2]⟩
  | inv g _ ih =>
    refine ⟨?_, fun p => ?_⟩
    · conv_lhs => rw [← ih.1, sphereMap_inv_apply]
    · rw [← ih.2, IsometryEquiv.apply_inv_self]

/-- Products of reflections in planes through a point fix it. -/
theorem apply_eq_self_of_mem_closure {q : UpperHalfSpace} {S : Set ι}
    (hS : ∀ i ∈ S, (P.wall i).value q = 0) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ Subgroup.closure ((fun i => (P.wall i).refl) '' S)) : g q = q := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact Wall.refl_eq_self (hS i hi)
  | one => rfl
  | mul g h _ _ ihg ihh => rw [IsometryEquiv.mul_apply, ihh, ihg]
  | inv g _ ih => conv_lhs => rw [← ih, IsometryEquiv.inv_apply_self]

variable {P}

/-- One size of horoballs at all uncovered points: planes missing the point miss the horoball, and
the horoballs at two points are disjoint. -/
theorem IsCuspedPattern.exists_horoball_size [Finite ι] (hP : P.IsCuspedPattern) :
    ∃ ε > 0, (∀ v ∈ P.uncovered, ∀ i p, horofunction v p < ε → (P.wall i).value p ≤ 0 →
        (P.wall i).idealValue v = 0) ∧
      ∀ v ∈ P.uncovered, ∀ w ∈ P.uncovered, ∀ p,
        horofunction v p < ε → horofunction w p < ε → v = w := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ P.uncovered, ∀ i p, horofunction v p < ε →
      (P.wall i).value p ≤ 0 → (P.wall i).idealValue v = 0 := by
    refine hP.finite_uncovered.eventually_all.2 fun v hv => eventually_all.2 fun i => ?_
    rcases (hv i).eq_or_lt with h | h
    · exact Eventually.of_forall fun ε p _ _ => h.symm
    obtain ⟨δ, hδ, hpos⟩ := Wall.exists_value_pos_of_horofunction_lt h
    filter_upwards [(eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hε p hp hle
    exact absurd (hpos p (hp.trans_le hε)) hle.not_gt
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ P.uncovered, ∀ w ∈ P.uncovered, ∀ p,
      horofunction v p < ε → horofunction w p < ε → v = w := by
    refine hP.finite_uncovered.eventually_all.2 fun v hv =>
      hP.finite_uncovered.eventually_all.2 fun w hw => ?_
    rcases eq_or_ne v w with h | h
    · exact Eventually.of_forall fun ε p _ _ => h
    obtain ⟨c, hc, hle⟩ := exists_le_horofunction_mul h
    filter_upwards [(eventually_lt_nhds (lt_min hc one_pos)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ε hε (hpos : 0 < ε) p hpv hpw
    obtain ⟨hεc, hε1⟩ := lt_min_iff.1 hε
    have := mul_lt_mul'' hpv hpw (horofunction_pos v p).le (horofunction_pos w p).le
    nlinarith [hle p]
  obtain ⟨ε, ⟨ha, hb⟩, hε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, ha, hb⟩

/-- The chamber outside horoballs at the uncovered points is compact. -/
theorem IsCuspedPattern.isCompact_setOf_le_horofunction [Finite ι] (hP : P.IsCuspedPattern)
    {ε : ℝ} (hε : 0 < ε) :
    IsCompact {p | p ∈ P.closedChamber ∧ ∀ v ∈ P.uncovered, ε ≤ horofunction v p} := by
  refine isCompact_of_forall_eventually_notMem ?_ fun w => ?_
  · simp only [ofPred_and, ofPred_forall]
    exact P.isClosed_closedChamber.inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_horofunction v))
  · by_cases hw : w ∈ P.uncovered
    · exact (hP.eventually_mem_horoball hw hε).mono fun p hp hD =>
        (hD.2 w hw).not_gt (hp hD.1)
    · obtain ⟨i, hi⟩ := not_forall.1 hw
      exact (eventually_notMem_closedChamber (not_le.1 hi)).mono fun p hp hD => hp hD.1

/-- An element of the group, corrected by at most one reflection, preserves the orientation. -/
theorem mem_or_mul_refl_mem_orientationPreserving (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (u : Wall) : g ∈ orientationPreserving ∨ g * u.refl ∈ orientationPreserving := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact Or.inl ⟨A, rfl⟩
  · refine Or.inr ⟨A * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) u.reflMatrix, ?_⟩
    rw [map_mul, ← reflection_mul_moebius_mul_reflection, Wall.refl]
    simp only [mul_assoc]

/-- **A curve to infinity comes back near the orbit or ends at a translate of a vertex.** -/
theorem IsCuspedPattern.near_orbit_or_eq_sphereMap [Finite ι] (hP : P.IsCuspedPattern)
    {f : ℝ → UpperHalfSpace} (hf : Continuous f) {w : OnePoint ℂ}
    (hw : Tendsto f atTop (idealNhds w)) :
    (∃ R, ∀ s₀, ∃ s ≥ s₀, ∃ g ∈ P.group, g ∈ orientationPreserving ∧
        dist (g P.base) (f s) ≤ R) ∨
      ∃ v ∈ P.uncovered, ∃ g ∈ P.group, sphereMap g v = w := by
  obtain ⟨ε, hε, hvert, hdisj⟩ := hP.exists_horoball_size
  set K := {p | p ∈ P.closedChamber ∧ ∀ v ∈ P.uncovered, ε ≤ horofunction v p}
  obtain ⟨R, hR⟩ := (hP.isCompact_setOf_le_horofunction hε).isBounded.subset_closedBall P.base
  obtain ⟨i₀⟩ := hP.nonempty
  set u := P.wall i₀
  have hu : u.refl ∈ P.group :=
    Subgroup.subset_closure (mem_range_self (f := fun i => (P.wall i).refl) i₀)
  by_cases hfreq : ∀ s₀, ∃ s ≥ s₀, ∃ g ∈ P.group, g (f s) ∈ K
  · refine Or.inl ⟨R + dist (u.refl P.base) P.base, fun s₀ => ?_⟩
    obtain ⟨s, hs, g, hg, hgK⟩ := hfreq s₀
    have hd : dist (g⁻¹ P.base) (f s) ≤ R := by
      rw [← g.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
      exact mem_closedBall.1 (hR hgK)
    rcases mem_or_mul_refl_mem_orientationPreserving g⁻¹ u with h | h
    · exact ⟨s, hs, g⁻¹, inv_mem hg, h, hd.trans (le_add_of_nonneg_right dist_nonneg)⟩
    · refine ⟨s, hs, g⁻¹ * u.refl, mul_mem (inv_mem hg) hu, h, ?_⟩
      rw [IsometryEquiv.mul_apply]
      calc dist (g⁻¹ (u.refl P.base)) (f s)
          ≤ dist (g⁻¹ (u.refl P.base)) (g⁻¹ P.base) + dist (g⁻¹ P.base) (f s) := dist_triangle _ _ _
        _ ≤ dist (u.refl P.base) P.base + R := by rw [g⁻¹.dist_eq]; linarith
        _ = R + dist (u.refl P.base) P.base := add_comm _ _
  right
  push Not at hfreq
  obtain ⟨s₀, hs₀⟩ := hfreq
  -- the translate of the vertex below which the curve runs
  set Below : ℝ → OnePoint ℂ → Prop := fun s L => ∃ g ∈ P.group, ∃ v ∈ P.uncovered,
    g (f s) ∈ P.closedChamber ∧ horofunction v (g (f s)) < ε ∧ sphereMap g⁻¹ v = L
  have hex : ∀ s : Ici s₀, ∃ L, Below s L := fun ⟨s, hs⟩ => by
    obtain ⟨g, hg, hC⟩ := P.exists_apply_mem_closedChamber (f s)
    have : ¬∀ v ∈ P.uncovered, ε ≤ horofunction v (g (f s)) := fun h => hs₀ s hs g hg ⟨hC, h⟩
    push Not at this
    obtain ⟨v, hv, hlt⟩ := this
    exact ⟨_, g, hg, v, hv, hC, hlt, rfl⟩
  have huniq : ∀ s L L', Below s L → Below s L' → L = L' := by
    rintro s _ _ ⟨g, hg, v, hv, hC, hlt, rfl⟩ ⟨g', hg', v', hv', hC', hlt', rfl⟩
    have e : (g' * g⁻¹) (g (f s)) = g' (f s) := by
      rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    obtain ⟨hfix, hmem⟩ := P.apply_eq_and_mem_closure (mul_mem hg' (inv_mem hg)) hC
      (by rw [e]; exact hC')
    rw [e] at hfix
    rw [hfix] at hlt'
    obtain rfl := hdisj v hv v' hv' _ hlt hlt'
    obtain ⟨hv1, -⟩ := P.sphereMap_and_horofunction_of_mem_closure
      (S := {i | (P.wall i).value (g (f s)) = 0})
      (fun i hi => hvert v hv i _ hlt (le_of_eq hi)) hmem
    rw [sphereMap_mul] at hv1
    conv_rhs => rw [← hv1, sphereMap_inv_apply]
  have hloc : ∀ s L, Below s L → ∀ᶠ s' in 𝓝 s, Below s' L := by
    rintro s _ ⟨g, hg, v, hv, hC, hlt, rfl⟩
    set q := g (f s) with hq
    set Z := {i | (P.wall i).value q = 0}
    have hU : ∀ᶠ y in 𝓝 q, (∀ i, i ∉ Z → 0 ≤ (P.wall i).value y) ∧ horofunction v y < ε := by
      refine (eventually_all.2 fun i => ?_).and
        ((continuous_horofunction v).continuousAt.eventually_lt continuousAt_const hlt)
      by_cases hi : i ∈ Z
      · exact Eventually.of_forall fun y h => absurd hi h
      · exact ((P.wall i).continuous_value.continuousAt.eventually (lt_mem_nhds
          (lt_of_le_of_ne (hC i) (Ne.symm hi)))).mono fun y hy _ => hy.le
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hU
    filter_upwards [((g.continuous.comp hf).tendsto s).eventually (Metric.ball_mem_nhds q hδ)]
      with s' hs'
    replace hs' : dist (g (f s')) q < δ := hs'
    obtain ⟨h, hh, hhC⟩ := (P.restrict Z).exists_apply_mem_closedChamber (g (f s'))
    have hh' := hh
    rw [restrict_group] at hh'
    have hhq : h q = q := P.apply_eq_self_of_mem_closure (fun i hi => hi) hh'
    obtain ⟨hhv, hhh⟩ := P.sphereMap_and_horofunction_of_mem_closure
      (fun i hi => hvert v hv i q hlt (le_of_eq hi)) hh'
    have hd : dist (h (g (f s'))) q < δ := by
      rw [← hhq, h.dist_eq]
      exact hs'
    refine ⟨h * g, mul_mem (P.restrict_group_le Z hh) hg, v, hv, fun i => ?_, ?_, ?_⟩
    · rw [IsometryEquiv.mul_apply]
      by_cases hi : i ∈ Z
      · exact hhC ⟨i, hi⟩
      · exact (hball hd).1 i hi
    · rw [IsometryEquiv.mul_apply, hhh]
      exact (hball hs').2
    · rw [mul_inv_rev, sphereMap_mul]
      congr 1
      conv_lhs => rw [← hhv, sphereMap_inv_apply]
  choose lab hlab using hex
  have hconst : IsLocallyConstant lab := (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
    filter_upwards [(continuous_subtype_val.tendsto s).eventually (hloc _ _ (hlab s))] with s' h
    exact huniq _ _ _ (hlab s') h
  obtain ⟨g, hg, v, hv, hC, hlt, hL⟩ := hlab ⟨s₀, self_mem_Ici⟩
  have := Subtype.preconnectedSpace (isPreconnected_Ici (a := s₀))
  have hev : ∀ᶠ s in atTop, horofunction v (g (f s)) < ε := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    obtain ⟨g', hg', v', hv', hC', hlt', hL'⟩ := hlab ⟨s, hs⟩
    rw [hconst.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨s₀, self_mem_Ici⟩, ← hL] at hL'
    have hsm : sphereMap (g' * g⁻¹) v = v' := by
      rw [sphereMap_mul, ← hL', sphereMap_apply_inv]
    obtain ⟨hfix, hmem⟩ := P.sphereMap_eq_and_mem_closure (mul_mem hg' (inv_mem hg)) hv
      (by rw [hsm]; exact hv')
    rw [hfix] at hsm
    subst hsm
    obtain ⟨-, hh⟩ := P.sphereMap_and_horofunction_of_mem_closure
      (S := {i | (P.wall i).idealValue v = 0}) (fun i hi => hi) hmem
    have e := hh (g (f s))
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at e
    change horofunction v (g' (f s)) < ε at hlt'
    rwa [← e]
  refine ⟨v, hv, g⁻¹, inv_mem hg, ?_⟩
  have := eq_of_eventually_horofunction_lt ((tendsto_sphereMap g w).comp hw) hev
  rw [← this, sphereMap_inv_apply]

/-- **Every point is conical or parabolic.** Every point of `ℂ` is a conical point of the
orientation-preserving part of the reflection group of a cusped pattern, or a parabolic fixed
point of it; at `∞` the dichotomy of `near_orbit_or_eq_sphereMap` says the same. -/
theorem IsCuspedPattern.isConical_or_isParabolicFixedPoint [Finite ι] (hP : P.IsCuspedPattern)
    (z : ℂ) :
    Kleinian.IsConical (P.group.comap moebius) z ∨
      IsParabolicFixedPoint P.group (z : OnePoint ℂ) := by
  set f : ℝ → UpperHalfSpace := fun s => UpperHalfSpace.mk z (Real.exp (-s)) (Real.exp_pos _)
  have hfc : Continuous f := by
    refine isOpenEmbedding_coords.isInducing.continuous_iff.2 ?_
    exact (continuous_const (y := z)).prodMk (Real.continuous_exp.comp continuous_neg)
  have hft : Tendsto f atTop (idealNhds (z : OnePoint ℂ)) := tendsto_idealNhds_coe_iff.2
    (tendsto_const_nhds.prodMk_nhds (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  rcases hP.near_orbit_or_eq_sphereMap hfc hft with ⟨R, hR⟩ | ⟨v, hv, g, hg, he⟩
  · refine Or.inl (Kleinian.isConical_of_dist_axis (g := Kleinian.rescale z 1 one_pos)
      (C := dist basePoint P.base + R) ?_ fun ε hε => ?_)
    · rw [Kleinian.rescale_smul, mul_zero, add_zero]
    obtain ⟨s, hs, g, hg, ⟨A, hA⟩, hd⟩ := hR (-Real.log ε + 1)
    refine ⟨Real.exp (-s), Real.exp_pos _, ?_, A, ?_, ?_⟩
    · rw [← Real.lt_log_iff_exp_lt hε]
      linarith
    · show moebius A ∈ P.group
      rw [hA]
      exact hg
    · have e : Kleinian.rescale z 1 one_pos • UpperHalfSpace.mk 0 (Real.exp (-s)) (Real.exp_pos _) = f s := by
        have e' : Kleinian.rescale z 1 one_pos * Kleinian.rescale 0 _ (Real.exp_pos (-s)) =
            Kleinian.rescale z _ (Real.exp_pos (-s)) := by
          refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [Kleinian.rescale, div_eq_mul_inv]
        rw [← Kleinian.rescale_zero_smul_basePoint _ (Real.exp_pos _), ← mul_smul, e',
          Kleinian.rescale_smul_basePoint]
      rw [e]
      subst hA
      calc dist (A • basePoint) (f s)
          ≤ dist (A • basePoint) (A • P.base) + dist (A • P.base) (f s) := dist_triangle _ _ _
        _ ≤ dist basePoint P.base + R := by rw [dist_smul]; exact add_le_add le_rfl hd
  · exact Or.inr (he ▸ hP.isParabolicFixedPoint_sphereMap hv hg)

end RightAngledWalls

end Hyperbolic
