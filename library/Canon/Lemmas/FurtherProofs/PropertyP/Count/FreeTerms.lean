/-
Free parts of twisted spaces outside the supports of terms on the torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TorusTerms

/-!
# Free parts outside terms on the ends

The terms on a torus end vanish far from an axis and its translates.  So a free part of a twisted
space stays connected when the supports of finitely many terms are taken out.

## Main definition

* `FurtherProofs.PropertyP.TorusEnd.beam Φ a b`: the points of an end near the translates of the
  axis at the times between `a` and `b`.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsTorusTerm.support_subset_beam`: they contain the
  supports of the terms.
* `FurtherProofs.PropertyP.IsFreePart.diff_beam`: their complement in a free part is a free part.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A closed set in a connected open part which does not separate this part does not separate the
whole set. -/
theorem IsPreconnected.diff_of_subset {M : Type*} [TopologicalSpace M] {W Ω K : Set M}
    (hW : IsPreconnected W) (hWo : IsOpen W) (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω)
    (h : IsPreconnected (Ω \ K)) (hΩW : Ω ⊆ W) : IsPreconnected (W \ K) := by
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → W \ K ⊆ u ∪ v → W \ K ∩ (u ∩ v) = ∅ →
      Ω \ K ⊆ u → W \ K ⊆ u ∨ W \ K ⊆ v := fun u v hu hv hc hd hΩu => by
    have h1 := isPreconnected_iff_subset_of_disjoint.1 hW (u ∩ (W \ K) ∪ Ω) (v ∩ (W \ K))
      ((hu.inter (hWo.sdiff hK)).union hΩ) (hv.inter (hWo.sdiff hK)) (fun x hx => ?_) ?_
    · rcases h1 with h1 | h1
      · refine .inl fun x hx => ?_
        rcases h1 hx.1 with h2 | h2
        exacts [h2.1, hΩu ⟨h2, hx.2⟩]
      · exact .inr fun x hx => (h1 hx.1).1
    · by_cases hxK : x ∈ K
      · exact .inl (.inr (hKΩ hxK))
      · rcases hc ⟨hx, hxK⟩ with h2 | h2
        exacts [.inl (.inl ⟨h2, hx, hxK⟩), .inr ⟨h2, hx, hxK⟩]
    · refine eq_empty_of_forall_notMem fun x ⟨_, h2, h3, h4⟩ => ?_
      have h5 : x ∈ u := h2.elim (fun h => h.1) fun h => hΩu ⟨h, h4.2⟩
      exact (hd ▸ (⟨h4, h5, h3⟩ : x ∈ W \ K ∩ (u ∩ v)) : x ∈ (∅ : Set M))
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hc hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 h u v hu hv
    ((sdiff_subset_sdiff_left hΩW).trans hc)
    (subset_eq_empty (inter_subset_inter_left _ (sdiff_subset_sdiff_left hΩW)) hd) with h1 | h1
  · exact key u v hu hv hc hd h1
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h1).symm

private theorem coe_two_mul_int (n : ℤ) : ((2 * n : ℝ) : UnitAddCircle) = 0 := by
  rw [two_mul]
  simp

section Beam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The points of a torus end near the translates of the axis at the times between `a` and `b`. -/
def TorusEnd.beam {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
    (Φ : TorusEnd e G) (a b : ℝ) : Set M :=
  Φ.toFun '' {p | p.1 ∈ Icc a b ∧ ∀ i, ‖((2 * p.2 i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4}

variable {e : Fin 4 → (x : M) → TangentSpace I x} [MulAction (Fin 2 → ℤˣ) M]
  (Φ : TorusEnd e (Fin 2 → ℤˣ)) {a b T : ℝ}

namespace TorusEnd

/-- The translations by the group of two signs are halves of periods. -/
theorem coe_two_mul_shift (g : Fin 2 → ℤˣ) (i : Fin 3) :
    ((2 * Φ.shift g i : ℝ) : UnitAddCircle) = 0 := by
  have h1 : g • g • Φ.toFun (1, 0) = Φ.toFun (1, 0) := by
    rw [smul_smul, show g * g = 1 from funext fun i => Int.units_mul_self (g i), one_smul]
  rw [Φ.smul_toFun g _ _ one_pos, Φ.smul_toFun g _ _ one_pos,
    Φ.toFun_eq_iff _ _ _ _ one_pos one_pos] at h1
  obtain ⟨-, n, hn⟩ := h1
  have h2 := hn i
  simp only [Pi.zero_apply, zero_add] at h2
  rw [two_mul, h2]
  simp

/-- The points near the translates of the axis at the times between `a` and `b` in terms of their
coordinates. -/
theorem toFun_mem_beam (ha : 0 < a) {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) : Φ.toFun p ∈ Φ.beam a b ↔
    p.1 ∈ Icc a b ∧ ∀ i, ‖((2 * p.2 i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4 := by
  refine ⟨?_, fun h => ⟨p, h, rfl⟩⟩
  rintro ⟨p', hp', h⟩
  obtain ⟨h1, n, h2⟩ := (Φ.toFun_eq_iff _ _ p'.2 p.2 (ha.trans_le hp'.1.1) hp).1 h
  refine ⟨h1 ▸ hp'.1, fun i => ?_⟩
  have h3 := hp'.2 i
  rw [h2 i, mul_add] at h3
  rwa [AddCircle.coe_add, coe_two_mul_int, add_zero] at h3

/-- The points near the translates of the axis are invariant. -/
theorem smul_mem_beam (ha : 0 < a) (g : Fin 2 → ℤˣ) {x : M} (hx : x ∈ Φ.beam a b) :
    g • x ∈ Φ.beam a b := by
  obtain ⟨⟨t, y⟩, hp, rfl⟩ := hx
  rw [Φ.smul_toFun g t y (ha.trans_le hp.1.1)]
  refine ⟨(t, fun i => y i + Φ.shift g i), ⟨hp.1, fun i => ?_⟩, rfl⟩
  show ‖((2 * (y i + Φ.shift g i) : ℝ) : UnitAddCircle)‖ ≤ 1 / 4
  rw [mul_add, AddCircle.coe_add, Φ.coe_two_mul_shift, add_zero]
  exact hp.2 i

omit [MulAction (Fin 2 → ℤˣ) M] in
/-- The points near the translates of the axis at the times in a compact interval form a compact
set. -/
theorem isCompact_beam {G : Type*} [Group G] [MulAction G M] (Φ : TorusEnd e G) (ha : 0 < a) :
    IsCompact (Φ.beam a b) := by
  have h1 : IsClosed {p : ℝ × (Fin 3 → ℝ) | ∀ i, ‖((2 * p.2 i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((AddCircle.continuous_mk' 1).comp (by fun_prop)).norm continuous_const
  have h2 := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  convert (h2.inter_right h1).image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono fun p hp => ha.trans_le hp.1.1.1) using 1
  refine Subset.antisymm ?_ (image_mono fun p hp => ⟨hp.1.1, hp.2⟩)
  rintro _ ⟨⟨t, y⟩, ht, rfl⟩
  have h0 : 0 < t := ha.trans_le ht.1.1
  refine ⟨(t, fun i => Int.fract (y i)), ⟨⟨ht.1, fun i _ => ⟨Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩⟩, fun i => ?_⟩, (Φ.toFun_eq_iff t t _ _ h0 h0).2
      ⟨rfl, fun i => -⌊y i⌋, fun i => ?_⟩⟩
  · show ‖((2 * Int.fract (y i) : ℝ) : UnitAddCircle)‖ ≤ 1 / 4
    rw [← Int.self_sub_floor, mul_sub, AddCircle.coe_sub, coe_two_mul_int, sub_zero]
    exact ht.2 i
  · rw [← Int.self_sub_floor]
    push_cast
    ring

/-- **A slab of an end stays connected** without the points near the translates of the axis at the
times in a shorter interval. -/
theorem isPreconnected_diff_beam (hT : 0 ≤ T) (ha : T < a) :
    IsPreconnected (Φ.toFun '' {p | T < p.1} \ Φ.beam a b) := by
  have h0 : ∀ p : ℝ × (Fin 3 → ℝ), T < p.1 → p.1 ∉ Icc a b ∨ ¬(∀ i,
      ‖((2 * p.2 i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4) →
        Φ.toFun p ∈ Φ.toFun '' {p | T < p.1} \ Φ.beam a b := fun p hp h =>
    ⟨⟨p, hp, rfl⟩, fun h1 => by
      have h2 := (Φ.toFun_mem_beam (hT.trans_lt ha) (hT.trans_lt hp)).1 h1
      exact h.elim (fun h => h h2.1) fun h => h h2.2⟩
  have hc : ∀ S ⊆ {p : ℝ × (Fin 3 → ℝ) | T < p.1}, IsPreconnected S →
      IsPreconnected (Φ.toFun '' S) := fun S hS h => h.image _
    (Φ.contMDiffOn_toFun.continuousOn.mono fun p hp => hT.trans_lt (hS hp))
  have hline : ∀ y : Fin 3 → ℝ, IsPreconnected (Φ.toFun '' {p | T < p.1 ∧ p.2 = y}) := fun y =>
    hc _ (fun p hp => hp.1) (((convex_halfSpace_gt (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).isLinear T).inter
      ((convex_singleton y).linear_preimage (LinearMap.snd ℝ ℝ (Fin 3 → ℝ)))).isPreconnected)
  set d := max T b
  have hup : IsPreconnected (Φ.toFun '' {p | d < p.1}) :=
    hc _ (fun p (hp : d < p.1) => (le_max_left T b).trans_lt hp)
      (convex_halfSpace_gt (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).isLinear d).isPreconnected
  have hdown : IsPreconnected (Φ.toFun '' {p | p.1 ∈ Ioo T a}) :=
    hc _ (fun p hp => hp.1) ((convex_Ioo T a).linear_preimage
      (LinearMap.fst ℝ ℝ (Fin 3 → ℝ))).isPreconnected
  set c : Fin 3 → ℝ := fun _ => 1 / 4
  have hc1 : ¬∀ i, ‖((2 * c i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4 := fun h => by
    have h1 := h 0
    rw [show 2 * c 0 = 1 / 2 by norm_num [c], AddCircle.norm_half_period_eq] at h1
    norm_num at h1
  refine isPreconnected_of_forall (Φ.toFun (d + 1, c)) fun x hx => ?_
  obtain ⟨⟨⟨t, y⟩, ht, rfl⟩, hx⟩ := hx
  replace hx := mt (Φ.toFun_mem_beam (hT.trans_lt ha) (p := (t, y)) (hT.trans_lt ht)).2 hx
  have hd1 : T < d + 1 := (le_max_left T b).trans_lt (lt_add_one d)
  have hup1 : Φ.toFun '' {p | d < p.1} ⊆ Φ.toFun '' {p | T < p.1} \ Φ.beam a b := by
    rintro _ ⟨p, hp, rfl⟩
    exact h0 p ((le_max_left T b).trans_lt hp)
      (.inl fun h => (((le_max_right T b).trans_lt hp).trans_le h.2).false)
  have hline1 : ∀ y : Fin 3 → ℝ, (¬∀ i, ‖((2 * y i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4) →
      Φ.toFun '' {p | T < p.1 ∧ p.2 = y} ⊆ Φ.toFun '' {p | T < p.1} \ Φ.beam a b := by
    rintro _ hy _ ⟨p, ⟨hp, rfl⟩, rfl⟩
    exact h0 p hp (.inr hy)
  by_cases hy : ∀ i, ‖((2 * y i : ℝ) : UnitAddCircle)‖ ≤ 1 / 4
  · have htab : t ∉ Icc a b := fun h => hx ⟨h, hy⟩
    by_cases hta : t < a
    · refine ⟨Φ.toFun '' {p | p.1 ∈ Ioo T a} ∪ Φ.toFun '' {p | T < p.1 ∧ p.2 = c},
        union_subset ?_ (hline1 c hc1), .inr ⟨(d + 1, c), ⟨hd1, rfl⟩, rfl⟩,
        .inl ⟨_, ⟨ht, hta⟩, rfl⟩,
        hdown.union (Φ.toFun ((T + a) / 2, c)) ⟨_, ?_, rfl⟩ ⟨_, ⟨?_, rfl⟩, rfl⟩ (hline c)⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact h0 p hp.1 (.inl fun h => (hp.2.trans_le h.1).false)
      · exact ⟨by show T < (T + a) / 2; linarith, by show (T + a) / 2 < a; linarith⟩
      · show T < (T + a) / 2
        linarith
    · refine ⟨_, hup1, ⟨_, lt_add_one d, rfl⟩, ⟨_, ?_, rfl⟩, hup⟩
      exact max_lt ht (not_le.1 fun h => htab ⟨not_lt.1 hta, h⟩)
  · exact ⟨Φ.toFun '' {p | T < p.1 ∧ p.2 = y} ∪ Φ.toFun '' {p | d < p.1},
      union_subset (hline1 y hy) hup1, .inr ⟨_, lt_add_one d, rfl⟩, .inl ⟨_, ⟨ht, rfl⟩, rfl⟩,
      (hline y).union (Φ.toFun (d + 1, y)) ⟨_, ⟨hd1, rfl⟩, rfl⟩ ⟨_, lt_add_one d, rfl⟩ hup⟩

end TorusEnd

/-- The support of a term lies near the translates of the axis. -/
theorem Perturbation.IsTorusTerm.support_subset_beam [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {q : (Fin 2 → ℤˣ) → ℍ[ℝ]}
    {P : Perturbation (I := I) e q} (hP : P.IsTorusTerm Φ (Icc a b)) (ha : 0 < a) :
    P.support ⊆ Φ.beam a b := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := hP.support_subset hx
  obtain ⟨g, t, v, ht, hv, h⟩ := hP.support_subset_column hx
  have h0 : 0 < (torusCoord Φ.length y).1 := ha.trans_le hy.1
  obtain ⟨-, n, hn⟩ := (Φ.toFun_eq_iff _ _ _ _ h0 ht).1 ((Φ.smul_toFun g _ _ h0).symm.trans h)
  refine (Φ.toFun_mem_beam ha h0).2 ⟨hy, fun i => ?_⟩
  have h1 : (torusCoord Φ.length y).2 i + Φ.shift g i = v i + n i := hn i
  have h2 : |2 * v i| ≤ 1 / 4 := by
    rw [abs_mul, abs_two]
    linarith [hv i]
  rw [show 2 * (torusCoord Φ.length y).2 i = 2 * v i + 2 * n i - 2 * Φ.shift g i by linarith,
    AddCircle.coe_sub, AddCircle.coe_add, Φ.coe_two_mul_shift, coe_two_mul_int, add_zero, sub_zero,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (h2.trans (by norm_num))]
  exact h2

end Beam

/-- **A free part stays connected** without the points near the translates of the axis of an end at
the times in a compact interval. -/
theorem IsFreePart.diff_beam {X : TwistedSpace} {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {W : Set X} (h : IsFreePart X P W) {a b T : ℝ} (hT : 0 ≤ T) (hTW : {x | T < X.time x} ⊆ W)
    (ha : T < a) (k : Fin X.card) (hP : P'.support ⊆ P.support ∪ (X.ends k).beam a b) :
    IsFreePart X P' (W \ (X.ends k).beam a b) where
  isOpen := h.isOpen.sdiff ((X.ends k).isCompact_beam (hT.trans_lt ha)).isClosed
  isPreconnected := by
    have h1 : ∀ p : ℝ × (Fin 3 → ℝ), T < p.1 → T < X.time ((X.ends k).toFun p) := fun p hp =>
      (X.isEndSystem.height k p.1 p.2 (hT.trans_lt hp)).symm ▸ hp
    refine IsPreconnected.diff_of_subset h.isPreconnected h.isOpen (isOpen_iff_mem_nhds.2 ?_)
      ((X.ends k).isCompact_beam (hT.trans_lt ha)).isClosed
      (image_mono fun p hp => ha.trans_le hp.1.1) ((X.ends k).isPreconnected_diff_beam hT ha) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact image_mem_nhds (isOpen_lt continuous_const continuous_fst) (fun p hp =>
        (X.ends k).isLocalDiffeomorphAt X.isLocalFrameOn (hT.trans_lt hp)) hp
    · rintro _ ⟨p, hp, rfl⟩
      exact hTW (h1 p hp)
  smul_mem g x hx := ⟨h.smul_mem g hx.1, fun hgx => hx.2 (by
    have h1 := (X.ends k).smul_mem_beam (hT.trans_lt ha) g⁻¹ hgx
    rwa [inv_smul_smul] at h1)⟩
  disjoint := disjoint_left.2 fun x hx hxP => (hP hxP).elim (disjoint_left.1 h.disjoint hx.1) hx.2
  exists_subset := by
    refine ⟨max T b, fun x hx => ⟨hTW ((le_max_left T b).trans_lt hx), ?_⟩⟩
    rintro ⟨p, hp, rfl⟩
    have h1 : b < X.time ((X.ends k).toFun p) := (le_max_right T b).trans_lt hx
    rw [X.isEndSystem.height k p.1 p.2 ((hT.trans_lt ha).trans_le hp.1.1)] at h1
    exact (h1.trans_le hp.1.2).false

end FurtherProofs.PropertyP
