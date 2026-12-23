/-
The slices of the lifted exterior by the whole levels of a level map.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Lines

/-!
# The slices by whole levels

A whole level meets the closed cylinder in a compact set.  In the lifted exterior its edge is one
circle on the wall and one on every tube.  A closed and relatively open part that misses the circle
on the wall misses all circles on the tubes: capped off it would be compact in the open cylinder, so
a lift of the map to the circle that steps across it would take the same value at both ends of every
core, but a core crosses the level just once.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.levelSlice`
* `FloerLinks.GrigsbyNi.LiftedExterior.wallRim`
* `FloerLinks.GrigsbyNi.LiftedExterior.tubeRim`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.disjoint_tubeRim`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {w : ℝ} {G : ℂ × ℝ → ℝ}

/-- The part of the level `m` in the lifted exterior. -/
def levelSlice (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) := {p | p ∈ X.liftedSide ∧ G p = m}

/-- The part of the level `m` on the wall. -/
def wallRim (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) := {p | ‖p.1‖ = X.radius ∧ G p = m}

/-- The part of the level `m` on the torus of a tube. -/
def tubeRim (G : ℂ × ℝ → ℝ) (m : ℤ) (i : Fin n) : Set (ℂ × ℝ) :=
  {p | (∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ X.tube i q = p) ∧ G p = m}

/-- The lifted exterior is closed. -/
theorem isClosed_liftedSide : IsClosed X.liftedSide := by
  have hopen : ∀ i, IsOpen (X.tube i '' {q : ℝ × ℂ | ‖q.2‖ < 1}) := fun i => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i (q := q)
      (lt_trans (show ‖q.2‖ < 1 from hq) one_lt_two)
    rw [← hL.map_nhds_eq_of_equiv]
    exact image_mem_map ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hq)
  have h : X.liftedSide = {p : ℂ × ℝ | ‖p.1‖ ≤ X.radius} ∩
      (⋃ i, X.tube i '' {q : ℝ × ℂ | ‖q.2‖ < 1})ᶜ := by
    ext p
    refine and_congr_right fun _ => ?_
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_exists, not_and]
  rw [h]
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    (isOpen_iUnion hopen).isClosed_compl

/-- A point of the closed cylinder is in the lifted exterior or in an open tube. -/
theorem mem_liftedSide_or_tube {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ X.radius) :
    p ∈ X.liftedSide ∨ ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ X.tube i q = p :=
  or_iff_not_imp_right.2 fun h => ⟨hp, fun i q hq he => h ⟨i, q, hq, he⟩⟩

/-- The unit tori of the tubes lie in the lifted exterior. -/
theorem tube_mem_liftedSide (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ = 1) :
    X.tube i q ∈ X.liftedSide :=
  ⟨(X.norm_tube_lt i q (by rw [hq]; norm_num)).le, fun j q' hq' he => by
    obtain ⟨-, rfl⟩ := X.tube_injective j i q' q (hq'.trans one_lt_two) (by rw [hq]; norm_num) he
    rw [hq] at hq'
    exact lt_irrefl _ hq'⟩

/-- The rim on a tube lies in the slice. -/
theorem tubeRim_subset (G : ℂ × ℝ → ℝ) (m : ℤ) (i : Fin n) :
    X.tubeRim G m i ⊆ X.levelSlice G m := by
  rintro _ ⟨⟨q, hq, rfl⟩, h⟩
  exact ⟨X.tube_mem_liftedSide i hq, h⟩

/-- The rim on the wall lies in the slice. -/
theorem wallRim_subset (G : ℂ × ℝ → ℝ) (m : ℤ) : X.wallRim G m ⊆ X.levelSlice G m :=
  fun p ⟨hp, h⟩ => ⟨⟨hp.le, fun i q hq he => by
    have h1 := X.norm_tube_lt i q (hq.trans one_lt_two)
    rw [he, hp] at h1
    exact lt_irrefl _ h1⟩, h⟩

/-- The edge of a slice is made of its rims. -/
theorem levelSlice_edge {G : ℂ × ℝ → ℝ} {m : ℤ} {p : ℂ × ℝ} (hp : p ∈ X.levelSlice G m) :
    X.side (X.proj p) = 0 ↔ p ∈ X.wallRim G m ∨ ∃ i, p ∈ X.tubeRim G m i := by
  rw [X.edge_iff p hp.1.1 (X.liftedSide_subset_domain hp.1).2]
  refine or_congr ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩ (exists_congr fun i => ?_)
  exact ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩

namespace IsLevelMap

variable {X} (hG : X.IsLevelMap φ ψ k w G)
include hG

/-- A whole level meets the closed unit cylinder in a compact set. -/
theorem isCompact_filled (hk : 0 < k) (m : ℤ) :
    IsCompact {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ G p = m} := by
  obtain ⟨B, hB⟩ := hG.exists_bound_wall 1
  have hk' : (0 : ℝ) < 2 * k := by positivity
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := ((m : ℝ) - B) / (2 * k))
    (b := ((m : ℝ) + B) / (2 * k)))).of_isClosed_subset
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq hG.contDiff.continuous continuous_const)) ?_
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have h1 := abs_le.1 (hB z t hz)
  rw [show G (z, t) = m from ht] at h1
  exact ⟨mem_closedBall_zero_iff.2 hz, by rw [div_le_iff₀ hk']; linarith,
    by rw [le_div_iff₀ hk']; linarith⟩

/-- A slice is compact. -/
theorem isCompact_levelSlice (hk : 0 < k) (m : ℤ) : IsCompact (X.levelSlice G m) :=
  (hG.isCompact_filled hk m).of_isClosed_subset
    (X.isClosed_liftedSide.inter (isClosed_eq hG.contDiff.continuous continuous_const))
    fun _ hp => ⟨hp.1.1.trans X.radius_lt_one.le, hp.2⟩

/-- The rim on a tube is connected. -/
theorem isConnected_tubeRim (hk : 0 < k) (m : ℤ) (i : Fin n) :
    IsConnected (X.tubeRim G m i) := by
  obtain ⟨a, hac, ha⟩ := hG.exists_crossing_tube hk i m
  have himg : X.tubeRim G m i = (fun v : ℂ => X.tube i (a v, v)) '' sphere (0 : ℂ) 1 := by
    ext p
    constructor
    · rintro ⟨⟨⟨s, v⟩, hv, rfl⟩, h⟩
      refine ⟨v, mem_sphere_zero_iff_norm.2 hv, ?_⟩
      rw [(ha v (mem_closedBall_zero_iff.2 (le_of_eq hv)) s).1 h]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      exact ⟨⟨(a v, v), hv, rfl⟩, (ha v (mem_closedBall_zero_iff.2 hv.le) (a v)).2 rfl⟩
  rw [himg]
  have hs : IsConnected (sphere (0 : ℂ) 1) := by
    refine ⟨⟨1, by simp⟩, isPreconnected_sphere ?_ _ _⟩
    rw [Complex.rank_real_complex]
    norm_num
  exact hs.image _ ((X.contDiff_tube i).continuous.comp_continuousOn
    ((hac.mono sphere_subset_closedBall).prodMk continuousOn_id))

/-- The rim on the wall is connected. -/
theorem isConnected_wallRim (hk : 0 < k) (m : ℤ) : IsConnected (X.wallRim G m) := by
  obtain ⟨a, hac, ha⟩ := hG.exists_crossing_wall hk m
  have himg : X.wallRim G m = (fun z : ℂ => (z, a z)) '' sphere (0 : ℂ) X.radius := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz,
        Prod.ext rfl ((ha z (le_of_eq (Eq.symm hz)) t).1 h).symm⟩
    · rintro ⟨z', hz, he⟩
      rw [← he]
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz, (ha z' hz.ge _).2 rfl⟩
  rw [himg]
  have hs : IsConnected (sphere (0 : ℂ) X.radius) := by
    refine ⟨⟨(X.radius : ℂ), ?_⟩, isPreconnected_sphere ?_ _ _⟩
    · simp [abs_of_pos X.radius_pos]
    · rw [Complex.rank_real_complex]
      norm_num
  exact hs.image _ (continuousOn_id.prodMk (hac.mono fun z hz =>
    (mem_sphere_zero_iff_norm.1 hz).ge))

/-- **No tube is capped off from the wall**: a closed and relatively open part of a slice that
misses the rim on the wall misses the rims on the tubes. -/
theorem disjoint_tubeRim (hk : 0 < k) {m : ℤ} {C : Set (ℂ × ℝ)} (hC : C ⊆ X.levelSlice G m)
    (hCc : IsClosed C) (hDc : IsClosed (X.levelSlice G m \ C))
    (hwall : Disjoint C (X.wallRim G m)) (i₀ : Fin n) :
    Disjoint C (X.tubeRim G m i₀) := by
  classical
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨p₀, hp₀C, hp₀⟩ := nonempty_iff_ne_empty.2 hne
  have hcomp := hG.isCompact_levelSlice hk m
  choose a hac ha using fun i => hG.exists_crossing_tube hk i m
  -- the caps, and the circles of the tubes in the part
  set I := {i | (C ∩ X.tubeRim G m i).Nonempty}
  set cap : Fin n → Set (ℂ × ℝ) := fun i =>
    (fun v : ℂ => X.tube i (a i v, v)) '' closedBall (0 : ℂ) 1
  have hcap : ∀ i, IsCompact (cap i) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn ((X.contDiff_tube i).continuous.comp_continuousOn
      ((hac i).prodMk continuousOn_id))
  have hrim : ∀ i ∈ I, X.tubeRim G m i ⊆ C := by
    intro i hi
    obtain ⟨x, hxC, hxr⟩ := hi
    intro y hy
    by_contra hyC
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
      (hG.isConnected_tubeRim hk m i).isPreconnected C (X.levelSlice G m \ C) hCc hDc
      (fun u hu => (Classical.em (u ∈ C)).imp id fun h => ⟨X.tubeRim_subset G m i hu, h⟩)
      ⟨x, hxr, hxC⟩ ⟨y, hy, X.tubeRim_subset G m i hy, hyC⟩
    exact hz'.2 hz
  set B := C ∪ ⋃ i ∈ I, cap i
  set R := (X.levelSlice G m \ C) ∪ (⋃ i ∈ Iᶜ, cap i) ∪
    {p : ℂ × ℝ | X.radius ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ G p = m}
  have hBc : IsCompact B :=
    (hcomp.of_isClosed_subset hCc hC).union (Set.toFinite I |>.isCompact_biUnion fun i _ => hcap i)
  have hRc : IsClosed R := (hDc.union ((Set.toFinite Iᶜ).isClosed_biUnion fun i _ =>
    (hcap i).isClosed)).union ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_eq hG.contDiff.continuous continuous_const)))
  have hcapmem : ∀ {i p}, p ∈ cap i → ∃ v : ℂ, ‖v‖ ≤ 1 ∧ p = X.tube i (a i v, v) := by
    rintro i p ⟨v, hv, rfl⟩
    exact ⟨v, mem_closedBall_zero_iff.1 hv, rfl⟩
  have hCr : ∀ p ∈ C, ‖p.1‖ < X.radius := fun p hp =>
    lt_of_le_of_ne (hC hp).1.1 fun e => disjoint_left.1 hwall hp ⟨e, (hC hp).2⟩
  have hBr : ∀ p ∈ B, ‖p.1‖ < X.radius := by
    rintro p (hp | hp)
    · exact hCr p hp
    · obtain ⟨i, -, hpi⟩ := mem_iUnion₂.1 hp
      obtain ⟨v, hv, rfl⟩ := hcapmem hpi
      exact X.norm_tube_lt i _ (show ‖v‖ < 2 by linarith)
  have hcapC : ∀ {i p}, p ∈ cap i → p ∈ X.levelSlice G m → p ∈ X.tubeRim G m i := by
    intro i p hp hps
    obtain ⟨v, hv, rfl⟩ := hcapmem hp
    exact ⟨⟨_, le_antisymm hv (not_lt.1 fun h => hps.1.2 i _ h rfl), rfl⟩, hps.2⟩
  have hBR : Disjoint B R := by
    rw [Set.disjoint_left]
    rintro p hpB ((hp | hp) | hp)
    · rcases hpB with h | h
      · exact hp.2 h
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
        exact hp.2 (hrim i hi (hcapC hpi hp.1))
    · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
      rcases hpB with h | h
      · exact hj ⟨p, h, hcapC hpj (hC h)⟩
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
        obtain ⟨v, hv, rfl⟩ := hcapmem hpi
        obtain ⟨u, hu, he⟩ := hcapmem hpj
        obtain ⟨rfl, -⟩ := X.tube_injective i j _ _ (show ‖v‖ < 2 by linarith)
          (show ‖u‖ < 2 by linarith) he
        exact hj hi
    · exact (hBr p hpB).not_ge hp.1
  have hcover : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → G p = m → p ∈ B ∨ p ∈ R := by
    intro p hp1 hpm
    rcases le_or_gt X.radius ‖p.1‖ with h | h
    · exact Or.inr (Or.inr ⟨h, hp1, hpm⟩)
    rcases X.mem_liftedSide_or_tube h.le with hs | ⟨i, ⟨s, v⟩, hv, rfl⟩
    · by_cases hpC : p ∈ C
      · exact Or.inl (Or.inl hpC)
      · exact Or.inr (Or.inl (Or.inl ⟨⟨hs, hpm⟩, hpC⟩))
    · have hv' : ‖v‖ ≤ 1 := le_of_lt hv
      have hmem : X.tube i (s, v) ∈ cap i := ⟨v, mem_closedBall_zero_iff.2 hv', by
        rw [(ha i v (mem_closedBall_zero_iff.2 hv') s).1 hpm]⟩
      by_cases hi : i ∈ I
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, hmem⟩))
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, hmem⟩)))
  -- a compact neighbourhood of the capped part, in the open cylinder and off the rest
  obtain ⟨K, hK, hBK, hKO⟩ := exists_compact_between hBc
    ((isOpen_lt continuous_fst.norm continuous_const).inter hRc.isOpen_compl)
    fun p hp => ⟨(hBr p hp : ‖p.1‖ < X.radius), disjoint_left.1 hBR hp⟩
  set U := interior K
  have hUm : ∀ p, p ∈ K → G p = m → p ∈ U := fun p hp hpm =>
    hBK ((hcover p ((hKO hp).1.trans X.radius_lt_one).le hpm).resolve_right (hKO hp).2)
  have hfr : IsCompact (frontier U) :=
    hK.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal interior_subset hK.isClosed))
  have hfrm : ∀ p ∈ frontier U, G p - m ≠ 0 := fun p hp h0 => by
    have h1 : p ∈ K := closure_minimal interior_subset hK.isClosed (frontier_subset_closure hp)
    rw [isOpen_interior.frontier_eq] at hp
    exact hp.2 (hUm p h1 (by linarith))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ : ∃ δ > (0 : ℝ), ∀ p ∈ frontier U, δ ≤ |G p - m| := by
    rcases (frontier U).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => (h0.subset hp).elim⟩
    obtain ⟨y, hy, hmin⟩ := hfr.exists_isMinOn h0
      (hG.contDiff.continuous.sub continuous_const).abs.continuousOn
    exact ⟨|G y - m|, abs_pos.2 (hfrm y hy), fun p hp => isMinOn_iff.1 hmin p hp⟩
  -- the core of the first tube
  obtain ⟨c, hc⟩ := hG.core i₀
  set γ : ℝ → ℂ × ℝ := fun s => X.tube i₀ (s, 0)
  have hγ : Continuous γ :=
    (X.contDiff_tube i₀).continuous.comp (continuous_id.prodMk continuous_const)
  set s₀ := a i₀ 0
  have hs₀ : G (γ s₀) = m := (ha i₀ 0 (by simp) s₀).2 rfl
  have hs₀U : γ s₀ ∈ U := hBK (Or.inr (mem_iUnion₂.2 ⟨i₀, ⟨p₀, hp₀C, hp₀⟩, 0, by simp, rfl⟩))
  obtain ⟨e, he, heU⟩ := Metric.mem_nhds_iff.1
    (hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hs₀U))
  set δ := min δ₁ (k * e)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < δ := lt_min hδ₁ (mul_pos hk' he)
  have hnear : ∀ s, |G (γ s) - m| < δ → γ s ∈ U := fun s hs => by
    refine heU ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : G (γ s) - m = 2 * k * (s - s₀) := by
      have := hc s₀
      simp only [γ] at hs₀ ⊢
      rw [this] at hs₀
      rw [hc s]; linarith
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * k)] at hs
    nlinarith [min_le_right δ₁ ((k : ℝ) * e), abs_nonneg (s - s₀)]
  -- the map to the circle that steps across the capped part
  have hstep : ∀ t : ℝ, δ ≤ |t| → Circle.exp (2 * π * windowStep δ t) = 1 := fun t ht => by
    rcases le_abs'.1 ht with h | h
    · rw [windowStep_of_le hδ h, mul_zero, Circle.exp_zero]
    · rw [windowStep_of_ge hδ h, mul_one, Circle.exp_two_pi]
  let χ : C(ℂ × ℝ, Circle) :=
    ⟨fun p => if p ∈ U then Circle.exp (2 * π * windowStep δ (G p - m)) else 1,
      Continuous.if (fun p hp => hstep _ ((min_le_left _ _).trans (hδ₁' p hp)))
        (Circle.exp.continuous.comp (continuous_const.mul
          ((contDiff_windowStep δ).continuous.comp
            (hG.contDiff.continuous.sub continuous_const)))) continuous_const⟩
  obtain ⟨f, ⟨-, hf⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts χ
    (0 : ℂ × ℝ) ((χ 0 : ℂ).arg) (Circle.exp_arg _)
  set F : ℂ × ℝ → ℝ := fun p => f p / (2 * π)
  have hF : ∀ p, Circle.exp (2 * π * F p) = χ p := fun p => by
    simp only [F]
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    exact congrFun hf p
  have hFc : Continuous F := f.continuous.div_const _
  -- along the core it is the step
  obtain ⟨j, hj⟩ := exists_int_eq_add (a := fun s => F (γ s))
    (b := fun s => windowStep δ (G (γ s) - m)) (hFc.comp hγ)
    ((contDiff_windowStep δ).continuous.comp ((hG.contDiff.continuous.comp hγ).sub continuous_const))
    fun s => by
      rw [hF]
      show ((if γ s ∈ U then _ else 1 : Circle) : ℂ) = _
      split_ifs with h
      · rfl
      · rw [hstep _ (not_lt.1 fun hlt => h (hnear s hlt))]
  -- outside a bounded part of the open cylinder it is constant
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  set W : Set (ℂ × ℝ) := ({z : ℂ | X.radius ≤ ‖z‖} ×ˢ univ) ∪
    (univ ×ˢ Ici (T + 1)) ∪ (univ ×ˢ Iic (-(T + 1)))
  have hW : IsPreconnected W := by
    have h0 : IsPreconnected ({z : ℂ | X.radius ≤ ‖z‖} ×ˢ (univ : Set ℝ)) :=
      isPreconnected_norm_ge_prod_univ X.radius_pos.le
    refine IsPreconnected.union ((1 : ℂ), -(T + 1)) (Or.inl ⟨?_, trivial⟩)
      ⟨trivial, mem_Iic.2 le_rfl⟩
      (IsPreconnected.union ((1 : ℂ), T + 1) ⟨?_, trivial⟩ ⟨trivial, mem_Ici.2 le_rfl⟩ h0
        (isPreconnected_univ.prod isPreconnected_Ici)) (isPreconnected_univ.prod isPreconnected_Iic)
    · show X.radius ≤ ‖(1 : ℂ)‖
      simpa using X.radius_lt_one.le
    · show X.radius ≤ ‖(1 : ℂ)‖
      simpa using X.radius_lt_one.le
  have hWU : ∀ p ∈ W, p ∉ U := fun p hp hpU => by
    have h1 := hKO (interior_subset hpU)
    have h2 := abs_le.1 (hT p (interior_subset hpU))
    rcases hp with (⟨h3, -⟩ | ⟨-, h3⟩) | ⟨-, h3⟩
    · exact (h1.1 : ‖p.1‖ < X.radius).not_ge (show X.radius ≤ ‖p.1‖ from h3)
    · linarith [mem_Ici.1 h3]
    · linarith [mem_Iic.1 h3]
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hW
  obtain ⟨j', hj'⟩ := exists_int_eq_add (S := W) (a := fun p => F p) (b := fun _ => (0 : ℝ))
    (hFc.comp continuous_subtype_val) continuous_const fun p => by
      rw [hF, mul_zero, Circle.exp_zero]
      exact congrArg Subtype.val (if_neg (hWU p p.2))
  -- but the core crosses the level once
  obtain ⟨Bw, hBw⟩ := hG.exists_bound_wall 1
  have hfar : ∀ s, T + 1 + (Bw + |c|) / (2 * k) + δ ≤ |s| → γ s ∈ W := fun s hs => by
    have hnorm : ‖(γ s).1‖ ≤ 1 :=
      ((X.norm_tube_lt i₀ (s, 0) (by simp)).trans X.radius_lt_one).le
    have h1 := hBw (γ s).1 (γ s).2 hnorm
    rw [Prod.mk.eta, show G (γ s) = 2 * k * s + c from hc s] at h1
    have h2 : |(γ s).2 - s| ≤ (Bw + |c|) / (2 * k) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : |2 * k * ((γ s).2 - s)| ≤ Bw + |c| := by
        rw [show 2 * k * ((γ s).2 - s) = c - (2 * k * s + c - 2 * k * (γ s).2) by ring]
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * k)] at h3
      linarith
    rcases le_abs'.1 (show T + 1 + (Bw + |c|) / (2 * k) ≤ |s| by linarith) with h | h
    · exact Or.inr ⟨trivial, mem_Iic.2 (by linarith [(abs_le.1 h2).2])⟩
    · exact Or.inl (Or.inr ⟨trivial, mem_Ici.2 (by linarith [(abs_le.1 h2).1])⟩)
  set M := |T + 1 + (Bw + |c|) / (2 * k) + δ| + |s₀| + δ / k + 1
  have hM0 : 0 ≤ M := by positivity
  have hval : ∀ s, s = M ∨ s = -M → F (γ s) = j' := fun s hs => by
    have hmem : γ s ∈ W := hfar s (by
      rcases hs with rfl | rfl <;> simp only [abs_neg, abs_of_nonneg hM0] <;>
        linarith [le_abs_self (T + 1 + (Bw + |c|) / (2 * k) + δ), abs_nonneg s₀,
          show 0 ≤ δ / k by positivity])
    simpa using hj' ⟨_, hmem⟩
  have hGs : ∀ s, G (γ s) - m = 2 * k * (s - s₀) := fun s => by
    have h1 : G (γ s₀) = 2 * k * s₀ + c := hc s₀
    have h2 : G (γ s) = 2 * k * s + c := hc s
    linarith
  have hMbig : δ ≤ 2 * k * (M - |s₀|) := by
    have h1 : δ = k * (δ / k) := by field_simp
    nlinarith [abs_nonneg (T + 1 + (Bw + |c|) / (2 * k) + δ), show (0 : ℝ) ≤ δ / k by positivity]
  have h1 := hj M
  have h2 := hj (-M)
  rw [hval M (Or.inl rfl), windowStep_of_ge hδ (by
    rw [hGs]; nlinarith [le_abs_self s₀])] at h1
  rw [hval (-M) (Or.inr rfl), windowStep_of_le hδ (by
    rw [hGs]; nlinarith [neg_abs_le s₀])] at h2
  linarith

end IsLevelMap

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
