/-
Bifolds along a foam that are changed in shells about a tetrahedral point.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamBifold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamSteps
import Canon.Lemmas.Topology.NullSupports

/-!
# Shells about a tetrahedral point

Infinitely many changes of a bifold along a foam, in disjoint shells that close down on a
tetrahedral point, are made by one homeomorphism.

## Main result

* `FoamBifolds.exists_isFoamMap_shells`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ δ a d : ℝ} {ρ : ℝ → ℝ}
  {A A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
  {x : CylinderSpace}

/-- Normal coordinates are seen near each point. -/
theorem isConicalAt_of_isIsoAt_id {p : CylinderSpace} (h : A.IsIsoAt A' id p)
    (hp : p ∈ foamSharpSet F ρ) (hA : A.IsConicalAt p) : A'.IsConicalAt p :=
  h.isConicalAt ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p) hp hA

/-- Isomorphisms by the identity are symmetric. -/
theorem isIsoAt_id_symm {p : CylinderSpace} (h : A.IsIsoAt A' id p) : A'.IsIsoAt A id p :=
  h.symm (.of_forall fun _ => rfl)

private theorem div_pow_le (ha : 0 < a) (k : ℕ) : a / 2 ^ k ≤ a :=
  div_le_self ha.le (one_le_pow₀ one_le_two)

private theorem mul_two_div_pow_succ (a : ℝ) (k : ℕ) : 2 * a / 2 ^ (k + 1) = a / 2 ^ k := by
  rw [pow_succ', mul_div_mul_left _ _ two_ne_zero]

/-- The shells are disjoint. -/
private theorem lt_of_shell (ha : 0 < a) (hda : d < 2 * a) {j k : ℕ} (hjk : j < k) :
    d / 2 ^ k < a / 2 ^ j := by
  refine (div_lt_div_of_pos_right hda (by positivity)).trans_le ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hjk)
  rw [mul_two_div_pow_succ]
  exact div_le_div_of_nonneg_left ha.le (by positivity)
    (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hjk))

/-- Each point other than the centre is near one of the shells or outside all of them. -/
theorem exists_shell (hda : d < 2 * a) {t : ℝ} (ht : 0 < t) (ht' : t < 2 * a) :
    ∃ k : ℕ, t ∈ Ioo (d / 2 ^ (k + 1)) (2 * a / 2 ^ k) := by
  have h : ∃ k : ℕ, d / 2 ^ (k + 1) < t := by
    have h1 : Tendsto (fun k : ℕ => d / 2 ^ (k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_add_atTop_nat 1))
    exact (h1.eventually (gt_mem_nhds ht)).exists
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  obtain h1 | h1 := (Nat.find h).eq_zero_or_pos
  · rwa [h1, pow_zero, div_one]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
    have h2 := Nat.find_min h (m := k) (by omega)
    rw [hk]
    exact (not_lt.1 h2).trans_lt (div_lt_div_of_pos_right hda (by positivity))

/-- **Changes in shells.**  The bifolds `B k` agree with `A` off disjoint shells about the
tetrahedral point `x`, and `A` is carried to one that agrees with each of them near its shell. -/
theorem exists_isFoamMap_shells (hρ : IsBallPath F r₀ r₁ ρ) (hA : IsFoamAtlas A)
    (hx : x ∈ toCylinder '' F.tetrahedralPoints) (ha : 0 < a) (had : a < d) (hda : d < 2 * a)
    (hδ : 0 < δ) (hdδ : ∀ p : CylinderSpace, dist p x < d → p.1 ∈ Icc δ (1 - δ))
    (hT : ∀ q ∈ toCylinder '' F.tetrahedralPoints, q ≠ x → d ≤ dist q x)
    {B : ℕ → BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
    (hB : ∀ k, IsFoamAtlas (B k))
    (hAB : ∀ k p, dist p x ∉ Ioo (a / 2 ^ k) (d / 2 ^ k) → A.IsIsoAt (B k) id p) :
    ∃ (h : CylinderSpace ≃ₜ CylinderSpace)
      (A₁ : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)),
        IsFoamMap F ρ h ∧ h x = x ∧ (∀ p, d ≤ dist p x → h p = p) ∧ (∀ p, A.IsIsoAt A₁ h p) ∧
          IsFoamAtlas A₁ ∧ (∀ p, d < dist p x → A.IsIsoAt A₁ id p) ∧
            ∀ k p, dist p x ∈ Ioo (d / 2 ^ (k + 1)) (2 * a / 2 ^ k) → A₁.IsIsoAt (B k) id p := by
  have hd : 0 < d := ha.trans had
  have hC k : IsClosed {p | dist p x ∉ Ioo (a / 2 ^ k) (d / 2 ^ k)} :=
    (isOpen_Ioo.preimage (continuous_id.dist continuous_const)).isClosed_compl
  have hTC k {p} (hp : p ∈ toCylinder '' F.tetrahedralPoints) :
      dist p x ∉ Ioo (a / 2 ^ k) (d / 2 ^ k) := fun h => by
    obtain rfl | hpx := eq_or_ne p x
    · rw [dist_self] at h
      exact h.1.not_gt (by positivity)
    · exact (hT p hp hpx).not_gt (h.2.trans_le (div_pow_le hd k))
  have key k := exists_isFoamMap (A' := B k) hρ (fun p hp => hA p hp.1 fun h => hp.2 (hTC k h))
    (fun p hp => hB k p hp.1 fun h => hp.2 (hTC k h)) (hC k) (hAB k) hδ
    (fun p hp => hdδ p ((not_not.1 hp).2.trans_le (div_pow_le hd k)))
    fun q hq => hTC k ⟨q, hq, (cylinderMap_true q).symm⟩
  choose T hT1 hT2 hT3 using key
  let U k : Set CylinderSpace := {p | dist p x ∈ Ioo (a / 2 ^ k) (d / 2 ^ k)}
  have hU k : IsOpen (U k) := isOpen_Ioo.preimage (continuous_id.dist continuous_const)
  have hTU k p : T k p ∈ U k ↔ p ∈ U k := by
    constructor <;> intro h <;> by_contra h'
    · exact h' (hT2 k p h' ▸ h)
    · exact h' (by rwa [(T k).injective (hT2 k _ h')])
  have hUd {j k} (hjk : j < k) {p} (hj : p ∈ U j) (hk : p ∈ U k) : False :=
    (hj.1.trans hk.2).not_gt (lt_of_shell ha hda hjk)
  obtain ⟨h, hhU, hh⟩ := Topology.exists_homeomorph_of_null_supports T hU (fun j k hjk =>
      disjoint_left.2 fun p hj hk => hjk.lt_or_gt.elim (fun h => hUd h hj hk) fun h => hUd h hk hj)
    hT2 (ε := fun k => 2 * (d / 2 ^ k)) (by
      have h1 : Tendsto (fun k : ℕ => d / 2 ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      simpa using h1.const_mul 2) fun k p => by
      by_cases hp : p ∈ U k
      · linarith [dist_triangle_right (T k p) p x, ((hTU k p).2 hp).2, hp.2]
      · rw [hT2 k p hp, dist_self]
        positivity
  -- near each shell the homeomorphism is the one of the shell
  let W k : Set CylinderSpace := {p | dist p x ∈ Ioo (d / 2 ^ (k + 1)) (2 * a / 2 ^ k)}
  have hW k : IsOpen (W k) := isOpen_Ioo.preimage (continuous_id.dist continuous_const)
  have hUW {j k p} (hj : p ∈ U j) (hk : p ∈ W k) : j = k := by
    by_contra hjk
    obtain hjk | hjk := Ne.lt_or_gt hjk
    · refine (hj.1.trans hk.2).not_ge ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hjk)
      rw [mul_two_div_pow_succ]
      exact div_le_div_of_nonneg_left ha.le (by positivity)
        (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hjk))
    · exact (hk.1.trans hj.2).not_ge (div_le_div_of_nonneg_left hd.le (by positivity)
        (pow_le_pow_right₀ one_le_two hjk))
  have hhW {k p} (hp : p ∈ W k) : h p = T k p := by
    by_cases hpU : ∃ j, p ∈ U j
    · obtain ⟨j, hj⟩ := hpU
      obtain rfl := hUW hj hp
      exact hhU j hj
    · push Not at hpU
      rw [hh p hpU, hT2 k p (hpU k)]
  have hhd {p} (hp : d ≤ dist p x) : h p = p := hh p fun k hk =>
    hp.not_gt (hk.2.trans_le (div_pow_le hd k))
  have hhp p : h p = p ∨ ∃ k, h p = T k p := by
    by_cases hpU : ∃ j, p ∈ U j
    · exact .inr (hpU.imp fun j hj => hhU j hj)
    · exact .inl (hh p (not_exists.1 hpU))
  have hx0 : h x = x := hh x fun k hk => by
    have h1 := hk.1
    rw [dist_self] at h1
    exact h1.not_gt (by positivity)
  have hcases {p} (hp : p ≠ x) : (∃ k, p ∈ W k) ∨ d < dist p x := by
    obtain h1 | h1 := lt_or_ge (dist p x) (2 * a)
    exacts [.inl (exists_shell hda (dist_pos.2 hp) h1), .inr (hda.trans_le h1)]
  have hxS : x ∈ foamSharpSet F ρ := by
    obtain ⟨q, hq, rfl⟩ := hx
    have h1 := (cylinderMap_true_mem_iff hρ hq.2.1 (tubeDepth_neg hρ hq.1)).2 hq.1
    rwa [cylinderMap_true] at h1
  have hhF : IsFoamMap F ρ h := by
    refine ⟨fun p hp => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
    · obtain h1 | ⟨k, h1⟩ := hhp p
      exacts [h1, h1.trans ((hT1 k).fixed p hp)]
    · obtain h1 | ⟨k, h1⟩ := hhp p
      exacts [by rw [h1], by rw [h1, (hT1 k).mem_iff]]
    · obtain h1 | ⟨k, h1⟩ := hhp p
      exacts [by rw [h1], by rw [h1, (hT1 k).mem_tube_iff]]
    · obtain h1 | ⟨k, h1⟩ := hhp p
      exacts [by rw [h1], by rw [h1, (hT1 k).mem_band_iff]]
    · obtain ⟨k, hk⟩ | h1 := hcases (p := p) fun h1 => hp (h1 ▸ hxS)
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hT1 k).smooth p hp)
          (eventually_of_mem ((hW k).mem_nhds hk) fun y hy => (hhW hy).symm)
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl _ CylinderSpace ∞).isLocalDiffeomorph p)
          ((continuousAt_const.eventually_lt (continuousAt_id.dist continuousAt_const) h1).mono
            fun y hy => (hhd hy.le).symm)
  obtain ⟨A₁, hA₁⟩ := exists_move A h hhF.mem_iff hhF.smooth
  have h1 {p} (hp : d < dist p x) : A.IsIsoAt A₁ id p := by
    refine (hA₁ p).1.congr ?_
    exact (continuousAt_const.eventually_lt (continuousAt_id.dist continuousAt_const) hp).mono
      fun y hy => (hhd hy.le).symm
  have h2 {k p} (hp : p ∈ W k) : A₁.IsIsoAt (B k) id p := by
    obtain ⟨p, rfl⟩ := h.surjective p
    have h2 : p ∈ W k := by
      by_cases hpU : ∃ j, p ∈ U j
      · obtain ⟨j, hj⟩ := hpU
        have h3 : h p ∈ U j := hhU j hj ▸ (hTU j p).2 hj
        obtain rfl := hUW h3 hp
        refine ⟨hj.1.trans' ?_, hj.2.trans (div_lt_div_of_pos_right hda (by positivity))⟩
        exact mul_two_div_pow_succ a j ▸ div_lt_div_of_pos_right hda (by positivity)
      · rwa [hh p (not_exists.1 hpU)] at hp
    exact isIsoAt_id_of_move (hA₁ p).1 ((hT3 k p).congr
      (eventually_of_mem ((hW k).mem_nhds h2) fun y hy => hhW hy))
  refine ⟨h, A₁, hhF, hx0, fun p => hhd, fun p => (hA₁ p).1, fun p hp hpT => ?_, fun p => h1,
    fun k p => h2⟩
  obtain ⟨k, hk⟩ | h3 := hcases (p := p) fun h3 => hpT (h3 ▸ hx)
  · exact isConicalAt_of_isIsoAt_id (isIsoAt_id_symm (h2 hk)) hp (hB k p hp hpT)
  · exact isConicalAt_of_isIsoAt_id (h1 h3) hp (hA p hp hpT)

end FoamBifolds
