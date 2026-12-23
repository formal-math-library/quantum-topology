/-
A change of coordinates near a cusp describes the end.
-/
import Canon.Lemmas.Hyperbolic.TubeEndLattice
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.ModelEnd

/-!
# Changes of coordinates that describe an end

Let a hyperbolic structure develop near a cusp by the model deformation, after an injective change
of coordinates `ψ`.  If the image of `ψ` lies in a horoball about the cusp, contains its high points
and stays away from the axis of the deformation, then `ψ` describes the whole end.

## Main statement

* `Published2.Links.HyperbolicStructures.IsModelMap.exists_isModelEnd`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- The nonzero elements of a lattice have norms that are bounded from below. -/
theorem exists_pos_forall_le_norm {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) :
    ∃ e > 0, ∀ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) → e ≤ ‖(i * a + j * b : ℂ)‖ := by
  let A : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.toSpanSingleton ℝ ℂ a).coprod (LinearMap.toSpanSingleton ℝ ℂ b)
  have hA : LinearMap.ker A = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    have h := LinearIndependent.pair_iff.1 h x y hxy
    exact Prod.ext h.1 h.2
  obtain ⟨K, hK, hAK⟩ := A.exists_antilipschitzWith hA
  have hK' : 0 < (K : ℝ) := NNReal.coe_pos.2 hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun i j hij => ?_⟩
  have h1 : (1 : ℝ) ≤ ‖((i : ℝ), (j : ℝ))‖ := by
    have key : ∀ {n : ℤ}, n ≠ 0 → (1 : ℝ) ≤ ‖(n : ℝ)‖ := fun h => by
      rw [Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs h
    exact le_max_iff.2 (hij.imp key key)
  have h2 := hAK.le_mul_norm_sub ((i : ℝ), (j : ℝ)) 0
  rw [map_zero, add_zero, add_zero, norm_neg, norm_neg] at h2
  rw [inv_le_iff_one_le_mul₀' hK']
  refine h1.trans (h2.trans_eq ?_)
  simp [A]

namespace IsModelMap

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {w : ℂ} {c : ℝ} {u v : ℂ}
  {ψ : UpperHalfSpace → UpperHalfSpace}
  (h : IsModelMap P m l k w c u v ψ) {a b : ℂ}

include h

section

variable (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift a p)
  (hl : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift b p)

include hm hl

/-- The map intertwines translations before and after the change of coordinates. -/
theorem inv_smul_apply_shift (i j : ℤ) {p : UpperHalfSpace} (hp : c < p.t) :
    g⁻¹ • ψ (shift (i * u + j * v) p) = shift (i * a + j * b) (g⁻¹ • ψ p) := by
  rw [h.apply_shift i j hp, inv_smul_eq_iff, ← zpow_mul_zpow_apply_smul hm hl, smul_inv_smul]
  rfl

/-- A change of coordinates keeps the linear independence of two translations. -/
theorem linearIndependent (hab : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  by_contra hne
  push Not at hne
  obtain ⟨x, y, hxy, hne⟩ := hne
  obtain ⟨e, he, hlow⟩ := exists_pos_forall_le_norm hab
  set p : UpperHalfSpace := UpperHalfSpace.mk 0 (c + 1) (by linarith [h.pos]) with hp
  have hpc : c < p.t := lt_add_one c
  let L : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.toSpanSingleton ℝ ℂ u).coprod (LinearMap.toSpanSingleton ℝ ℂ v)
  have hshift : Continuous fun ε : ℂ => shift ε p :=
    isOpenEmbedding_coords.isInducing.continuous_iff.2
      ((continuous_const.add continuous_id).prodMk continuous_const)
  have hz : Continuous fun q : UpperHalfSpace => (g⁻¹ • q).z :=
    (continuous_fst.comp continuous_coords).comp (moebius g⁻¹).continuous
  have hcont : Continuous fun ε : ℂ => (g⁻¹ • ψ (shift ε p)).z :=
    hz.comp (h.continuousOn.comp_continuous hshift fun _ => hpc)
  obtain ⟨δ, hδ, hδe⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) e he
  obtain ⟨n, hn, hnδ⟩ := exists_ne_zero_norm_lt_of_map_eq_zero L (v := (x, y))
    (fun h0 => hne (congrArg Prod.fst h0) (congrArg Prod.snd h0)) hxy hδ
  have hL : L ((n.1 : ℝ), (n.2 : ℝ)) = n.1 * u + n.2 * v := by simp [L]
  have h0 : shift 0 p = p := UpperHalfSpace.ext (add_zero _) rfl
  have h1 := hδe (x := L ((n.1 : ℝ), (n.2 : ℝ))) (by rwa [dist_zero_right])
  rw [hL, h.inv_smul_apply_shift hm hl n.1 n.2 hpc, h0, dist_eq_norm] at h1
  refine (hlow n.1 n.2 ?_).not_gt (lt_of_eq_of_lt (congrArg norm ?_) h1)
  · by_contra hn0
    push Not at hn0
    exact hn (Prod.ext hn0.1 hn0.2)
  · exact (add_sub_cancel_left _ _).symm

end

variable (hg : IsCuspFrame m l g a b)

include hg

/-- High points are mapped deep into the horoballs about the cusp, if the image lies in one of them
and stays away from the axis. -/
theorem exists_forall_lt {T₁ : ℝ} (hT₁ : 0 < T₁) (hlow : ∀ p, c < p.t → T₁ < (g⁻¹ • ψ p).t)
    (havoid : ∀ q ∈ closure (ψ '' {p | c < p.t}), depth w (k⁻¹ • P.dev q) ≠ 0) (T : ℝ) :
    ∃ t ≥ c, ∀ p, t < p.t → T < (g⁻¹ • ψ p).t := by
  have hclosure : ∀ {γ : S.Γ} {x : ℂ}, (∀ p, c < p.t →
      ψ (shift x p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) → ∀ p,
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ closure (ψ '' {p | c < p.t}) ↔
          p ∈ closure (ψ '' {p | c < p.t}) := fun {γ x} hγ p => by
    have e : ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).toHomeomorph) ⁻¹' (ψ '' {p | c < p.t}) =
        ψ '' {p | c < p.t} := ext fun q => apply_mem_image_iff le_rfl hγ q
    conv_rhs => rw [← e, ← Homeomorph.preimage_closure]
    rfl
  have hK := hg.isCompact_image (continuous_depth_dev P k w) (h.depth_dev_apply h.apply_fst)
    (h.depth_dev_apply h.apply_snd) isClosed_closure (hclosure h.apply_fst) (hclosure h.apply_snd)
    hT₁ T
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds (x := 0) (by
    rintro ⟨q, ⟨hq, -⟩, hq0⟩
    exact havoid q hq hq0))
  refine ⟨max c (1 / δ), le_max_left _ _, fun p hp => ?_⟩
  have hpc : c < p.t := (le_max_left _ _).trans_lt hp
  by_contra hle
  refine hball (a := 1 / p.t) ?_
    ⟨ψ p, ⟨subset_closure ⟨p, hpc, rfl⟩, (hlow p hpc).le, not_lt.1 hle⟩, h.depth_dev hpc⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (one_div_pos.2 p.t_pos).le]
  exact (one_div_lt hδ p.t_pos).1 ((le_max_right _ _).trans_lt hp)

/-- The points of one height are mapped into a bounded part of the horoball. -/
theorem exists_forall_le {t : ℝ} (ht : c < t) : ∃ T, ∀ p, p.t = t → (g⁻¹ • ψ p).t ≤ T := by
  have ht0 : 0 < t := h.pos.trans ht
  have hcont : ContinuousOn (fun p => (g⁻¹ • ψ p).t) {p | c < p.t} :=
    ((continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous).comp_continuousOn
      h.continuousOn
  obtain ⟨T, hT⟩ := ((isCompact_setOf_norm_z_le_and_t_mem_Icc (‖u‖ + ‖v‖) ht0
    t).image_of_continuousOn (hcont.mono fun p hp => ht.trans_le hp.2.1)).bddAbove
  refine ⟨T, fun p hp => ?_⟩
  obtain ⟨i, j, hij⟩ := exists_int_norm_sub_le
    (h.linearIndependent hg.apply_fst hg.apply_snd hg.linearIndependent) p.z
  have hpc : c < p.t := ht.trans_eq hp.symm
  have e := congrArg UpperHalfSpace.t
    (h.inv_smul_apply_shift hg.apply_fst hg.apply_snd (-i) (-j) hpc)
  refine (e.symm.trans_le (hT ⟨shift ((-i : ℤ) * u + (-j : ℤ) * v) p, ⟨?_, hp.ge, hp.le⟩, rfl⟩))
  refine le_trans (le_of_eq (congrArg norm ?_)) hij
  show p.z + ((-i : ℤ) * u + (-j : ℤ) * v) = _
  push_cast
  ring

/-- **A change of coordinates describes the end.** Let a structure develop by the model after an
injective change of coordinates, whose image lies in a horoball about the cusp, contains the high
points of small depth and stays away from the axis. Then the points above some height describe the
end. -/
theorem exists_isModelEnd (hinj : InjOn ψ {p | c < p.t}) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (hlow : ∀ p, c < p.t → T₁ < (g⁻¹ • ψ p).t)
    (havoid : ∀ q ∈ closure (ψ '' {p | c < p.t}), depth w (k⁻¹ • P.dev q) ≠ 0) {T₀ : ℝ}
    (hdeep : ∀ p, T₀ < p.t → depth w (k⁻¹ • P.dev (g • p)) < 1 / c → g • p ∈ ψ '' {p | c < p.t}) :
    ∃ c' ≥ c, IsModelEnd P m l g k w c' u v ψ := by
  have hc := h.pos
  have hsmall : ∀ s > 0, ∃ T, ∀ p, T < p.t → depth w (k⁻¹ • P.dev (g • p)) < s := fun s hs => by
    refine exists_forall_lt_of_level (continuous_depth_dev P k w) (one_div_pos.2 hc)
      (fun s hs => ?_) (fun T s hs => ?_) hs
    · obtain ⟨T, hT⟩ := h.exists_forall_le hg ((lt_one_div hc hs.1).2 hs.2)
      refine ⟨max T₀ T, fun p hp => ?_⟩
      by_contra! hlt
      obtain ⟨q, hq, hqp⟩ := hdeep p ((le_max_left _ _).trans_lt hlt) (hp.trans_lt hs.2)
      refine ((le_max_right _ _).trans_lt hlt).not_ge ?_
      have e : p = g⁻¹ • ψ q := by rw [hqp, inv_smul_smul]
      rw [e]
      refine hT q ?_
      rw [← hp, ← hqp, h.depth_dev hq, one_div_one_div]
    · obtain ⟨t, htc, ht⟩ := h.exists_forall_lt hg hT₁ hlow havoid T
      set r : ℝ := max t (1 / s) + 1 with hr
      have hrt : t < r := (le_max_left _ _).trans_lt (lt_add_one _)
      have hr0 : 0 < r := hc.trans_le (htc.trans hrt.le)
      refine ⟨g⁻¹ • ψ (UpperHalfSpace.mk 0 r hr0), ht _ hrt, ?_⟩
      rw [smul_inv_smul, h.depth_dev (p := UpperHalfSpace.mk 0 r hr0) (htc.trans_lt hrt)]
      exact (one_div_lt hs hr0).1 ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨c', hc', hhigh⟩ := h.exists_forall_lt hg hT₁ hlow havoid 1
  refine ⟨c', hc', ⟨hc.trans_le hc', h.continuousOn.mono fun p hp => hc'.trans_lt hp,
    fun p hp => h.dev_apply p (hc'.trans_lt hp), fun p hp => h.apply_fst p (hc'.trans_lt hp),
    fun p hp => h.apply_snd p (hc'.trans_lt hp)⟩,
    h.linearIndependent hg.apply_fst hg.apply_snd hg.linearIndependent, fun p q hp hq γ hγ => ?_,
    fun t ht => ?_⟩
  · have hball : ∀ p, c' < p.t → ψ p ∈ horoball g := fun p hp => ⟨_, hhigh p hp, smul_inv_smul g _⟩
    obtain ⟨i, j, rfl⟩ := hg.exists_eq_zpow (hball q hq) (hγ ▸ hball p hp)
    refine ⟨i, j, hinj (hc'.trans_lt hp) (show c < q.t from hc'.trans_lt hq) ?_⟩
    rw [hγ, h.apply_shift i j (hc'.trans_lt hq)]
  · have ht0 : 0 < t := hc.trans_le (hc'.trans ht)
    obtain ⟨T, hT⟩ := hsmall (1 / t) (one_div_pos.2 ht0)
    refine ⟨max T₀ T, fun p hp => ?_⟩
    have hlt := hT p ((le_max_right _ _).trans_lt hp)
    obtain ⟨q, hq, hqp⟩ := hdeep p ((le_max_left _ _).trans_lt hp)
      (hlt.trans_le (one_div_le_one_div_of_le hc (hc'.trans ht)))
    refine ⟨1, q, ?_, hqp.symm⟩
    rw [← hqp, h.depth_dev hq] at hlt
    exact (one_div_lt_one_div q.t_pos ht0).1 hlt

end IsModelMap

end Published2.Links.HyperbolicStructures

end
