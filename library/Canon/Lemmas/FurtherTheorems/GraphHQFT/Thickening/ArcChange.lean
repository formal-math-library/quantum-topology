/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponStep

/-!
# The thickenings of an arc once those of the coupons are matched

When the thickenings of the coupons of two ribbon graphs are matched, those of an arc differ by a
map of the layer between its ends, which is the identity at attached ends.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_arcChange`: the map.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within joint)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- The map `ψ` carries the middle line of the layer to itself, by the map `τ`, keeps the ends, the
direction of the framing and the side of the line, and is the identity at the ends in `A`. -/
structure IsArcChange (A : Set Bool) (ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ) : Prop where
  map_mid : ∀ t ∈ Icc (0 : ℝ) 1, ψ (mid t) = mid (τ t)
  strictMonoOn : StrictMonoOn τ (Icc 0 1)
  map_zero : τ 0 = 0
  map_one : τ 1 = 1
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, ∃ c > 0, ∃ l > 0, HasStrictDerivWithinAt ψ L layer (mid t) ∧
    0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, c, 0) ∧ L (0, 0, 1) = (0, 0, l)
  map_layer : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → ψ p ∈ layer ∧
    ∀ e, p.2.1 = level e → (ψ p).2.1 = level e
  eq_self : ∀ e ∈ A, ∀ᶠ p in 𝓝 (mid (level e)), p.2.1 = level e → ψ p = p

/-- The arcs of both graphs have the same ends on the boundary. -/
theorem SameStrata.freeEnds_eq (h : SameStrata Γ Γ') (r : Fin Γ.arcs) :
    freeEnds Γ' (h.arc r) = freeEnds Γ r := by
  ext e
  refine (h.coupon.surjective.forall (p := fun c => ∀ top, (h.arc r, e) ∉ Γ'.legs c top)).trans
    (forall_congr' fun c => forall_congr' fun top => ?_)
  rw [h.legs_eq, not_iff_not]
  constructor
  · intro hm
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
    obtain rfl : a = (r, e) := Prod.ext (h.arc.injective (congrArg Prod.fst hae))
      (by simpa using congrArg Prod.snd hae)
    exact ha
  · exact fun hm => List.mem_map.2 ⟨_, hm, rfl⟩

/-- The ends of an arc that are attached to coupons, or have the same square across them in both
graphs, near the middle. -/
def SameStrata.evenEnds (h : SameStrata Γ Γ') (r : Fin Γ.arcs) : Set Bool :=
  {e | e ∈ freeEnds Γ' (h.arc r) → ∀ᶠ p in 𝓝 (mid (level e)), p.2.1 = level e →
    Γ'.arc (h.arc r) p = Γ.arc r p}

/-- Near an attached end the box of an arc continues that of the coupon. -/
theorem eventually_arc_eq_coupon (Γ : RibbonGraph W) (c : Fin Γ.coupons) (top : Bool)
    (i : Fin (Γ.legs c top).length) {r : Fin Γ.arcs} {e : Bool}
    (hi : (Γ.legs c top).get i = (r, e)) :
    ∀ᶠ p in 𝓝 (mid (level e)),
      Γ.arc r p = Γ.coupon c (weld (Γ.legs c top).length i e top p) := by
  obtain ⟨d, hd, H⟩ := Γ.arc_eq_coupon c top i
  rw [hi] at H
  have hnear : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (mid (level e)), q.1 ∈ Ioo (0 : ℝ) 1 ∧ |q.2.1 - level e| < d ∧
      |q.2.2| < 1 := by
    refine ((isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt
      (f := fun q : ℝ × ℝ × ℝ => |q.2.1 - level e|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => |q.2.2|) (by fun_prop) continuous_const))).mem_nhds
          ⟨?_, ?_, ?_⟩
    · norm_num [mid]
    · simpa [mid] using hd
    · simp [mid]
  filter_upwards [hnear] with q hq
  simpa [weld] using H q.1 (Ioo_subset_Icc_self hq.1) q.2.2 (abs_le.1 hq.2.2.le)
    (q.2.1 - level e) hq.2.1

/-- Points not beyond the end, seen from the coupon, are in its box. -/
theorem weld_mem_box {n : ℕ} (i : Fin n) (e top : Bool) {p : ℝ × ℝ × ℝ} (h₁ : p.1 ∈ Icc (0 : ℝ) 1)
    (h₂ : |p.2.1 - level e| ≤ 1 / 3) (h₃ : |p.2.2| ≤ 1) (h : p.2.1 ∉ Ioo (0 : ℝ) 1) :
    weld n i e top p ∈ box := by
  have h₁' : 1 - p.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  have h₂ := abs_le.1 h₂
  have h₄ : cond e (1 ≤ p.2.1) (p.2.1 ≤ 0) := by
    cases e
    · by_contra hcon
      have hcon : 0 < p.2.1 := not_le.1 hcon
      refine h ⟨hcon, ?_⟩
      have := h₂.2
      simp [level] at this
      linarith
    · by_contra hcon
      have hcon : p.2.1 < 1 := not_le.1 hcon
      refine h ⟨?_, hcon⟩
      have := h₂.1
      simp [level] at this
      linarith
  unfold weld joint
  split_ifs with het
  · refine ⟨portPlace_mem i h₁', ?_, abs_le.1 h₃⟩
    subst het
    cases e <;> simp [level] at h₂ h₄ ⊢ <;> constructor <;> linarith
  · refine ⟨portPlace_mem i h₁, ?_, abs_le.1 h₃⟩
    obtain rfl : top = !e := by cases e <;> cases top <;> simp_all
    cases e <;> simp [level] at h₂ h₄ ⊢ <;> constructor <;> linarith

/-- Near an attached end the boxes of an arc in both graphs continue those of the coupon, in the
same coordinates. -/
theorem SameStrata.exists_attached (h : SameStrata Γ Γ') (r : Fin Γ.arcs) {e : Bool}
    (he : e ∉ freeEnds Γ' (h.arc r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin Γ.coupons) (w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), ∀ᶠ p in 𝓝 (mid (level e)),
      Γ.arc r p = Γ.coupon c (w p) ∧ Γ'.arc (h.arc r) p = Γ'.coupon (h.coupon c) (w p) ∧
        (p.2.1 ∉ Ioo (0 : ℝ) 1 → w p ∈ box ∧ |(w p).2.2| ≤ ε) := by
  obtain ⟨c', top, hm⟩ : ∃ c top, (h.arc r, e) ∈ Γ'.legs c top := by
    by_contra hcon
    push Not at hcon
    exact he hcon
  obtain ⟨c, rfl⟩ := h.coupon.surjective c'
  obtain ⟨i', hi'⟩ := List.get_of_mem hm
  have hl : (Γ'.legs (h.coupon c) top).length = (Γ.legs c top).length := by
    rw [h.legs_eq, List.length_map]
  have hi : (Γ.legs c top).get (i'.cast hl) = (r, e) := by
    have h₁ : Prod.map h.arc id ((Γ.legs c top).get (i'.cast hl)) = (h.arc r, e) := by
      rw [← hi']
      simp [h.legs_eq]
    exact Prod.ext (h.arc.injective (congrArg Prod.fst h₁)) (by simpa using congrArg Prod.snd h₁)
  have hnear : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (mid (level e)), q.1 ∈ Ioo (0 : ℝ) 1 ∧
      |q.2.1 - level e| < 1 / 3 ∧ |q.2.2| < min ε 1 := by
    refine ((isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt
      (f := fun q : ℝ × ℝ × ℝ => |q.2.1 - level e|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => |q.2.2|) (by fun_prop) continuous_const))).mem_nhds
          ⟨?_, ?_, ?_⟩
    · norm_num [mid]
    · norm_num [mid]
    · simpa [mid] using hε
  have h₂ := eventually_arc_eq_coupon Γ' (h.coupon c) top i' hi'
  simp only [hl] at h₂
  refine ⟨c, weld (Γ.legs c top).length i' e top, ?_⟩
  filter_upwards [eventually_arc_eq_coupon Γ c top _ hi, h₂, hnear] with p h₁ h₂ h₃
  have h₄ := lt_min_iff.1 h₃.2.2
  exact ⟨h₁, h₂, fun h₅ => ⟨weld_mem_box (i'.cast hl) e top (Ioo_subset_Icc_self h₃.1) h₃.2.1.le
    h₄.2.le h₅, (congrArg abs (weld_height (i'.cast hl) e top p)).trans_le h₄.1.le⟩⟩

/-- **The change between the thickenings of an arc** once `T` matches those of the coupons. -/
theorem exists_arcChange (h : SameStrata Γ Γ') {T : W.W → W.W} (hT : IsHomeomorph T)
    (hTb : ∀ w ∈ (𝓡∂ (2 + 1)).boundary W.W, T w = w) {ε : ℝ} (hε : 0 < ε)
    (hTc : ∀ c, ∀ p ∈ box, |p.2.2| ≤ ε → T (Γ'.coupon (h.coupon c) p) = Γ.coupon c p)
    (r : Fin Γ.arcs)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ N ∈ 𝓝 (mid t), ∀ᶠ p in 𝓝 (mid t), p ∈ layer →
        γ p ∈ N ∩ within (freeEnds Γ' (h.arc r)) ∧
          Γ'.arc (h.arc r) (γ p) = T (Γ'.arc (h.arc r) p)) ∧
      γ (mid t) = mid t ∧ ∃ b > 0, ∃ l > 0, HasStrictDerivWithinAt γ (diag b 1 l) layer (mid t)) :
    ∃ (ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ), IsArcChange (h.evenEnds r) ψ τ ∧
      ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → T (Γ'.arc (h.arc r) (ψ p)) = Γ.arc r p := by
  set F : Set Bool := freeEnds Γ' (h.arc r) with hF
  have hA : IsThick W F (Γ.arc r) := by
    rw [hF, h.freeEnds_eq]
    exact Γ.isThick_arc r
  have hB : IsThick W F (Γ'.arc (h.arc r)) := Γ'.isThick_arc _
  obtain ⟨φ, τ, hφ, hτ, hτ₀, hτ₁, hφL, hφB⟩ := exists_arcGerm hA hB (h.image_arc r) (h.arc_eq r)
  obtain ⟨χ⟩ := nonempty_thickChart hB
  obtain ⟨χ'⟩ := nonempty_thickChart hA
  have hτm : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨hτ₀ ▸ hτ.monotoneOn (by simp) ht ht.1, hτ₁ ▸ hτ.monotoneOn ht (by simp) ht.2⟩
  obtain ⟨H, hHc, hTH, hHT⟩ : ∃ H : W.W → W.W, Continuous H ∧ (∀ w, T (H w) = w) ∧
      ∀ w, H (T w) = w := ⟨_, hT.homeomorph.symm.continuous, hT.homeomorph.apply_symm_apply,
    hT.homeomorph.symm_apply_apply⟩
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, mid t ∈ χ.dom ∩ within F := fun t ht =>
    ⟨χ.box_subset (mid_mem_box ht), layer_subset_within F ht⟩
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, H (Γ'.arc (h.arc r) (mid t)) = Γ'.arc (h.arc r) (mid t) := by
    intro t ht
    obtain ⟨γ, hγ, hγt, -⟩ := hγ t ht
    have h₁ := ((hγ univ univ_mem).self_of_nhds ht).2
    rw [hγt] at h₁
    exact (congrArg H h₁).trans (hHT _)
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, Γ.arc r (mid t) = Γ'.arc (h.arc r) (mid (τ t)) := fun t ht => by
    rw [← hφ t ht]
    exact (hφB.self_of_nhdsSet _ (mem_image_of_mem mid ht) (layer_subset_within F ht)).2.symm
  set ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => χ.inv (H (Γ.arc r p)) with hψ
  have hψτ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (mid t) = mid (τ t) := fun t ht => by
    simp only [hψ]
    rw [hAB t ht, hfix _ (hτm ht), χ.inv_apply _ (hdom _ (hτm ht))]
  -- the map near the middle line
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto ψ (𝓝[layer] (mid t)) (𝓝 (mid (τ t))) ∧
      ∀ᶠ p in 𝓝[layer] (mid t), p ∈ box ∧ ψ p ∈ χ.dom ∩ within F ∧
        Γ'.arc (h.arc r) (ψ p) = H (Γ.arc r p) := by
    intro t ht
    have hb : ∀ᶠ p in 𝓝[layer] (mid t), p ∈ box :=
      eventually_nhdsWithin_iff.2 (eventually_mem_box t)
    have hc : ContinuousWithinAt (fun p => H (Γ.arc r p)) layer (mid t) :=
      (hHc.continuousAt.comp_continuousWithinAt
        (Γ.continuousOn_thick (.inl r) _ (mid_mem_box ht))).mono_of_mem_nhdsWithin hb
    have him : H (Γ.arc r (mid t)) ∈ Γ'.arc (h.arc r) '' (χ.dom ∩ within F) := by
      rw [hAB t ht, hfix _ (hτm ht)]
      exact mem_image_of_mem _ (hdom _ (hτm ht))
    constructor
    · rw [← hψτ t ht]
      exact (χ.continuousOn_inv.continuousAt (χ.isOpen_image.mem_nhds him)).tendsto.comp hc
    · filter_upwards [hb, hc.eventually_mem (χ.isOpen_image.mem_nhds him)] with p hp hp'
      obtain ⟨q, hq, hqp⟩ := hp'
      obtain rfl : ψ p = q := by
        simp only [hψ]
        rw [← hqp, χ.inv_apply q hq]
      exact ⟨hp, hq, hqp⟩
  have hlevel : ∀ e, ∀ᶠ p in 𝓝 (mid (level e)), (∀ e', p.2.1 = level e' → e' = e) ∧
      (e ∈ F → p ∈ within F → p ∈ layer) := by
    intro e
    have h₁ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (mid (level e)), |p.2.1 - level e| < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [mid])
    filter_upwards [h₁] with p hp
    rw [abs_lt] at hp
    refine ⟨fun e' he' => ?_, fun he hw => ?_⟩
    · rw [he'] at hp
      cases e <;> cases e' <;> simp [level] at hp ⊢
    · cases e
      · exact ⟨hw.1 he, by simpa [level] using hp.2.le⟩
      · exact ⟨by simpa [level] using hp.1.le, hw.2 he⟩
  have hle : ∀ e, level e ∈ Icc (0 : ℝ) 1 ∧ τ (level e) = level e := by
    intro e
    cases e <;> simp [level, hτ₀, hτ₁]
  -- attached ends
  have hatt : ∀ e ∉ F, ∀ᶠ p in 𝓝[layer] (mid (level e)),
      (p.2.1 = level e → ψ p = p) ∧ ψ p ∈ layer := by
    intro e he
    obtain ⟨c, w, hw⟩ := h.exists_attached r he hε
    obtain ⟨h₃, h₄⟩ := key _ (hle e).1
    rw [(hle e).2] at h₃
    filter_upwards [nhdsWithin_le_nhds hw, h₃.eventually hw, nhdsWithin_le_nhds (hlevel e), h₄,
      self_mem_nhdsWithin] with p ⟨hp, hp', hpb⟩ ⟨_, hq, hqb⟩ hpe hpψ hpl
    have hfixp : p.2.1 = level e → ψ p = p := fun hpe => by
      obtain ⟨h₅, h₆⟩ := hpb (by rw [hpe]; cases e <;> simp [level])
      simp only [hψ]
      rw [hp, ← hTc c _ h₅ h₆, ← hp', hHT,
        χ.inv_apply p ⟨χ.box_subset hpψ.1, layer_subset_within F hpl⟩]
    refine ⟨hfixp, ?_⟩
    by_contra hcon
    obtain ⟨h₅, h₆⟩ := hqb fun hI => hcon (Ioo_subset_Icc_self hI)
    have h₇ := hTc c _ h₅ h₆
    rw [← hq, hpψ.2.2, hTH] at h₇
    obtain ⟨e', -, -, he'⟩ := Γ.arc_coupon r c p hpψ.1 _ h₅ h₇
    obtain rfl := hpe.1 e' he'
    exact hcon (by rwa [hfixp he'])
  -- the layer is preserved
  have hlay : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝[layer] (mid t),
      ψ p ∈ layer ∧ ∀ e, p.2.1 = level e → (ψ p).2.1 = level e := by
    intro t ht
    obtain ⟨h₃, h₄⟩ := key t ht
    by_cases hte : ∃ e, t = level e
    · obtain ⟨e, rfl⟩ := hte
      by_cases he : e ∈ F
      · rw [(hle e).2] at h₃
        filter_upwards [nhdsWithin_le_nhds (hlevel e), h₃.eventually (hlevel e), h₄,
          self_mem_nhdsWithin] with p hpe hqe ⟨hpb, hqd, hqp⟩ hpl
        refine ⟨hqe.2 he hqd.2, fun e' he' => ?_⟩
        have hb := (χ'.mem_boundary p ⟨χ'.box_subset hpb, layer_subset_within F hpl⟩).2
          ⟨e', hpe.1 e' he' ▸ he, he'⟩
        have hHb : H (Γ.arc r p) = Γ.arc r p := (congrArg H (hTb _ hb)).symm.trans (hHT _)
        rw [← hHb, ← hqp] at hb
        obtain ⟨e'', -, hq⟩ := (χ.mem_boundary _ hqd).1 hb
        rw [hq, hpe.1 e' he', hqe.1 e'' hq]
      · filter_upwards [nhdsWithin_le_nhds (hlevel e), hatt e he] with p hpe hp
        refine ⟨hp.2, fun e' he' => ?_⟩
        rw [hp.1 (hpe.1 e' he' ▸ he'), he']
    · push Not at hte
      have hI : ∀ t ∈ Icc (0 : ℝ) 1, (∀ e, t ≠ level e) → t ∈ Ioo (0 : ℝ) 1 := fun t ht h =>
        ⟨lt_of_le_of_ne ht.1 (h false).symm, lt_of_le_of_ne ht.2 (h true)⟩
      have hIo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (mid t), p.2.1 ∈ Ioo (0 : ℝ) 1 := fun t ht =>
        (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds ht
      filter_upwards [nhdsWithin_le_nhds (hIo t (hI t ht hte)), h₃.eventually (hIo (τ t)
        (hI _ (hτm ht) fun e he => hte e (hτ.injOn ht (hle e).1 (he.trans (hle e).2.symm))))]
        with p hp hq
      refine ⟨Ioo_subset_Icc_self hq, fun e he => ?_⟩
      rw [he] at hp
      cases e <;> simp [level] at hp
  refine ⟨ψ, τ, ⟨hψτ, hτ, hτ₀, hτ₁, fun t ht => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨L, c, hc, l, hl, hL, h₁, h₂, h₃⟩ := hφL t ht
    obtain ⟨γ, hγ, -, b, hb, l', hl', hγd⟩ := hγ (τ t) (hτm ht)
    obtain ⟨h₄, h₅⟩ := key t ht
    have h₆ := h₄.eventually (hγ χ.dom (χ.isOpen_dom.mem_nhds (hdom _ (hτm ht)).1))
    have h₇ := eventually_nhdsSet_iff_forall.1 hφB _ (mem_image_of_mem mid ht)
    have h₈ := (hL.continuousWithinAt ht).eventually_mem
      (χ.isOpen_dom.mem_nhds (by rw [hφ t ht]; exact (hdom _ (hτm ht)).1))
    have hd : HasStrictDerivWithinAt ψ ((diag b⁻¹ 1 l'⁻¹).comp L) layer (mid t) := by
      refine HasStrictDerivWithinAt.of_comp (g := γ) (h := φ) (L' := diag b 1 l') (D' := layer)
        (by rwa [hψτ t ht]) (fun v => by simp [hb.ne', hl'.ne']) hL ?_ ?_ ?_
      · rw [ContinuousWithinAt, hψτ t ht]
        exact h₄
      · filter_upwards [hlay t ht] with p hp using hp.1
      · filter_upwards [h₅, h₆, nhdsWithin_le_nhds h₇, h₈, hlay t ht, self_mem_nhdsWithin]
          with p hp hpγ hpφ hpd hpl hpl'
        obtain ⟨h₉, h₁₀⟩ := hpγ hpl.1
        obtain ⟨h₁₁, h₁₂⟩ := hpφ (layer_subset_within F hpl')
        rw [← χ.inv_apply _ h₉, h₁₀, hp.2.2, hTH, ← h₁₂, χ.inv_apply _ ⟨hpd, h₁₁⟩]
    exact ⟨_, c, hc, l'⁻¹ * l, by positivity, hd, by simpa using mul_pos (inv_pos.2 hb) h₁,
      by simp [h₂], by simp [h₃]⟩
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact eventually_nhdsWithin_iff.1 (hlay t ht)
  · by_cases heF : e ∈ F
    · filter_upwards [he heF, eventually_mem_box (level e)] with p hp hpb hpe
      have hpl : p ∈ layer := show p.2.1 ∈ Icc (0 : ℝ) 1 from hpe ▸ (hle e).1
      have hpd : p ∈ χ.dom ∩ within F := ⟨χ.box_subset (hpb hpl), layer_subset_within F hpl⟩
      have hb := hTb _ ((χ.mem_boundary p hpd).2 ⟨e, heF, hpe⟩)
      simp only [hψ]
      rw [← hp hpe, (congrArg H hb).symm.trans (hHT _), χ.inv_apply p hpd]
    · filter_upwards [eventually_nhdsWithin_iff.1 (hatt e heF)] with p hp hpe
      exact (hp (show p.2.1 ∈ Icc (0 : ℝ) 1 from hpe ▸ (hle e).1)).1 hpe
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (key t ht).2] with p hp hpl
    rw [(hp hpl).2.2, hTH]

end FurtherTheorems.GraphHQFT.Thickening

end
