/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ImplantFamily
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Room

/-!
# Matching the thickenings of coupons

Two ribbon graphs with the same strata, ends, bases and framing differ only by their thickenings.
An isotopy of the manifold that keeps the graph matches them near the coupons.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.SameStrata`: ribbon graphs with the same strata.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_couponStep`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within joint)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2}

/-- The ribbon graphs `Γ` and `Γ'` have the **same strata**, with the same ends of arcs, bases of
coupons and directions of the framing. -/
structure SameStrata (Γ Γ' : RibbonGraph W) where
  /-- The arc of `Γ'` that is an arc of `Γ`. -/
  arc : Fin Γ.arcs ≃ Fin Γ'.arcs
  /-- The coupon of `Γ'` that is a coupon of `Γ`. -/
  coupon : Fin Γ.coupons ≃ Fin Γ'.coupons
  legs_eq : ∀ c top, Γ'.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id)
  image_coupon : ∀ c,
    Γ.coupon c '' (sheet '' unitSquare) = Γ'.coupon (coupon c) '' (sheet '' unitSquare)
  coupon_eq : ∀ c, ∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
    Γ.coupon c (sheet x) = Γ'.coupon (coupon c) (sheet y) → (∀ b, x.2 = level b ↔ y.2 = level b) ∧
      SameRay ℝ (speed fun z => Γ.coupon c (x.1, x.2, z))
        (speed fun z => Γ'.coupon (coupon c) (y.1, y.2, z))
  image_arc : ∀ r, Γ.arc r '' midline = Γ'.arc (arc r) '' midline
  arc_eq : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    Γ.arc r (mid t) = Γ'.arc (arc r) (mid t') → (∀ b, t = level b ↔ t' = level b) ∧
      SameRay ℝ (speed fun z => Γ.arc r (1 / 2, t, z))
        (speed fun z => Γ'.arc (arc r) (1 / 2, t', z))

variable {Γ Γ' : RibbonGraph W} (h : SameStrata Γ Γ')

include h in
/-- The ends of the arcs are at the same points. -/
theorem SameStrata.arc_level (r : Fin Γ.arcs) (e : Bool) :
    Γ.arc r (mid (level e)) = Γ'.arc (h.arc r) (mid (level e)) := by
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  obtain ⟨_, ⟨t, ht, rfl⟩, h₁⟩ :=
    (h.image_arc r).subset (mem_image_of_mem _ (mem_image_of_mem mid hl))
  rw [← h₁, ((h.arc_eq r _ hl t ht h₁.symm).1 e).1 rfl]

/-- The place of an arc on the base of a coupon. -/
theorem coupon_portPlace (Γ : RibbonGraph W) (c : Fin Γ.coupons) (top : Bool)
    (i : Fin (Γ.legs c top).length) :
    Γ.coupon c (sheet (portPlace (Γ.legs c top).length i (1 / 2), level top)) =
      Γ.arc ((Γ.legs c top).get i).1 (mid (level ((Γ.legs c top).get i).2)) := by
  have h := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  refine Eq.trans (congrArg (Γ.coupon c) ?_) h.symm
  unfold joint
  split_ifs <;> norm_num

include h in
/-- The places of the arcs on the bases of the coupons are the same. -/
theorem SameStrata.coupon_portPlace (c : Fin Γ.coupons) (top : Bool)
    (i : Fin (Γ'.legs (h.coupon c) top).length) :
    Γ.coupon c (sheet (portPlace (Γ'.legs (h.coupon c) top).length i (1 / 2), level top)) =
      Γ'.coupon (h.coupon c)
        (sheet (portPlace (Γ'.legs (h.coupon c) top).length i (1 / 2), level top)) := by
  have hl : (Γ'.legs (h.coupon c) top).length = (Γ.legs c top).length := by
    rw [h.legs_eq, List.length_map]
  have hi : (Γ'.legs (h.coupon c) top).get i =
      Prod.map h.arc id ((Γ.legs c top).get (i.cast hl)) := by
    simp [h.legs_eq]
  have h₁ := Thickening.coupon_portPlace Γ c top (i.cast hl)
  rw [Thickening.coupon_portPlace Γ', hi, Prod.map_fst, Prod.map_snd, id, ← h.arc_level, ← h₁]
  simp [hl]

theorem portPlace_mem_Ioo {n : ℕ} (i : Fin n) : portPlace n i (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
  have h₁ : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Points of the layer near the middle line are in the box. -/
theorem eventually_mem_box (t : ℝ) : ∀ᶠ p in 𝓝 (mid t), p ∈ layer → p ∈ box := by
  have h : Ioo (0 : ℝ) 1 ×ˢ univ ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 (mid t) :=
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨by norm_num [mid], mem_univ _,
      by norm_num [mid]⟩
  filter_upwards [h] with p hp hpl
  exact ⟨Ioo_subset_Icc_self hp.1, hpl, Ioo_subset_Icc_self hp.2.2⟩

theorem mem_slab_of_mem_box {p : ℝ × ℝ × ℝ} (hp : p ∈ box) {δ : ℝ} (hδ : |p.2.2| ≤ δ) :
    p ∈ slab δ :=
  ⟨by rw [rim_of_mem (show shadow p ∈ unitSquare from ⟨hp.1, hp.2.1⟩)]
      exact (abs_nonneg _).trans hδ, hδ⟩

/-- **Matching the thickenings of coupons.** -/
theorem exists_couponStep (h : SameStrata Γ Γ') {B : Set W.W} (hB : IsClosed B)
    (hBΓ : Disjoint B Γ'.support) : ∃ G : I → W.W → W.W, Continuous (fun p : I × W.W => G p.1 p.2) ∧
      (∀ u, Injective (G u)) ∧ (∀ w, G 0 w = w) ∧
      (∀ u, ∀ w ∈ B ∪ (𝓡∂ (2 + 1)).boundary W.W, G u w = w) ∧
      (∃ ε > 0, ∀ c, ∀ p ∈ box, |p.2.2| ≤ ε → G 1 (Γ'.coupon (h.coupon c) p) = Γ.coupon c p) ∧
      (∀ u c, G u '' (Γ'.coupon c '' (sheet '' unitSquare)) =
        Γ'.coupon c '' (sheet '' unitSquare)) ∧
      (∀ c, ∀ x ∈ openSquare, ∀ d > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        G u (Γ'.coupon c (x.1, x.2, z)) ∈ Γ'.coupon c '' {p ∈ box | p.2.2 ∈ Ioo 0 d}) ∧
      ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ γ : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
        (∀ N ∈ 𝓝 (mid t), ∀ᶠ p in 𝓝 (mid t), p ∈ layer → ∀ u, γ u p ∈ N ∩ within (freeEnds Γ' r) ∧
          Γ'.arc r (γ u p) = G u (Γ'.arc r p) ∧ (0 < p.2.2 → 0 < (γ u p).2.2)) ∧
        (∀ u, γ u (mid t) = mid t) ∧ ∃ b > 0, ∃ l > 0,
          HasStrictDerivWithinAt (γ 1) (diag b 1 l) layer (mid t) := by
  -- the germs
  choose φ α hb hh hv hφ hL hφB using fun c => exists_couponGerm (Γ.isThick_coupon c)
    (Γ'.isThick_coupon (h.coupon c)) (h.image_coupon c) (h.coupon_eq c)
  have hport : ∀ c top (i : Fin (Γ'.legs (h.coupon c) top).length),
      α c (portPlace (Γ'.legs (h.coupon c) top).length i (1 / 2), level top) =
        (portPlace (Γ'.legs (h.coupon c) top).length i (1 / 2), level top) := by
    intro c top i
    have hx : (portPlace (Γ'.legs (h.coupon c) top).length i (1 / 2), level top) ∈ unitSquare :=
      ⟨portPlace_mem i (by norm_num), by cases top <;> simp [level]⟩
    have h₁ := (hφB c).self_of_nhdsSet _ (mem_image_of_mem sheet hx)
    rw [hφ c _ hx, h.coupon_portPlace] at h₁
    exact congrArg shadow ((Γ'.isThick_coupon _).injOn_box (sheet_mem_box ((hb c).mapsTo hx))
      (sheet_mem_box hx) h₁)
  -- the room
  obtain ⟨δ₁, hroom, hδ₁ : 0 < δ₁⟩ := ((eventually_couponRoom Γ').and self_mem_nhdsWithin).exists
  obtain ⟨δ, ⟨hδ, hδB, harc⟩, hδ₀ : 0 < δ⟩ :=
    ((eventually_couponRoom_arc Γ' hδ₁ hroom hB hBΓ).and self_mem_nhdsWithin).exists
  choose g hgc hgi hg₀ hgδ hg₁ hgK hgO hgz hgw using fun c =>
    exists_couponIsotopy (hb c) (hh c) (hv c) (hφ c) (hL c) hδ₀
  have hgout : ∀ c u, ∀ p ∉ slab δ, g c u p = p := fun c u p hp => hgδ c u p <| by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hp ⟨hcon.1.le, hcon.2.le⟩
  have hgm : ∀ c u, MapsTo (g c u) (slab δ) (slab δ) := fun c u p hp => by
    by_contra hcon
    have h₁ := hgi c u (hgout c u _ hcon)
    rw [h₁] at hcon
    exact hcon hp
  set O : Set (ℝ × ℝ × ℝ) := {p | rim (shadow p) < δ ∧ |p.2.2| < δ} with hO
  have hOo : IsOpen O := (isOpen_lt (continuous_rim.comp shadow.continuous) continuous_const).inter
    (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.2|) (by fun_prop) continuous_const)
  have hOs : O ⊆ slab δ := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hss : slab δ ⊆ slab δ₁ := slab_mono hδ
  obtain ⟨G, hGc, hGi, hG, hGout⟩ := exists_implant (ι := Fin Γ.coupons) (K := I)
    (f := fun c => Γ'.coupon (h.coupon c)) (R := fun _ => slab δ) (O := fun _ => O) (g := g)
    (fun _ => isCompact_slab δ) (fun c => (hroom.continuousOn _).mono hss)
    (fun c => (hroom.injOn _).mono hss) (fun c c' hcc =>
      (hroom.disjoint _ _ (h.coupon.injective.ne hcc)).mono (image_mono hss) (image_mono hss))
    (fun _ => hOs) (fun c => hroom.isOpen_image _ O hOo (hOs.trans hss))
    (fun c => (hgc c).continuousOn) (fun c u => (hgi c u).injOn) hgm fun c u p _ hp' =>
    hgδ c u p <| by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact hp' hcon
  -- the map in the coordinates of a coupon
  have hG' : ∀ c u, ∀ p ∈ slab δ₁,
      G u (Γ'.coupon (h.coupon c) p) = Γ'.coupon (h.coupon c) (g c u p) := by
    intro c u p hp
    by_cases hp' : p ∈ slab δ
    · exact hG c u p hp'
    · rw [hgout c u p hp']
      refine hGout u _ fun c' => ?_
      rintro ⟨q, hq, hqp⟩
      obtain rfl : c' = c := by
        by_contra hcc
        exact (hroom.disjoint _ _ (h.coupon.injective.ne hcc)).ne_of_mem
          (mem_image_of_mem _ (hss hq)) (mem_image_of_mem _ hp) hqp
      rw [hroom.injOn _ (hss hq) hp hqp] at hq
      exact hp' hq
  have hsq : ∀ p ∈ sheet '' unitSquare, p ∈ slab δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_slab_of_mem_box (sheet_mem_box hx) (by simpa using hδ₀.le)
  refine ⟨G, hGc, hGi, fun w => ?_, fun u w hw => hGout u w fun c => ?_, ?_, fun u c => ?_,
    fun c x hx d hd => ?_, fun r t ht => ?_⟩
  · by_cases hw : ∃ c, w ∈ Γ'.coupon (h.coupon c) '' slab δ
    · obtain ⟨c, p, hp, rfl⟩ := hw
      rw [hG c 0 p hp, hg₀]
    · exact hGout 0 w (not_exists.1 hw)
  · rintro ⟨p, hp, rfl⟩
    exact hw.elim (hδB _ p hp) (hroom.notMem_boundary _ p (hss hp))
  · choose ε' hε' hgφ using hg₁
    have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ε ≤ ε' c ∧
        ∀ p ∈ slab ε, Γ'.coupon (h.coupon c) (φ c p) = Γ.coupon c p := eventually_all.2 fun c => by
      obtain ⟨N, hN, hKN, hNP⟩ := mem_nhdsSet_iff_exists.1 (hφB c)
      filter_upwards [eventually_slab_subset hN hKN, Ioo_mem_nhdsGT (hε' c)] with ε h₁ h₂
      exact ⟨h₂.2.le, fun p hp => hNP (h₁ hp)⟩
    obtain ⟨ε, h₁, h₂⟩ := (h₁.and (Ioo_mem_nhdsGT hδ₀)).exists
    refine ⟨ε, h₂.1, fun c p hp hz => ?_⟩
    rw [hG c 1 p (mem_slab_of_mem_box hp (hz.trans h₂.2.le)), hgφ c p ⟨hp.1, hp.2.1⟩
      (hz.trans (h₁ c).1), (h₁ c).2 p (mem_slab_of_mem_box hp hz)]
  · obtain ⟨c, rfl⟩ := h.coupon.surjective c
    conv_rhs => rw [← hgK c u, image_image (Γ'.coupon (h.coupon c)) (g c u)]
    rw [image_image (G u) (Γ'.coupon (h.coupon c))]
    exact image_congr fun p hp => hG c u p (hsq p hp)
  · obtain ⟨c, rfl⟩ := h.coupon.surjective c
    have h₁ : ∀ᶠ p in 𝓝 (sheet x), ∀ u ∈ (univ : Set I), shadow (g c u p) ∈ openSquare ∧
        |(g c u p).2.2| < min 1 d := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
      have hc : Continuous fun p : (ℝ × ℝ × ℝ) × I => g c p.2 p.1 :=
        (hgc c).comp (f := fun p : (ℝ × ℝ × ℝ) × I => (p.2, p.1)) (by fun_prop)
      obtain ⟨y, hy, hyx⟩ := hgO c u (mem_image_of_mem sheet hx)
      refine hc.continuousAt.eventually_mem
        (s := {p | shadow p ∈ openSquare ∧ |p.2.2| < min 1 d}) ?_
      refine IsOpen.mem_nhds (((isOpen_Ioo.prod isOpen_Ioo).preimage shadow.continuous).inter
        (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.2|) (by fun_prop) continuous_const)) ?_
      simp only [← hyx]
      exact ⟨hy, by simpa using hd⟩
    have h₂ : Tendsto (fun z : ℝ => (x.1, x.2, z)) (𝓝[>] 0) (𝓝 (sheet x)) := by
      have : Continuous fun z : ℝ => (x.1, x.2, z) := by fun_prop
      exact (this.tendsto' 0 (sheet x) rfl).mono_left nhdsWithin_le_nhds
    have hxO : sheet x ∈ O := by
      refine ⟨?_, by simpa using hδ₀⟩
      change rim x < δ
      rw [rim_of_mem ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩]
      exact hδ₀
    filter_upwards [h₂.eventually (h₁.and (hOo.mem_nhds hxO)), self_mem_nhdsWithin]
      with z ⟨hz, hzO⟩ (hz₀ : 0 < z) u
    rw [hG c u _ (hOs hzO)]
    obtain ⟨h₃, h₄⟩ := hz u (mem_univ u)
    have h₅ := lt_min_iff.1 h₄
    exact mem_image_of_mem _ ⟨⟨Ioo_subset_Icc_self h₃.1, Ioo_subset_Icc_self h₃.2,
      abs_le.1 h₅.1.le⟩, hgz c u _ hz₀, (abs_lt.1 h₅.2).2⟩
  · by_cases hw : ∃ c, Γ'.arc r (mid t) ∈ Γ'.coupon c '' slab δ
    · obtain ⟨c, p₀, hp₀, hp₀t⟩ := hw
      obtain ⟨top, i, e, hi, hpw, hnear⟩ := harc r t ht c p₀ hp₀ hp₀t
      obtain ⟨c, rfl⟩ := h.coupon.surjective c
      obtain ⟨V, hVc, hwc, hwV, hVw, hVz, hVd⟩ := exists_unweld i e top
      have hwall := weld_mem_wall i e top (p := mid t) ht
      have hwt := weld_mid i e top t
      rw [hwt] at hwall
      obtain ⟨hfix, b, hb, l, hl, hbl⟩ := hgw c top _ (portPlace_mem_Ioo i) (hport c top i) _ hwall
      rw [← hwt] at hfix hbl
      have hγ : ∀ u, V (g c u (weld (Γ'.legs (h.coupon c) top).length i e top (mid t))) = mid t :=
        fun u => by rw [hfix, hVw]
      refine ⟨fun u p => V (g c u (weld (Γ'.legs (h.coupon c) top).length i e top p)),
        fun N hN => ?_, hγ, b, hb, l, hl, hVd hbl (fun q hq => weld_mem_wall i e top hq) ht⟩
      have h₁ : ∀ᶠ p in 𝓝 (mid t), ∀ u ∈ (univ : Set I),
          V (g c u (weld (Γ'.legs (h.coupon c) top).length i e top p)) ∈ N ∩ {q |
            q ∈ within (freeEnds Γ' r) ∧
              weld (Γ'.legs (h.coupon c) top).length i e top q ∈ slab δ₁ ∧
                Γ'.arc r q = Γ'.coupon (h.coupon c)
                (weld (Γ'.legs (h.coupon c) top).length i e top q)} := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
        have hc : Continuous fun p : (ℝ × ℝ × ℝ) × I =>
            V (g c p.2 (weld (Γ'.legs (h.coupon c) top).length i e top p.1)) :=
          hVc.comp ((hgc c).comp (f := fun p : (ℝ × ℝ × ℝ) × I =>
            (p.2, weld (Γ'.legs (h.coupon c) top).length i e top p.1)) (by fun_prop))
        refine hc.continuousAt.eventually_mem ?_
        simp only [hγ]
        exact inter_mem hN hnear
      filter_upwards [h₁, hnear] with p hp hpn hpl u
      obtain ⟨h₂, h₃, -, h₄⟩ := hp u (mem_univ u)
      refine ⟨⟨h₂, h₃⟩, ?_, fun hz => ?_⟩
      · rw [h₄, hwV, hpn.2.2, hG' c u _ hpn.2.1]
      · rw [hVz]
        exact hgz c u _ (by rwa [weld_height])
    · refine ⟨fun _ p => p, fun N hN => ?_, fun _ => rfl, 1, one_pos, 1, one_pos, ?_⟩
      · have hZ : IsClosed (⋃ c, Γ'.coupon c '' slab δ) := (isCompact_iUnion fun c =>
          (isCompact_slab δ).image_of_continuousOn ((hroom.continuousOn c).mono hss)).isClosed
        have h₁ := ((Γ'.continuousOn_thick (.inl r)) _ (mid_mem_box ht)).eventually_mem
          (hZ.isOpen_compl.mem_nhds fun hm => hw (mem_iUnion.1 hm))
        filter_upwards [hN, eventually_nhdsWithin_iff.1 h₁, eventually_mem_box t]
          with p hp hpZ hpb hpl u
        refine ⟨⟨hp, layer_subset_within _ hpl⟩, (hGout u _ fun c hc => ?_).symm, id⟩
        exact hpZ (hpb hpl) (mem_iUnion.2 ⟨_, hc⟩)
      · exact (congrArg (HasStrictDerivWithinAt _ · layer (mid t))
          (ContinuousLinearMap.ext fun v => by simp)).mpr
            ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0).congr
              (Eventually.of_forall fun q => by simp))

end FurtherTheorems.GraphHQFT.Thickening

end
