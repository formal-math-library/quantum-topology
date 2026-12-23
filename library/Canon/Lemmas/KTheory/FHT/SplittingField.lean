/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Boxes
import Canon.Lemmas.KTheory.FHT.FixedSplitting
import Canon.Lemmas.KTheory.FHT.SplittingFamily
import Mathlib.Analysis.Convex.Topology

/-!
# Fields of splitting classes

A field of splitting classes along a map into the points fixed by a torus gives a class over each
image point, locally that of a continuous family of splittings.  On a preconnected set two
fields differ by one weight, and over a finite dimensional real space there is a field through
every class.

## Main results

* `KTheory.CompactOperatorBundle.IsSplittingField.exists_shift_eq`: fields differ by one weight.
* `KTheory.CompactOperatorBundle.exists_isSplittingField_Icc`: fields on boxes.
* `KTheory.CompactOperatorBundle.exists_isSplittingField`: fields on real spaces.
-/

open Filter Function LieStrata Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  {Z : Type*} [TopologicalSpace Z] {c : Z → X} {s t : Set Z} {Λ Λ' : Z → τ.SplittingClass a}

/-- A field of splitting classes along `c` on the set `s`: the classes lie over the images, and
near each point of `s` they are those of a continuous family of splittings. -/
structure IsSplittingField (c : Z → X) (s : Set Z) (Λ : Z → τ.SplittingClass a) : Prop where
  point_eq : ∀ z ∈ s, (Λ z).point = c z
  exists_family : ∀ z ∈ s, ∃ (N : Set Z) (S : N → τ.TorusSplitting a),
    N ∈ 𝓝[s] z ∧ IsContinuousFamily S ∧ ∀ x : N, (S x).toClass = Λ x

omit [Fintype ι] in
/-- A field restricts to smaller sets. -/
theorem IsSplittingField.mono (h : IsSplittingField c s Λ) (hts : t ⊆ s) :
    IsSplittingField c t Λ :=
  ⟨fun z hz => h.point_eq z (hts hz), fun z hz =>
    let ⟨N, S, hN, hS, hSe⟩ := h.exists_family z (hts hz)
    ⟨N, S, nhdsWithin_mono z hts hN, hS, hSe⟩⟩

omit [Fintype ι] in
/-- A field pulls back along a continuous map. -/
theorem IsSplittingField.comp (h : IsSplittingField c s Λ) {Z' : Type*} [TopologicalSpace Z']
    {f : Z' → Z} {s' : Set Z'} (hf : ContinuousOn f s') (hmaps : MapsTo f s' s) :
    IsSplittingField (fun z => c (f z)) s' fun z => Λ (f z) := by
  refine ⟨fun z hz => h.point_eq _ (hmaps hz), fun z hz => ?_⟩
  obtain ⟨N, S, hN, hS, hSe⟩ := h.exists_family _ (hmaps hz)
  refine ⟨s' ∩ f ⁻¹' N, fun x => S ⟨f x.1, x.2.2⟩,
    inter_mem self_mem_nhdsWithin ((hf.continuousWithinAt hz).tendsto_nhdsWithin hmaps hN),
    hS.comp ?_, fun x => hSe _⟩
  exact (hf.comp_continuous continuous_subtype_val fun x => x.2.1).subtype_mk _

/-- A shifted field is a field. -/
theorem IsSplittingField.shift (h : IsSplittingField c s Λ) (μ : ι → ℤ) :
    IsSplittingField c s fun z => (Λ z).shift μ :=
  ⟨fun z hz => (SplittingClass.point_shift _ _).trans (h.point_eq z hz), fun z hz =>
    let ⟨N, S, hN, hS, hSe⟩ := h.exists_family z hz
    ⟨N, fun x => (S x).shift μ, hN, hS.shift μ, fun x => by
      rw [← SplittingClass.shift_toClass, hSe]⟩⟩

/-- **Two fields on a preconnected set differ by one weight.** -/
theorem IsSplittingField.exists_shift_eq (hs : IsPreconnected s) (h : IsSplittingField c s Λ)
    (h' : IsSplittingField c s Λ') : ∃ μ, ∀ z ∈ s, (Λ z).shift μ = Λ' z := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, by simp⟩
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have hex : ∀ z : s, ∃ μ, (Λ z).shift μ = Λ' z := fun z =>
    (existsUnique_shift_eq ((h'.point_eq z z.2).trans (h.point_eq z z.2).symm)).exists
  choose μ hμ using hex
  suffices hlc : IsLocallyConstant μ from ⟨μ ⟨z₀, hz₀⟩, fun z hz => by
    rw [hlc.apply_eq_of_preconnectedSpace ⟨z₀, hz₀⟩ ⟨z, hz⟩, hμ ⟨z, hz⟩]⟩
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
  obtain ⟨N, S, hN, hS, hSe⟩ := h.exists_family z z.2
  obtain ⟨N', S', hN', hS', hSe'⟩ := h'.exists_family z z.2
  set M : Set s := {x | x.1 ∈ N ∧ x.1 ∈ N'} with hMdef
  have hM : M ∈ 𝓝 z := preimage_coe_mem_nhds_subtype.2 (inter_mem hN hN')
  have hev := eventually_shift_eq
    (hS.comp (f := fun x : M => (⟨x.1.1, x.2.1⟩ : N))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    (hS'.comp (f := fun x : M => (⟨x.1.1, x.2.2⟩ : N'))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    (μ := fun x : M => μ x.1) (fun x => by simp only [hSe, hSe', hμ]) ⟨z, mem_of_mem_nhds hM⟩
  rw [← nhdsWithin_eq_nhds.2 hM, ← map_nhds_subtype_val (⟨z, mem_of_mem_nhds hM⟩ : M)]
  exact hev

/-- Two fields on a preconnected set that agree at a point agree. -/
theorem IsSplittingField.eqOn (hs : IsPreconnected s) (h : IsSplittingField c s Λ)
    (h' : IsSplittingField c s Λ') {z₀ : Z} (hz₀ : z₀ ∈ s) (he : Λ z₀ = Λ' z₀) :
    EqOn Λ Λ' s := by
  obtain ⟨μ, hμ⟩ := h.exists_shift_eq hs h'
  have h0 : μ = 0 := (Λ z₀).shift_injective <| by
    simpa only [SplittingClass.shift_zero, ← he] using hμ z₀ hz₀
  intro z hz
  simpa [h0] using hμ z hz

variable [IsTopologicalGroup G]

/-- **Near a point fixed by the torus there is a field through every class.** -/
theorem exists_isSplittingField_nhds (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hc : ContinuousOn c s) (hfix : ∀ z ∈ s, ∀ y, a y • c z = c z) {z₀ : Z} (hz₀ : z₀ ∈ s)
    {C : τ.SplittingClass a} (hC : C.point = c z₀) :
    ∃ N ∈ 𝓝[s] z₀, ∃ Λ : Z → τ.SplittingClass a,
      IsSplittingField c (N ∩ s) Λ ∧ Λ z₀ = C := by
  classical
  obtain ⟨S₀, rfl⟩ := C.exists_toClass_eq
  obtain ⟨M, hM, S, hS, hSp, hS₀⟩ := exists_family_of_splitting ha ha_add ha_int
    (continuousOn_iff_continuous_domRestrict.1 hc) (fun w => hfix w w.2) (w₀ := ⟨z₀, hz₀⟩) S₀ hC
  refine ⟨Subtype.val '' M, by rw [← map_nhds_subtype_val ⟨z₀, hz₀⟩]; exact image_mem_map hM,
    fun z => if h : ∃ hz : z ∈ s, (⟨z, hz⟩ : s) ∈ M then (S ⟨_, h.2⟩).toClass else S₀.toClass,
    ⟨fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · have hex : ∃ hz : z ∈ s, (⟨z, hz⟩ : s) ∈ M := by
      obtain ⟨⟨x, hxM, rfl⟩, -⟩ := hz
      exact ⟨x.2, hxM⟩
    rw [dif_pos hex]
    exact hSp _
  · have hmem : ∀ x : (Subtype.val '' M ∩ s : Set Z), (⟨x.1, x.2.2⟩ : s) ∈ M := fun x => by
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := x.2
      rwa [show (⟨x.1, x.2.2⟩ : s) = y from Subtype.ext hyx.symm]
    refine ⟨Subtype.val '' M ∩ s, fun x => S ⟨⟨x.1, x.2.2⟩, hmem x⟩, self_mem_nhdsWithin,
      hS.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun x => ?_⟩
    rw [dif_pos (⟨x.2.2, hmem x⟩ : ∃ hz : x.1 ∈ s, (⟨x.1, hz⟩ : s) ∈ M)]
  · have hex : ∃ hz : z₀ ∈ s, (⟨z₀, hz⟩ : s) ∈ M := ⟨hz₀, mem_of_mem_nhds hM⟩
    simp only [dif_pos hex]
    exact hS₀ _

section Boxes

variable {κ : Type*} [Fintype κ] {c : (κ → ℝ) → X}

/-- **On a box there is a field through every class.** -/
theorem exists_isSplittingField_Icc (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    {p q : κ → ℝ} (hc : ContinuousOn c (Icc p q)) (hfix : ∀ z ∈ Icc p q, ∀ y, a y • c z = c z)
    {z₀ : κ → ℝ} (hz₀ : z₀ ∈ Icc p q) {C : τ.SplittingClass a} (hC : C.point = c z₀) :
    ∃ Λ, IsSplittingField c (Icc p q) Λ ∧ Λ z₀ = C := by
  classical
  suffices H : ∀ l r, p ≤ l → l ≤ r → r ≤ q →
      ∃ Λ : (κ → ℝ) → τ.SplittingClass a, IsSplittingField c (Icc l r) Λ by
    obtain ⟨Λ, hΛ⟩ := H p q le_rfl (hz₀.1.trans hz₀.2) le_rfl
    obtain ⟨μ, hμ, -⟩ := existsUnique_shift_eq (hC.trans (hΛ.point_eq z₀ hz₀).symm)
    exact ⟨fun z => (Λ z).shift μ, hΛ.shift μ, hμ⟩
  intro l r
  refine box_induction (a₀ := p) (b₀ := q)
    (P := fun l r => ∃ Λ : (κ → ℝ) → τ.SplittingClass a, IsSplittingField c (Icc l r) Λ)
    (fun x hx => ?_) ?_
  · obtain ⟨E, hE⟩ := τ.exists_splittingClass ha ha_add ha_int (hfix x hx)
    obtain ⟨N, hN, Λ, hΛ, -⟩ := exists_isSplittingField_nhds ha ha_add ha_int hc hfix hx hE
    obtain ⟨O, hO, hOx, hON⟩ := mem_nhdsWithin.1 hN
    refine ⟨O, hO.mem_nhds hOx, fun l r hl _ hr hsub => ⟨Λ, hΛ.mono fun z hz => ?_⟩⟩
    exact ⟨hON ⟨hsub hz, Icc_subset_Icc hl hr hz⟩, Icc_subset_Icc hl hr hz⟩
  rintro l r i t h₁ h₂ h₃ hlt htr ⟨Λ₁, hΛ₁⟩ ⟨Λ₂', hΛ₂'⟩
  have g₁ : l ≤ update l i t := le_update_self_iff.2 hlt.le
  have g₃ : update r i t ≤ r := update_le_self_iff.2 htr.le
  have hface : update l i t ≤ update r i t := update_le_update_iff.2 ⟨le_rfl, fun k _ => h₂ k⟩
  have hL : ∀ z, z ∈ Icc l r → z i ≤ t → z ∈ Icc l (update r i t) := fun z hz hzt =>
    ⟨hz.1, le_update_iff.2 ⟨hzt, fun k _ => hz.2 k⟩⟩
  have hR : ∀ z, z ∈ Icc l r → t ≤ z i → z ∈ Icc (update l i t) r := fun z hz hzt =>
    ⟨update_le_iff.2 ⟨hzt, fun k _ => hz.1 k⟩, hz.2⟩
  -- make the two agree on the face
  obtain ⟨μ, hμ, -⟩ := existsUnique_shift_eq ((hΛ₁.point_eq _ ⟨g₁, hface⟩).trans
    (hΛ₂'.point_eq _ ⟨le_rfl, hface.trans g₃⟩).symm)
  let Λ₂ : (κ → ℝ) → τ.SplittingClass a := fun z => (Λ₂' z).shift μ
  have hΛ₂ : IsSplittingField c (Icc (update l i t) r) Λ₂ := hΛ₂'.shift μ
  have hfaceEq := (hΛ₁.mono (Icc_subset_Icc g₁ le_rfl)).eqOn
    (convex_Icc (update l i t) (update r i t)).isPreconnected
    (hΛ₂.mono (Icc_subset_Icc le_rfl g₃)) ⟨le_rfl, hface⟩ hμ.symm
  let Λ : (κ → ℝ) → τ.SplittingClass a := fun z => if z i ≤ t then Λ₁ z else Λ₂ z
  have e₁ : ∀ z, z i ≤ t → Λ z = Λ₁ z := fun z hz => if_pos hz
  have e₂ : ∀ z ∈ Icc l r, t ≤ z i → Λ z = Λ₂ z := fun z hzb hz => by
    rcases hz.lt_or_eq with hz' | hz'
    · exact if_neg (not_le.2 hz')
    · rw [e₁ z hz'.ge]
      exact hfaceEq ⟨(hR z hzb hz).1, (hL z hzb hz'.ge).2⟩
  have hpoint : ∀ z ∈ Icc l r, (Λ z).point = c z := fun z hz => by
    rcases le_total (z i) t with hzt | hzt
    · rw [e₁ z hzt]; exact hΛ₁.point_eq z (hL z hz hzt)
    · rw [e₂ z hz hzt]; exact hΛ₂.point_eq z (hR z hz hzt)
  refine ⟨Λ, hpoint, fun z hz => ?_⟩
  obtain ⟨N, hN, Λz, hΛz, hΛzz⟩ := exists_isSplittingField_nhds ha ha_add ha_int
    (hc.mono (Icc_subset_Icc h₁ h₃)) (fun x hx => hfix x (Icc_subset_Icc h₁ h₃ hx)) hz (hpoint z hz)
  obtain ⟨O, hO, hOz, hON⟩ := mem_nhdsWithin.1 hN
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hOz)
  let δ : ℝ := if z i = t then δ₀ else min δ₀ |z i - t|
  have hδ : 0 < δ := by
    simp only [δ]
    split_ifs with h
    · exact hδ₀
    · exact lt_min hδ₀ (abs_pos.2 (sub_ne_zero.2 h))
  have hδle : δ ≤ δ₀ := by
    simp only [δ]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  -- near `z` a point is on the side of `z`
  have hside : ∀ x ∈ Metric.ball z δ, z i ≠ t → |x i - z i| < |z i - t| := fun x hx h => by
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist x z i).trans_lt (lt_of_lt_of_le hx ?_)
    simp only [δ, if_neg h]
    exact min_le_right _ _
  let B : Set (κ → ℝ) := Metric.ball z δ ∩ Icc l r
  have hBsub : B ⊆ N ∩ Icc l r :=
    fun x hx => ⟨hON ⟨hball (Metric.ball_subset_ball hδle hx.1), hx.2⟩, hx.2⟩
  have hBc : Convex ℝ B := (convex_ball z δ).inter (convex_Icc l r)
  have hzB : z ∈ B := ⟨Metric.mem_ball_self hδ, hz⟩
  have hB : B ∈ 𝓝[Icc l r] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)) self_mem_nhdsWithin
  have hEq : EqOn Λz Λ B := fun x hx => by
    rcases le_total (x i) t with hxt | hxt
    · have hzt : z i ≤ t := by
        by_contra h
        have := hside x hx.1 (fun e => h e.le)
        rw [abs_of_pos (sub_pos.2 (not_le.1 h))] at this
        linarith [neg_le_abs (x i - z i)]
      rw [e₁ x hxt]
      exact (hΛz.mono fun y hy => hBsub hy.1).eqOn
        (hBc.inter (convex_Icc l (update r i t))).isPreconnected
        (hΛ₁.mono inter_subset_right) ⟨hzB, hL z hz hzt⟩ (by rw [hΛzz, e₁ z hzt])
        ⟨hx, hL x hx.2 hxt⟩
    · have hzt : t ≤ z i := by
        by_contra h
        have := hside x hx.1 (fun e => h e.ge)
        rw [abs_of_neg (sub_neg.2 (not_le.1 h))] at this
        linarith [le_abs_self (x i - z i)]
      rw [e₂ x hx.2 hxt]
      exact (hΛz.mono fun y hy => hBsub hy.1).eqOn
        (hBc.inter (convex_Icc (update l i t) r)).isPreconnected
        (hΛ₂.mono inter_subset_right) ⟨hzB, hR z hz hzt⟩ (by rw [hΛzz, e₂ z hz hzt])
        ⟨hx, hR x hx.2 hxt⟩
  obtain ⟨M, S, hM, hS, hSe⟩ := (hΛz.mono hBsub).exists_family z hzB
  refine ⟨M ∩ B, fun x => S ⟨x.1, x.2.1⟩, ?_, hS.comp (continuous_subtype_val.subtype_mk _),
    fun x => (hSe _).trans (hEq x.2.2)⟩
  rw [← nhdsWithin_inter_of_mem hB]
  exact inter_mem (nhdsWithin_mono z inter_subset_left hM)
    (nhdsWithin_mono z inter_subset_left self_mem_nhdsWithin)

/-- **On a real space there is a field through every class.** -/
theorem exists_isSplittingField (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hc : Continuous c) (hfix : ∀ z y, a y • c z = c z) {z₀ : κ → ℝ} {C : τ.SplittingClass a}
    (hC : C.point = c z₀) : ∃ Λ, IsSplittingField c univ Λ ∧ Λ z₀ = C := by
  let b : ℕ → Set (κ → ℝ) := fun n => Icc (z₀ - fun _ => (n : ℝ)) (z₀ + fun _ => (n : ℝ))
  have hmono : ∀ m n, m ≤ n → b m ⊆ b n := fun m n h =>
    Icc_subset_Icc (fun i => sub_le_sub_left (Nat.cast_le.2 h) _)
      fun i => add_le_add le_rfl (Nat.cast_le.2 h)
  have hz₀ : ∀ n, z₀ ∈ b n := fun n =>
    ⟨fun i => sub_le_self _ n.cast_nonneg, fun i => le_add_of_nonneg_right n.cast_nonneg⟩
  have hF : ∀ n, ∃ Λ, IsSplittingField c (b n) Λ ∧ Λ z₀ = C := fun n =>
    exists_isSplittingField_Icc ha ha_add ha_int hc.continuousOn (fun z _ => hfix z) (hz₀ n) hC
  choose F hF hF₀ using hF
  have hball : ∀ z : κ → ℝ, ∀ n : ℕ, dist z z₀ + 1 ≤ n → b n ∈ 𝓝 z := fun z n hn => by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun x hx => ?_
    have hd : ∀ i, |x i - z₀ i| ≤ n := fun i => by
      rw [← Real.dist_eq]
      have := (dist_le_pi_dist x z₀ i).trans (dist_triangle x z z₀)
      linarith [Metric.mem_ball.1 hx]
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      [show z₀ i - n ≤ x i; show x i ≤ z₀ i + n] <;> linarith [abs_le.1 (hd i)]
  let Λ : (κ → ℝ) → τ.SplittingClass a := fun z => F ⌈dist z z₀ + 1⌉₊ z
  have hΛ : ∀ n, EqOn Λ (F n) (b n) := fun n z hz => by
    have hzm : z ∈ b ⌈dist z z₀ + 1⌉₊ := mem_of_mem_nhds (hball z _ (Nat.le_ceil _))
    rcases le_total ⌈dist z z₀ + 1⌉₊ n with h | h
    · exact (hF _).eqOn (convex_Icc _ _).isPreconnected ((hF n).mono (hmono _ _ h)) (hz₀ _)
        (by rw [hF₀, hF₀]) hzm
    · exact ((hF _).mono (hmono _ _ h)).eqOn (convex_Icc _ _).isPreconnected (hF n) (hz₀ _)
        (by rw [hF₀, hF₀]) hz
  refine ⟨Λ, ⟨fun z _ => ?_, fun z _ => ?_⟩, ?_⟩
  · exact (hF _).point_eq z (mem_of_mem_nhds (hball z _ (Nat.le_ceil _)))
  · set n := ⌈dist z z₀ + 1⌉₊
    have hn : b n ∈ 𝓝 z := hball z n (Nat.le_ceil _)
    obtain ⟨M, S, hM, hS, hSe⟩ := (hF n).exists_family z (mem_of_mem_nhds hn)
    rw [nhdsWithin_eq_nhds.2 hn] at hM
    refine ⟨M ∩ b n, fun x => S ⟨x.1, x.2.1⟩, by rw [nhdsWithin_univ]; exact inter_mem hM hn,
      hS.comp (continuous_subtype_val.subtype_mk _), fun x => (hSe _).trans (hΛ n x.2.2).symm⟩
  · exact (hΛ _ (hz₀ 0)).trans (hF₀ 0)

end Boxes

end KTheory.CompactOperatorBundle
