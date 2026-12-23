/-
The directions of the moved edges on the compactification.
-/
import Canon.Lemmas.Jacobi.Compactification.Gauss
import Canon.Lemmas.Jacobi.Invariance.Moved

/-!
# The directions of the moved edges

Along an isotopy followed by maps of space, the difference of the ends of an edge divided by the
distance of the fixed ends is near every limit configuration a smooth function of the parameter
and the blow-up coordinates, and it stays away from zero.

## Main results

* `Jacobi.Invariance.Variation.exists_direction`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter NormedSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (BlowupSpace Ambient pole spatial pairUnit)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ} (V : Variation Γ u₀)

/-- The position in space of a vertex in blow-up coordinates. -/
def placeInSpace (z : BlowupSpace t s) (v : Fin t ⊕ Fin s) : Space :=
  Knot.stereoProj (z.1 (some v))

theorem contDiffOn_placeInSpace (v : Fin t ⊕ Fin s) :
    ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => placeInSpace z v) {z | z.1 (some v) 3 ≠ 1} :=
  Compactification.contDiffOn_stereoProj.comp
    (((contDiff_apply ℝ Ambient (some v)).comp contDiff_fst).contDiffOn) fun _ h => h

theorem isOpen_finite (v : Fin t ⊕ Fin s) : IsOpen {z : BlowupSpace t s | z.1 (some v) 3 ≠ 1} :=
  isOpen_ne_fun ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp
    ((continuous_apply (some v)).comp continuous_fst)) continuous_const

theorem placeInSpace_knotBlowupMap (c : Config t s) (v : Fin t ⊕ Fin s) :
    placeInSpace (knotBlowupMap (Γ.curve u₀) c) v = Diagram.knotPosition (Γ.curve u₀) c v :=
  Knot.stereoProj_stereoInv _

/-- The chordal distance of a vertex from the pole, in blow-up coordinates. -/
def poleDistance (z : BlowupSpace t s) (v : Fin t ⊕ Fin s) : ℝ :=
  ⟪z.1 (some v) - pole, pairUnit z (some v) none⟫

/-- The data of a vertex near infinity in blow-up coordinates. -/
theorem poleDistance_knotBlowupMap {γ : ℝ → Space} {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition γ c)) (v : Fin t ⊕ Fin s) :
    0 < poleDistance (knotBlowupMap γ c) v ∧
      poleDistance (knotBlowupMap γ c) v • Diagram.knotPosition γ c v =
        (2 : ℝ) • spatial (pairUnit (knotBlowupMap γ c) (some v) none) := by
  have hz : Compactification.IsBlowupPoint γ (knotBlowupMap γ c) := by
    rw [Compactification.knotBlowupMap_eq]
    exact ⟨Compactification.allowed_spherePosition c,
      Compactification.injective_spherePosition c hc, rfl⟩
  set x := Diagram.knotPosition γ c v
  have hp : (knotBlowupMap γ c).1 (some v) = (Knot.stereoInv x : Ambient) := rfl
  set P : Ambient := (Knot.stereoInv x : Ambient) - pole
  have hne : P ≠ 0 := sub_ne_zero.2 (Knot.stereoInv_ne_pole x)
  have hunit : pairUnit (knotBlowupMap γ c) (some v) none = ‖P‖⁻¹ • P := by
    rw [Compactification.pairUnit_of_blowupPoint hz (by simp)]
    rfl
  have hd : poleDistance (knotBlowupMap γ c) v = ‖P‖ := by
    rw [poleDistance, hunit, hp]
    change ⟪P, ‖P‖⁻¹ • P⟫ = ‖P‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hne]
  refine ⟨hd ▸ norm_pos_iff.2 hne, ?_⟩
  have h := (Compactification.inverted_stereoInv x).1
  rw [map_smul] at h
  change (‖P‖ ^ 2)⁻¹ • spatial P = (1 / 2 : ℝ) • x at h
  rw [hd, hunit, map_smul, smul_smul]
  have h' : x = (2 * (‖P‖ ^ 2)⁻¹) • spatial P := by
    rw [mul_smul, h, smul_smul]
    norm_num
  conv_lhs => rw [h', smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.2 hne]

theorem contDiffOn_pairUnit (i j : Option (Fin t ⊕ Fin s)) :
    ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => pairUnit z i j)
      {z | z.2 {i, j} i ≠ z.2 {i, j} j} := by
  have hd : ∀ k, ContDiff ℝ ∞ fun z : BlowupSpace t s => z.2 {i, j} k := fun k =>
    (contDiff_apply ℝ Ambient k).comp
      ((contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) {i, j}).comp contDiff_snd)
  intro z hz
  have hn : DifferentiableAt ℝ (fun z : BlowupSpace t s => z.1) z := differentiableAt_fst
  exact ((((hd i).sub (hd j)).contDiffAt.norm ℝ (sub_ne_zero.2 hz)).inv
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))).smul ((hd i).sub (hd j)).contDiffAt
    |>.contDiffWithinAt

/-- **The moved direction of an edge near a limit.** -/
theorem Variation.exists_direction {v w : Fin t ⊕ Fin s} (hvw : v ≠ w) {z : BlowupSpace t s}
    (hz : z ∈ knotCompactification t s (Γ.curve u₀)) :
    ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ G : ℝ × BlowupSpace t s → Space,
      ContDiffOn ℝ ∞ G (V.J ×ˢ O) ∧
      (∀ u ∈ V.J, ∀ z' ∈ knotCompactification t s (Γ.curve u₀), z' ∈ O → G (u, z') ≠ 0) ∧
      ∀ u, ∀ c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
        knotBlowupMap (Γ.curve u₀) c ∈ O →
          G (u, knotBlowupMap (Γ.curve u₀) c) =
            ‖Diagram.knotPosition (Γ.curve u₀) c w - Diagram.knotPosition (Γ.curve u₀) c v‖⁻¹ •
              (V.move u (Diagram.knotPosition (Γ.curve u₀) c w) -
                V.move u (Diagram.knotPosition (Γ.curve u₀) c v)) := by
  have hγ := Γ.contDiff_curve u₀
  have hper := Γ.periodic u₀
  set γ := Γ.curve u₀ with hγdef
  -- it is enough to find a smooth continuation
  suffices ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ G : ℝ × BlowupSpace t s → Space,
      ContDiffOn ℝ ∞ G (V.J ×ˢ O) ∧
      ∀ u, ∀ c, Function.Injective (Diagram.knotPosition γ c) → knotBlowupMap γ c ∈ O →
        G (u, knotBlowupMap γ c) =
          ‖Diagram.knotPosition γ c w - Diagram.knotPosition γ c v‖⁻¹ •
            (V.move u (Diagram.knotPosition γ c w) - V.move u (Diagram.knotPosition γ c v)) by
    obtain ⟨O, hO, hzO, G, hG, hval⟩ := this
    refine ⟨O, hO, hzO, G, hG, fun u hu z' hz' hz'O h0 => ?_, hval⟩
    have hcont : ContinuousOn (fun y => ‖G (u, y)‖) O :=
      (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨hu, hy⟩).norm
    have hopen : IsOpen (O ∩ (fun y => ‖G (u, y)‖) ⁻¹' Iio (1 / 2)) :=
      hcont.isOpen_inter_preimage hO isOpen_Iio
    obtain ⟨y, ⟨hyO, hy⟩, c, hc, rfl⟩ :=
      mem_closure_iff.1 hz' _ hopen ⟨hz'O, by simp [h0]⟩
    have hne := sub_ne_zero.2 (hc.2.ne hvw.symm)
    rw [mem_preimage, mem_Iio, hval u c hc.2 hyO, norm_smul, norm_inv, norm_norm,
      inv_mul_lt_iff₀ (norm_pos_iff.2 hne)] at hy
    have h1 := V.short u hu (Diagram.knotPosition γ c w) (Diagram.knotPosition γ c v)
    have h2 : Diagram.knotPosition γ c w - Diagram.knotPosition γ c v =
        V.move u (Diagram.knotPosition γ c w) - V.move u (Diagram.knotPosition γ c v) -
          (V.g (u, Diagram.knotPosition γ c w) - V.g (u, Diagram.knotPosition γ c v)) := by
      simp only [Variation.move]
      abel
    have h3 := norm_sub_le (V.move u (Diagram.knotPosition γ c w) -
        V.move u (Diagram.knotPosition γ c v))
      (V.g (u, Diagram.knotPosition γ c w) - V.g (u, Diagram.knotPosition γ c v))
    rw [← h2] at h3
    linarith [norm_pos_iff.2 hne]
  obtain ⟨hall, -, hnorm, -⟩ := Compactification.closure_facts hγ hper hz
  obtain ⟨O₀, hO₀, hzO₀, d, hd, hdval⟩ := Compactification.exists_gauss_local hγ hper hvw hz
  have hdsmooth : ContDiffOn ℝ ∞ (fun q : ℝ × BlowupSpace t s => d q.2) (V.J ×ˢ O₀) :=
    hd.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hdir : ∀ c, Function.Injective (Diagram.knotPosition γ c) → knotBlowupMap γ c ∈ O₀ →
      d (knotBlowupMap γ c) =
        ‖Diagram.knotPosition γ c w - Diagram.knotPosition γ c v‖⁻¹ •
          (Diagram.knotPosition γ c w - Diagram.knotPosition γ c v) := hdval
  have hplace : ∀ (c : Config t s) (a : Fin t ⊕ Fin s),
      placeInSpace (knotBlowupMap γ c) a = Diagram.knotPosition γ c a := fun c a =>
    placeInSpace_knotBlowupMap c a
  -- a vertex at infinity does not move
  set far : Fin t ⊕ Fin s → Set (BlowupSpace t s) := fun a =>
    {z | poleDistance z a < 1} ∩
      {z | V.R * poleDistance z a < 2 * ‖spatial (pairUnit z (some a) none)‖} ∩
      {z | z.2 {some a, none} (some a) ≠ z.2 {some a, none} none}
  have hpairne : ∀ a b : Option (Fin t ⊕ Fin s), a ≠ b → z.2 {a, b} a ≠ z.2 {a, b} b := by
    intro a b hab h
    obtain ⟨i, hi, j, hj, hij⟩ := (hnorm {a, b} (by rw [Finset.card_pair hab])).exists_ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
  have hpd : ∀ a, ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => poleDistance z a)
      {z | z.2 {some a, none} (some a) ≠ z.2 {some a, none} none} := fun a =>
    ((((contDiff_apply ℝ Ambient (some a)).comp contDiff_fst).sub contDiff_const).contDiffOn).inner
      ℝ (contDiffOn_pairUnit _ _)
  have hne_open : ∀ a b : Option (Fin t ⊕ Fin s),
      IsOpen {z : BlowupSpace t s | z.2 {a, b} a ≠ z.2 {a, b} b} := fun a b =>
    isOpen_ne_fun ((continuous_apply a).comp ((continuous_apply _).comp continuous_snd))
      ((continuous_apply b).comp ((continuous_apply _).comp continuous_snd))
  have hfaro : ∀ a, IsOpen (far a) := fun a => by
    have hsp : ContinuousOn (fun z : BlowupSpace t s => 2 * ‖spatial (pairUnit z (some a) none)‖)
        {z | z.2 {some a, none} (some a) ≠ z.2 {some a, none} none} :=
      continuousOn_const.mul
        (spatial.continuous.comp_continuousOn (contDiffOn_pairUnit _ _).continuousOn).norm
    have h1 := (hpd a).continuousOn.isOpen_inter_preimage (hne_open _ _) (isOpen_Iio (a := 1))
    have h2 := ((hsp.sub (continuousOn_const.mul (hpd a).continuousOn) :
      ContinuousOn (fun z => 2 * ‖spatial (pairUnit z (some a) none)‖ -
        V.R * poleDistance z a) _).isOpen_inter_preimage (hne_open _ _) (isOpen_Ioi (a := 0)))
    refine (congrArg IsOpen (Set.ext fun y => ?_)).mpr (h1.inter h2)
    simp only [far, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio, mem_Ioi, Pi.sub_apply,
      sub_pos]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, h.2, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2.2⟩, h.1.1⟩⟩
  have hfarz : ∀ a, z.1 (some a) 3 = 1 → z ∈ far a := fun a ha => by
    have hp : z.1 (some a) = pole := by
      rcases a with a | a
      · exact (Compactification.apply_three_eq_one_iff (hall (some (Sum.inl a)))).1 ha
      · obtain ⟨u, hu⟩ := hall (some (Sum.inr a))
        exact absurd ha (hu ▸ Knot.stereoInv_apply_three_ne_one _)
    have h0 : poleDistance z a = 0 := by simp [poleDistance, hp]
    refine ⟨⟨by simp [h0], ?_⟩, hpairne _ _ (by simp)⟩
    simp only [mem_ofPred_eq, h0, mul_zero]
    refine mul_pos two_pos (norm_pos_iff.2 fun hs => ?_)
    set P : BlowupSpace t s → Ambient := fun y => pairUnit y (some a) none
    have h3 : P z 3 = 0 := by
      have hcont : ContinuousOn
          (fun y => P y 3 + poleDistance y a / 2)
          {y | y.2 {some a, none} (some a) ≠ y.2 {some a, none} none} :=
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp_continuousOn
          (contDiffOn_pairUnit _ _).continuousOn).add ((hpd a).continuousOn.div_const 2)
      have hzero : ∀ c ∈ knotTupleDomain γ, P (knotBlowupMap γ c) 3 +
          poleDistance (knotBlowupMap γ c) a / 2 = 0 := fun c hc => by
        have hb : Compactification.IsBlowupPoint γ (knotBlowupMap γ c) := by
          rw [Compactification.knotBlowupMap_eq]
          exact ⟨Compactification.allowed_spherePosition c,
            Compactification.injective_spherePosition c hc.2, rfl⟩
        have h := (Compactification.inverted_stereoInv (Diagram.knotPosition γ c a)).2
        simp only [P, poleDistance, Compactification.pairUnit_of_blowupPoint hb
          (show (some a : Option (Fin t ⊕ Fin s)) ≠ none by simp)]
        set Q : Ambient := (Knot.stereoInv (Diagram.knotPosition γ c a) : Ambient) - pole
        have hQ : Q ≠ 0 := sub_ne_zero.2 (Knot.stereoInv_ne_pole _)
        change (‖Q‖⁻¹ • Q) 3 + ⟪Q, ‖Q‖⁻¹ • Q⟫ / 2 = 0
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        simp only [PiLp.smul_apply, smul_eq_mul] at h ⊢
        have hn := norm_ne_zero_iff.2 hQ
        field_simp at h ⊢
        linarith
      have := mem_closure_iff_nhdsWithin_neBot.1 hz
      have hev : ∀ᶠ y in 𝓝[knotBlowupMap γ '' knotTupleDomain γ] z,
          P y 3 + poleDistance y a / 2 = 0 :=
        eventually_nhdsWithin_of_forall fun y ⟨c, hc, e⟩ => e ▸ hzero c hc
      have hlim := ((hcont.continuousAt ((hne_open _ _).mem_nhds
        (hpairne (some a) none (by simp)))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := knotBlowupMap γ '' knotTupleDomain γ)))
      have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
      simpa [h0] using this
    have hunit : ‖P z‖ = 1 := norm_normalize (sub_ne_zero.2 (hpairne _ _ (by simp)))
    have hP0 : P z = 0 := by
      ext i
      fin_cases i
      · simpa [Compactification.spatial_apply] using congrArg (fun x : Space => x 0) hs
      · simpa [Compactification.spatial_apply] using congrArg (fun x : Space => x 1) hs
      · simpa [Compactification.spatial_apply] using congrArg (fun x : Space => x 2) hs
      · simpa using h3
    simp [hP0] at hunit
  have hfar : ∀ a, ∀ u c, Function.Injective (Diagram.knotPosition γ c) →
      knotBlowupMap γ c ∈ far a → V.g (u, Diagram.knotPosition γ c a) = 0 := by
    intro a u c hc hca
    refine V.support _ ?_
    obtain ⟨hpos, heq⟩ := poleDistance_knotBlowupMap hc a
    have h := congrArg (fun x : Space => ‖x‖) heq
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, abs_two] at h
    have h2 : V.R * poleDistance (knotBlowupMap γ c) a <
        2 * ‖spatial (pairUnit (knotBlowupMap γ c) (some a) none)‖ := hca.1.2
    rw [← h, mul_comm V.R] at h2
    exact lt_of_mul_lt_mul_left h2 hpos.le
  by_cases hv : z.1 (some v) 3 = 1 <;> by_cases hw : z.1 (some w) 3 = 1
  · -- both at infinity
    refine ⟨O₀ ∩ (far v ∩ far w), hO₀.inter ((hfaro v).inter (hfaro w)),
      ⟨hzO₀, hfarz v hv, hfarz w hw⟩, fun q => d q.2,
      hdsmooth.mono (prod_mono_right inter_subset_left), fun u c hc hcO => ?_⟩
    simp only [Variation.move, hfar v u c hc hcO.2.1, hfar w u c hc hcO.2.2, add_zero]
    exact hdir c hc hcO.1
  · -- the tail at infinity
    set den : ℝ × BlowupSpace t s → Space := fun q =>
      (2 : ℝ) • spatial (pairUnit q.2 (some v) none) - poleDistance q.2 v • placeInSpace q.2 w
    set O₁ : Set (BlowupSpace t s) := O₀ ∩ (far v ∩ {y | y.1 (some w) 3 ≠ 1}) with hO₁
    have hO₁o : IsOpen O₁ := hO₀.inter ((hfaro v).inter (isOpen_finite w))
    have hzO₁ : z ∈ O₁ := ⟨hzO₀, hfarz v hv, hw⟩
    have hden : ContDiffOn ℝ ∞ (fun y => den (0, y)) O₁ :=
      ((spatial.contDiff.comp_contDiffOn ((contDiffOn_pairUnit _ _).mono
        fun y hy => hy.2.1.2)).const_smul (2 : ℝ)).sub
        (((hpd v).mono fun y hy => hy.2.1.2).smul
          ((contDiffOn_placeInSpace w).mono fun y hy => hy.2.2))
    have hpv : z.1 (some v) = pole := by
      rcases v with a | a
      · exact (Compactification.apply_three_eq_one_iff (hall (some (Sum.inl a)))).1 hv
      · obtain ⟨u, hu⟩ := hall (some (Sum.inr a))
        exact absurd hv (hu ▸ Knot.stereoInv_apply_three_ne_one _)
    have hden0 : den (0, z) ≠ 0 := by
      have h0 : poleDistance z v = 0 := by simp [poleDistance, hpv]
      simp only [den, h0, zero_smul, sub_zero]
      refine smul_ne_zero two_ne_zero fun hs => ?_
      have h := (hfarz v hv).1.2
      simp [h0, hs] at h
    set O := O₁ ∩ (fun y => den (0, y)) ⁻¹' {x | x ≠ 0}
    have hOo : IsOpen O := hden.continuousOn.isOpen_inter_preimage hO₁o isOpen_ne
    refine ⟨O, hOo, ⟨hzO₁, hden0⟩, fun q =>
      d q.2 + (poleDistance q.2 v / ‖den (0, q.2)‖) • V.g (q.1, placeInSpace q.2 w), ?_,
      fun u c hc hcO => ?_⟩
    · have hsnd : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
          {f : BlowupSpace t s → X}, ContDiffOn ℝ ∞ f O →
          ContDiffOn ℝ ∞ (fun q : ℝ × BlowupSpace t s => f q.2) (V.J ×ˢ O) := fun hf =>
        hf.comp contDiff_snd.contDiffOn fun q hq => hq.2
      refine (hdsmooth.mono (prod_mono_right fun y hy => hy.1.1)).add ?_
      refine (((hsnd ((hpd v).mono fun y hy => hy.1.2.1.2)).div
        ((hsnd (hden.mono inter_subset_left)).norm ℝ fun q hq => hq.2.2)
        fun q hq => norm_ne_zero_iff.2 hq.2.2)).smul ?_
      exact V.smooth.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
        (hsnd ((contDiffOn_placeInSpace w).mono fun y hy => hy.1.2.2)))
    · obtain ⟨hpos, heq⟩ := poleDistance_knotBlowupMap hc v
      have hdv : den (0, knotBlowupMap γ c) = poleDistance (knotBlowupMap γ c) v •
          (Diagram.knotPosition γ c v - Diagram.knotPosition γ c w) := by
        simp only [den, hplace, ← heq, smul_sub]
      simp only [Variation.move, hfar v u c hc hcO.1.2.1, add_zero, hdir c hc hcO.1.1, hdv,
        hplace, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div, norm_sub_rev, ← smul_add]
      congr 1
      abel
  · -- the head at infinity
    set den : ℝ × BlowupSpace t s → Space := fun q =>
      (2 : ℝ) • spatial (pairUnit q.2 (some w) none) - poleDistance q.2 w • placeInSpace q.2 v
    set O₁ : Set (BlowupSpace t s) := O₀ ∩ (far w ∩ {y | y.1 (some v) 3 ≠ 1}) with hO₁
    have hO₁o : IsOpen O₁ := hO₀.inter ((hfaro w).inter (isOpen_finite v))
    have hzO₁ : z ∈ O₁ := ⟨hzO₀, hfarz w hw, hv⟩
    have hden : ContDiffOn ℝ ∞ (fun y => den (0, y)) O₁ :=
      ((spatial.contDiff.comp_contDiffOn ((contDiffOn_pairUnit _ _).mono
        fun y hy => hy.2.1.2)).const_smul (2 : ℝ)).sub
        (((hpd w).mono fun y hy => hy.2.1.2).smul
          ((contDiffOn_placeInSpace v).mono fun y hy => hy.2.2))
    have hpw : z.1 (some w) = pole := by
      rcases w with a | a
      · exact (Compactification.apply_three_eq_one_iff (hall (some (Sum.inl a)))).1 hw
      · obtain ⟨u, hu⟩ := hall (some (Sum.inr a))
        exact absurd hw (hu ▸ Knot.stereoInv_apply_three_ne_one _)
    have hden0 : den (0, z) ≠ 0 := by
      have h0 : poleDistance z w = 0 := by simp [poleDistance, hpw]
      simp only [den, h0, zero_smul, sub_zero]
      refine smul_ne_zero two_ne_zero fun hs => ?_
      have h := (hfarz w hw).1.2
      simp [h0, hs] at h
    set O := O₁ ∩ (fun y => den (0, y)) ⁻¹' {x | x ≠ 0}
    have hOo : IsOpen O := hden.continuousOn.isOpen_inter_preimage hO₁o isOpen_ne
    refine ⟨O, hOo, ⟨hzO₁, hden0⟩, fun q =>
      d q.2 - (poleDistance q.2 w / ‖den (0, q.2)‖) • V.g (q.1, placeInSpace q.2 v), ?_,
      fun u c hc hcO => ?_⟩
    · have hsnd : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
          {f : BlowupSpace t s → X}, ContDiffOn ℝ ∞ f O →
          ContDiffOn ℝ ∞ (fun q : ℝ × BlowupSpace t s => f q.2) (V.J ×ˢ O) := fun hf =>
        hf.comp contDiff_snd.contDiffOn fun q hq => hq.2
      refine (hdsmooth.mono (prod_mono_right fun y hy => hy.1.1)).sub ?_
      refine (((hsnd ((hpd w).mono fun y hy => hy.1.2.1.2)).div
        ((hsnd (hden.mono inter_subset_left)).norm ℝ fun q hq => hq.2.2)
        fun q hq => norm_ne_zero_iff.2 hq.2.2)).smul ?_
      exact V.smooth.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
        (hsnd ((contDiffOn_placeInSpace v).mono fun y hy => hy.1.2.2)))
    · obtain ⟨hpos, heq⟩ := poleDistance_knotBlowupMap hc w
      have hdw : den (0, knotBlowupMap γ c) = poleDistance (knotBlowupMap γ c) w •
          (Diagram.knotPosition γ c w - Diagram.knotPosition γ c v) := by
        simp only [den, hplace, ← heq, smul_sub]
      simp only [Variation.move, hfar w u c hc hcO.1.2.1, add_zero, hdir c hc hcO.1.1, hdw,
        hplace, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div, ← smul_sub]
      congr 1
      abel
  · -- both finite
    obtain ⟨H, hH, hHsub, -⟩ :=
      Compactification.exists_dividedDifference (E := ℝ × Space) (F := Space) V.smooth
    set O : Set (BlowupSpace t s) :=
      O₀ ∩ ({y | y.1 (some v) 3 ≠ 1} ∩ {y | y.1 (some w) 3 ≠ 1})
    refine ⟨O, hO₀.inter ((isOpen_finite v).inter (isOpen_finite w)), ⟨hzO₀, hv, hw⟩, fun q =>
      d q.2 + H ((q.1, placeInSpace q.2 w), (q.1, placeInSpace q.2 v)) (0, d q.2), ?_,
      fun u c hc hcO => ?_⟩
    · have hd' := hdsmooth.mono (prod_mono_right (inter_subset_left (t :=
        {y | y.1 (some v) 3 ≠ 1} ∩ {y | y.1 (some w) 3 ≠ 1})))
      refine hd'.add ((hH.comp_contDiffOn ((contDiff_fst.contDiffOn.prodMk
        ((contDiffOn_placeInSpace w).comp contDiff_snd.contDiffOn fun q hq => hq.2.2.2)).prodMk
        (contDiff_fst.contDiffOn.prodMk
        ((contDiffOn_placeInSpace v).comp contDiff_snd.contDiffOn fun q hq => hq.2.2.1)))).clm_apply
        (contDiff_const.contDiffOn.prodMk hd'))
    · simp only [hdir c hc hcO.1, hplace, Variation.move]
      set x := Diagram.knotPosition γ c w
      set y := Diagram.knotPosition γ c v
      rw [show ((0 : ℝ), ‖x - y‖⁻¹ • (x - y)) = ‖x - y‖⁻¹ • (((u, x) : ℝ × Space) - (u, y)) by
        simp [Prod.smul_mk], map_smul, hHsub, ← smul_add]
      congr 1
      abel

end Jacobi.Invariance
