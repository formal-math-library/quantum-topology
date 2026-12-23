/-
The boxes at the middles of the edges in which the rings are cut.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.HalfEdges
import Canon.Lemmas.LatticeConjectures.Skein.Removal.UnitSquash

/-!
# Boxes at the middles of the edges

A map of space that sends the height `t` of the cube to the length `3 / 8 + t / 4` of an edge,
stays inside the chart of the edge across it, and is straight near the two faces at given places,
gives boxes at the middles of all edges that the layers at these places cross straight. Far from
the cube the height is first squeezed into a bounded interval.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.edgeBox`: the boxes.
* `LatticeConjectures.Skein.lineBox`: the map for a single layer.
* `LatticeConjectures.Skein.heightSat`, `LatticeConjectures.Skein.satPoint`: the height squeezed
  into a bounded interval.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isCutBoxes_edgeBox`: they are boxes crossed straight.
* `LatticeConjectures.Skein.ThickGraph.range_edgeBox_subset`: they lie in the bands.
-/

open CombinatorialMapB Set Function RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The height squeezed into a bounded interval, the identity near the unit interval. -/
def heightSat (t : ℝ) : ℝ :=
  5 / 4 * Removal.exists_unitSquash.choose ((t + 1 / 8) * (4 / 5)) - 1 / 8

/-- The point of the cube with squeezed height. -/
def satPoint (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2.1, heightSat q.2.2)

/-- The squeezed height is smooth. -/
theorem contDiff_heightSat : ContDiff ℝ ∞ heightSat :=
  (contDiff_const.mul (Removal.exists_unitSquash.choose_spec.1.comp
    ((contDiff_id.add contDiff_const).mul contDiff_const))).sub contDiff_const

/-- The squeezed height increases. -/
theorem exists_hasDerivAt_heightSat (t : ℝ) : ∃ δ > 0, HasDerivAt heightSat δ t := by
  obtain ⟨hf, hpos, -⟩ := Removal.exists_unitSquash.choose_spec
  have hd := ((hf.differentiable (by simp) ((t + 1 / 8) * (4 / 5))).hasDerivAt.comp t
    (((hasDerivAt_id t).add_const (1 / 8)).mul_const (4 / 5))).const_mul (5 / 4)
  exact ⟨_, by have := hpos ((t + 1 / 8) * (4 / 5)); positivity, hd.sub_const _⟩

/-- The squeezed height is bounded, and the height itself near the unit interval. -/
theorem heightSat_values (t : ℝ) : heightSat t ∈ Icc (-(11 / 8) : ℝ) (19 / 8) ∧
    (t ∈ Icc (-(1 / 8) : ℝ) (9 / 8) → heightSat t = t) := by
  obtain ⟨-, -, hr, hid⟩ := Removal.exists_unitSquash.choose_spec
  refine ⟨⟨?_, ?_⟩, fun ht => ?_⟩
  · rw [heightSat]; linarith [(hr ((t + 1 / 8) * (4 / 5))).1]
  · rw [heightSat]; linarith [(hr ((t + 1 / 8) * (4 / 5))).2]
  · rw [heightSat, hid _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring

/-- The derivative of squeezing the height. -/
theorem exists_hasFDerivAt_satPoint (q : ℝ × ℝ × ℝ) : ∃ δ > 0, ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
    HasFDerivAt satPoint A q ∧ ∀ v, A v = (v.1, v.2.1, δ * v.2.2) := by
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_heightSat q.2.2
  refine ⟨δ, hδ, _, hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
    (hd.comp_hasFDerivAt (f := fun p : ℝ × ℝ × ℝ => p.2.2) q
      (hasFDerivAt_snd.comp q hasFDerivAt_snd))), fun v => ?_⟩
  simp

/-- Turning the coordinates of a band is linear up to a translation and keeps orientation. -/
theorem exists_hasFDerivAt_bandOrient (up : Bool) (q : ℝ × ℝ × ℝ) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (bandOrient up) A q ∧
      det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) = 1 ∧ ∀ w, A (0, 0, w) = (0, 0, w) := by
  cases up
  · refine ⟨_, (hasFDerivAt_fst.const_sub (1 : ℝ)).prodMk
      ((hasFDerivAt_fst.comp q hasFDerivAt_snd).neg.prodMk
        (hasFDerivAt_snd.comp q hasFDerivAt_snd)), ?_, fun w => ?_⟩ <;> simp [det3]
  · exact ⟨_, hasFDerivAt_id q, by simp [det3], fun w => rfl⟩

/-- The map for one layer: straight, and squeezed across it. -/
def lineBox (probe : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 8 + q.2.2 / 4, -layerFraming probe * Real.arctan (q.2.1 - 1 / 2),
    layerHeight probe + layerFraming probe * Real.arctan (q.1 - 1 / 2))

/-- The map for one layer is positive, stays in the band and is straight on its middle line. -/
theorem lineBox_spec (probe : Bool) :
    ContDiff ℝ ∞ (lineBox probe) ∧
      (∀ q, 0 < det3 (fderiv ℝ (lineBox probe) q (1, 0, 0)) (fderiv ℝ (lineBox probe) q (0, 1, 0))
        (fderiv ℝ (lineBox probe) q (0, 0, 1))) ∧
      Function.Injective (lineBox probe) ∧
      (∀ q, (lineBox probe q).1 = 3 / 8 + q.2.2 / 4 ∧
        (lineBox probe q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
        (lineBox probe q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8)) ∧
      ∀ t, lineBox probe (1 / 2, 1 / 2, t) = (3 / 8 + t / 4, 0, layerHeight probe) ∧
        fderiv ℝ (lineBox probe) (1 / 2, 1 / 2, t) (1, 0, 0) = (0, 0, layerFraming probe) := by
  set κ := layerFraming probe
  have hκ : κ = 3 / 128 ∨ κ = -(3 / 128) := by cases probe <;> simp [κ, layerFraming, outward]
  have hd : ∀ q v, fderiv ℝ (lineBox probe) q v =
      (v.2.2 / 4, -κ * (1 / (1 + (q.2.1 - 1 / 2) ^ 2) * v.2.1),
        κ * (1 / (1 + (q.1 - 1 / 2) ^ 2) * v.1)) := fun q v => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 3 / 8 + p.2.2 / 4) _ q :=
      (((hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).mul_const
        (4⁻¹ : ℝ)).const_add (3 / 8 : ℝ))
    have h2 := (((hasFDerivAt_fst.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).sub_const
      (1 / 2 : ℝ)).arctan).const_mul (-κ)
    have h3 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const
      (1 / 2 : ℝ)).arctan.const_mul κ).const_add (layerHeight probe)
    rw [show fderiv ℝ (lineBox probe) q = _ from ((h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => by simp [lineBox, div_eq_mul_inv, κ])).fderiv]
    simp [div_eq_mul_inv]
    ring
  have hpi := Real.pi_lt_four
  refine ⟨?_, fun q => ?_, fun p q h => ?_, fun q => ?_, fun t => ⟨?_, ?_⟩⟩
  · have := Real.contDiff_arctan (n := ∞)
    unfold lineBox
    fun_prop
  · rw [hd, hd, hd]
    rcases hκ with h | h <;> rw [h] <;> simp only [det3, zero_div, one_div, mul_one, neg_mul,
      mul_zero, sub_self, zero_mul, sub_neg_eq_add, zero_add, neg_neg, zero_sub,
      mul_neg] <;> positivity
  · simp only [lineBox, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hκ0 : κ ≠ 0 := by rcases hκ with h | h <;> rw [h] <;> norm_num
    exact Prod.ext (sub_left_injective (Real.arctan_injective (mul_left_cancel₀ hκ0 h3)))
      (Prod.ext (sub_left_injective (Real.arctan_injective
        (mul_left_cancel₀ (neg_ne_zero.2 hκ0) h2))) (by linarith))
  · have a1 := Real.arctan_lt_pi_div_two (q.1 - 1 / 2)
    have a2 := Real.neg_pi_div_two_lt_arctan (q.1 - 1 / 2)
    have b1 := Real.arctan_lt_pi_div_two (q.2.1 - 1 / 2)
    have b2 := Real.neg_pi_div_two_lt_arctan (q.2.1 - 1 / 2)
    refine ⟨rfl, ?_, ?_⟩ <;>
      cases probe <;> simp only [lineBox, layerHeight, layerFraming, outward, if_true, if_false,
        Bool.false_eq_true] <;> constructor <;> linarith
  · simp [lineBox]
  · rw [hd]
    simp [κ]

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable [Fintype E] (G : ThickGraph Γ)

/-- The boxes at the middles of the edges with the map `ρ` of the cube into a band. -/
def edgeBox (up : E → Bool) (ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin (Fintype.card E))
    (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G.bandMap ((Fintype.equivFin E).symm j)
    (bandOrient (up ((Fintype.equivFin E).symm j)) (ρ (satPoint q)))

variable {G} {up : E → Bool} {ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hρ : ∀ q, (ρ q).1 = 3 / 8 + q.2.2 / 4 ∧ (ρ q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    (ρ q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8))

include hρ

omit [Finite D] [DecidableEq D] in
/-- The boxes map into the charts of the bands. -/
theorem bandOrient_mem (b : Bool) (q : ℝ × ℝ × ℝ) :
    bandOrient b (ρ (satPoint q)) ∈ bandDom := by
  obtain ⟨h1, h2, h3⟩ := hρ (satPoint q)
  obtain ⟨h4, h5⟩ := (heightSat_values q.2.2).1
  simp only [satPoint] at h1
  cases b <;>
    simp only [bandOrient, cond_true, cond_false, satPoint, bandDom, mem_prod, mem_Ioo]
      at h2 h3 ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The boxes lie in the bands. -/
theorem range_edgeBox_subset (j : Fin (Fintype.card E)) :
    range (G.edgeBox up ρ j) ⊆ G.bandMap ((Fintype.equivFin E).symm j) '' bandDom :=
  range_subset_iff.2 fun q => mem_image_of_mem _ (bandOrient_mem hρ _ q)

/-- The differential of a box. -/
theorem exists_hasFDerivAt_edgeBox (hs : ContDiff ℝ ∞ ρ) (j : Fin (Fintype.card E))
    (q : ℝ × ℝ × ℝ) :
    ∃ δ > (0 : ℝ), ∃ A B : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (G.edgeBox up ρ j)
        ((fderiv ℝ (G.bandMap ((Fintype.equivFin E).symm j))
          (bandOrient (up ((Fintype.equivFin E).symm j)) (ρ (satPoint q)))).comp
            (A.comp ((fderiv ℝ ρ (satPoint q)).comp B))) q ∧
      det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) = 1 ∧ (∀ w, A (0, 0, w) = (0, 0, w)) ∧
        ∀ v, B v = (v.1, v.2.1, δ * v.2.2) := by
  obtain ⟨δ, hδ, B, hB, hBv⟩ := exists_hasFDerivAt_satPoint q
  obtain ⟨A, hA, hdet, hz⟩ :=
    exists_hasFDerivAt_bandOrient (up ((Fintype.equivFin E).symm j)) (ρ (satPoint q))
  have hb := ((G.bandMap_positive ((Fintype.equivFin E).symm j)).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds
      (bandOrient_mem hρ (up ((Fintype.equivFin E).symm j)) q))).differentiableAt (by simp)
  have h1 := hA.comp q (((hs.differentiable (by simp)) (satPoint q)).hasFDerivAt.comp q hB)
  exact ⟨δ, hδ, A, B, hb.hasFDerivAt.comp q h1, hdet, hz, hBv⟩

/-- **The boxes are crossed straight by the layers.** -/
theorem isCutBoxes_edgeBox (hs : ContDiff ℝ ∞ ρ)
    (hdet : ∀ q, 0 < det3 (fderiv ℝ ρ q (1, 0, 0)) (fderiv ℝ ρ q (0, 1, 0))
      (fderiv ℝ ρ q (0, 0, 1))) (hinj : Function.Injective ρ) {P : Type} {ly : P → Bool}
    {pos : P → ℝ} (hface : ∀ p top, ∀ᶠ t in 𝓝 (level top : ℝ),
      ρ (1 / 2, pos p, t) = (3 / 8 + t / 4, 0, layerHeight (ly p)) ∧
        fderiv ℝ ρ (1 / 2, pos p, t) (1, 0, 0) = (0, 0, layerFraming (ly p))) :
    IsCutBoxes G up ly pos (G.edgeBox up ρ) where
  boxes :=
  { contDiff := fun j => contDiff_iff_contDiffAt.2 fun q => by
      refine ((G.bandMap_positive _).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds
        (bandOrient_mem hρ (up ((Fintype.equivFin E).symm j)) q))).comp q ?_
      have ho : ContDiff ℝ ∞ (bandOrient (up ((Fintype.equivFin E).symm j))) := by
        unfold bandOrient
        cases up ((Fintype.equivFin E).symm j) <;> simp only [cond_true, cond_false] <;> fun_prop
      exact (ho.comp (hs.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_heightSat.comp (contDiff_snd.comp contDiff_snd)))))).contDiffAt
    det_pos := fun j q => by
      obtain ⟨δ, hδ, A, B, hd, hA, -, hB⟩ :=
        exists_hasFDerivAt_edgeBox (G := G) (up := up) hρ hs j q
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [det3_map, det3_map A, det3_map (fderiv ℝ ρ (satPoint q)), hA, one_mul]
      refine mul_pos ((G.bandMap_positive _).det_pos _ (bandOrient_mem hρ _ q))
        (mul_pos (hdet _) ?_)
      simp [det3, hB, hδ]
    injOn := fun j p hp q hq h => by
      have h' := (G.bandMap_positive _).injOn (bandOrient_mem hρ _ p) (bandOrient_mem hρ _ q) h
      have h'' : satPoint p = satPoint q := hinj (by
        cases hu : up ((Fintype.equivFin E).symm j) <;>
          simpa [hu, bandOrient, Prod.ext_iff] using h')
      simp only [satPoint, Prod.mk.injEq] at h''
      rw [(heightSat_values p.2.2).2 ⟨by linarith [hp.1.2.2.trans' (by norm_num : (-(1/8):ℝ) ≤ 0)],
        by linarith [show p.2.2 ≤ 1 from hp.2.2.2]⟩,
        (heightSat_values q.2.2).2 ⟨by linarith [show (0 : ℝ) ≤ q.2.2 from hq.1.2.2],
        by linarith [show q.2.2 ≤ 1 from hq.2.2.2]⟩] at h''
      exact Prod.ext h''.1 (Prod.ext h''.2.1 h''.2.2)
    disjoint := fun j j' hne => (G.bandMap_disjoint
      fun h => hne ((Fintype.equivFin E).symm.injective h)).mono
        ((image_subset_range _ _).trans (range_edgeBox_subset hρ j))
        ((image_subset_range _ _).trans (range_edgeBox_subset hρ j')) }
  outer e p top := by
    have hlev : (level top : ℝ) = 0 ∨ (level top : ℝ) = 1 := by cases top <;> simp [level]
    have htend : Tendsto (fun t : ℝ => level top - outward top * t) (𝓝 0) (𝓝 (level top)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [htend.eventually ((hface p top).and
      (Ioo_mem_nhds (show -(1 / 8) < level top by rcases hlev with h | h <;> rw [h] <;> norm_num)
        (show level top < 9 / 8 by rcases hlev with h | h <;> rw [h] <;> norm_num)))]
      with t ht
    set x := level top - outward top * t
    obtain ⟨⟨h1, h2⟩, hx⟩ := ht
    have hsat : satPoint (1 / 2, pos p, x) = (1 / 2, pos p, x) := by
      simp only [satPoint, (heightSat_values x).2 (Ioo_subset_Icc_self hx)]
    obtain ⟨δ, hδ, A, B, hd, -, hz, hB⟩ := exists_hasFDerivAt_edgeBox (G := G) (up := up) hρ hs
      (Fintype.equivFin E e) (1 / 2, pos p, x)
    refine ⟨?_, ?_⟩
    · rw [edgeBox, hsat, h1, Equiv.symm_apply_apply]
    · rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Equiv.symm_apply_apply, hsat, h1]
      rw [show B ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [hB], h2, hz]
  image_subset e := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨bandOrient (up e) (ρ (satPoint q)), ?_, by rw [edgeBox, Equiv.symm_apply_apply]⟩
    have hz : heightSat q.2.2 = q.2.2 := (heightSat_values q.2.2).2
      ⟨by linarith [show (0 : ℝ) ≤ q.2.2 from hq.1.2.2], by linarith [show q.2.2 ≤ 1 from hq.2.2.2]⟩
    obtain ⟨h1, h2, h3⟩ := hρ (satPoint q)
    simp only [satPoint, hz] at h1
    have h0 : (0 : ℝ) ≤ q.2.2 := hq.1.2.2
    have h0' : q.2.2 ≤ 1 := hq.2.2.2
    obtain ⟨h2a, h2b⟩ := h2
    obtain ⟨h3a, h3b⟩ := h3
    cases up e <;> simp only [bandOrient, cond_true, cond_false, satPoint, hz, mem_prod, mem_Icc,
        mem_Ioo] at h2a h2b h3a h3b ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end ThickGraph

end LatticeConjectures.Skein
