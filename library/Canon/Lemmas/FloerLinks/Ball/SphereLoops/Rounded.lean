/-
A lift of a drawn diagram, rounded by mollification, is a drawn link.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Chart

/-!
# Rounded lifts are drawn links

The mollification of a lift of a drawn diagram by a small bump is a link.  The diagram is drawn on
it by the product of the shears of the corners, which is the identity outside small discs about
them.

## Main results

* `FloerLinks.SphereLoops.Lifts.exists_rounded`: the drawn link.
-/

open Set Filter Topology AffineMap GlFoam FoamCat Knot
open Diagram (SameParam vertProj)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SphereLoops

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ} (φ : ContDiffBump (0 : ℝ))

/-- Two points of space have one vertical projection exactly if they have one shadow. -/
theorem vertProj_eq_iff {x y : Space} : vertProj x = vertProj y ↔ planeProj x = planeProj y := by
  simp [vertProj, planeProj]

/-- Vectors with independent shadows have independent vertical projections. -/
theorem linearIndependent_vertProj {x y : Space} (h : det2 (planeProj x) (planeProj y) ≠ 0) :
    LinearIndependent ℝ ![vertProj x, vertProj y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 : s * x 0 + t * y 0 = 0 := by simpa [vertProj] using congrArg (fun v => v 0) hst
  have h1 : s * x 1 + t * y 1 = 0 := by simpa [vertProj] using congrArg (fun v => v 1) hst
  simp only [det2, planeProj] at h
  exact ⟨(mul_eq_zero.1 (show s * (x 0 * y 1 - x 1 * y 0) = 0 by
      linear_combination y 1 * h0 - y 0 * h1)).resolve_right h,
    (mul_eq_zero.1 (show t * (x 0 * y 1 - x 1 * y 0) = 0 by
      linear_combination x 0 * h1 - x 1 * h0)).resolve_right h⟩

/-- A combination with weights adding to one of independent or equal vectors is not zero. -/
theorem combination_ne_zero {a b : ℝ × ℝ} (ha : a ≠ 0) (h : det2 a b ≠ 0 ∨ b = a) (μ : ℝ) :
    (1 / 2 : ℝ) • (a + b) + μ • ((1 / 2 : ℝ) • (b - a)) ≠ 0 := by
  rcases h with h | rfl
  · intro h0
    obtain ⟨h1, h2⟩ := corner_coordinates_of_eq h 1 μ
    rw [one_smul, h0] at h1
    simp [det2] at h1
  · simpa [← two_smul ℝ b, smul_smul] using ha

variable {φ} {ρ : ℝ} (hL : Lifts D P comp lo hi) (hsm : IsSmall D lo hi φ ρ)

include hsm hL

/-- The shadow of the rounding is immersed. -/
theorem Lifts.planeProj_deriv_ne_zero (i : Fin n) (θ : ℝ) :
    planeProj (deriv (mollify φ (P i)) θ) ≠ 0 := by
  set r := φ.rOut with hr
  have hr0 : 0 < r := φ.rOut_pos
  have hnode : ∀ (e : Fin D.numEdges) (x : ℝ), |x - lo e| ≤ 2 * r →
      planeProj (deriv (mollify φ (P (comp e))) x) ≠ 0 := by
    intro e x hx
    have hd : HasDerivAt (roundedAbs φ) (deriv (roundedAbs φ) (x - lo e)) (x - lo e) :=
      (((contDiff_mollify φ continuous_abs).differentiable (by simp)) _).hasDerivAt
    have hu : HasDerivAt (fun t => roundedAbs φ (t - lo e))
        (deriv (roundedAbs φ) (x - lo e)) x := hd.comp_sub_const x (lo e)
    have hid : HasDerivAt (fun t => t - lo e) 1 x := (hasDerivAt_id x).sub_const (lo e)
    have h := ((hid.smul_const
      ((1 / 2 : ℝ) • (spaceVel P comp lo hi (D.succEdge.symm e) +
        spaceVel P comp lo hi e))).const_add (P (comp e) (lo e))).add
      (hu.smul_const ((1 / 2 : ℝ) • (spaceVel P comp lo hi e -
        spaceVel P comp lo hi (D.succEdge.symm e))))
    have hev : ∀ᶠ t in 𝓝 x, |t - lo e| ≤ 3 * r :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (Iic_mem_nhds (show |x - lo e| < 3 * r from hx.trans_lt
            (mul_lt_mul_of_pos_right (by norm_num) hr0)))
    rw [(h.congr_of_eventuallyEq (hev.mono fun t (ht : |t - lo e| ≤ 3 * r) =>
      (hL.mollify_corner φ e (by linarith [hsm.length e])
        (by linarith [hsm.length (D.succEdge.symm e)])).trans rfl)).deriv]
    simp only [planeProj_add, planeProj_smul, planeProj_sub, hL.planeProj_spaceVel, one_smul]
    exact combination_ne_zero (hL.planeVel_ne_zero _) (hL.shear_hyp e) _
  obtain ⟨e, he, z, hz⟩ := hL.cover i θ
  subst he
  set x := θ + z * (2 * Real.pi) with hxdef
  have hper : ∀ (w : ℤ) (t : ℝ), deriv (mollify φ (P (comp e))) (t + w * (2 * Real.pi)) =
      deriv (mollify φ (P (comp e))) t := fun w t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t)
      (funext fun u => (hL.mollify_periodic φ (comp e)).int_mul w u)
  rw [← hper z θ, ← hxdef]
  rcases le_or_gt (x - lo e) (2 * r) with hnear | hfar
  · exact hnode e x (by rwa [abs_of_nonneg (sub_nonneg.2 hz.1)])
  rcases le_or_gt (hi e - x) (2 * r) with hnear | hfar'
  · obtain ⟨hc, w, hw⟩ := hL.next e _ (D.tail_succEdge e)
    rw [← hper w x, ← hc]
    refine hnode (D.succEdge e) _ ?_
    rw [hw, add_sub_add_right_eq_sub, abs_of_nonpos (sub_nonpos.2 hz.2)]
    linarith
  rw [(hL.hasDerivAt_mollify φ (θ := x) (z := 0) rfl
    (by simp only [Int.cast_zero, zero_mul, add_zero]; constructor <;> linarith)).deriv,
    hL.planeProj_spaceVel]
  exact hL.planeVel_ne_zero e

omit hsm in
/-- At the place of a crossing on one of its segments the rounding is the lift. -/
theorem Lifts.mollify_crossing {i : Fin n} {θ s : ℝ} {e : Fin D.numEdges}
    (hs : 2 * φ.rOut < s * (hi e - lo e) ∧ 2 * φ.rOut < (1 - s) * (hi e - lo e))
    (h : SameParam i (comp e) θ (lineMap (lo e) (hi e) s)) :
    mollify φ (P i) θ = lineMap (P (comp e) (lo e)) (P (comp e) (hi e)) s ∧
      deriv (mollify φ (P i)) θ = spaceVel P comp lo hi e := by
  obtain ⟨rfl, k, hk⟩ := h
  have hθ : θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = lineMap (lo e) (hi e) s := by
    push_cast; linarith
  have hm : θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) ∈ Ioo (lo e + φ.rOut) (hi e - φ.rOut) := by
    rw [hθ, lineMap_apply_ring']
    constructor <;> linarith [hs.1, hs.2, φ.rOut_pos]
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by
    have hl := sub_pos.2 (hL.lt e)
    constructor <;> nlinarith [hs.1, hs.2, φ.rOut_pos]
  exact ⟨by rw [hL.mollify_apply_eq φ rfl (Ioo_subset_Icc_self hm), hL.apply_rep rfl hθ,
    hL.affine e s hs01], (hL.hasDerivAt_mollify φ rfl hm).deriv⟩

omit hsm in
/-- Two parameters of the rounding with one shadow are one point of the circles, or are at a
crossing, one on each segment. -/
theorem Lifts.rounded_double {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : ∀ i θ, h (planeProj (P i θ)) = planeProj (mollify φ (P i) θ))
    {i j : Fin n} {θ η : ℝ}
    (heq : planeProj (mollify φ (P i) θ) = planeProj (mollify φ (P j) η)) :
    SameParam i j θ η ∨ ∃ c s s', s ∈ Icc (0 : ℝ) 1 ∧ s' ∈ Icc (0 : ℝ) 1 ∧
      lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
        lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' ∧
      planeProj (P i θ) = lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s ∧
      (SameParam i (comp (D.overEdge c)) θ (lineMap (lo (D.overEdge c)) (hi (D.overEdge c)) s) ∧
          SameParam j (comp (D.underEdge c)) η
            (lineMap (lo (D.underEdge c)) (hi (D.underEdge c)) s') ∨
        SameParam j (comp (D.overEdge c)) η (lineMap (lo (D.overEdge c)) (hi (D.overEdge c)) s) ∧
          SameParam i (comp (D.underEdge c)) θ
            (lineMap (lo (D.underEdge c)) (hi (D.underEdge c)) s')) := by
  rw [← hh, ← hh] at heq
  have heq' := h.injective heq
  refine (hL.crossing_or_sameParam heq').imp id ?_
  rintro ⟨c, s, hs, s', hs', hst, hrole⟩
  refine ⟨c, s, s', hs, hs', hst, ?_, hrole⟩
  have hval : ∀ {k : Fin n} {t : ℝ} {e : Fin D.numEdges} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      SameParam k (comp e) t (lineMap (lo e) (hi e) u) →
      planeProj (P k t) = lineMap (D.tail e) (D.head e) u := by
    rintro k t e u hu ⟨rfl, m, hm⟩
    rw [hL.apply_rep rfl (show t + ((-m : ℤ) : ℝ) * (2 * Real.pi) = lineMap (lo e) (hi e) u by
      push_cast; linarith), hL.planeProj_apply e hu]
  rcases hrole with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hval hs h1
  · exact heq'.trans (hval hs h1)

/-- **A small rounding is a link with the diagram drawn on it.** -/
theorem Lifts.exists_rounded_of_isSmall :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∀ i θ, L i θ = mollify φ (P i) θ) ∧ Draws D L h ∧
      ∀ x, h x = x + ∑ e, edgeShift D lo hi φ e x := by
  classical
  choose g hg using fun e => exists_cornerShear φ (V := D.tail e) (hL.shear_hyp e)
  obtain ⟨h, hiso, hx⟩ := exists_shears g (edgeShift D lo hi φ) hg hsm.eq_of_shift_ne_zero
    Finset.univ
  have hh : ∀ i θ, h (planeProj (P i θ)) = planeProj (mollify φ (P i) θ) := fun i θ => by
    rw [hx, hL.shift_planeProj hsm]
  have hinj : ∀ i j s t, mollify φ (P i) s = mollify φ (P j) t → SameParam i j s t := by
    intro i j s t heq
    refine (hL.rounded_double hh (congrArg planeProj heq)).resolve_right ?_
    rintro ⟨c, u, u', hu, hu', hst, -, hrole⟩
    obtain ⟨m1, m2⟩ := hsm.crossing c u hu u' hu' hst
    have hz := hL.over c u hu u' hu' hst
    rcases hrole with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [← (hL.mollify_crossing m1 a).1, ← (hL.mollify_crossing m2 b).1, heq] at hz <;>
      exact lt_irrefl _ hz
  let L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (fun i => mollify φ (P i))
      (fun i => contDiff_mollify φ (hL.continuous i))
      (fun i => hL.mollify_periodic φ i)
      (fun i t h0 => hL.planeProj_deriv_ne_zero hsm i t (by rw [h0]; simp [planeProj])) hinj
  have hLi : ∀ i, (L i : ℝ → EuclideanSpace ℝ (Fin 3)) = mollify φ (P i) := fun i => rfl
  have himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := fun i t h0 => by
    refine hL.planeProj_deriv_ne_zero hsm i t (?_ : _ = (0 : ℝ × ℝ))
    have h1 := vertProj_eq_iff (x := deriv (L i) t) (y := 0)
    rw [h0, show vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 by simp [vertProj]] at h1
    rw [← hLi, h1.1 rfl]
    simp [planeProj]
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
    intro i j s t heq hne
    obtain ⟨c, u, u', hu, hu', hst, -, hrole⟩ :=
      (hL.rounded_double hh (vertProj_eq_iff.1 heq)).resolve_left hne
    obtain ⟨m1, m2⟩ := hsm.crossing c u hu u' hu' hst
    refine linearIndependent_vertProj ?_
    rw [hLi, hLi]
    have hc := (D.crosses c).1
    rcases hrole with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [(hL.mollify_crossing m1 a).2, (hL.mollify_crossing m2 b).2,
        hL.planeProj_spaceVel, hL.planeProj_spaceVel, planeVel, planeVel]
    all_goals
      intro h0
      apply hc
      have ho := inv_ne_zero (sub_pos.2 (hL.lt (D.overEdge c))).ne'
      have hun := inv_ne_zero (sub_pos.2 (hL.lt (D.underEdge c))).ne'
      refine mul_left_cancel₀ (mul_ne_zero ho hun) ?_
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
      first
        | linear_combination h0
        | linear_combination -h0
  have htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
    intro i j k s t u e₁ e₂
    rcases hL.rounded_double hh (vertProj_eq_iff.1 e₁) with h₁ | ⟨c, a, a', ha, ha', hst, hp, hr⟩
    · exact Or.inl h₁
    rcases hL.rounded_double hh (vertProj_eq_iff.1 (e₁.trans e₂)) with
      h₂ | ⟨c', b, b', hb, hb', hst', hp', hr'⟩
    · exact Or.inr (Or.inr h₂)
    have hmem : ∀ (c : Fin D.numCrossings) (a a' : ℝ), a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 →
        lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) a =
          lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) a' →
        Placement.IsCrossPoint D c (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) a) :=
      fun c a a' ha ha' he =>
        ⟨by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ha,
          by rw [he, segment_eq_image_lineMap]; exact mem_image_of_mem _ ha'⟩
    obtain rfl := Placement.crossPoint_injective (hmem c a a' ha ha' hst)
      (hp.symm.trans hp' ▸ hmem c' b b' hb hb' hst')
    obtain ⟨q, -, q', -, -, huniq⟩ := exists_crossParams c
    obtain ⟨rfl, rfl⟩ := huniq a ha a' ha' hst
    obtain ⟨rfl, rfl⟩ := huniq b hb b' hb' hst'
    rcases hr with ⟨iO, jU⟩ | ⟨jO, iU⟩ <;> rcases hr' with ⟨iO', kU⟩ | ⟨kO, iU'⟩
    · exact Or.inr (Or.inl (jU.trans kU.symm))
    · exact Or.inr (Or.inr (iO.trans kO.symm))
    · exact Or.inr (Or.inr (iU.trans kU.symm))
    · exact Or.inr (Or.inl (jO.trans kO.symm))
  refine ⟨L, h, fun _ _ => rfl, ⟨hiso,
    ⟨Diagram.PlaneDiagram.ofLink L himm htrans htriple,
      Diagram.PlaneDiagram.isProjectionOf_ofLink L himm htrans htriple⟩,
    comp, fun e s => lineMap (lo e) (hi e) s, fun e => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hx⟩
  · exact lineMap_continuous.continuousOn
  · intro a _ b _ hab
    simp only [lineMap_apply_ring']
    nlinarith [hL.lt e]
  · intro s hs
    rw [hLi, ← hh, hL.planeProj_apply e hs]
  · intro e e' he
    obtain ⟨hc, z, hz⟩ := hL.next e e' he
    simp only [lineMap_apply_zero, lineMap_apply_one, hc, hz]
    exact (L.periodic _).int_mul z _
  · intro i θ
    obtain ⟨e, s, hs, he, z, hz⟩ := hL.exists_rep i θ
    refine ⟨e, s, Ico_subset_Icc_self hs, ?_⟩
    show L i θ = L (comp e) (lineMap (lo e) (hi e) s)
    rw [← hz, he]
    exact ((L.periodic i).int_mul z θ).symm
  · intro c s hs s' hs' hst
    obtain ⟨m1, m2⟩ := hsm.crossing c s hs s' hs' hst
    rw [hLi, hLi, (hL.mollify_crossing m1 ⟨rfl, 0, by simp⟩).1,
      (hL.mollify_crossing m2 ⟨rfl, 0, by simp⟩).1]
    exact hL.over c s hs s' hs' hst

omit hsm

/-- **Rounded lifts.**  For every radius `ρ` and every small enough bump the mollified lift is a
link, and the diagram is drawn on it by the product of the shears of the corners, each of which
rests further than `ρ` from its corner and none of which reaches another disc. -/
theorem Lifts.exists_rounded (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < δ →
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∀ i θ, L i θ = mollify φ (P i) θ) ∧ Draws D L h ∧
        (∀ x, h x = x + ∑ e, edgeShift D lo hi φ e x) ∧
        (∀ e x, ρ ≤ dist x (D.tail e) → edgeShift D lo hi φ e x = 0) ∧
        ∀ x, (∀ e, ρ ≤ dist x (D.tail e)) → h x = x := by
  classical
  obtain ⟨ρ₀, hρ₀, hclear⟩ := exists_clearance D
  set ρ' := min ρ ρ₀
  have hρ' : 0 < ρ' := lt_min hρ hρ₀
  choose σ hσ σ' hσ' hσe huniq using fun c => exists_crossParams (D := D) c
  have hle : ∀ (c : ℝ) {b : ℝ}, 0 < b → ∀ᶠ d in 𝓝[>] (0 : ℝ), c * d < b := fun c b hb => by
    have hc : Tendsto (fun d => c * d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hc.eventually (Iio_mem_nhds hb)
  have hl : ∀ e, 0 < hi e - lo e := fun e => sub_pos.2 (hL.lt e)
  obtain ⟨δ, ⟨hlen, hspeed, hcross⟩, hδ⟩ :=
    (((eventually_all.2 fun e => hle 4 (hl e)).and
      ((eventually_all.2 fun e => hle
          (3 * (‖planeVel D lo hi (D.succEdge.symm e)‖ + ‖planeVel D lo hi e‖)) hρ').and
        (eventually_all.2 fun c : Fin D.numCrossings =>
          ((hle 2 (mul_pos (hσ c).1 (hl (D.overEdge c)))).and
            (hle 2 (mul_pos (sub_pos.2 (hσ c).2) (hl (D.overEdge c))))).and
          ((hle 2 (mul_pos (hσ' c).1 (hl (D.underEdge c)))).and
            (hle 2 (mul_pos (sub_pos.2 (hσ' c).2) (hl (D.underEdge c)))))))).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  have hr := φ.rOut_pos
  have hsm : IsSmall D lo hi φ ρ' := by
    refine ⟨fun e => (mul_le_mul_of_nonneg_left hφ.le (by norm_num)).trans (hlen e).le, fun c s hs
        s' hs' hst => ?_, fun e x hx => ?_,
      fun e f x hx => ?_⟩
    · obtain ⟨rfl, rfl⟩ := huniq c s hs s' hs' hst
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcross c
      exact ⟨⟨(mul_le_mul_of_nonneg_left hφ.le zero_le_two).trans_lt h1,
          (mul_le_mul_of_nonneg_left hφ.le zero_le_two).trans_lt h2⟩,
          (mul_le_mul_of_nonneg_left hφ.le zero_le_two).trans_lt h3,
          (mul_le_mul_of_nonneg_left hφ.le zero_le_two).trans_lt h4⟩
    · refine cornerShift_eq_zero φ (hL.shear_hyp e) (le_trans ?_ hx)
      have h0 : 0 ≤ ‖planeVel D lo hi (D.succEdge.symm e)‖ + ‖planeVel D lo hi e‖ := by positivity
      nlinarith [hspeed e]
    · obtain ⟨h1, h2⟩ := hclear e f x (hx.trans_le (min_le_right _ _))
      exact ⟨fun h => (min_le_right _ _).trans (h1 h), h2⟩
  obtain ⟨L, h, hval, hdraws, hx⟩ := hL.exists_rounded_of_isSmall hsm
  refine ⟨L, h, hval, hdraws, hx, fun e x he => hsm.rest e x ((min_le_left _ _).trans he),
    fun x hfar => ?_⟩
  rw [hx, Finset.sum_eq_zero fun e _ => hsm.rest e x ((min_le_left _ _).trans (hfar e)), add_zero]

end FloerLinks.SphereLoops
