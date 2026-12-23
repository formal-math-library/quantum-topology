/-
A circle that is born below a strand.
-/
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links3.Knot.CobordismTangent
import Canon.Lemmas.Links3.Knot.CollarSlice
import Canon.Lemmas.Links3.Knot.StandardCritical
import Canon.Lemmas.Links3.LinkCobordism.MorseSlice

/-!
# A circle that is born below a strand

The cap is a surface in which a circle is born at the origin of space.  The unit circle round the
point `(1, 0, 1)` passes above this point.  In the union of the two all slices have a regular
projection except the one at the moment of the birth.

## Main definitions and results

* `Published3.LinkCobordism.strand`: the circle.
* `Published3.LinkCobordism.hasRegularProjectionOver_strand`: the slices of the union.
-/

noncomputable section

namespace Published3.LinkCobordism

open scoped Manifold ContDiff
open Set Diagram

/-- The circle `t ↦ (1 + cos t, sin t, 1)`. -/
def strand : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.unknot.translate !₂[1, 0, 1]

/-- The coordinates of the points of the circle. -/
theorem strand_apply (i : Fin 1) (s : ℝ) :
    strand i s = !₂[1 + Real.cos s, Real.sin s, 1] := by
  ext k
  fin_cases k
  exacts [add_comm _ _, add_zero _, zero_add _]

/-- The velocity of the circle. -/
theorem deriv_strand (i : Fin 1) (s : ℝ) : deriv (strand i) s = !₂[-Real.sin s, Real.cos s, 0] := by
  rw [show strand i = fun s => !₂[1 + Real.cos s, Real.sin s, 1] from funext (strand_apply i)]
  refine HasDerivAt.deriv (Knot.hasDerivAt_euclidean_iff.2 fun k => ?_)
  fin_cases k
  exacts [(Real.hasDerivAt_cos s).const_add 1, Real.hasDerivAt_sin s, hasDerivAt_const s 1]

/-- The circle stays above the cap. -/
theorem avoidsLink_strand : Knot.capCobordism.AvoidsLink strand := by
  intro p hp h
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
  have h1 : p.1 2 = 0 := hp.1
  rw [← hs, strand_apply] at h1
  exact one_ne_zero h1

/-- The birth of the circle in the cap, beside a link at rest, is a minimum of the time. -/
theorem hasMorseIndex_cap_beside {n : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Knot.capCobordism.AvoidsLink K) :
    HasMorseIndex (Knot.capCobordism.beside K h) (0, 1 / 2) 0 := by
  obtain ⟨V, φ, hφ, q, hq, hp⟩ := Knot.capCobordism.exists_chart' (0, 1 / 2)
    ((Knot.mem_capCobordism_half_iff 0).2 rfl)
  have hc := (Knot.cap_critical_iff hφ hq).2 hp
  have h1 := hφ.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
    (Knot.cap_critical_hessian hφ hq hc)
  exact HasMorseIndex.beside h ⟨V, φ, hφ, q, hq, hp, h1.1, h1.2.trans (by norm_num)⟩

/-- The circle passes above the origin. -/
theorem strand_over_zero : ∃ y ∈ strand.carrier, vertProj y = 0 := by
  refine ⟨strand 0 Real.pi, mem_iUnion.2 ⟨0, Real.pi, rfl⟩, ?_⟩
  rw [strand_apply]
  ext k
  fin_cases k <;> simp [vertProj]

variable {t : ℝ}

/-- The tangent planes of the union along the circle. -/
theorem mem_tangentConeAt_strand_iff (i : Fin 1) (s : ℝ) {w : EuclideanSpace ℝ (Fin 3) × ℝ} :
    w ∈ tangentConeAt ℝ (Knot.capCobordism.beside strand avoidsLink_strand).carrier
      (strand i s, t) ↔ ∃ a : ℝ, w.1 = a • deriv (strand i) s := by
  rw [← mem_tangentConeAt_cylinder_iff i s t, tangentConeAt_beside_right avoidsLink_strand
    (mem_iUnion.2 ⟨i, s, rfl⟩)]

/-- Tangent vectors of the union have no vertical component. -/
theorem apply_two_eq_zero_of_mem_sliceTangent {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ timeSlice (Knot.capCobordism.beside strand avoidsLink_strand) t)
    (hv : v ∈ sliceTangent (Knot.capCobordism.beside strand avoidsLink_strand) t x) : v 2 = 0 := by
  rcases hx with hx | hx
  · have h1 : (v, (0 : ℝ)) ∈ tangentConeAt ℝ Knot.capCarrier (x, t) :=
      tangentConeAt_beside avoidsLink_strand hx ▸ hv
    exact (eq_of_mem_tangentConeAt_cap hx h1).1
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    obtain rfl : strand i s = x := hs
    obtain ⟨a, ha⟩ := (mem_tangentConeAt_strand_iff i s).1 hv
    obtain rfl : v = a • deriv (strand i) s := ha
    rw [deriv_strand]
    simp

/-- Where the circle passes above a growing circle, the two projections cross transversally. -/
theorem planeDet_strand_ne_zero {x v w : EuclideanSpace ℝ (Fin 3)} (i : Fin 1) (s : ℝ)
    (hx : (x, t) ∈ Knot.capCarrier) (hp : vertProj x = vertProj (strand i s)) (ht : 1 / 2 < t)
    (hv : (v, (0 : ℝ)) ∈ tangentConeAt ℝ Knot.capCarrier (x, t)) (hv0 : v ≠ 0)
    (hw : ∃ a : ℝ, w = a • deriv (strand i) s) (hw0 : w ≠ 0) :
    planeDet (vertProj v) (vertProj w) ≠ 0 := by
  obtain ⟨a, rfl⟩ := hw
  obtain ⟨h2, h3⟩ := eq_of_mem_tangentConeAt_cap hx hv
  have hx0 : x 0 = 1 + Real.cos s := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hp
    rwa [strand_apply] at h
  have hx1 : x 1 = Real.sin s := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hp
    rwa [strand_apply] at h
  have hr : x 0 ^ 2 + x 1 ^ 2 = Knot.capProfile t := hx.2
  have h4 : Knot.capProfile t ≤ 2 := by
    rcases le_or_gt t 1 with h | h
    · exact Knot.capProfile_le_two h
    · rw [Knot.capProfile_of_ge (by linarith)]
      norm_num
  have h5 := Knot.capProfile_pos ht
  have hs := Real.sin_sq_add_cos_sq s
  simp only [mul_zero, hx0, hx1] at h3 hr
  have ha : a ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
  rw [deriv_strand]
  intro h0
  have h6 : a * (v 0 * Real.cos s + v 1 * Real.sin s) = 0 := by
    simp only [planeDet, vertProj] at h0
    simp at h0
    linarith
  have h7 : v 0 = 0 := by
    have := (mul_eq_zero.1 h6).resolve_left ha
    linarith
  have h8 : v 1 ≠ 0 := by
    intro h8
    refine hv0 ?_
    ext k
    fin_cases k
    exacts [h7, h8, h2]
  have h9 : Real.sin s = 0 := by
    rw [h7] at h3
    exact (mul_eq_zero.1 (by linarith : Real.sin s * v 1 = 0)).resolve_right h8
  rw [h9] at hs hr
  have h10 : (Real.cos s - 1) * (Real.cos s + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h10 with h11 | h11
  · nlinarith
  · nlinarith

/-- **The slices of the union have a regular projection over every region of the plane, except at
the time `1 / 2` over the origin**, where the circle is born below the strand. -/
theorem hasRegularProjectionOver_strand {U : Set (EuclideanSpace ℝ (Fin 2))}
    (h : t ≠ 1 / 2 ∨ 0 ∉ U) : HasRegularProjectionOver
      (Knot.capCobordism.beside strand avoidsLink_strand) t U := by
  have hlt : ∀ {x}, (x, t) ∈ Knot.capCarrier → vertProj x ∈ U → 1 / 2 < t := fun {x} hx hU => by
    rcases lt_trichotomy t (1 / 2) with h1 | rfl | h1
    · have h2 : x 0 ^ 2 + x 1 ^ 2 = Knot.capProfile t := hx.2
      nlinarith [Knot.capProfile_neg h1, sq_nonneg (x 0), sq_nonneg (x 1)]
    · obtain rfl : x = 0 := (Knot.mem_capCobordism_half_iff x).1 hx
      exact ((h.resolve_left fun h => h rfl) (vertProjL.map_zero ▸ hU)).elim
    · exact h1
  have hcap : ∀ {x v}, (x, t) ∈ Knot.capCarrier →
      v ∈ sliceTangent (Knot.capCobordism.beside strand avoidsLink_strand) t x →
        (v, (0 : ℝ)) ∈ tangentConeAt ℝ Knot.capCarrier (x, t) := fun hx hv =>
    tangentConeAt_beside avoidsLink_strand hx ▸ hv
  have hsame : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, x ≠ y → vertProj x = vertProj y → x 2 ≠ y 2 :=
    fun hne hp h2 => hne (eq_of_vertProj_eq_of_apply_two_eq hp h2)
  have hz : ∀ {x}, (x, t) ∈ Knot.capCarrier → x 2 = 0 := fun hx => hx.1
  have ho : ∀ {x}, x ∈ strand.carrier → x 2 = 1 := fun hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rw [strand_apply]
    rfl
  refine ⟨fun x hx hU => ?_, fun x hx _ v hv hv0 hp => hv0 ?_, fun x hx y hy hne hp hU =>
    ⟨hx, hy, hne, hp, fun v hv w hw hv0 hw0 => linearIndependent_of_planeDet_ne_zero ?_⟩,
    fun p _ => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨w, hw, hw0⟩ := exists_mem_tangentConeAt_cap hx (hlt hx hU)
      exact ⟨w, tangentConeAt_mono subset_union_left hw, hw0⟩
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(0, 1), (mem_tangentConeAt_strand_iff i s).2 ⟨0, by simp⟩, one_ne_zero⟩
  · exact eq_of_vertProj_eq_of_apply_two_eq (hp.trans vertProjL.map_zero.symm)
      (apply_two_eq_zero_of_mem_sliceTangent hx hv)
  · rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd ((hz hx).trans (hz hy).symm) (hsame hne hp)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact planeDet_strand_ne_zero i s hx hp (hlt hx hU) (hcap hx hv) hv0
        ((mem_tangentConeAt_strand_iff i s).1 hw) hw0
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      have h := planeDet_strand_ne_zero i s hy hp.symm (hlt hy (hp ▸ hU)) (hcap hy hw) hw0
        ((mem_tangentConeAt_strand_iff i s).1 hv) hv0
      intro h0
      refine h ?_
      simp only [planeDet] at h0 ⊢
      linarith
    · exact absurd ((ho hx).trans (ho hy).symm) (hsame hne hp)
  · refine (encard_le_encard (t := {!₂[p 0, p 1, 0], !₂[p 0, p 1, 1]}) ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
    rintro x ⟨hx, rfl⟩
    rcases hx with hx | hx
    · refine Or.inl ?_
      ext k
      fin_cases k
      exacts [rfl, rfl, hz hx]
    · refine Or.inr ?_
      ext k
      fin_cases k
      exacts [rfl, rfl, ho hx]

end Published3.LinkCobordism
