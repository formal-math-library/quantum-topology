/-
The site vectors of the net and the horoballs, and the nearest of them at each point.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Covering

/-!
# Nearest sites

The sites are the points of the net and the null vectors of the horoballs. A horoball is nearest
only inside itself. Outside the tubes the nearest point of the net is within one step, near the
border of a tube within three, and deep in a tube it lies in the band of the tube.

## Main results

* `Hyperbolic.ThickTriangulation.ThickNet.Site`: the sites.
* `ThickNet.inHoroball_of_isLeast`, `dist_lt_of_isLeast`, `inBand_of_isLeast_of_deep`: the nearest
  sites.
-/

noncomputable section

open Matrix MatrixGroups Set

namespace Hyperbolic.ThickTriangulation.ThickNet

open SiteCells

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving)

/-- The vectors of the net and of the horoballs. -/
def siteVectors : Set Space :=
  ofPoint '' Nt.carrier ∪
    {v | ∃ P, (transPart S.matrixGroup P).Nonempty ∧ v = K.cuspVector S.matrixGroup P}

/-- The sites: the orbit of the vectors of the net and of the horoballs. -/
abbrev Site : Type :=
  Orbit (S.linearAction hΓ) (Subtype.val : Nt.siteVectors → Space)

/-- The group preserves the site vectors. -/
theorem linearAction_mem_siteVectors (γ : S.Γ) {v : Space} (hv : v ∈ Nt.siteVectors) :
    S.linearAction hΓ γ v ∈ Nt.siteVectors := by
  rcases hv with ⟨q, hq, rfl⟩ | ⟨P, hP, rfl⟩
  · exact .inl ⟨_, Nt.invariant γ γ.2 q hq, (S.linearAction_ofPoint hΓ γ q).symm⟩
  · obtain ⟨A, hA, -, he⟩ := CompleteStructure.exists_linearAction_eq hΓ γ
    rw [he]
    exact .inr ⟨P * A⁻¹, by rwa [transPart_mul_mem (S.matrixGroup.inv_mem hA)],
      K.congruence_cuspVector hA P⟩

/-- The vector of a site is a site vector. -/
theorem vec_mem_siteVectors (a : Nt.Site hΓ) : a.vec ∈ Nt.siteVectors := by
  obtain ⟨γ, ⟨v, hv⟩, rfl⟩ := a.exists_of_eq
  exact Nt.linearAction_mem_siteVectors hΓ γ hv

/-- Each site vector is the vector of a site. -/
theorem exists_vec_eq {v : Space} (hv : v ∈ Nt.siteVectors) : ∃ a : Nt.Site hΓ, a.vec = v :=
  ⟨Orbit.of 1 ⟨v, hv⟩, by simp [Orbit.of, Orbit.vec]⟩

/-- The site is nearest at the point. -/
def IsLeast (p : UpperHalfSpace) (a : Nt.Site hΓ) : Prop :=
  ∀ b : Nt.Site hΓ, polar a.vec (ofPoint p) ≤ polar b.vec (ofPoint p)

/-- A nearest site is at least as near as a point of the net. -/
theorem value_lt_of_dist_lt {p q : UpperHalfSpace} {a : Nt.Site hΓ} (ha : Nt.IsLeast hΓ p a)
    (hq : q ∈ Nt.carrier) {s : ℝ} (h : dist p q < s) :
    polar a.vec (ofPoint p) < 2 * Real.cosh s := by
  obtain ⟨b, hb⟩ := Nt.exists_vec_eq hΓ (.inl ⟨q, hq, rfl⟩)
  refine (ha b).trans_lt ?_
  rw [hb, polar_ofPoint, dist_comm]
  have : |dist p q| < |s| := by
    rwa [abs_of_nonneg dist_nonneg, abs_of_pos (dist_nonneg.trans_lt h)]
  linarith [Real.cosh_lt_cosh.2 this]

/-- A value below `2 cosh s` at a point site is a distance below `s`. -/
theorem dist_lt_of_value_lt {p q : UpperHalfSpace} {v : Space} (hv : v = ofPoint q) {s : ℝ}
    (hs : 0 ≤ s) (h : polar v (ofPoint p) < 2 * Real.cosh s) : dist p q < s := by
  rw [hv, polar_ofPoint, dist_comm] at h
  have := Real.cosh_lt_cosh.1 (show Real.cosh (dist p q) < Real.cosh s by linarith)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hs] at this

include hΓ in
/-- A point in the tube of a frame is nearest to something nearer than a bound. -/
theorem value_lt_of_inTube {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P) {p : UpperHalfSpace}
    (hp : InTube S.matrixGroup K.E P p) {a : Nt.Site hΓ} (ha : Nt.IsLeast hΓ p a) :
    (axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 4 * K.δ ∧ polar a.vec (ofPoint p) <
        2 * Real.cosh (tubeDepth S.matrixGroup K.E P - 2 * K.δ - axisDist (P • p))) ∨
      (tubeDepth S.matrixGroup K.E P - 4 * K.δ < axisDist (P • p) ∧
        polar a.vec (ofPoint p) < 2 * Real.cosh (3 * K.δ) ∧
        (axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 2 * K.δ →
          polar a.vec (ofPoint p) < 2 * Real.cosh K.δ)) := by
  rcases le_or_gt (axisDist (P • p)) (tubeDepth S.matrixGroup K.E P - 4 * K.δ) with h | h
  · obtain ⟨q, hq, -, hd⟩ := Nt.exists_band_near hΓ hP (p := p) (by linarith [K.δ_pos])
    exact .inl ⟨h, Nt.value_lt_of_dist_lt hΓ ha hq hd⟩
  · obtain ⟨q, hq, hd, hd'⟩ := Nt.exists_near_layer hP hp h.le
    exact .inr ⟨h, Nt.value_lt_of_dist_lt hΓ ha hq hd,
      fun hle => Nt.value_lt_of_dist_lt hΓ ha hq (hd' hle)⟩

/-- Outside the tubes the nearest value is below `2 cosh δ`. -/
theorem value_lt_of_outside {p : UpperHalfSpace} (hp : OutsideTubes S.matrixGroup K.E p)
    {a : Nt.Site hΓ} (ha : Nt.IsLeast hΓ p a) :
    polar a.vec (ofPoint p) < 2 * Real.cosh K.δ := by
  rcases Nt.exists_near_outside hp with ⟨P, hP⟩ | ⟨q, hq, hd⟩
  · obtain ⟨b, hb⟩ := Nt.exists_vec_eq hΓ (.inr ⟨P, hP.1, rfl⟩)
    exact (ha b).trans_lt (hb ▸ (K.inHoroball_iff hP.1).1 hP)
  · exact Nt.value_lt_of_dist_lt hΓ ha hq hd

/-- The hyperbolic cosine grows at most exponentially from its value. -/
theorem cosh_le_cosh_mul_exp {s : ℝ} (hs : 0 ≤ s) :
    2 * Real.cosh s ≤ 2 * Real.cosh K.δ * Real.exp s := by
  have h1 := Real.cosh_add_sinh s
  have h2 := Real.sinh_nonneg_iff.2 hs
  have h3 := Real.one_le_cosh K.δ
  nlinarith [Real.exp_pos s]

include hΓ in
/-- **A horoball is nearest only inside itself**, which is outside the tubes. -/
theorem inHoroball_of_isLeast {p : UpperHalfSpace} {a : Nt.Site hΓ} (ha : Nt.IsLeast hΓ p a)
    {P : SL(2, ℂ)} (hP : (transPart S.matrixGroup P).Nonempty) (hv : a.vec = K.cuspVector S.matrixGroup P) :
    InHoroball S.matrixGroup K.E P p ∧ OutsideTubes S.matrixGroup K.E p := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  have hout : OutsideTubes S.matrixGroup K.E p := fun Q hQ hp => by
    have hδ := K.δ_le
    have hδ0 := K.δ_pos
    have hnear : ∀ s, 0 ≤ s → polar a.vec (ofPoint p) < 2 * Real.cosh s →
        ∃ q, InHoroball S.matrixGroup K.E P q ∧ dist p q ≤ s + K.δ := fun s hs h =>
      K.exists_inHoroball_near hP hs K.δ_pos
        (hv ▸ h.le.trans (cosh_le_cosh_mul_exp hs))
    rcases Nt.value_lt_of_inTube hΓ hQ hp ha with ⟨hdeep, h⟩ | ⟨-, h, -⟩
    · obtain ⟨q, hq, hd⟩ := hnear _ (by linarith) h
      have h1 := abs_le.1 (abs_axisDist_sub_le (Q • p) (Q • q))
      rw [dist_smul] at h1
      have hin : InTube S.matrixGroup K.E Q q := inTube_iff.2 (by linarith)
      have := K.not_near_horoball hH hin hq
      simp at this
      linarith
    · obtain ⟨q, hq, hd⟩ := hnear _ (by linarith) h
      linarith [K.not_near_horoball hH hp hq]
  exact ⟨(K.inHoroball_iff hP).2 (hv ▸ Nt.value_lt_of_outside hΓ hout ha), hout⟩

include hΓ in
/-- **The nearest point of the net, off the deep parts of the tubes.** -/
theorem dist_lt_of_isLeast {p q : UpperHalfSpace} {a : Nt.Site hΓ} (ha : Nt.IsLeast hΓ p a)
    (hv : a.vec = ofPoint q) :
    (OutsideTubes S.matrixGroup K.E p → dist p q < K.δ) ∧
      ∀ P, IsTube S.matrixGroup K.E P → InTube S.matrixGroup K.E P p →
        tubeDepth S.matrixGroup K.E P - 4 * K.δ < axisDist (P • p) →
        dist p q < 3 * K.δ ∧
          (axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 2 * K.δ → dist p q < K.δ) := by
  refine ⟨fun hout => dist_lt_of_value_lt hv K.δ_pos.le (Nt.value_lt_of_outside hΓ hout ha),
    fun P hP hp hlow => ?_⟩
  rcases Nt.value_lt_of_inTube hΓ hP hp ha with ⟨hdeep, -⟩ | ⟨-, h, h'⟩
  · linarith
  · exact ⟨dist_lt_of_value_lt hv (by linarith [K.δ_pos]) h,
      fun hle => dist_lt_of_value_lt hv K.δ_pos.le (h' hle)⟩

include hΓ in
/-- **Deep in a tube the nearest site is in its band.** -/
theorem inBand_of_isLeast_of_deep {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P) {p : UpperHalfSpace}
    (hp : InTube S.matrixGroup K.E P p)
    (hdeep : axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 4 * K.δ) {a : Nt.Site hΓ}
    (ha : Nt.IsLeast hΓ p a) :
    ∃ q ∈ Nt.carrier, a.vec = ofPoint q ∧ InBand S.matrixGroup K.E K.δ P q := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨Q, hQ, hv⟩
  · refine ⟨q, hq, hv.symm, ?_⟩
    rcases Nt.value_lt_of_inTube hΓ hP hp ha with ⟨-, h⟩ | ⟨hlow, -⟩
    · have hd := dist_lt_of_value_lt hv.symm (by linarith [K.δ_pos]) h
      have h1 := abs_le.1 (abs_axisDist_sub_le (P • p) (P • q))
      rw [dist_smul] at h1
      have hin : InTube S.matrixGroup K.E P q := inTube_iff.2 (by linarith [K.δ_pos])
      exact (Nt.inBand_or_outside hΓ hP hq hin (by simp)).resolve_right fun h' => h' P hP hin
    · linarith
  · exact absurd hp ((Nt.inHoroball_of_isLeast hΓ ha hQ hv).2 P hP)

include hΓ in
/-- **A nearest band site puts the point in a tube.** -/
theorem exists_inTube_of_isLeast {p q : UpperHalfSpace} {a : Nt.Site hΓ}
    (ha : Nt.IsLeast hΓ p a) (hv : a.vec = ofPoint q)
    (hq : ¬ OutsideTubes S.matrixGroup K.E q) (hqN : q ∈ Nt.carrier) :
    ∃ P, IsTube S.matrixGroup K.E P ∧ InTube S.matrixGroup K.E P p := by
  by_contra! hno
  have hout : OutsideTubes S.matrixGroup K.E p := hno
  rcases Nt.subset hqN with ⟨h, -⟩ | ⟨P, hP⟩
  · exact hq h
  · have hd := (Nt.dist_lt_of_isLeast hΓ ha hv).1 hout
    have h1 := abs_le.1 (abs_axisDist_sub_le (P • p) (P • q))
    rw [dist_smul] at h1
    exact hno P hP.1 (inTube_iff.2 (by linarith [hP.2.2, K.δ_pos]))

end Hyperbolic.ThickTriangulation.ThickNet
