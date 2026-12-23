/-
The mirror of the cell code of a pointed Heegaard diagram is a cell code of the same diagram.
-/
import Canon.Lemmas.HeegaardFloer.MirrorCode
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The mirror code of a diagram

A cell code is read off a pointed diagram with a chart of the surface at every crossing, in which
the lower circles are the real axis and the upper circles the imaginary axis.  The complex
conjugates of these charts are charts of the same kind, for the other orientation of the surface
near the crossings.  Read with them, the diagram has the mirror code: the end `j` at a crossing
becomes the end `-j`, the corner `j` becomes the corner `-j - 1`, and the arc of an end, run
backwards and pushed off to its other side, is the arc of the other end.

## Main results

* `HeegaardFloer.IsCellCode.mirror`, `HeegaardFloer.isCellCode_mirror_iff`: a diagram has a code
  exactly when it has the mirror code.
-/

open Set Function

namespace HeegaardFloer

/-- Complex conjugation as a homeomorphism of the plane. -/
def conjHomeomorph : ℂ ≃ₜ ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  continuous_toFun := Complex.continuous_conj
  continuous_invFun := Complex.continuous_conj

/-- Complex conjugation maps the quarter `-j - 1` of the unit disc onto the quarter `j`. -/
theorem conj_mem_sector_iff (j : ZMod 4) (z : ℂ) :
    (starRingEnd ℂ) z ∈ sector j ↔ z ∈ sector (-j - 1) := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have e0 : (-0 - 1 : ZMod 4) = 3 := by decide
  have e1 : (-1 - 1 : ZMod 4) = 2 := by decide
  have e2 : (-2 - 1 : ZMod 4) = 1 := by decide
  have e3 : (-3 - 1 : ZMod 4) = 0 := by decide
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · rw [e0]
    simp [sector, h3, pow_succ, and_comm]
  · rw [e1]
    simp [sector, h1, h2, pow_two, and_comm]
  · rw [e2]
    simp [sector, h1, h2, pow_two, and_comm]
  · rw [e3]
    simp [sector, h3, pow_succ, and_comm]

/-- Complex conjugation maps the direction `i ^ j` to the direction `i ^ (-j)`. -/
theorem conj_I_pow_val (j : ZMod 4) :
    (starRingEnd ℂ) (Complex.I ^ j.val) = Complex.I ^ (-j).val := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have e1 : (-1 : ZMod 4) = 3 := by decide
  have e2 : (-2 : ZMod 4) = 2 := by decide
  have e3 : (-3 : ZMod 4) = 1 := by decide
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · simp
  · rw [e1, h1, h3]
    simp [pow_succ]
  · rw [e2, h2]
    simp [pow_two]
  · rw [e3, h1, h3]
    simp [pow_succ]

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y}

/-- The chart `c` followed by complex conjugation. -/
noncomputable def mirrorChart (c : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S ℂ :=
  c.transHomeomorph conjHomeomorph

/-- The inverse of the conjugate chart is the inverse of the chart after conjugation. -/
theorem mirrorChart_symm_apply (c : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    (mirrorChart c).symm z = c.symm ((starRingEnd ℂ) z) := rfl

/-- The conjugate of a chart onto the open unit disc is a chart onto the open unit disc. -/
theorem mirrorChart_target (c : OpenPartialHomeomorph S ℂ) (h : c.target = Metric.ball 0 1) :
    (mirrorChart c).target = Metric.ball 0 1 := by
  ext z
  change (starRingEnd ℂ) z ∈ c.target ↔ _
  rw [h, mem_ball_zero_iff, mem_ball_zero_iff, Complex.norm_conj]

/-- The corner `j` of the conjugate chart is the corner `-j - 1` of the chart. -/
theorem cornerSet_mirrorChart (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) :
    cornerSet (mirrorChart c) j = cornerSet c (-j - 1) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(starRingEnd ℂ) z, ?_, rfl⟩
    rw [← conj_mem_sector_iff, Complex.conj_conj]
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(starRingEnd ℂ) z, (conj_mem_sector_iff j _).2 hz, ?_⟩
    simp [mirrorChart_symm_apply]

variable {m g : ℕ}

/-- The axes of the conjugate chart are those of the chart. -/
theorem mirrorChart_axes {A B : Set Y} {c : OpenPartialHomeomorph S ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (((c.symm z : S) : Y) ∈ A ↔ z.im = 0) ∧ (((c.symm z : S) : Y) ∈ B ↔ z.re = 0))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((((mirrorChart c).symm z : S) : Y) ∈ A ↔ z.im = 0) ∧
      ((((mirrorChart c).symm z : S) : Y) ∈ B ↔ z.re = 0) := by
  obtain ⟨ha, hb⟩ := h _ (show (starRingEnd ℂ) z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)
  rw [mirrorChart_symm_apply]
  exact ⟨ha.trans (by simp), hb.trans (by simp)⟩

/-- The conjugate charts induce one orientation. -/
theorem AreCoherentlyOriented.mirror {c : Fin m → OpenPartialHomeomorph S ℂ}
    (h : AreCoherentlyOriented c) : AreCoherentlyOriented fun p => mirrorChart (c p) := by
  intro p q
  obtain ⟨k, hk, hmem, hends⟩ := h p q
  have hball : MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) := fun z hz => by
    simpa using hz
  refine ⟨fun t z => k t ((starRingEnd ℂ) z), hk.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun v : ℝ × ℂ => (v.1, (starRingEnd ℂ) v.2))) fun v hv => ⟨hv.1, hball hv.2⟩,
    fun t ht => ⟨(hmem t ht).1.comp (RingHom.injective _).injOn hball, (hmem t ht).2.comp hball⟩,
    fun z hz => ?_⟩
  rw [mirrorChart_symm_apply, mirrorChart_symm_apply]
  exact hends _ (hball hz)

/-- A code read off a pointed diagram with charts at the crossings gives, with the conjugate
charts, the mirror code of the same diagram. -/
theorem IsCellCode.mirror {a b : Fin g × Circle → Y} {w : Y}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (h : IsCellCode S a b w edge circ P) :
    IsCellCode S a b w (mirrorEdge edge) circ (mirrorBase P) := by
  obtain ⟨pt, c, hpt, hcirc, hchart, hcoh, hedge, ⟨hw, hP⟩, hdisc, hcorner⟩ := h
  have hinv : ∀ d, edge (edge d) = d := fun d => (hedge d).1
  have hcs : ∀ d : Fin m × ZMod 4, cornerSet (mirrorChart (c d.1)) d.2 =
      cornerSet (c (mirrorCorner d).1) (mirrorCorner d).2 := fun d =>
    cornerSet_mirrorChart (c d.1) d.2
  refine ⟨pt, fun p => mirrorChart (c p), hpt, hcirc, fun p => ⟨?_, ?_, fun z hz => ?_⟩,
    fun p q => ?_, fun d' => ⟨mirrorEdge_involutive hinv d', ?_, ?_⟩, ⟨hw, fun d' => ?_⟩, fun d' hd' => ?_,
    fun y hy hwy => ?_⟩
  · exact mirrorChart_target _ (hchart p).1
  · rw [mirrorChart_symm_apply, map_zero]
    exact (hchart p).2.1
  · exact mirrorChart_axes (hchart p).2.2 hz
  · exact hcoh.mirror p q
  · intro h'
    have h1 : edge (mirrorEnd d') = mirrorEnd d' := by
      have h2 := congrArg mirrorEnd h'
      rwa [mirrorEdge, mirrorEnd_mirrorEnd] at h2
    exact (hedge (mirrorEnd d')).2.1 h1
  · -- the arc of the end `d'` of the mirror is the arc of the code at the other end, run backwards
    have hd : edge (edge (mirrorEnd d')) = mirrorEnd d' := hinv _
    obtain ⟨h₀, hcont, h00, h10, harc, ⟨ε₀, hε₀, hnear0⟩, ⟨ε₁, hε₁, hnear1⟩, hpush⟩ :=
      (hedge (edge (mirrorEnd d'))).2.2
    rw [hd] at h10 hnear1
    refine ⟨fun t s => h₀ (1 - t) s, ?_, ?_, ?_, fun t ht => ?_, ⟨ε₁, hε₁, fun t ht => ?_⟩,
      ⟨ε₀, hε₀, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · have hmaps : MapsTo (fun q : ℝ × ℝ => (1 - q.1, q.2)) (Icc 0 1 ×ˢ Icc 0 1)
          (Icc 0 1 ×ˢ Icc 0 1) := by
        rintro ⟨t, s⟩ ⟨ht, hs⟩
        exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩
      exact hcont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (1 - q.1, q.2)).continuousOn
        hmaps
    · simp only [sub_zero]
      exact h10
    · simp only [sub_self]
      exact h00
    · exact harc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · obtain ⟨r, hr, hr'⟩ := hnear1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨r, hr, ?_⟩
      change h₀ (1 - t) 0 = (((mirrorChart (c d'.1)).symm (r * Complex.I ^ d'.2.val) : S) : Y)
      rw [hr', mirrorChart_symm_apply, map_mul, Complex.conj_ofReal, conj_I_pow_val]
      rfl
    · obtain ⟨r, hr, hr'⟩ := hnear0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨r, hr, ?_⟩
      change h₀ (1 - t) 0 = (((mirrorChart (c (mirrorEdge edge d').1)).symm
        (r * Complex.I ^ (mirrorEdge edge d').2.val) : S) : Y)
      rw [hr', mirrorChart_symm_apply, map_mul, Complex.conj_ofReal, conj_I_pow_val]
      change _ = (((c (edge (mirrorEnd d')).1).symm
        (r * Complex.I ^ (- -(edge (mirrorEnd d')).2).val) : S) : Y)
      rw [neg_neg]
    · have h1 := (hpush s hs).2.1
      simp only [sub_zero]
      rw [hcs]
      have e : faceNext edge (edge (mirrorEnd d')) = mirrorCorner d' := by
        unfold faceNext
        rw [hd]
        rfl
      rwa [e] at h1
    · have h1 := (hpush s hs).1
      simp only [sub_self]
      rw [hcs]
      have e : mirrorCorner (faceNext (mirrorEdge edge) d') = edge (mirrorEnd d') := by
        refine Prod.ext rfl ?_
        change -(-(edge (mirrorEnd d')).2 - 1) - 1 = (edge (mirrorEnd d')).2
        ring
      rwa [e]
    · exact (hpush s hs).2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [mem_mirrorBase, hP, hcs]
  · obtain ⟨y, hy, hy'⟩ := hdisc (mirrorCorner d') (fun h' => hd' (mem_mirrorBase.2 h'))
    exact ⟨y, by rwa [hcs], hy'⟩
  · obtain ⟨d, hd⟩ := hcorner y hy hwy
    refine ⟨mirrorCorner d, ?_⟩
    rwa [hcs, mirrorCorner_mirrorCorner]

/-- A diagram has the mirror of a code exactly when it has the code. -/
theorem isCellCode_mirror_iff {a b : Fin g × Circle → Y} {w : Y}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} :
    IsCellCode S a b w (mirrorEdge edge) circ (mirrorBase P) ↔ IsCellCode S a b w edge circ P := by
  refine ⟨fun h => ?_, IsCellCode.mirror⟩
  have h' := h.mirror
  rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at h'

end HeegaardFloer
