/-
A family over the triangle, changed in the ends, with the vertices permuted.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.VertexDepth

/-!
# Families over the triangle with the vertices permuted

A family over the triangle is near each vertex a path, read at the coordinate of the strip.  Read
through the automorphism that permutes the vertices it is there the path at a moved coordinate.
When the coordinate is moved back deep in the ends the result is a family over the triangle for
the three pairs of tori permuted, with the same values, and only deep in the ends it differs from
the family read through the automorphism.

## Main definitions

* `FurtherProofs.FloerNaturality.vertexPaths`: the paths at the vertices turned to `-i`.
* `FurtherProofs.FloerNaturality.endAbscissa`: the coordinate, moved deep in an end.
* `FurtherProofs.FloerNaturality.moveEnds`: the family with moved coordinates.

## Main results

* `FurtherProofs.FloerNaturality.exists_moveEnds_eq`: its values are those of the family.
* `FurtherProofs.FloerNaturality.moveEnds_vertexShiftFun`: its ends through the automorphism.
* `FurtherProofs.FloerNaturality.isTriangleFamily_rotateFamily_moveEnds`: the family with the
  vertices permuted.
-/

open Complex Filter Set FloerAnalysis HeegaardFloer
open scoped Manifold Topology Real ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The coordinate of the strip at the vertex of index `k`, moved beyond the depth `T`. -/
def endAbscissa (T : ℝ) (k : Fin 3) (z : ℂ) : ℝ :=
  vertexCoordinate (vertexMove k * Real.smoothTransition (vertexDepth k z - T)) (vertexTurn k * z)

section Values

variable {α : Type*}

/-- The paths at the vertices `-i`, `-1`, `i`, turned to `-i`. -/
def vertexPaths (Jab Jbc Jac : ℝ → α) : Fin 3 → ℝ → α := ![Jab, Jbc, fun s => Jac (1 - s)]

open Classical in
/-- The family `K` with the paths `P`, read at the moved coordinate, in the ends beyond the
depth `T`. -/
def moveEnds (T : ℝ) (P : Fin 3 → ℝ → α) (K : ℂ → α) (z : ℂ) : α :=
  if h : ∃ k, T < vertexDepth k z then P h.choose (endAbscissa T h.choose z) else K z

/-- The ends of a family over the triangle are paths at the vertices turned to `-i`. -/
theorem eq_vertexPaths {Jab Jbc Jac : ℝ → α} {R : ℝ} {K : ℂ → α} (hR : 0 ≤ R)
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd R → K z = Jab (stripCoordinate z))
    (hbc : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd R → K z = Jbc (stripCoordinate (I * z)))
    (hac : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd R → K z = Jac (stripCoordinate z)) (k : Fin 3)
    {z : ℂ} (hz : z ∈ puncturedTriangle) (h : R < vertexDepth k z) :
    K z = vertexPaths Jab Jbc Jac k (stripCoordinate (vertexTurn k * z)) := by
  rw [lt_vertexDepth_iff hz hR] at h
  obtain ⟨hn, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  fin_cases k
  · have h' : z ∈ incomingEnd R := by simpa [vertexTurn] using h
    simpa [vertexPaths, vertexTurn] using hab z hz h'
  · exact hbc z hz h
  · have h' : z ∈ outgoingEnd R := by
      simpa [vertexTurn, incomingEnd, outgoingEnd, sub_eq_add_neg] using h
    have hs := one_sub_vertexCoordinate_neg hn h₁ h₂
    rw [vertexCoordinate_zero] at hs
    simpa [vertexPaths, vertexTurn, hs] using hac z hz h'

/-- Conversely, such ends are those of a family over the triangle. -/
theorem ends_of_eq_vertexPaths {P : Fin 3 → ℝ → α} {R : ℝ} {K : ℂ → α} (hR : 0 ≤ R)
    (h : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
      K z = P k (stripCoordinate (vertexTurn k * z))) :
    (∀ z ∈ puncturedTriangle, z ∈ incomingEnd R → K z = P 0 (stripCoordinate z)) ∧
      (∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd R → K z = P 1 (stripCoordinate (I * z))) ∧
      ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd R → K z = P 2 (1 - stripCoordinate z) := by
  refine ⟨fun z hz he => ?_, fun z hz he => ?_, fun z hz he => ?_⟩
  · have := h 0 z hz ((lt_vertexDepth_iff hz hR).2 (by simpa [vertexTurn] using he))
    simpa [vertexTurn] using this
  · exact h 1 z hz ((lt_vertexDepth_iff hz hR).2 he)
  · obtain ⟨hn, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
    have := h 2 z hz ((lt_vertexDepth_iff hz hR).2 (by
      simpa [vertexTurn, incomingEnd, outgoingEnd, sub_eq_add_neg] using he))
    have hs := one_sub_vertexCoordinate_neg hn h₁ h₂
    rw [vertexCoordinate_zero] at hs
    rw [this, ← hs]
    simp [vertexTurn]

variable {R T : ℝ} {P : Fin 3 → ℝ → α} {K : ℂ → α} {z : ℂ}

/-- The moved coordinate lies in the interval. -/
theorem endAbscissa_mem (T : ℝ) (k : Fin 3) (hz : z ∈ puncturedTriangle) :
    endAbscissa T k z ∈ Icc (0 : ℝ) 1 :=
  vertexCoordinate_mem_Icc _ (vertexTurn_mul k hz).1

/-- Up to the depth `T` the coordinate is not moved. -/
theorem endAbscissa_eq {k : Fin 3} (h : vertexDepth k z ≤ T) :
    endAbscissa T k z = stripCoordinate (vertexTurn k * z) := by
  rw [endAbscissa, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), mul_zero,
    vertexCoordinate_zero]

/-- Up to the depth `T` nothing is changed. -/
theorem moveEnds_eq_self (h : ∀ k, vertexDepth k z ≤ T) : moveEnds T P K z = K z :=
  dif_neg fun ⟨k, hk⟩ => absurd hk (h k).not_gt

section Ends

variable (hR : 1 ≤ R) (hRT : R ≤ T) (hK : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
    K z = P k (stripCoordinate (vertexTurn k * z)))
include hR hRT hK

/-- In the ends the family is the paths at the moved coordinate. -/
theorem moveEnds_eq_path {k : Fin 3} (hz : z ∈ puncturedTriangle) (h : R < vertexDepth k z) :
    moveEnds T P K z = P k (endAbscissa T k z) := by
  rw [moveEnds]
  split_ifs with h'
  · rw [eq_of_lt_vertexDepth hz hR (hRT.trans_lt h'.choose_spec) h]
  · push Not at h'
    rw [endAbscissa_eq (h' k), hK k z hz h]

/-- **The ends through the automorphism.**  Deep in the ends the changed family, read through the
automorphism, is the path of the next vertex at the coordinate of the strip. -/
theorem moveEnds_vertexShiftFun {k : Fin 3} (hz : z ∈ puncturedTriangle)
    (h : T + 2 < vertexDepth k z) :
    moveEnds T P K (vertexShiftFun z) = P (k - 1) (stripCoordinate (vertexTurn k * z)) := by
  have h' := lt_vertexDepth_vertexShiftFun hz (T := T + 1)
      (add_nonneg ((zero_le_one.trans hR).trans hRT) zero_le_one) (by linarith)
  rw [moveEnds_eq_path hR hRT hK (vertexShiftFun_mem_puncturedTriangle hz)
      (show R < vertexDepth (k - 1) (vertexShiftFun z) from
          (le_add_of_le_of_nonneg hRT zero_le_one).trans_lt h'), endAbscissa,
    Real.smoothTransition.one_of_one_le (le_sub_iff_add_le'.2 h'.le), mul_one,
    vertexCoordinate_vertexShiftFun k hz]

/-- **The values** of the changed family are values of the family. -/
theorem exists_moveEnds_eq (hz : z ∈ puncturedTriangle) :
    ∃ z' ∈ puncturedTriangle, moveEnds T P K z = K z' := by
  by_cases h : ∃ k, R < vertexDepth k z
  · obtain ⟨k, hk⟩ := h
    rw [moveEnds_eq_path hR hRT hK hz hk]
    have hs := endAbscissa_mem T k hz
    set w : ℂ := endAbscissa T k z + (-(R + 1) : ℝ) * I with hw
    have hre : w.re = endAbscissa T k z := by simp [hw]
    have hwm : w.re ∈ Icc (0 : ℝ) 1 := hre ▸ hs
    have hdepth : vertexDepth k ((vertexTurn k)⁻¹ * stripMap w) = R + 1 := by
      rw [vertexDepth_inv_mul_stripMap k hwm]
      simp [hw]
    have hmem : (vertexTurn k)⁻¹ * stripMap w ∈ puncturedTriangle :=
      ⟨by simpa [norm_vertexTurn] using norm_stripMap_le hwm.1 hwm.2, fun hv => by
        linarith [vertexDepth_eq_zero k hv]⟩
    refine ⟨_, hmem, ?_⟩
    have hsc : stripCoordinate (stripMap w) = w.re := by
      simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one hwm
    rw [hK k _ hmem (by rw [hdepth]; exact lt_add_of_pos_right _ zero_lt_one), mul_inv_cancel_left₀
        (norm_pos_iff.1
      (by rw [norm_vertexTurn]; exact one_pos)), hsc, hre]
  · push Not at h
    exact ⟨z, hz, moveEnds_eq_self fun k => (h k).trans hRT⟩

end Ends

end Values

section Smooth

variable {R T : ℝ} {k : Fin 3}

/-- The depth is smooth in the end. -/
theorem contDiffOn_vertexDepth (hR : 0 ≤ R) (k : Fin 3) :
    ContDiffOn ℝ ∞ (vertexDepth k) {z | z ∈ puncturedTriangle ∧ R < vertexDepth k z} := by
  refine (contDiffOn_stripTime.comp (contDiff_const.mul contDiff_id).contDiffOn fun z hz =>
    ⟨(vertexTurn_mul k hz.1).2, fun h => ?_⟩).neg
  have h1 := hz.2
  simp only [id] at h
  rw [vertexDepth, h] at h1
  simp [stripTime] at h1
  exact hR.not_gt h1

/-- The moved coordinate is smooth in the end. -/
theorem contDiffOn_endAbscissa (hR : 0 ≤ R) (T : ℝ) (k : Fin 3) :
    ContDiffOn ℝ ∞ (endAbscissa T k) {z | z ∈ puncturedTriangle ∧ R < vertexDepth k z} := by
  have hf : ContDiffOn ℝ ∞ (fun z => (vertexMove k * Real.smoothTransition (vertexDepth k z - T),
      vertexTurn k * z)) {z | z ∈ puncturedTriangle ∧ R < vertexDepth k z} :=
    (contDiffOn_const.mul (Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_vertexDepth hR k).sub contDiffOn_const))).prodMk
        (contDiffOn_const.mul contDiffOn_id)
  refine (contDiffOn_vertexCoordinate.comp hf fun z hz => ?_).congr fun _ _ => rfl
  refine ⟨(vertexTurn_mul k hz.1).1, (vertexTurn_mul k hz.1).2, fun h0 => ?_⟩
  have h1 := norm_halfPlanePoint_vertexTurn (hR.trans_lt hz.2)
  have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [h1, norm_neg, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg _)] at h2
  have h3 : 1 < Real.exp (π * vertexDepth k z) :=
    Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos (hR.trans_lt hz.2))
  have h4 := mul_le_one₀ (abs_vertexMove_le k) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one (vertexDepth k z - T))
  exact h3.not_ge (h2.trans_le h4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
  {K : EndomorphismFamily 𝓘(ℝ, E) X}

/-- The changed family is smooth. -/
theorem contMDiffOn_moveEnds (hR : 1 ≤ R) (hRT : R < T)
    (hK : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
      K z = P k (stripCoordinate (vertexTurn k * z)))
    (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, E) (P k))
    (hsm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨p.2.1, K p.1 p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (puncturedTriangle ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨p.2.1, moveEnds T P K p.1 p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (puncturedTriangle ×ˢ univ) := by
  have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  intro p hp
  have hev : ∀ {Q : ℂ → Prop}, (∀ᶠ z in 𝓝[puncturedTriangle] p.1, Q z) →
      ∀ᶠ q in 𝓝[puncturedTriangle ×ˢ univ] p, Q q.1 := fun h =>
    (tendsto_fst.mono_left (nhdsWithin_prod_eq p.1 p.2 _ _).le).eventually h
  have hval : ∀ (q : ℂ × TangentBundle 𝓘(ℝ, E) X) {A B : EndomorphismField 𝓘(ℝ, E) X}, A = B →
      (⟨q.2.1, A q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨q.2.1, B q.2.1 q.2.2⟩ :=
    fun _ _ _ h => by rw [h]
  by_cases h : ∃ k, R < vertexDepth k p.1
  · obtain ⟨k, hk⟩ := h
    have hnear := hev (eventually_lt_vertexDepth hp.1 hR0 hk)
    have hm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) ∞
        (fun q : ℂ × TangentBundle 𝓘(ℝ, E) X => (endAbscissa T k q.1, q.2))
        ({z | z ∈ puncturedTriangle ∧ R < vertexDepth k z} ×ˢ univ) :=
      ((contDiffOn_endAbscissa hR0 T k).contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1).prodMk
        contMDiffOn_snd
    have hsmooth := ((hP k).2.comp hm fun q hq =>
      ⟨endAbscissa_mem T k hq.1.1, mem_univ _⟩) p ⟨⟨hp.1, hk⟩, mem_univ _⟩
    refine ((hsmooth.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (hval p (moveEnds_eq_path hR hRT.le hK hp.1 hk)))
    · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hq' using ⟨⟨hq'.1, hq⟩, mem_univ _⟩
    · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hq' using
        hval q (moveEnds_eq_path hR hRT.le hK hq'.1 hq)
  · push Not at h
    refine (hsm p hp).congr_of_eventuallyEq ?_
      (hval p (moveEnds_eq_self fun k => (h k).trans hRT.le))
    filter_upwards [hev (eventually_all.2 fun k => eventually_vertexDepth_le hp.1 hR0 hRT (h k))]
      with q hq using hval q (moveEnds_eq_self hq)

end Smooth

section Data

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R T : ℝ}

/-- The reversed path of a nearly symmetric one is nearly symmetric. -/
theorem isNearlySymmetricPathFor_reverse
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      fun s => Jac (1 - s) :=
  ⟨Duality.isAlmostComplexPath_reversePath 𝓘(ℝ, Fin D.d → ℂ) h.1,
    fun s hs => h.2.1 (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩,
    fun s hs => h.2.2 (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩⟩

/-- **The family with the vertices permuted.**  A family over the triangle for three tori, changed
in the ends and read through the automorphism that permutes the vertices, is one for the tori
permuted. -/
theorem isTriangleFamily_rotateFamily_moveEnds
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R) (hRT : R < T) :
    IsTriangleFamily (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j)
      Δ.marked Δ.nearDiagonal Δ.metric (fun s => Jac (1 - s)) Jab (fun s => Jbc (1 - s)) (T + 2)
      (rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K)) := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  have hends := eq_vertexPaths hR0 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (vertexPaths Jab Jbc Jac k) := fun k => by
    fin_cases k
    exacts [hab.1, hbc.1, (isNearlySymmetricPathFor_reverse Δ hac).1]
  have hmem : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        fun _ => rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K) z := fun z hz => by
    obtain ⟨z', hz', he⟩ := exists_moveEnds_eq hR hRT.le hends
      (vertexShiftFun_mem_puncturedTriangle hz)
    rw [show rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K) z = K z' from he]
    exact (hK.2.1 z' hz').1.2
  have hT : (0 : ℝ) ≤ T + 2 := add_nonneg ((zero_le_one.trans hR).trans hRT.le) zero_le_two
  obtain ⟨h₁, h₂, h₃⟩ := ends_of_eq_vertexPaths (R := T + 2)
    (P := fun k => vertexPaths Jab Jbc Jac (k - 1))
    (K := rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K)) hT fun k z hz hk =>
      moveEnds_vertexShiftFun hR hRT.le hends hz hk
  refine ⟨?_, fun z hz => ⟨⟨(hJ₀ l i).1, hmem z hz⟩, (hJ₀ i j).1, hmem z hz⟩, h₁, h₂, h₃⟩
  have hρ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) ∞
      (fun q : ℂ × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
        (vertexShiftFun q.1, q.2)) (puncturedTriangle ×ˢ univ) :=
    ((contDiffOn_vertexShiftFun.mono (sdiff_subset :
      puncturedTriangle ⊆ Metric.closedBall (0 : ℂ) 1)).contMDiffOn.comp contMDiffOn_fst
        fun q hq => hq.1).prodMk contMDiffOn_snd
  exact (contMDiffOn_moveEnds hR hRT hends hP hK.1).comp hρ fun q hq =>
    ⟨vertexShiftFun_mem_puncturedTriangle hq.1, mem_univ _⟩

end Data

end FurtherProofs.FloerNaturality
