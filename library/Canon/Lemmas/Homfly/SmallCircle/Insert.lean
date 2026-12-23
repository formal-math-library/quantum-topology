/-
Strips and loops inserted into a strand of a framed tangle.
-/
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.SmallCircle.Strand
import Canon.Lemmas.Homfly.TanglePush

/-!
# Strips and loops in a strand

A tangle with one straight untwisted strand in a coordinate cube is changed there: the strand is
bent along a strip, and loops are added beside it.

## Main definitions

* `Homfly.SmallCircle.IsStraightIn F ψ L`: the tangle `L` has one straight strand in the cube.
* `Homfly.SmallCircle.insert ψ L S ℓ`: the strip `S` and the loops `ℓ` in place of the strand.

## Main results

* `Homfly.SmallCircle.isSurfaceTangle_insert`: the result is a tangle.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein Skein.StripSurgery FurtherTheory.CrossingCurl
open scoped ContDiff Topology Manifold

/-- The curves `L`, with the strip `S` and the loops `ℓ` in the cube `ψ`. -/
def insert (ψ : E3 → E3) (L : FramedCurves) {m : ℕ} (S : ℝ × ℝ → E3) (ℓ : Fin m → ℝ × ℝ → E3) :
    FramedCurves :=
  ⟨L.1, L.2.1 + m, fun i => (bentCurve ψ S (Icc 0 1) (L.2.2.1 i).1,
      bentField ψ S (Icc 0 1) (L.2.2.1 i).1 (L.2.2.1 i).2),
    Fin.append (fun j => (bentCurve ψ S univ (L.2.2.2 j).1,
      bentField ψ S univ (L.2.2.2 j).1 (L.2.2.2 j).2))
      fun j => (fun τ => ψ (ℓ j (τ, 0)), fun τ => fderiv ℝ ψ (ℓ j (τ, 0)) (coreField (ℓ j) τ))⟩

/-- The tangle `L` over `F` has one straight untwisted strand in the cube `ψ` over `F`, and no ends
there. -/
structure IsStraightIn (F : Set ℂ) (ψ : E3 → E3) (L : FramedCurves) : Prop where
  ball : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ
  injective : Function.Injective ψ
  subset : ψ '' standardBall ⊆ thickening F
  shows : ShowsPicture ψ (twistedStrand 0) L
  ends : Disjoint L.ends (ψ '' standardBall)

variable {F Qin Qout : Set ℂ} {ψ : E3 → E3} {L : FramedCurves}

/-- The framed points in the cube lie on the axis. -/
theorem IsStraightIn.axis (h : IsStraightIn F ψ L) {p v w : E3} (hq : (p, v, w) ∈ L.points)
    (hp : p ∈ ψ '' standardBall) : ∃ t : ℝ, |t| ≤ 3 ∧ ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
      p = ψ !₂[t, 0, 0] ∧ v = fderiv ℝ ψ !₂[t, 0, 0] (a • !₂[1, 0, 0]) ∧
      w = fderiv ℝ ψ !₂[t, 0, 0] (e • vertical + b • !₂[1, 0, 0]) := by
  obtain ⟨q, ⟨⟨t, -, a, e, b, ha, he, rfl⟩, hq'⟩, hpq⟩ := h.shows.subset ⟨hq, hp⟩
  have hd : deriv (fun t : ℝ => (!₂[t, 0, 0] : E3)) t = !₂[1, 0, 0] :=
    (AxisStrands.deriv_lineCurve t).trans (AxisStrands.toLp_eq_vec 1 0 0).symm
  have hv : twistFrame 0 t = vertical := by simp [twistFrame, vertical]
  rw [hd, hv] at hpq
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  exact ⟨t, by simpa using hq' 0, a, e, b, ha, he, h1.symm, h2.symm, h3.symm⟩

/-- The arcs run along the axis of the cube. -/
theorem IsStraightIn.isStrand_arc (h : IsStraightIn F ψ L) (hL : IsSurfaceTangle F Qin Qout L)
    (i : Fin L.1) : IsStrand ψ (Icc 0 1) (L.2.2.1 i).1 (L.2.2.1 i).2 where
  contDiff := (hL.1 i).1
  contDiff_field := (hL.1 i).2.1
  isClosed := isClosed_Icc
  nhds τ hτ hm := by
    refine Icc_mem_nhds (lt_of_le_of_ne hτ.1 ?_) (lt_of_le_of_ne hτ.2 ?_)
    · rintro rfl
      exact disjoint_left.1 h.ends (Or.inl (mem_range_self i)) hm
    · rintro rfl
      exact disjoint_left.1 h.ends (Or.inr (mem_range_self i)) hm
  axis τ hτ hm := h.axis (Or.inl (mem_iUnion.2 ⟨i, τ, hτ, 1, 1, 0, one_pos, one_pos, by simp⟩)) hm

/-- The closed curves run along the axis of the cube. -/
theorem IsStraightIn.isStrand_circle (h : IsStraightIn F ψ L) (hL : IsSurfaceTangle F Qin Qout L)
    (j : Fin L.2.1) : IsStrand ψ univ (L.2.2.2 j).1 (L.2.2.2 j).2 where
  contDiff := (hL.2.1 j).1
  contDiff_field := (hL.2.1 j).2.1
  isClosed := isClosed_univ
  nhds τ _ _ := Filter.univ_mem
  axis τ _ hm :=
    h.axis (Or.inr (mem_iUnion.2 ⟨j, τ, mem_univ τ, 1, 1, 0, one_pos, one_pos, by simp⟩)) hm

/-! ### The bent strands -/

section Bent

variable {m : ℕ} {S : ℝ × ℝ → E3} {ℓ : Fin m → ℝ × ℝ → E3} {I I' : Set ℝ} {γ f γ' f' : ℝ → E3}

/-- The core of the strip lies in the cube, is immersed, and its normal is nowhere tangent. -/
theorem core_props (hS : IsStripOn 0 S ℓ) {t : ℝ} (ht : |t| ≤ 3) : S (t, 0) ∈ standardBall ∧
    coreVel S t ≠ 0 ∧ ∀ r : ℝ, coreField S t ≠ r • coreVel S t :=
  have h := coreField_ne_smul (hS.injective_fderiv t (abs_le.1 ht) 0 (by simp))
  ⟨hS.mem t (abs_le.1 ht) 0 (by simp), (h 0).1, fun r => (h r).2⟩

/-- The bent curve and its field are smooth. -/
theorem IsStrand.contDiff_bent (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L)
    (hS : IsStripOn 0 S ℓ) :
    ContDiff ℝ ∞ (bentCurve ψ S I γ) ∧ ContDiff ℝ ∞ (bentField ψ S I γ f) := by
  have hS' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.contDiff.comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun τ : ℝ => ((0 : ℝ), τ) := contDiff_const.prodMk contDiff_id
  have h1 := (h.contDiff_bentCurve hψ.ball hψ.injective (S := fun _ => S) hS' fun _ => hS.flat).comp
    hg
  have h2 := (h.contDiff_bentField hψ.ball hψ.injective (S := fun _ => S) hS' fun _ => hS.flat).comp
    hg
  simp only [Function.comp_def] at h1 h2
  exact ⟨h1, h2⟩

/-- The bent curve is immersed and its field is nowhere tangent. -/
theorem IsStrand.regular (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L) (hS : IsStripOn 0 S ℓ)
    {τ : ℝ} (hr : deriv γ τ ≠ 0 ∧ ∀ a : ℝ, f τ ≠ a • deriv γ τ) :
    deriv (bentCurve ψ S I γ) τ ≠ 0 ∧
      ∀ a : ℝ, bentField ψ S I γ f τ ≠ a • deriv (bentCurve ψ S I γ) τ := by
  by_cases hm : τ ∈ I ∧ γ τ ∈ ψ '' standardBall
  · obtain ⟨t, ht, -, -, a, e, b, ha, he, h1, h2⟩ :=
      h.on hψ.ball hψ.injective hS.contDiff hS.flat hm.1 hm.2
    obtain ⟨-, hv, hf⟩ := core_props hS ht
    have hi : Function.Injective (fderiv ℝ ψ (S (t, 0))) := by
      have := (bijective_mfderiv_of_isOrientedBall hψ.ball (S (t, 0))).injective
      rwa [mfderiv_eq_fderiv] at this
    rw [h1, h2]
    refine ⟨fun h0 => ?_, fun c h0 => ?_⟩
    · exact smul_ne_zero ha.ne' hv (hi (h0.trans (map_zero _).symm))
    · rw [← map_smul] at h0
      have h3 := hi h0
      refine hf (e⁻¹ * (c * a - b)) ?_
      rw [mul_smul, sub_smul, mul_smul, ← h3, add_sub_cancel_right, smul_smul,
        inv_mul_cancel₀ he.ne', one_smul]
  · obtain ⟨-, h2, h3⟩ := h.off hψ.ball.1.continuous S fun hI hm' => hm ⟨hI, hm'⟩
    rwa [h2, h3]

/-- A point of the bent curve lies in the cube exactly when the old one does. -/
theorem IsStrand.mem_iff (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L) (hS : IsStripOn 0 S ℓ)
    {τ : ℝ} (hτ : τ ∈ I) : bentCurve ψ S I γ τ ∈ ψ '' standardBall ↔ γ τ ∈ ψ '' standardBall := by
  by_cases hm : γ τ ∈ ψ '' standardBall
  · obtain ⟨t, ht, -, h1, -⟩ := h.on hψ.ball hψ.injective hS.contDiff hS.flat hτ hm
    rw [h1]
    exact iff_of_true (mem_image_of_mem _ (core_props hS ht).1) hm
  · rw [(h.off hψ.ball.1.continuous S fun _ => hm).1]

/-- Bent curves meet only where the old ones do. -/
theorem IsStrand.eq_of_eq (h : IsStrand ψ I γ f) (h' : IsStrand ψ I' γ' f')
    (hψ : IsStraightIn F ψ L) (hS : IsStripOn 0 S ℓ) {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I')
    (he : bentCurve ψ S I γ τ = bentCurve ψ S I' γ' τ') : γ τ = γ' τ' := by
  by_cases hm : γ τ ∈ ψ '' standardBall
  · have hm' : γ' τ' ∈ ψ '' standardBall := by
      rwa [← h'.mem_iff hψ hS hτ', ← he, h.mem_iff hψ hS hτ]
    obtain ⟨t, ht, h0, h1, -⟩ := h.on hψ.ball hψ.injective hS.contDiff hS.flat hτ hm
    obtain ⟨t', ht', h0', h1', -⟩ := h'.on hψ.ball hψ.injective hS.contDiff hS.flat hτ' hm'
    rw [h1, h1'] at he
    rw [h0, h0', (hS.inj t (abs_le.1 ht) t' (abs_le.1 ht') 0 0 (by simp) (by simp)
      (hψ.injective he)).1]
  · have hm' : γ' τ' ∉ ψ '' standardBall := by
      rwa [← h'.mem_iff hψ hS hτ', ← he, h.mem_iff hψ hS hτ]
    rwa [(h.off hψ.ball.1.continuous S fun _ => hm).1,
      (h'.off hψ.ball.1.continuous S fun _ => hm').1] at he

/-- Bent curves miss the loops. -/
theorem IsStrand.ne_loop (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L) (hS : IsStripOn 0 S ℓ)
    {τ : ℝ} (hτ : τ ∈ I) (j : Fin m) (σ : ℝ) : bentCurve ψ S I γ τ ≠ ψ (ℓ j (σ, 0)) := fun he => by
  have hm : γ τ ∈ ψ '' standardBall := by
    rw [← h.mem_iff hψ hS hτ, he]
    exact mem_image_of_mem _ (hS.loop_mem j σ 0 (by simp))
  obtain ⟨t, ht, -, h1, -⟩ := h.on hψ.ball hψ.injective hS.contDiff hS.flat hτ hm
  rw [h1] at he
  exact hS.loop_ne j σ 0 t (abs_le.1 ht) 0 (by simp) (by simp) (hψ.injective he).symm

/-- Bent curves lie over the surface where the old ones do. -/
theorem IsStrand.mem_thickening (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L)
    (hS : IsStripOn 0 S ℓ) {τ : ℝ} (hτ : τ ∈ I) (hm : γ τ ∈ thickening F) :
    bentCurve ψ S I γ τ ∈ thickening F := by
  by_cases hm' : γ τ ∈ ψ '' standardBall
  · exact hψ.subset ((h.mem_iff hψ hS hτ).2 hm')
  · rwa [(h.off hψ.ball.1.continuous S fun _ => hm').1]

/-- The loops in the cube are framed closed curves. -/
theorem loop_props (hψ : IsStraightIn F ψ L) (hS : IsStripOn 0 S ℓ) (j : Fin m) :
    ContDiff ℝ ∞ (fun τ => ψ (ℓ j (τ, 0))) ∧
      ContDiff ℝ ∞ (fun τ => fderiv ℝ ψ (ℓ j (τ, 0)) (coreField (ℓ j) τ)) ∧
      Function.Periodic (fun τ => ψ (ℓ j (τ, 0))) 1 ∧
      Function.Periodic (fun τ => fderiv ℝ ψ (ℓ j (τ, 0)) (coreField (ℓ j) τ)) 1 ∧
      ∀ τ, deriv (fun τ => ψ (ℓ j (τ, 0))) τ = fderiv ℝ ψ (ℓ j (τ, 0)) (coreVel (ℓ j) τ) ∧
        deriv (fun τ => ψ (ℓ j (τ, 0))) τ ≠ 0 ∧ ∀ a : ℝ,
          fderiv ℝ ψ (ℓ j (τ, 0)) (coreField (ℓ j) τ) ≠ a • deriv (fun τ => ψ (ℓ j (τ, 0))) τ := by
  have hs := hψ.ball.1.contDiff
  have hc : ContDiff ℝ ∞ fun τ => ℓ j (τ, 0) :=
    (hS.contDiff_loop j).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hs.comp hc, ((hs.fderiv_right (m := ∞) le_rfl).comp hc).clm_apply
    (contDiff_coreField (hS.contDiff_loop j)), fun τ => ?_, fun τ => ?_, fun τ => ?_⟩
  · simp only [hS.loop_add_one]
  · obtain ⟨h1, h2⟩ := coreVel_add_one (hS.loop_add_one j) τ
    simp only [hS.loop_add_one, coreField, h1, h2]
  · have hd : deriv (fun τ => ψ (ℓ j (τ, 0))) τ = fderiv ℝ ψ (ℓ j (τ, 0)) (coreVel (ℓ j) τ) :=
      ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_core (hS.contDiff_loop j) τ)).deriv
    have hi : Function.Injective (fderiv ℝ ψ (ℓ j (τ, 0))) := by
      have := (bijective_mfderiv_of_isOrientedBall hψ.ball (ℓ j (τ, 0))).injective
      rwa [mfderiv_eq_fderiv] at this
    have hr := coreField_ne_smul (hS.loop_injective_fderiv j τ 0 (by simp))
    rw [hd]
    refine ⟨rfl, fun h0 => (hr 0).1 (hi (h0.trans (map_zero _).symm)), fun a h0 => (hr a).2 (hi ?_)⟩
    rw [h0, map_smul]

/-- **A tangle with a strip and loops in a strand** is a tangle with the same ends. -/
theorem isSurfaceTangle_insert (hL : IsSurfaceTangle F Qin Qout L) (hψ : IsStraightIn F ψ L)
    (hS : IsStripOn 0 S ℓ) : IsSurfaceTangle F Qin Qout (insert ψ L S ℓ) := by
  have hA := hψ.isStrand_arc hL
  have hC := hψ.isStrand_circle hL
  have hc := hψ.ball.1.continuous
  have h0 : ∀ i, (L.2.2.1 i).1 0 ∉ ψ '' standardBall := fun i hm =>
    disjoint_left.1 hψ.ends (Or.inl (mem_range_self i)) hm
  have h1 : ∀ i, (L.2.2.1 i).1 1 ∉ ψ '' standardBall := fun i hm =>
    disjoint_left.1 hψ.ends (Or.inr (mem_range_self i)) hm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hL
  simp only [IsSurfaceTangle, insert]
  refine ⟨fun i => ⟨((hA i).contDiff_bent hψ hS).1, ((hA i).contDiff_bent hψ hS).2, fun t ht =>
      (hA i).regular hψ hS ((a1 i).2.2 t ht)⟩, ?_,
    fun i i' t ht t' ht' he => a3 i i' t ht t' ht' ((hA i).eq_of_eq (hA i') hψ hS ht ht' he),
    ?_, ?_, fun i t ht => (hA i).mem_thickening hψ hS (Ioo_subset_Icc_self ht) (a6 i t ht), ?_,
    (congrArg range (funext fun i => ((hA i).off hc S fun _ => h0 i).1)).trans a8,
    (congrArg range (funext fun i => ((hA i).off hc S fun _ => h1 i).1)).trans a9,
    fun i => ⟨((hA i).off hc S fun _ => h0 i).2.2.trans (a10 i).1,
      ((hA i).off hc S fun _ => h1 i).2.2.trans (a10 i).2⟩⟩
  · refine Fin.addCases (fun j => ?_) fun j => ?_ <;> simp only [Fin.append_left, Fin.append_right]
    · exact ⟨((hC j).contDiff_bent hψ hS).1, ((hC j).contDiff_bent hψ hS).2,
        fun t => by simp [bentCurve, (a2 j).2.2.1 t],
        fun t => by simp [bentField, (a2 j).2.2.1 t, (a2 j).2.2.2.1 t],
        fun t => (hC j).regular hψ hS ((a2 j).2.2.2.2 t)⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := loop_props hψ hS j
      exact ⟨h1, h2, h3, h4, fun t => (h5 t).2⟩
  · refine Fin.addCases (fun j => Fin.addCases (fun j' t ht t' ht' he => ?_) ?_)
      fun j => Fin.addCases (fun j' t ht t' ht' he => ?_) fun j' t ht t' ht' he => ?_
    all_goals simp only [Fin.append_left, Fin.append_right] at *
    · obtain ⟨rfl, h⟩ := a4 j j' t ht t' ht'
        ((hC j).eq_of_eq (hC j') hψ hS (mem_univ t) (mem_univ t') he)
      exact ⟨rfl, h⟩
    · exact fun j' t ht t' ht' he => absurd he ((hC j).ne_loop hψ hS (mem_univ t) j' t')
    · exact absurd he.symm ((hC j').ne_loop hψ hS (mem_univ t') j t)
    · obtain ⟨rfl, -, k, hk⟩ := hS.loop_inj j j' t 0 t' 0 (by simp) (by simp) (hψ.injective he)
      have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
      have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
      obtain rfl : k = 0 := by
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      exact ⟨rfl, by simpa using hk.symm⟩
  · refine fun i => Fin.addCases (fun j t ht t' he => ?_) fun j t ht t' he => ?_
    all_goals simp only [Fin.append_left, Fin.append_right] at he
    · exact a5 i j t ht t' ((hA i).eq_of_eq (hC j) hψ hS ht (mem_univ t') he)
    · exact (hA i).ne_loop hψ hS ht j t' he
  · refine Fin.addCases (fun j t => ?_) fun j t => ?_ <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact (hC j).mem_thickening hψ hS (mem_univ t) (a7 j t)
    · exact hψ.subset (mem_image_of_mem _ (hS.loop_mem j t 0 (by simp)))

end Bent

end Homfly.SmallCircle
