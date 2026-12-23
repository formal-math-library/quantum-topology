/-
The strips of which the framed link of a relative 2-handlebody in standard form consists.
-/
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.PieceLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLegs

/-!
# The strips of the standard form

The framed link of a relative 2-handlebody in standard form consists of the ribbon of a framed
tangle `S` and of the strands through the 1-handles.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_equiv`: the ends of the arcs of the tangle are the
  ends of the strands.
* `FurtherNotions.RelativeHandlebody.injective_mfderiv_fieldStrip`,
  `FurtherNotions.RelativeHandlebody.injective_mfderiv_strandStrip`: the strips are immersed.
* `FurtherNotions.RelativeHandlebody.eq_of_strandStrip_eq`,
  `FurtherNotions.RelativeHandlebody.eq_of_point_eq_strandStrip`: the strips of the strands are disjoint
  and meet the box of the tangle at their ends only.
-/

open Set Function Metric Skein Skein.RibbonSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c s m t : ℕ} {k : ℕ → ℕ} {h ε : ℝ} {S : FramedTangleB a c}

/-! ### The ends of the arcs are the ends of the strands -/

/-- On the faces of the box of the tangle the legs are the ends of the strands. -/
theorem boxPoint_mem_strandLeg_iff (hh : 2 < h) {x z : ℝ} (hz : z = 0 ∨ z = h - 2)
    {σ : Strand s m t k} {b : Bool} :
    boxPoint (x, 0, z) ∈ strandLeg h 1 σ b ↔ strandEnd h (σ, b) = (x, 0, z) := by
  have h1 : σ.1.rise h (boxPoint (x, 0, z)) = σ.1.side * (z + 1 - σ.1.level h) := rfl
  have h2 := σ.1.level_add (h := h)
  have h3 := σ.1.reach_mem
  have h4 := σ.1.sq_side
  have h5 : strandEnd h (σ, b) = (x, 0, z) ↔ σ.place b = x ∧ σ.1.face h = z := by
    simp [strandEnd]
  have h6 : spread σ.1.reach = 1 := spread_of_ge (by linarith [h3.1])
  rw [h5, Strand.place_eq]
  constructor
  · rintro ⟨h7, h8, -, h9⟩
    rw [h1] at h7 h8 h9
    have h10 : σ.1.face h = z := by
      obtain ⟨i | i | i, j⟩ := σ <;>
        simp only [Stand.side, Stand.level, Stand.reach, Stand.face] at h7 h8 ⊢ <;>
        rcases hz with rfl | rfl <;> first | rfl | linarith
    have h11 : σ.1.side * (z + 1 - σ.1.level h) = σ.1.reach := by
      linear_combination -σ.1.side * h10 - σ.1.side * h2 + σ.1.reach * h4
    rw [h11, h6, mul_one] at h9
    exact ⟨h9.symm, h10⟩
  · rintro ⟨h7, h8⟩
    have h11 : σ.1.side * (z + 1 - σ.1.level h) = σ.1.reach := by
      linear_combination -σ.1.side * h8 - σ.1.side * h2 + σ.1.reach * h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, h11]
      linarith [h3.1]
    · rw [h1, h11]
    · rw [h1, h11, h6]
      show |(0 : ℝ)| ≤ _
      norm_num
    · rw [h1, h11, h6, mul_one]
      exact h7.symm

/-- The ends of the arcs of a tangle in place are the ends of the strands. -/
theorem IsPlaced.range_endPoint (hS : IsPlaced s t m k S) (hh : S.height + 2 = h) :
    range (strandEnd (s := s) (m := m) (t := t) (k := k) h) = range S.endPoint := by
  have hpos := S.height_pos
  have hh' : 2 < h := by linarith
  have key : ∀ x z : ℝ, z = 0 ∨ z = h - 2 → ((x, 0, z) ∈ S.carrier ↔
      ∃ e : Strand s m t k × Bool, strandEnd h e = (x, 0, z)) := fun x z hz => by
    rw [Prod.exists]
    simp only [← boxPoint_mem_strandLeg_iff hh' hz, ← mem_legs_union_iff]
    rcases hz with rfl | rfl
    · rw [hS.bottom]
      refine ⟨fun h => Or.inl (by simpa [boxPoint] using h), ?_⟩
      rintro (h1 | ⟨h1, -⟩)
      · simpa [boxPoint] using h1
      · simp [boxPoint] at h1
        linarith
    · rw [show h - 2 = S.height by linarith, hS.top, hh]
      refine ⟨fun h => Or.inr h, ?_⟩
      rintro (⟨h1, -⟩ | h1)
      · simp [boxPoint] at h1
        linarith
      · exact h1
  rw [TangleB.range_endPoint]
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    have hz : e.1.1.face h = 0 ∨ e.1.1.face h = h - 2 := by
      obtain ⟨⟨i | i | i, j⟩, b⟩ := e <;> simp [Stand.face]
    exact ⟨(key _ _ hz).2 ⟨e, rfl⟩, hz.imp_right fun h1 => h1.trans (by linarith)⟩
  · intro hp
    have h1 : p ∈ range S.endPoint := by rwa [TangleB.range_endPoint]
    obtain ⟨e, rfl⟩ := h1
    obtain ⟨-, -, h2, h3⟩ := S.endPoint_mem_endLines e
    have h4 : S.endPoint e = ((S.endPoint e).1, 0, (S.endPoint e).2.2) :=
      Prod.ext rfl (Prod.ext h2 rfl)
    rw [h4] at hp ⊢
    exact (key _ _ (h3.imp_right fun h1 => h1.trans (by linarith))).1 hp.1

/-- The ends of the arcs of a tangle in place correspond to the ends of the strands. -/
theorem IsPlaced.exists_equiv (hS : IsPlaced s t m k S) (hh : S.height + 2 = h) :
    ∃ e : Fin a × Bool ≃ Strand s m t k × Bool, ∀ x, strandEnd h (e x) = S.endPoint x := by
  have hinj : Injective (strandEnd (s := s) (m := m) (t := t) (k := k) h) :=
    strandEnd_injective (by linarith [S.height_pos])
  refine ⟨(Equiv.ofInjective _ S.endPoint_injective).trans ((Equiv.setCongr
    (hS.range_endPoint hh).symm).trans (Equiv.ofInjective _ hinj).symm), fun x => ?_⟩
  exact Equiv.apply_ofInjective_symm hinj _

/-! ### Points between the feet -/

/-- Points between the standing handles and the ceiling are identified with no other points. -/
theorem rel_iff_of_between (hh : 2 < h) {p q : Space} (h1 : 3 / 4 < p 2) (h2 : p 2 < h - 1 / 4) :
    (standingBase s m t hh).region.Rel p q ↔ p = q := by
  refine ⟨?_, Or.inl⟩
  rintro (e | ⟨φ, hφ, b, v, hv, rfl, -⟩)
  · exact e
  · obtain ⟨e, rfl⟩ : ∃ e : Stand s m t, φ = standardFoot e.number (e.level h) :=
      mem_feet_iff.1 hφ
    have h3 := abs_le.1 (abs_apply_le (mem_closedBall_of_mem_shell hv) 2)
    rw [standardFoot_apply_two] at h1 h2
    obtain i | i | i := e <;> simp only [Stand.level] at h1 h2 <;> linarith

/-- Points between the standing handles and the ceiling lie in the front face outside the feet. -/
theorem mem_outside_of_between (hh : 2 < h) {p : Space} (h1 : 3 / 4 < p 2)
    (h2 : p 2 < h - 1 / 4) : p ∈ (standingBase s m t hh).region.outside := by
  refine ⟨⟨?_, ?_⟩, fun hp => ?_⟩
  · show 0 < p 2
    linarith
  · show p 2 < h
    linarith
  · obtain ⟨φ, hφ, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨e, rfl⟩ : ∃ e : Stand s m t, φ = standardFoot e.number (e.level h) :=
      mem_feet_iff.1 hφ
    have h3 := abs_le.1 (abs_apply_le (closedBall_subset_closedBall (by norm_num) hv) 2)
    rw [standardFoot_apply_two] at h1 h2
    obtain i | i | i := e <;> simp only [Stand.level] at h1 h2 <;> linarith

/-! ### Strips along curves -/

/-- The map from the box of the tangle to the front face is smooth. -/
theorem contDiff_boxPoint : ContDiff ℝ ∞ boxPoint := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact (contDiff_snd.comp contDiff_snd).add contDiff_const

/-- The map from the box of the tangle to the front face is injective. -/
theorem boxPoint_injective : Injective boxPoint := fun p q e => by
  have h0 := congrArg (fun p : Space => p 0) e
  have h1 := congrArg (fun p : Space => p 1) e
  have h2 := congrArg (fun p : Space => p 2) e
  simp only [boxPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_left_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The strip of half width `ε` along the curve `A` with the field `F`, in the front boundary. -/
def fieldStrip (R : Region) (x₀ : R.Front) (ε : ℝ) (A F : ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : R.Front :=
  R.point x₀ (boxPoint (A q.1 + (ε * q.2) • F q.1))

/-- A smooth map to space gives a smooth map to the front boundary where its values lie outside the
feet. -/
theorem contMDiffOn_point_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Region}
    (x₀ : R.Front) {g : E → Space} (hg : ContDiff ℝ ∞ g) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ (fun q => R.point x₀ (g q)) (g ⁻¹' R.outside) := fun q hq =>
  ((Region.contMDiffAt_point hq).comp q hg.contMDiff.contMDiffAt).contMDiffWithinAt

/-- A strip is immersed where its field is not tangent to it. -/
theorem injective_mfderiv_fieldStrip {R : Region} (x₀ : R.Front) {A F : ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) (hε : ε ≠ 0) {x r : ℝ}
    (hout : boxPoint (A x + (ε * r) • F x) ∈ R.outside) (hF0 : F x ≠ 0)
    (himm : ∀ y : ℝ, deriv A x + (ε * r) • deriv F x ≠ y • F x) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fieldStrip R x₀ ε A F) (x, r)) := by
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => A q.1 + (ε * q.2) • F q.1
  have hf : ContDiff ℝ ∞ f := (hA.comp contDiff_fst).add
    ((contDiff_const.mul contDiff_snd).smul (hF.comp contDiff_fst))
  have hf' : ∀ v, fderiv ℝ f (x, r) v =
      v.1 • (deriv A x + (ε * r) • deriv F x) + (ε * v.2) • F x := fun v => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => A q.1) _ (x, r) :=
      ((hA.differentiable (by simp)) x).hasFDerivAt.comp (x, r) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => F q.1) _ (x, r) :=
      ((hF.differentiable (by simp)) x).hasFDerivAt.comp (x, r) hasFDerivAt_fst
    have h3 : HasFDerivAt f _ (x, r) := h1.add ((hasFDerivAt_snd.const_mul ε).smul h2)
    rw [h3.fderiv]
    have h4 : ∀ (G : ℝ → ℝ × ℝ × ℝ) (y : ℝ), fderiv ℝ G x y = y • deriv G x := fun G y => by
      rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', h4]
    module
  have hg : ContDiff ℝ ∞ (boxPoint ∘ f) := contDiff_boxPoint.comp hf
  have hinj : Injective (fderiv ℝ (boxPoint ∘ f) (x, r)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
    have hu : ContDiff ℝ ∞ fun p : Space => (p 0, p 1, p 2 - 1) :=
      (hp 0).prodMk ((hp 1).prodMk ((hp 2).sub contDiff_const))
    have h1 : f = (fun p : Space => (p 0, p 1, p 2 - 1)) ∘ (boxPoint ∘ f) := by
      funext q
      simp [boxPoint]
    have h2 : fderiv ℝ f (x, r) v = 0 := by
      rw [h1, fderiv_comp _ (hu.differentiable (by simp) _) (hg.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, hv, map_zero]
    rw [hf'] at h2
    have h3 : v.1 = 0 := by
      by_contra h3
      refine himm (v.1⁻¹ * -(ε * v.2)) ?_
      rw [mul_smul v.1⁻¹, neg_smul, ← eq_neg_of_add_eq_zero_left h2, inv_smul_smul₀ h3]
    rw [h3, zero_smul, zero_add, smul_eq_zero, mul_eq_zero] at h2
    exact Prod.ext h3 ((h2.resolve_right hF0).resolve_left hε)
  have hinj' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (boxPoint ∘ f) (x, r)) := by
    rw [mfderiv_eq_fderiv]
    exact hinj
  have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (R.point x₀ ∘ boxPoint ∘ f) (x, r) =
      (mfderiv (𝓡 3) (𝓡 3) (R.point x₀) ((boxPoint ∘ f) (x, r))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (boxPoint ∘ f) (x, r)) :=
    mfderiv_comp _ ((Region.contMDiffAt_point hout).mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp))
  show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (R.point x₀ ∘ boxPoint ∘ f) (x, r))
  rw [hc]
  exact (Region.injective_mfderiv_point hout).comp hinj'

/-! ### The strips of the strands -/

/-- The coordinates of the points of the strip of a strand in its cable. -/
def strandCoord (ε : ℝ) (σ : Strand s m t k) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((σ.shift, -(ε * q.2)), σ.1.depth - q.1)

/-- The coordinates of the strip of a strand are smooth. -/
theorem contDiff_strandCoord (ε : ℝ) (σ : Strand s m t k) : ContDiff ℝ ∞ (strandCoord ε σ) :=
  (contDiff_const.prodMk (contDiff_const.mul contDiff_snd).neg).prodMk
    (contDiff_const.sub contDiff_fst)

/-- The derivative of the coordinates of a strip of nonzero width is injective. -/
theorem injective_fderiv_strandCoord (hε : ε ≠ 0) (σ : Strand s m t k) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (strandCoord ε σ) q) := by
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => σ.1.depth - q.1) _ q :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_sub _
  have h : HasFDerivAt (strandCoord ε σ) _ q :=
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_snd.const_mul ε).neg).prodMk h0
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [h.fderiv] at hv
  have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hv
  have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) hv
  simp at h1 h2
  exact Prod.ext h1 (h2.resolve_left hε)

/-- The strip of a strand near its points. -/
theorem isLocalDiffeomorphAt_strand (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (σ : Strand s m t k) {q : ℝ × ℝ} (hq : |σ.1.depth - q.1| < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞
      ((standingBase s m t hh).region.cableChart x₀ (standCable h σ.1)) (strandCoord ε σ q) :=
  (isCable_stand hh σ.1).isLocalDiffeomorphAt_cableChart x₀
    ⟨σ.abs_shift_lt.trans (by norm_num), abs_lt.1 hq⟩

/-- The strip of a strand is smooth in the domain of its cable. -/
theorem contMDiffOn_strandStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (σ : Strand s m t k) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (strandStrip hh x₀ ε σ)
      {q | |σ.1.depth - q.1| < 2} := fun q hq =>
  ((isLocalDiffeomorphAt_strand hh x₀ σ hq).contMDiffAt.comp q
    (contDiff_strandCoord ε σ).contMDiff.contMDiffAt).contMDiffWithinAt

/-- The strip of a strand of nonzero width is immersed in the domain of its cable. -/
theorem injective_mfderiv_strandStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (hε : ε ≠ 0) (σ : Strand s m t k) {q : ℝ × ℝ} (hq : |σ.1.depth - q.1| < 2) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (strandStrip hh x₀ ε σ) q) := by
  have h1 := isLocalDiffeomorphAt_strand (ε := ε) hh x₀ σ hq
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (strandCoord ε σ) q) := by
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_strandCoord hε σ q
  have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((standingBase s m t hh).region.cableChart x₀
      (standCable h σ.1) ∘ strandCoord ε σ) q = (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3)
        ((standingBase s m t hh).region.cableChart x₀ (standCable h σ.1)) (strandCoord ε σ q)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (strandCoord ε σ) q) :=
    mfderiv_comp _ (h1.contMDiffAt.mdifferentiableAt (by simp))
      ((contDiff_strandCoord ε σ).contMDiff.mdifferentiableAt (by simp))
  show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((standingBase s m t hh).region.cableChart x₀
      (standCable h σ.1) ∘ strandCoord ε σ) q)
  rw [hc]
  exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp hinj

/-- Two strips of strands meet only if they are equal. -/
theorem eq_of_strandStrip_eq (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) (hε : ε ≠ 0)
    {σ σ' : Strand s m t k} {x y r r' : ℝ} (hx : x ∈ Icc 0 (2 * σ.1.depth))
    (hy : y ∈ Icc 0 (2 * σ'.1.depth))
    (e : strandStrip hh x₀ ε σ (x, r) = strandStrip hh x₀ ε σ' (y, r')) :
    σ = σ' ∧ x = y ∧ r = r' := by
  have hc := isCable_stand hh σ.1
  have hc' := isCable_stand hh σ'.1
  have h0 : σ.1 = σ'.1 := by
    obtain ⟨b, u, h1, h2, -, h3⟩ := exists_strandStrip_eq (ε := ε) hh x₀ σ hx r
    obtain ⟨b', u', h1', h2', -, h3'⟩ := exists_strandStrip_eq (ε := ε) hh x₀ σ' hy r'
    have hq := σ.mem_cableDomain (-(ε * r)) (by linarith) h2
    have hq' := σ'.mem_cableDomain (-(ε * r')) (by linarith) h2'
    rw [h3, h3'] at e
    exact eq_of_rel_standCable hh hq hq' h2 h2' ((Region.point_eq_point_iff (hc.mem_outside b _ hq)
      (hc'.mem_outside b' _ hq')).1 e)
  obtain ⟨i, j⟩ := σ
  obtain ⟨i', j'⟩ := σ'
  obtain rfl : i = i' := h0
  have hd := i.depth_mem
  have key : ∀ j : Fin (i.count k), ∀ r, ∀ x ∈ Icc 0 (2 * i.depth),
      strandCoord ε ⟨i, j⟩ (x, r) ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-2 : ℝ) 2 :=
    fun j r x hx => ⟨(Strand.abs_shift_lt ⟨i, j⟩).trans (by norm_num),
      show -2 < i.depth - x by linarith [hx.2, hd.2], show i.depth - x < 2 by
        linarith [hx.1, hd.2]⟩
  have h1 := hc.injOn_cableChart x₀ (key j r x hx) (key j' r' y hy) e
  have h2 : offset (i.count k) j = offset (i.count k) j' := congrArg (fun q => q.1.1) h1
  have h3 : -(ε * r) = -(ε * r') := congrArg (fun q => q.1.2) h1
  have h4 : i.depth - x = i.depth - y := congrArg (fun q => q.2) h1
  exact ⟨by rw [Fin.ext (offset_injective h2)], by linarith, mul_left_cancel₀ hε (neg_injective h3)⟩

/-- The strip of a strand meets the box of the tangle at its ends only. -/
theorem eq_of_point_eq_strandStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    {P : ℝ × ℝ × ℝ} (h0 : 0 ≤ P.2.2) (h1 : P.2.2 ≤ h - 2) {σ : Strand s m t k} {y r : ℝ}
    (hy : y ∈ Icc 0 (2 * σ.1.depth))
    (e : (standingBase s m t hh).region.point x₀ (boxPoint P) = strandStrip hh x₀ ε σ (y, r)) :
    ∃ b, y = endPos (fun σ : Strand s m t k => 2 * σ.1.depth) (σ, b) ∧
      P = strandEnd h (σ, b) + (ε * r) • (0, -1, 0) := by
  have hc := isCable_stand hh σ.1
  obtain ⟨b, u, hu, hu', hyu, h2⟩ := exists_strandStrip_eq (ε := ε) hh x₀ σ hy r
  have hq := σ.mem_cableDomain (-(ε * r)) (by linarith) hu'
  have hz : boxPoint P 2 = P.2.2 + 1 := rfl
  have h3 : boxPoint P = standCable h σ.1 b ((σ.shift, -(ε * r)), u) :=
    (rel_iff_of_between hh (by linarith) (by linarith)).1 ((Region.point_eq_point_iff
      (mem_outside_of_between hh (by linarith) (by linarith)) (hc.mem_outside b _ hq)).1
        (e.trans h2))
  have h4 : σ.1.rise h (boxPoint P) = cableHeight ((σ.shift, -(ε * r)), u) := by
    rw [h3]
    exact (standCable_apply σ.1 b _).1
  have h5 : σ.1.reach ≤ σ.1.rise h (boxPoint P) := by
    obtain ⟨i | i | i, j⟩ := σ <;>
      simp only [Stand.rise, Stand.side, Stand.level, Stand.reach, hz] <;> linarith
  have h6 : u = σ.1.depth := by
    refine hu'.antisymm ?_
    rw [h4, ← cableHeight_depth σ.1 (σ.shift, -(ε * r))] at h5
    exact (strictMono_cableHeight _).le_iff_le.1 h5
  refine ⟨b, ?_, ?_⟩
  · rw [hyu, h6]
    cases b
    · exact sub_self _
    · exact (two_mul _).symm
  · have h7 := standCable_of_ge (h := h) σ b (y := -(ε * r)) (x := 0) (by norm_num)
    rw [sub_zero, mul_zero, sub_zero] at h7
    rw [h6, h7] at h3
    rw [boxPoint_injective h3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [strandEnd]

end FurtherNotions.RelativeHandlebody

end
