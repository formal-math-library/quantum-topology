/-
A closed strand run against its parameter.
-/
import Canon.Lemmas.Kirby.DiskValue.Seam
import Canon.Lemmas.Kirby.DiskValue.Threaded
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# A closed strand run against its parameter

A closed component of a diagram without coupons is one annulus.  Its direction is free, and so is
the direction of the strand through a given point off this component.

## Main results

* `Kirby.DiskValue.IsLoop.annular_eq_true`: a closed component is an annulus.
* `Kirby.DiskValue.exists_outward_smul_deriv_eq`: the directions along it agree.
* `Kirby.DiskValue.exists_against`: the diagram with the directions that are asked for.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram FurtherNotions.KirbyValue
open scoped ContDiff

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {S : V}
  {A B : Boundary V} {D : Diagram A B}

/-- A closed component which a ribbon of a diagram without coupons meets is this ribbon, an
annulus. -/
theorem IsLoop.annular_eq_true {C : Set (ℝ × ℝ × ℝ)} (hC : IsLoop D.figure C)
    (h0 : D.graph.coupons = 0) {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s ∈ C) : D.graph.annular r = true ∧ D.strand r '' Icc 0 1 = C := by
  have hc r := (D.strand_contDiff r).continuous
  have h1 : D.strand r '' Icc 0 1 ⊆ C := by
    refine (hC.subset_or_disjoint (isPreconnected_Icc.image _ (hc r).continuousOn) ?_).resolve_right
      fun h2 => disjoint_left.1 h2 ⟨s, hs, rfl⟩ h
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  refine ⟨by_contra fun ha => ?_, h1.antisymm ?_⟩
  · obtain ⟨top, a, -, -, -, h2, -⟩ :=
      D.free_end (r, false) (D.isFree_of_coupons_eq_zero h0 (by simpa using ha) false)
    have h3 := hC.height_mem _ (h1 ⟨level false, level_mem_Icc _, h2⟩)
    cases top <;> simp [level] at h3
  · refine TangleB.subset_of_isPreconnected_of_subset_iUnion (K := fun r => D.strand r '' Icc 0 1)
      (fun r => (isCompact_Icc.image (hc r)).isClosed) ?_ hC.isPreconnected (fun p hp => ?_)
      ⟨_, h, s, hs, rfl⟩
    · rintro r r' ⟨_, ⟨s, hs, rfl⟩, s', hs', e⟩
      exact (D.eq_of_strand_eq hs' hs e).1.symm
    · obtain ⟨_, ⟨r, s, hs, -, -, -, -, -, rfl⟩, rfl⟩ := hC.subset hp
      exact mem_iUnion.2 ⟨r, s, hs, rfl⟩

/-- **The directions along a closed curve agree.**  An annulus on a closed curve has a direction
that is everywhere against the parameter of the curve. -/
theorem exists_outward_smul_deriv_eq {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) (hγ' : ∀ s, deriv γ s ≠ 0) (h : range γ ⊆ range (D.strand r)) :
    ∃ b, ∀ s t, D.strand r s = γ t → ∃ x < (0 : ℝ), outward b • deriv (D.strand r) s =
      x • deriv γ t := by
  have hmod (s t) (e : D.strand r s = D.strand r t) : ∃ k : ℤ, s - t = k := by
    obtain ⟨m, hm⟩ := exists_fract_eq s
    obtain ⟨n, hn⟩ := exists_fract_eq t
    rw [← D.strand_add_intCast hr s m, ← D.strand_add_intCast hr t n] at e
    obtain ⟨-, h1 | ⟨-, h1⟩⟩ := D.strand_injective _ _ _ _ (Ico_subset_Icc_self hm)
      (Ico_subset_Icc_self hn) e
    · exact ⟨n - m, by push_cast; linarith⟩
    · exact absurd h1 (abs_lt.2 ⟨by linarith [hm.1, hn.2], by linarith [hm.2, hn.1]⟩).ne
  have hd (t : ℝ) : HasDerivAt (fun t => γ (T * t)) (T • deriv γ (T * t)) t := by
    have h1 := (hasDerivAt_id t).const_mul T
    rw [mul_one] at h1
    exact (hγ.differentiable (by simp) _).hasDerivAt.scomp t h1
  have hz (t : ℝ) (n : ℤ) : γ (T * (t + n)) = γ (T * t) := by
    rw [mul_add, mul_comm T n]
    exact hper.int_mul n _
  obtain ⟨b, ψ, hψ, -, e⟩ := TangleB.exists_isIncrDiffeo_of_range_subset (D.strand_contDiff r)
    (D.annular_periodic r hr).1 (fun t => by
      obtain ⟨n, hn⟩ := exists_fract_eq t
      rw [← D.deriv_strand_add_intCast hr t n]
      exact D.deriv_strand_ne_zero r (Ico_subset_Icc_self hn)) hmod
    (γ' := fun t => γ (T * t)) (hγ.comp (contDiff_const.mul contDiff_id))
    (fun t => by simpa using hz t 1) (fun t => by
      rw [(hd t).deriv]
      exact smul_ne_zero hT.ne' (hγ' _))
    (fun s t e => by
      obtain ⟨m, hm⟩ := exists_fract_eq s
      obtain ⟨n, hn⟩ := exists_fract_eq t
      have key {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : T * x ∈ Ico 0 T :=
        ⟨mul_nonneg hT.le hx.1, mul_lt_of_lt_one_right hT hx.2⟩
      have h1 := mul_left_cancel₀ hT.ne' (hinj (key hm) (key hn) (by rw [hz, hz]; exact e))
      exact ⟨n - m, by push_cast; linarith⟩)
    (by
      rintro _ ⟨t, rfl⟩
      exact h ⟨_, rfl⟩)
  refine ⟨b, fun s t hst => ?_⟩
  have ht : T * (t / T) = t := mul_div_cancel₀ t hT.ne'
  set τ := t / T
  obtain ⟨k, hk⟩ := hmod _ _ (hst.trans ((congrArg γ ht.symm).trans (e τ)))
  have h1 : HasDerivAt (TangleB.negParam b) (-outward b) (ψ τ) := by
    cases b
    · rw [show -outward false = 1 from neg_neg 1]
      exact hasDerivAt_id' _
    · exact hasDerivAt_neg _
  have h2 := (((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp τ
    (h1.comp τ (hψ.1.differentiable (by simp) τ).hasDerivAt)).unique
    ((hd τ).congr_of_eventuallyEq (.of_forall fun t => (e t).symm))
  have h3 : deriv (D.strand r) (TangleB.negParam b (ψ τ)) = deriv (D.strand r) s := by
    rw [← D.deriv_strand_add_intCast hr _ k]
    exact congrArg _ (by linarith)
  have h4 := (hψ.2.1 τ).ne'
  refine ⟨-(T / deriv ψ τ), neg_lt_zero.2 (div_pos hT (hψ.2.1 τ)), ?_⟩
  rw [ht] at h2
  rw [← h3, neg_smul, div_eq_inv_mul, mul_smul, ← h2, smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- Directions of the ribbons of a diagram induce directions of the points of its boundaries. -/
theorem exists_face_directions (D : Diagram A B) (d : Fin D.graph.ribbons → Bool) (top : Bool) :
    ∃ w : ℝ × ℝ → Bool, ∀ (b : Fin D.graph.ribbons × Bool) (p : ℝ × ℝ),
      D.graph.annular b.1 = false →
      D.strand b.1 (level b.2) = (p.1, p.2, level top) → w p = ((b.2 == d b.1) == top) := by
  classical
  refine ⟨fun p => decide (∃ b : Fin D.graph.ribbons × Bool, D.graph.annular b.1 = false ∧
    D.strand b.1 (level b.2) = (p.1, p.2, level top) ∧ (b.2 == d b.1) = top), fun b p hb h => ?_⟩
  rw [Bool.beq_eq_decide_eq (b.2 == d b.1), decide_eq_decide]
  exact ⟨fun ⟨b', hb', h', h5⟩ => end_injective D hb' (h'.trans h.symm) ▸ h5,
    fun h5 => ⟨b, hb, h, h5⟩⟩

/-- **A closed strand run against its parameter.**  The closed component `γ` of a diagram without
coupons is run against its parameter, and the strand through the point `q` downwards. -/
theorem exists_against (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
    (h0 : D.graph.coupons = 0) (hD : IsColoured S D) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {T : ℝ} (hT : 0 < T) (hper : ∀ s, γ (s + T) = γ s) (hinj : InjOn γ (Ico 0 T))
    (hγ' : ∀ s, deriv γ s ≠ 0) (hC : IsLoop D.figure (range γ)) {q : ℝ × ℝ × ℝ}
    (hq : q ∉ range γ) (hq' : ∀ z ∈ D.figure.1, z.1 = q → z.2.1.2.2 ≠ 0) :
    ∃ (A' B' : Boundary V) (D' : Diagram A' B'), A'.IsCentred ∧ B'.IsCentred ∧
      D'.graph.coupons = 0 ∧ IsColoured S D' ∧ framedPoints D'.figure = framedPoints D.figure ∧
      (∀ z ∈ D'.figure.1, ∀ s, z.1 = γ s → ∃ x < (0 : ℝ), z.2.1 = x • deriv γ s) ∧
      ∀ z ∈ D'.figure.1, z.1 = q → z.2.1.2.2 < 0 := by
  have key (r : Fin D.graph.ribbons) : ∃ b : Bool, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t, D.strand r s = γ t → ∃ x < (0 : ℝ), outward b • deriv (D.strand r) s = x • deriv γ t) ∧
      (D.strand r s = q → (outward b • deriv (D.strand r) s).2.2 < 0) := by
    by_cases h1 : ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ range γ
    · obtain ⟨s, hs, h⟩ := h1
      obtain ⟨hr, h2⟩ := hC.annular_eq_true h0 hs h
      obtain ⟨b, hb⟩ := exists_outward_smul_deriv_eq hr hγ hT hper hinj hγ'
        (h2 ▸ image_subset_range _ _)
      exact ⟨b, fun s hs => ⟨hb s, fun e => absurd (h2.le ⟨s, hs, e⟩) hq⟩⟩
    by_cases h2 : ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = q
    · obtain ⟨s, hs, e⟩ := h2
      refine ⟨decide ((deriv (D.strand r) s).2.2 < 0), fun s' hs' =>
        ⟨fun t e' => absurd ⟨s', hs', t, e'.symm⟩ h1, fun e' => ?_⟩⟩
      rw [(D.eq_of_strand_eq hs' hs (e'.trans e.symm)).2.1]
      have h3 : (deriv (D.strand r) s).2.2 ≠ 0 := fun h3 =>
        hq' _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ e (mul_eq_zero_of_right _ h3)
      by_cases h4 : (deriv (D.strand r) s).2.2 < 0
      · simp [h4, outward]
      · simpa [h4, outward] using lt_of_le_of_ne (not_lt.1 h4) h3.symm
    · exact ⟨true, fun s hs => ⟨fun t e => absurd ⟨s, hs, t, e.symm⟩ h1,
        fun e => absurd ⟨s, hs, e⟩ h2⟩⟩
  choose d hd using key
  obtain ⟨u, hu⟩ := exists_face_directions D d false
  obtain ⟨u', hu'⟩ := exists_face_directions D d true
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_directed D h0 hD d (u := u) (u' := u')
      fun b top p hb h => by
    cases top
    exacts [hu b p hb.1 h, hu' b p hb.1 h]
  refine ⟨_, _, D', isCentred_directed hA _, isCentred_directed hB _, h1, h2, h3,
    fun z hz t e => ?_, fun z hz e => ?_⟩ <;> obtain ⟨r, s, hs, e', x, hx, h⟩ := h4 z hz
  · obtain ⟨y, hy, h5⟩ := (hd r s hs).1 t (e'.symm.trans e)
    exact ⟨x * y, mul_neg_of_pos_of_neg hx hy, by rw [h, h5, mul_smul]⟩
  · rw [h]
    exact mul_neg_of_pos_of_neg hx ((hd r s hs).2 (e'.symm.trans e))

end Kirby.DiskValue

end
