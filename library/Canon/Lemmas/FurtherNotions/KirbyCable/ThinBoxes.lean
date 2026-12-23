/-
Thin boxes along the arcs of a component between the coupons of a picture.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Extension
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingOrder

/-!
# Thin boxes along the arcs

The tube of a handle slide is divided into arcs, which run from coupon to coupon.  Boxes along the
arcs that are thin enough are embedded and disjoint.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs.exists_isThin`: there
  are such boxes.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {C : S.Crossings}
  {r a b : AttachingMap → Bool → ℝ} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}

/-- A function with positive derivative in the third direction increases in this direction. -/
theorem strictMonoOn_last {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x y : ℝ}
    (h : ∀ z ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ f (x, y, z) (0, 0, 1)) :
    StrictMonoOn (fun z => f (x, y, z)) (Icc 0 1) := by
  have hd : ∀ z, HasDerivAt (fun z => f (x, y, z)) (fderiv ℝ f (x, y, z) (0, 0, 1)) z := fun z =>
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (x, y, z)) z
      (hf.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [(hd z).deriv]
  exact h z (interior_subset hz)

/-- The arcs lie behind one another. -/
theorem IsArcs.lt (h : C.IsArcs r a b L) {k k' : Fin (C.count + 1)} (hk : k < k') {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) {z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) :
    L k (0, y, z) < L k' (0, y, z') := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans_le (Fin.le_last _)).ne
  exact (h.lt_crossing le_rfl hy hz).trans (h.crossing_lt (Fin.castSucc_lt_iff_succ_le.1 hk) hy hz')

/-- **There are thin boxes** along the arcs. -/
theorem IsArcs.exists_isThin (h : C.IsArcs r a b L) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ Ψ, C.IsThin L ε Ψ := by
  have hA : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1 * (x.2.1 - 1 / 2), x.2.2) := by fun_prop
  -- the coordinates in which the arcs are charts
  let U : Fin (C.count + 1) → Set (ℝ × ℝ × ℝ) := fun k =>
    {q | (q.1, q.2.1, L k q) ∈ S.free ∧ 0 < fderiv ℝ (L k) q (0, 0, 1)}
  have hU : ∀ k, IsOpen (U k) := fun k =>
    (isOpen_free.preimage (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (h.contDiff k).continuous))).inter (isOpen_lt continuous_const
        (((h.contDiff k).continuous_fderiv (by simp)).clm_apply continuous_const))
  have h0 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ k,
      (ε * (q.1 - 1 / 2), q.2) ∈ U k :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun q hq => eventually_all.2 fun k =>
      hA.continuousAt.eventually ((hU k).mem_nhds (by
        show (0 * (q.1 - 1 / 2), q.2) ∈ U k
        rw [zero_mul]
        exact ⟨h.mem_free k _ ⟨hq.1.2.1, hq.2.2.1⟩ _ ⟨hq.1.2.2, hq.2.2.2⟩,
          h.deriv_pos k _ ⟨hq.1.2.1, hq.2.2.1⟩ _ ⟨hq.1.2.2, hq.2.2.2⟩⟩))
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ k k', k < k' →
      L k (ε * (x.1.1 - 1 / 2), x.1.2) < L k' (ε * (x.1.1 - 1 / 2), x.1.2.1, x.2) :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx =>
      eventually_all.2 fun k => eventually_all.2 fun k' => eventually_imp_distrib_left.2 fun hk =>
        ContinuousAt.eventually_lt
          (f := fun z : ℝ × (ℝ × ℝ × ℝ) × ℝ => L k (z.1 * (z.2.1.1 - 1 / 2), z.2.1.2))
          (g := fun z : ℝ × (ℝ × ℝ × ℝ) × ℝ => L k' (z.1 * (z.2.1.1 - 1 / 2), z.2.1.2.1, z.2.2))
          ((h.contDiff k).continuous.comp (by fun_prop)).continuousAt
          ((h.contDiff k').continuous.comp (by fun_prop)).continuousAt (by
            simp only [zero_mul]
            exact h.lt hk ⟨hx.1.1.2.1, hx.1.2.2.1⟩ ⟨hx.1.1.2.2, hx.1.2.2.2⟩ hx.2)
  filter_upwards [nhdsWithin_le_nhds h0, nhdsWithin_le_nhds h1, Ioc_mem_nhdsGT one_pos]
    with ε h0 h1 hε
  have hT : ∀ k, ContDiff ℝ ∞ (thin L k ε) := fun k => by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ε * (q.1 - 1 / 2) :=
      contDiff_const.mul (contDiff_fst.sub contDiff_const)
    exact h2.prodMk (contDiff_snd.fst.prodMk
      ((h.contDiff k).comp (h2.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd))))
  choose Ψ hΨ hΨ' using fun k => CouponTurn.exists_contDiff_eventuallyEq
    (isCompact_Icc (a := (0 : ℝ × ℝ × ℝ)) (b := 1)) (isOpen_free.preimage (hT k).continuous)
    (fun q hq => (h0 q hq k).1) ((contDiff_toCube V.height).comp_contDiffOn
      (contDiffOn_drawn.comp (hT k).contDiffOn fun q hq => hq))
  have hinj : ∀ k k', ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ q' ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q = Ψ k' q' →
      k = k' ∧ q = q' := by
    rintro k k' ⟨x, y, z⟩ hq ⟨x', y', z'⟩ hq' e
    have h2 := injOn_drawn (h0 _ hq k).1 (h0 _ hq' k').1 (injective_toCube V
      ((hΨ' k _ hq).eq_of_nhds.symm.trans (e.trans (hΨ' k' _ hq').eq_of_nhds)))
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl, h4⟩ := h2
    obtain rfl : x = x' := by simpa using mul_left_cancel₀ hε.1.ne' h3
    obtain hk | rfl | hk := lt_trichotomy k k'
    · exact absurd h4 (h1 ((x, y, z), z') ⟨hq, hq'.1.2.2, hq'.2.2.2⟩ k k' hk).ne
    · refine ⟨rfl, congrArg (fun z => (x, y, z)) ((strictMonoOn_last (h.contDiff k) fun z hz =>
        (h0 (x, y, z) ⟨⟨hq.1.1, hq.1.2.1, hz.1⟩, hq.2.1, hq.2.2.1, hz.2⟩ k).2).injOn
        ⟨hq.1.2.2, hq.2.2.2⟩ ⟨hq'.1.2.2, hq'.2.2.2⟩ h4)⟩
    · exact absurd h4 (h1 ((x, y, z'), z) ⟨hq', hq.1.2.2, hq.2.2.2⟩ k' k hk).ne'
  refine ⟨Ψ, hε.1, hε.2, ⟨hΨ, fun k q hq q' hq' e => (hinj k k q hq q' hq' e).2, fun k q hq => ?_,
    fun k q hq => ?_, fun k k' hk => disjoint_left.2 ?_⟩, fun k q hq => (h0 q hq k).1,
    fun k q hq => (h0 q hq k).2, fun k q hq => hΨ' k q hq⟩
  · rw [(hΨ' k q hq).eq_of_nhds]
    have h2 : 0 < S.drawn (thin L k ε q) 2 ∧ S.drawn (thin L k ε q) 2 < V.height :=
      (OneHandlebody.mem_cut.1 (drawn_mem (h0 q hq k).1)).1
    exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by
      show -1 < S.drawn (thin L k ε q) 2
      linarith, by
      show S.drawn (thin L k ε q) 2 < _
      linarith⟩
  · have h2 := (((contDiff_toCube V.height).comp_contDiffOn contDiffOn_drawn).contDiffAt
      (isOpen_free.mem_nhds (h0 q hq k).1)).differentiableAt (by simp) |>.hasFDerivAt
    have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ε * (q.1 - 1 / 2))
        (ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.sub_const _).const_mul ε
    have h4 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => L k (ε * (q.1 - 1 / 2), q.2)) _ q :=
      HasFDerivAt.comp (g := L k) q ((h.contDiff k).differentiable (by simp) _).hasFDerivAt
        (h3.prodMk (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
    have h5 := HasFDerivAt.comp (g := toCube V.height ∘ S.drawn) q h2
      (h3.prodMk (hasFDerivAt_snd.fst.prodMk h4))
    set A := fderiv ℝ (toCube V.height ∘ S.drawn) (thin L k ε q)
    have h6 : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (Ψ k) q v = A (ε * v.1, v.2.1, 0) +
        fderiv ℝ (L k) (ε * (q.1 - 1 / 2), q.2) (ε * v.1, v.2) • A (0, 0, 1) := fun v => by
      rw [(hΨ' k q hq).fderiv_eq.trans h5.fderiv, ← map_smul, ← map_add]
      refine congrArg A (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    have h7 : ∀ (u v w : ℝ × ℝ × ℝ) (a b c : ℝ),
        det3 (ε • u + a • w) (v + b • w) (0 + c • w) = ε * c * det3 u v w := fun u v w a b c => by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero]
      ring
    have h8 := mul_pos (mul_pos hε.1 (h0 q hq k).2) (det_drawn_pos (h0 q hq k).1)
    have h9 : A (ε, 0, 0) = ε • A (1, 0, 0) := by
      rw [← map_smul]
      simp
    rw [h6, h6, h6]
    simp only [mul_one, mul_zero]
    rw [h9, show A (0, 0, 0) = 0 from map_zero A, h7]
    exact h8
  · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    exact hk (hinj k' k q' hq' q hq e).1.symm

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

end
