/-
The holonomies of a connection whose curvature has no part along the first angle.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Frame
import Canon.Lemmas.FurtherProofs.SplitCircles.Maps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Parallel holonomies

If the curvature of a connection for the split circles has no part along the first angle, then the
frame which is parallel in this direction turns the connection into that on the plane.  Hence the
holonomies of the loops along the first angle are parallel for the connection on the plane.

## Main results

* `FurtherProofs.SplitCircles.IsFrame.intertwines`: the frame turns the connection into that on
  the plane.
* `FurtherProofs.SplitCircles.IsFrame.intertwines_end`: the same at the ends of the turn.
* `FurtherProofs.SplitCircles.IsConnection.exists_isFrame`: the frame with its properties.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.SplitCircles

variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {w : ℝ × ℝ × ℝ → ℍ[ℝ]}

/-! ### The frame and the connection on the plane -/

/-- The lines along the first angle. -/
theorem hasDerivAt_line (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

/-- The derivative of the values of a one-form along the first angle. -/
theorem hasDerivAt_apply {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    {f' : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {s : ℝ} {x : ℝ × ℝ} (hf : HasFDerivAt f f' (s, x))
    (v : ℝ × ℝ × ℝ) : HasDerivAt (fun r => f (r, x) v) (f' (1, 0) v) s :=
  (ContinuousLinearMap.apply ℝ ℍ[ℝ] v).hasFDerivAt.comp_hasDerivAt s
    (hf.comp_hasDerivAt_of_eq s (hasDerivAt_line x s) rfl)

/-- The second derivatives of a frame, one of them along the first angle. -/
theorem fderiv_fderiv_apply (hw : ContDiffOn ℝ ∞ w slab)
    (h : ∀ p ∈ slab, fderiv ℝ w p (1, 0) = -(A p (1, 0) * w p)) {p : ℝ × ℝ × ℝ} (hp : p ∈ slab)
    {A' : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hA : HasFDerivAt A A' p) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ w) p (1, 0) v = -(A p (1, 0) * fderiv ℝ w p v + A' v (1, 0) * w p) := by
  have hwp : ContDiffAt ℝ ∞ w p := hw.contDiffAt (isOpen_slab.mem_nhds hp)
  have hF : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) p) p :=
    ((hwp.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.apply ℝ ℍ[ℝ] ((1 : ℝ), (0 : ℝ × ℝ))
  have h1 : HasFDerivAt (fun q => fderiv ℝ w q (1, 0)) (L ∘L fderiv ℝ (fderiv ℝ w) p) p :=
    L.hasFDerivAt.comp p hF
  have h2 : HasFDerivAt (fun q => A q (1, 0)) (L ∘L A') p := L.hasFDerivAt.comp p hA
  have h3 := h1.unique ((h2.mul' (hwp.differentiableAt (by simp)).hasFDerivAt).neg
    |>.congr_of_eventuallyEq (eventually_of_mem (isOpen_slab.mem_nhds hp) h))
  rw [(hwp.isSymmSndFDerivAt (by simp; norm_cast)).eq]
  simpa [L] using DFunLike.congr_fun h3 v

/-- If the curvature has no part along the first angle, then the frame turns the connection into
that on the plane. -/
theorem IsFrame.intertwines (hw : IsFrame A w) (hA : IsConnection D A) (hw' : ContDiffOn ℝ ∞ w slab)
    (hπ : ∀ x, w (Real.pi, x) = 1) (hF : ∀ p ∈ slab, ∀ v, curvature A p (1, 0) (0, v) = 0) :
    Intertwines slab A (fun p => planar A p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) w := by
  have hd : ∀ p ∈ slab, ContDiffAt ℝ ∞ w p := fun p hp => hw'.contDiffAt (isOpen_slab.mem_nhds hp)
  have hwd : ∀ p ∈ slab, HasFDerivAt w (fderiv ℝ w p) p := fun p hp =>
    ((hd p hp).differentiableAt (by simp)).hasFDerivAt
  have hAd : ∀ p ∈ slab, HasFDerivAt A (fderiv ℝ A p) p := fun p hp =>
    ((hA.contDiffOn.contDiffAt (isOpen_slab.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ p ∈ slab, fderiv ℝ w p (1, 0) = -(A p (1, 0) * w p) := fun p hp =>
    ((hwd p hp).comp_hasDerivAt_of_eq p.1 (hasDerivAt_line p.2 p.1) rfl).unique
      (hw.hasDerivAt p.2 hp.1)
  have key (x v : ℝ × ℝ) (t : ℝ) (ht : t ∈ Ioo 0 (2 * Real.pi)) :
      fderiv ℝ w (t, x) (0, v) + A (t, x) (0, v) * w (t, x) - w (t, x) * planar A x v = 0 := by
    let e : ℝ → ℍ[ℝ] := fun s => fderiv ℝ w (s, x) (0, v) + A (s, x) (0, v) * w (s, x) -
      w (s, x) * planar A x v
    have he : ∀ s ∈ Ioo 0 (2 * Real.pi), HasDerivAt e (-(A (s, x) (1, 0) * e s)) s := by
      intro s hs
      have hp : (s, x) ∈ slab := ⟨hs, mem_univ x⟩
      have hF' : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (s, x)) (s, x) :=
        (((hd _ hp).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
      refine (((hasDerivAt_apply hF' (0, v)).add ((hasDerivAt_apply (hAd _ hp) (0, v)).mul
        (hw.hasDerivAt x hs))).sub ((hw.hasDerivAt x hs).mul_const _)).congr_deriv ?_
      have h2 := hF _ hp v
      rw [curvature, sub_add, sub_eq_zero] at h2
      rw [fderiv_fderiv_apply hw' h1 hp (hAd _ hp), h2]
      simp only [e]
      noncomm_ring
    have h3 := star_mul_eq_of_hasDerivAt isOpen_Ioo isPreconnected_Ioo
      (fun s hs => hA.re (.inl ⟨hs, mem_univ x⟩) _) (fun s hs => hw.hasDerivAt x hs) he ht
      (mem_slab x).1
    have h4 : fderiv ℝ w (Real.pi, x) (0, v) = 0 :=
      DFunLike.congr_fun (((hwd _ (mem_slab x)).comp x (hasFDerivAt_prodMk_right Real.pi x)).unique
        ((hasFDerivAt_const (1 : ℍ[ℝ]) x).congr_of_eventuallyEq (.of_forall hπ))) v
    have h5 : e Real.pi = 0 := by simp [e, h4, hπ, planar]
    have h6 := (LinearTransport.star_mul_self_of_norm_eq_one (hw.norm x (Ioo_subset_Icc_self ht))).2
    rw [h5, mul_zero] at h3
    change e t = 0
    rw [← one_mul (e t), ← h6, mul_assoc, h3, mul_zero]
  refine fun p hp => ⟨(hwd p hp).differentiableAt, fun v => ?_⟩
  have h2 : fderiv ℝ w p (0, v.2) = w p * planar A p.2 v.2 - A p (0, v.2) * w p := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero]
    exact key p.2 v.2 p.1 hp.1
  have hv (L : ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) : L v = v.1 • L (1, 0) + L (0, v.2) := by
    rw [← map_smul, ← map_add]
    simp
  rw [hv, hv (A p), h1 p hp, h2, add_mul, smul_neg, smul_mul_assoc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  abel

/-! ### The ends of the turn -/

/-- The part of a connection in the directions of the plane, where the first angle is `t`. -/
def sliceForm (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
  A (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ)

/-- The derivative of a frame in the directions of the plane. -/
def planeDeriv (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (w : ℝ × ℝ × ℝ → ℍ[ℝ]) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] (w p) ∘L planar A p.2 -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (w p) ∘L sliceForm A p.1 p.2

/-- This derivative is continuous where the frame and the connection are. -/
theorem continuousWithinAt_planeDeriv {s : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}
    (hw : ContinuousWithinAt w s p) (hA : ContinuousAt A p) (hπ : Continuous (planar A)) :
    ContinuousWithinAt (planeDeriv A w) s p := by
  have h1 : ContinuousWithinAt (fun q => ContinuousLinearMap.mul ℝ ℍ[ℝ] (w q)) s p :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.continuousAt.comp_continuousWithinAt hw
  have h2 : ContinuousWithinAt (fun q => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (w q)) s p :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.continuousAt.comp_continuousWithinAt hw
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => planar A q.2 := hπ.comp continuous_snd
  have h4 : ContinuousAt (fun q => A q ∘L .inr ℝ ℝ (ℝ × ℝ)) p := hA.clm_comp continuousAt_const
  exact (h1.clm_comp h3.continuousWithinAt).sub (h2.clm_comp h4.continuousWithinAt)

/-- The frame turns the connection at any time of the turn into that on the plane, off the boundary
of the discs. -/
theorem IsFrame.intertwines_end (hw : IsFrame A w) (hA : IsConnection D A)
    (hi : Intertwines slab A (fun p => planar A p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) w) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * Real.pi)) :
    Intertwines (frontier D)ᶜ (sliceForm A t) (planar A) fun x => w (t, x) := by
  intro x hx
  have hAx : ContinuousAt A (t, x) :=
    (contDiffOn_clm_apply.2 fun v => (hA.isTwisted v).contDiffOn).continuousOn.continuousAt
      ((isOpen_slab.union (isClosed_frontier.isOpen_compl.preimage continuous_snd)).mem_nhds
        (.inr hx))
  have hc : ContinuousWithinAt (planeDeriv A w) (Icc 0 (2 * Real.pi) ×ˢ univ) (t, x) :=
    continuousWithinAt_planeDeriv (hw.continuousOn (t, x) ⟨ht, mem_univ x⟩) hAx
      hA.contDiff_planar.continuous
  have hl : (𝓝[Ioo 0 (2 * Real.pi)] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo Real.two_pi_pos.ne]
    exact ht
  have hle : 𝓝[Ioo 0 (2 * Real.pi)] t ×ˢ 𝓝 x ≤ 𝓝[Icc 0 (2 * Real.pi) ×ˢ univ] (t, x) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mono (nhdsWithin_mono _ Ioo_subset_Icc_self) le_rfl
  have h : HasFDerivAt (fun y => w (t, y)) (planeDeriv A w (t, x)) x := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (𝕜 := ℝ) (l := 𝓝[Ioo 0 (2 * Real.pi)] t)
      (f := fun s y => w (s, y)) (f' := fun s y => planeDeriv A w (s, y))
      (g' := fun y => planeDeriv A w (t, y)) ?_ ?_ (.of_forall fun y => ?_)
    · refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
      have h1 : Tendsto (fun y => planeDeriv A w (t, y)) (𝓝 x) (𝓝 (planeDeriv A w (t, x))) :=
        hc.tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(by fun_prop : Continuous fun y : ℝ × ℝ => (t, y)).tendsto x,
            .of_forall fun y => ⟨ht, mem_univ y⟩⟩)
      have h2 := Filter.Tendsto.dist (α := ℝ × ℝ →L[ℝ] ℍ[ℝ])
        (h1.comp (tendsto_snd (f := 𝓝[Ioo 0 (2 * Real.pi)] t))) (hc.tendsto.mono_left hle)
      rw [dist_self] at h2
      exact h2.eventually (gt_mem_nhds hε)
    · have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[Ioo 0 (2 * Real.pi)] t ×ˢ 𝓝 x, p.1 ∈ Ioo 0 (2 * Real.pi) :=
        tendsto_fst.eventually self_mem_nhdsWithin
      filter_upwards [h1] with p hp
      obtain ⟨hd, hv⟩ := hi p ⟨hp, mem_univ _⟩
      have h2 : fderiv ℝ w p ∘L .inr ℝ ℝ (ℝ × ℝ) = planeDeriv A w p :=
        ContinuousLinearMap.ext fun v => hv (0, v)
      exact (hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).congr_fderiv h2
    · exact (hw.continuousOn (t, y) ⟨ht, mem_univ y⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun s hs => ⟨Ioo_subset_Icc_self hs, mem_univ y⟩⟩)
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  rfl

/-- The holonomies past `q` are parallel where the connection at the end of the turn is that at its
beginning, turned by `q`. -/
theorem IsFrame.intertwines_holonomy (hw : IsFrame A w) (hA : IsConnection D A)
    (hi : Intertwines slab A (fun p => planar A p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) w) {s : Set (ℝ × ℝ)}
    (hs : s ⊆ (frontier D)ᶜ) {q : ℍ[ℝ]} (hq : q * star q = 1)
    (h : ∀ x ∈ s, ∀ v, A (2 * Real.pi, x) v = star q * A (0, x) v * q) :
    Intertwines s (planar A) (planar A) fun x => star (w (0, x)) * q * w (2 * Real.pi, x) := by
  have h0 := (hw.intertwines_end hA hi ⟨le_rfl, Real.two_pi_pos.le⟩).mono hs
  have h1 := (hw.intertwines_end hA hi ⟨Real.two_pi_pos.le, le_rfl⟩).mono hs
  have h2 : Intertwines s (sliceForm A 0) (sliceForm A (2 * Real.pi)) fun _ => q := fun x hx =>
    ⟨differentiableAt_const q, fun v => by
      rw [fderiv_fun_const, sliceForm, ContinuousLinearMap.comp_apply, h x hx, ← mul_assoc,
        ← mul_assoc, hq, one_mul]
      exact (sub_self _).symm⟩
  have h3 : ∀ x ∈ s, ∀ v, (sliceForm A 0 x v).re = 0 := fun x hx v => hA.re (.inr (hs hx)) _
  exact ((h0.star h3 fun x _ v => hA.re_planar x v).mul h2).mul h1

/-- Frames of turned connections are turned. -/
theorem IsFrame.eq_star_mul_mul (hw : IsFrame A w) (hA : IsConnection D A)
    (hπ : ∀ x, w (Real.pi, x) = 1) {q : ℍ[ℝ]} (hq : q * star q = 1) {x x' : ℝ × ℝ}
    (h : ∀ s ∈ Ioo 0 (2 * Real.pi), A (s, x') (1, 0) = star q * A (s, x) (1, 0) * q) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * Real.pi)) : w (t, x') = star q * w (t, x) * q := by
  have hq' : star q * q = 1 := by
    rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, hq]
  have hc (x : ℝ × ℝ) : ContinuousOn (fun s => w (s, x)) (Icc 0 (2 * Real.pi)) :=
    hw.continuousOn.comp (by fun_prop) fun s hs => ⟨hs, mem_univ x⟩
  refine EqOn.of_subset_closure (s := Ioo 0 (2 * Real.pi))
    (f := fun s => w (s, x')) (g := fun s => star q * w (s, x) * q) (fun s hs => ?_) (hc _)
    ((continuousOn_const.mul (hc _)).mul continuousOn_const) Ioo_subset_Icc_self
    (closure_Ioo Real.two_pi_pos.ne).ge ht
  have h1 := star_mul_eq_of_hasDerivAt (a := fun s => A (s, x') (1, 0))
    (v := fun s => star q * w (s, x) * q) isOpen_Ioo isPreconnected_Ioo
    (fun r hr => hA.re (.inl ⟨hr, mem_univ x'⟩) _) (fun r hr => hw.hasDerivAt _ hr)
    (fun r hr => (((hw.hasDerivAt x hr).const_mul (star q)).mul_const q).congr_deriv ?_) hs
    (mem_slab x).1
  · have h2 := (LinearTransport.star_mul_self_of_norm_eq_one
      (hw.norm x' (Ioo_subset_Icc_self hs))).2
    simp only [hπ, star_one, mul_one, hq'] at h1
    change w (s, x') = star q * w (s, x) * q
    rw [← one_mul (star q * w (s, x) * q), ← h2, mul_assoc (w (s, x')), h1, mul_one]
  · have h2 : star q * A (r, x) (1, 0) * (q * star q) * w (r, x) * q =
        star q * A (r, x) (1, 0) * w (r, x) * q := by rw [hq, mul_one]
    change star q * -(A (r, x) (1, 0) * w (r, x)) * q =
      -(A (r, x') (1, 0) * (star q * w (r, x) * q))
    rw [h r hr]
    rw [← sub_eq_zero] at h2
    rw [← sub_eq_zero, ← h2]
    noncomm_ring

/-- **The frame which is parallel along the first angle.** -/
theorem IsConnection.exists_isFrame (hD : IsOpen D) (hA : IsConnection D A)
    (hF : ∀ p ∈ slab, ∀ v, curvature A p (1, 0) (0, v) = 0) :
    ∃ w, IsFrame A w ∧ (∀ x, w (Real.pi, x) = 1) ∧
      Intertwines slab A (fun p => planar A p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) w ∧
      Intertwines D (planar A) (planar A) (holonomy w) ∧
      Intertwines (closure D)ᶜ (planar A) (planar A) (twistedHolonomy w) ∧
      ∀ t ∈ Icc 0 (2 * Real.pi), ∀ y z,
        w (t, y + 2 * Real.pi, z) = star ⟨0, 0, 1, 0⟩ * w (t, y, z) * ⟨0, 0, 1, 0⟩ := by
  obtain ⟨w, hw, hws, hπ⟩ := hA.exists_contDiffOn_frame
  have hi := hw.intertwines hA hws hπ hF
  refine ⟨w, hw, hπ, hi, ?_, ?_, fun t ht y z => ?_⟩
  · have h := hw.intertwines_holonomy hA hi (s := D) (q := 1)
      (fun x hx h => h.2 (hD.interior_eq.symm ▸ hx)) (by simp) fun x hx v => by
        have h := (hA.isTwisted v).add_of_mem (t := 0) hx
        rw [star_one, one_mul, mul_one, ← h, zero_add]
    simp only [mul_one] at h
    exact h
  · have hI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star ⟨0, 1, 0, 0⟩ = 1 := by ext <;> simp
    exact hw.intertwines_holonomy hA hi (s := (closure D)ᶜ) (fun x hx h => hx h.1) hI
      fun x hx v => by
        have h := (hA.isTwisted v).add_of_notMem (t := 0) hx
        rwa [zero_add] at h
  · have hJ : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * star ⟨0, 0, 1, 0⟩ = 1 := by ext <;> simp
    exact hw.eq_star_mul_mul hA hπ hJ
      (fun s hs => (hA.isTwisted (1, 0)).turn (.inl ⟨hs, mem_univ _⟩)) ht

end FurtherProofs.SplitCircles
