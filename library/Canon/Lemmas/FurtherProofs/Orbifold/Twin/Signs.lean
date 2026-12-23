/-
Composites of flat paths and signs of loops.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signs of loops

The composite of two flat paths is a flat path, and its transports are the products of theirs.  So
signs of closed curves are signs of loops.

## Main results

* `FurtherProofs.Orbifold.isFlatPath_composite`: composites of flat paths.
* `FurtherProofs.Orbifold.curveTransport_composite`: their transports.
* `FurtherProofs.Orbifold.IsSign.isLoopSign`: signs of loops.
* `FurtherProofs.Orbifold.IsSign.eq_of_isFlatPath`: conjugate loops have the same sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {x y z : M} {c d : ℝ → M} {R : Set M} {χ χ' : (ℝ → M) → ℝ}

section Composite

variable (hc : IsFlatPath x y c) (hd : IsFlatPath y z d)

include hc hd

/-- The first path of a composite. -/
theorem composite_early {t : ℝ} (ht : t ≤ 5 / 9) : composite c d t = c (6 * t - 2) := by
  rw [composite]
  refine ite_eq_left_iff.2 fun h => ?_
  rw [hd.2.1 _ (by linarith), hc.2.2 _ (by linarith)]

/-- The second path of a composite. -/
theorem composite_late {t : ℝ} (ht : 4 / 9 ≤ t) : composite c d t = d (6 * t - 3) := by
  rw [composite]
  refine ite_eq_right_iff.2 fun h => ?_
  rw [hd.2.1 _ (by linarith), hc.2.2 _ (by linarith)]

/-- Composites of flat paths are flat. -/
theorem isFlatPath_composite : IsFlatPath x z (composite c d) := by
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t (1 / 2) with h | h
    · refine (hc.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
        t).congr_of_eventuallyEq (f := fun t => c (6 * t - 2)) ?_
      filter_upwards [Iio_mem_nhds (show t < 5 / 9 by linarith)] with s hs
      exact composite_early hc hd (le_of_lt hs)
    · refine (hd.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
        t).congr_of_eventuallyEq (f := fun t => d (6 * t - 3)) ?_
      filter_upwards [Ioi_mem_nhds (show 4 / 9 < t by linarith)] with s hs
      exact composite_late hc hd (le_of_lt hs)
  · rw [composite_early hc hd (by linarith), hc.2.1 _ (by linarith)]
  · rw [composite_late hc hd (by linarith), hd.2.2 _ (by linarith)]

/-- The composite runs through the points of the two paths. -/
theorem range_composite : range (composite c d) = range c ∪ range d := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    rw [composite]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 1 with h | h
    · exact ⟨(s + 2) / 6, by rw [composite_early hc hd (by linarith)]; ring_nf⟩
    · exact ⟨1 / 2, by rw [composite_early hc hd (by norm_num), hc.2.2 s (by linarith),
        hc.2.2 _ (by norm_num)]⟩
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · exact ⟨1 / 2, by rw [composite_late hc hd (by norm_num), hd.2.1 s (by linarith),
        hd.2.1 _ (by norm_num)]⟩
    · exact ⟨(s + 3) / 6, by rw [composite_late hc hd (by linarith)]; ring_nf⟩

end Composite

section Transport

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The transport along a curve over an interval in which it runs like another one. -/
theorem curveTransport_eq_mul {A : Form M} (hA : IsConnection A) (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c)
    (hd : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ d) {r s : ℝ}
    (h : ∀ t, -(1 / 6) < t → t < 7 / 6 → c ((s - r) * t + r) = d t) :
    curveTransport e A c s = curveTransport e A d 1 * curveTransport e A c r := by
  have hψ : ContDiff ℝ ∞ fun t : ℝ => (s - r) * t + r :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  obtain ⟨h1, -⟩ := curveTransport_congr e hd hA hA (hc.comp hψ.contMDiff)
    (convex_Ioo (-(1 / 6) : ℝ) (7 / 6)) (by norm_num) (fun t ht =>
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s hs.1 hs.2) (τ := 1)
        (by norm_num)
  rw [curveTransport_comp e hc hA hψ, mul_one, mul_zero, zero_add, sub_add_cancel] at h1
  rw [← h1, mul_assoc, (star_mul_curveTransport e hc hA r).1, mul_one]

/-- The transports along a composite. -/
theorem curveTransport_composite (hc : IsFlatPath x y c) (hd : IsFlatPath y z d) {A : Form M}
    (hA : IsConnection A) :
    curveTransport e A (composite c d) 1 = curveTransport e A d 1 * curveTransport e A c 1 := by
  have hw := (isFlatPath_composite hc hd).1
  have h0 (p : M) : curveTransport e A (fun _ => p) 1 = 1 := by
    have h := curveTransport_comp e (c := fun _ => p) contMDiff_const hA
      (ψ := fun _ => 0) contDiff_const 1
    rwa [curveTransport_zero e contMDiff_const hA, one_mul, star_one] at h
  rw [curveTransport_eq_mul e hA hw (contMDiff_const (c := z)) (r := 2 / 3) fun t h _ => by
      rw [composite_late hc hd (by linarith), hd.2.2 _ (by linarith)],
    curveTransport_eq_mul e hA hw hd.1 (r := 1 / 2) fun t h _ => by
      rw [composite_late hc hd (by linarith)]; ring_nf,
    curveTransport_eq_mul e hA hw hc.1 (r := 1 / 3) fun t _ h => by
      rw [composite_early hc hd (by linarith)]; ring_nf,
    curveTransport_eq_mul e hA hw (contMDiff_const (c := x)) (r := 0) fun t _ h => by
      rw [composite_early hc hd (by linarith), hc.2.1 _ (by linarith)],
    h0, h0, curveTransport_zero e hw hA, one_mul, one_mul, mul_one]

end Transport

namespace IsSign

/-- Products of signs. -/
theorem mul (hχ : IsSign R χ) (hχ' : IsSign R χ') : IsSign R (χ * χ') where
  eq_one_or y := by
    rw [Pi.mul_apply]
    rcases hχ.eq_one_or y with h | h <;> rcases hχ'.eq_one_or y with h' | h' <;> simp [h, h']
  map_composite hy hz hyR hzR := by
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hχ.map_composite hy hz hyR hzR,
      hχ'.map_composite hy hz hyR hzR]
    ring
  eventually_eq hy hy' hyR := by
    filter_upwards [hχ.eventually_eq hy hy' hyR, hχ'.eventually_eq hy hy' hyR] with z h h' hz hz'
    rw [Pi.mul_apply, Pi.mul_apply, h hz hz', h' hz hz']

/-- Signs of closed curves are signs of loops. -/
theorem isLoopSign [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (e : OrientedFrame o) (hχ : IsSign R χ) (x : M) : IsLoopSign e R x χ where
  eq_one_or := hχ.eq_one_or
  exists_mul hy hz hyR hzR := ⟨_, isFlatPath_composite hy hz,
    (range_composite hy hz).trans_subset (union_subset hyR hzR), hχ.map_composite hy hz hyR hzR,
      fun _ => curveTransport_composite e hy hz⟩

/-- The sign of a closed curve does not change when its clock moves. -/
theorem eq_of_clock (hχ : IsSign R χ) (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) (hcR : range c ⊆ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ s ∈ Icc (0 : ℝ) 1,
      c ((1 - s) * f (2 * Real.pi) + s * g (2 * Real.pi)) = c ((1 - s) * f 0 + s * g 0)) :
    χ (c ∘ f) = χ (c ∘ g) := by
  have h1 (s : ℝ) : ContDiff ℝ ∞ fun t => (1 - s) * f t + s * g t :=
    (contDiff_const.mul hf).add (contDiff_const.mul hg)
  let F : C(unitInterval × ℝ, M) := ⟨fun p => c ((1 - p.1) * f p.2 + p.1 * g p.2),
    hc.continuous.comp (by have := hf.continuous; have := hg.continuous; fun_prop)⟩
  have h2 : IsLocallyConstant fun s => χ (F.curry s) := (IsLocallyConstant.iff_eventually_eq _).2
    fun s => by
      have h3 (s : unitInterval) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (F.curry s) :=
        hc.comp (h1 s).contMDiff
      filter_upwards [F.curry.continuous.tendsto s (hχ.eventually_eq (h3 s) (h s s.2)
        ((range_comp_subset_range _ c).trans hcR))] with r hr
      exact hr (h3 r) (h r r.2)
  have h3 := h2.apply_eq_of_preconnectedSpace 0 1
  refine Eq.trans (congrArg χ (funext fun t => ?_)) (h3.trans (congrArg χ (funext fun t => ?_)))
  · simp [F]
  · simp [F]

/-- **Conjugate loops** have the same sign, also if the second one has another clock. -/
theorem eq_of_isFlatPath (hχ : IsSign R χ) (hc : IsFlatPath x y c)
    (hcR : range c ⊆ R) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (hγ0 : γ 0 = y)
    (hγ1 : γ (2 * Real.pi) = y) (hγR : range γ ⊆ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ t ≤ 1 / 3, φ t = 0) (hφ1 : ∀ t, 2 / 3 ≤ t → φ t = 2 * Real.pi) :
    χ (composite (composite c (γ ∘ φ)) fun t => c (1 - t)) = χ γ := by
  have h1 : IsFlatPath y y (γ ∘ φ) := ⟨hγ.comp hφ.contMDiff,
    fun t ht => by rw [Function.comp_apply, hφ0 t ht, hγ0],
    fun t ht => by rw [Function.comp_apply, hφ1 t ht, hγ1]⟩
  have h2 := isFlatPath_composite hc h1
  have h3 := isFlatPath_composite h2 hc.symm
  have h4 : range (composite (composite c (γ ∘ φ)) fun t => c (1 - t)) ⊆ R := by
    rw [range_composite h2 hc.symm, range_composite hc h1]
    exact union_subset (union_subset hcR ((range_comp_subset_range φ γ).trans hγR))
      ((range_comp_subset_range (fun t => 1 - t) c).trans hcR)
  have h5 : flatTime 0 = 0 := flatTime_early (by norm_num)
  have h6 : flatTime (2 * Real.pi) = 1 := flatTime_late (by linarith [Real.pi_gt_three])
  have h7 : ContDiff ℝ ∞ fun t => 3 * flatTime t := contDiff_const.mul contDiff_flatTime
  calc
    _ = χ (composite (composite c (γ ∘ φ)) (fun t => c (1 - t)) ∘ fun t => 3 * flatTime t) :=
      hχ.eq_of_clock h3.1 h4 contDiff_id h7 fun s hs => by
        rw [h3.2.2 _ ?_, h3.2.1 _ ?_]
        · simp [h5]
        · rw [h6, id]
          nlinarith [hs.1, hs.2, Real.pi_gt_three]
    _ = χ (composite (composite c (γ ∘ φ)) (fun t => c (1 - t)) ∘ fun t =>
          1 / 12 * flatTime t + 5 / 12) :=
      hχ.eq_of_clock h3.1 h4 h7 ((contDiff_const.mul contDiff_flatTime).add contDiff_const)
        fun s hs => by
          rw [h5, h6, composite_late h2 hc.symm (by linarith [hs.2]),
            composite_early h2 hc.symm (by linarith [hs.2]),
            composite_early hc h1 (by linarith [hs.2])]
          ring_nf
    _ = χ (γ ∘ fun t => φ (3 * flatTime t)) := congrArg χ (funext fun t => by
        have h8 : 0 ≤ flatTime t := Real.smoothTransition.nonneg _
        have h9 : flatTime t ≤ 1 := Real.smoothTransition.le_one _
        rw [Function.comp_apply, composite_early h2 hc.symm (by linarith),
          composite_late hc h1 (by linarith)]
        simp only [Function.comp_apply]
        ring_nf)
    _ = χ (γ ∘ id) := hχ.eq_of_clock hγ hγR (hφ.comp h7) contDiff_id fun s _ => by
        rw [h5, h6, hφ1 _ (by norm_num), hφ0 _ (by norm_num), id, id]
        ring_nf
        rw [hγ0, mul_comm, hγ1]

end IsSign

/-- The trivial signs. -/
theorem isSign_one : IsSign R 1 where
  eq_one_or _ := .inl rfl
  map_composite _ _ _ _ := (mul_one 1).symm
  eventually_eq _ _ _ := .of_forall fun _ _ _ => rfl

end FurtherProofs.Orbifold
