/-
Connections on the product of the line with a three-manifold which do not change with the time, up
to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantPath
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowNeckEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Steep

/-!
# Connections without mixed curvature

If the mixed part of the curvature of a connection on the product of the line with a closed
three-manifold vanishes, the connections on the slices are gauge equivalent to each other.  So the
connection is gauge equivalent to a constant path, and it has the same limit at both ends.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.isGaugeEquivalent_of_isNearSlice`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction G N] {o : Manifold.Orientation (𝓡 3) N} {f : InstantonFloer.Closed.OrientedFrame o}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A X : Fin 4 → M → ℍ[ℝ]} {x y : Fin 3 → N → ℍ[ℝ]}

/-- **A connection without mixed curvature** which is near `x` and near `y` on some slices is gauge
equivalent to the constant path `x`, and `x` and `y` are gauge equivalent. -/
theorem IsProductPart.isGaugeEquivalent_of_isNearSlice (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) (hF : ∀ (i : Fin 3) p,
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) 0 i.succ p = 0)
    (hx : IsConnection (𝓡 3) q x) (hy : IsConnection (𝓡 3) q y)
    (hAx : ∀ ε > 0, ∃ t, IsNearSlice q f.isFrame (productForm R j A) x t ε)
    (hAy : ∀ ε > 0, ∃ t, IsNearSlice q f.isFrame (productForm R j A) y t ε) :
    IsGaugeEquivalent f.toFun q x y ∧ ∀ X, IsConnection I q X → (∀ t, IsConstantAt R j X x t) →
      IsGaugeEquivalent e q A X := by
  have hs := h.isConnectionOver he ht ht' hA
  obtain ⟨u, hu, hug, hud, -, hud'⟩ := exists_temporalGauge (e := f) (q := q)
    (B := fun t => sliceForm R j A t) (γ := fun t y => productForm R j A 0 (t, y)) ht'.norm_eq_one
    (fun i p => h.contMDiffAt_productForm (mem_univ _) (fun k => (hA k).1) i.succ)
    (fun p => h.contMDiffAt_productForm (mem_univ _) (fun k => (hA k).1) 0)
    (fun t y => hs.re_eq_zero 0 _ (mem_univ _)) fun t g y => hs.smul 0 g t y (mem_univ _)
  have hAt : ∀ t, IsConnection (𝓡 3) q (sliceForm R j A t) :=
    (hs.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  set C := gaugeTransform f.toFun (u 0) (sliceForm R j A 0)
  have hC : IsConnection (𝓡 3) q C := (hAt 0).gaugeTransform ht' f.isFrame (hug 0)
  have hconst : ∀ t, gaugeTransform f.toFun (u t) (sliceForm R j A t) = C := fun t => by
    funext i y
    refine is_const_of_deriv_eq_zero (f := fun s => gaugeTransform f.toFun (u s)
      (sliceForm R j A s) i y) (fun t => (hud' t i y).differentiableAt) (fun t => ?_) t 0
    have h1 := hs.curvature_zero_succ f.isFrame isOpen_univ (mem_univ t) i y
    rw [hF] at h1
    exact (hud' t i y).deriv.trans ((congrArg (fun z => (u t y)⁻¹ * z * u t y) h1.symm).trans
      (by simp))
  -- the limits
  have hlim : ∀ z, IsConnection (𝓡 3) q z →
      (∀ ε > 0, ∃ t, IsNearSlice q f.isFrame (productForm R j A) z t ε) →
        IsGaugeEquivalent f.toFun q C z := fun z hz hn => by
    have h1 := eventually_isGaugeEquivalent_of_near f.isFrame ht' hC hz
    obtain ⟨ε, h2, hε⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨t, ht1⟩ := hn ε hε
    obtain ⟨w, hw, hwz⟩ := ht1.exists_gauge
    refine h2 (sliceForm R j A t) (sliceForm R j A t) (u t) w (hAt t) (hAt t) (hug t) hw
      (fun i y => ?_) hwz ?_
    · rw [hconst, sub_self, norm_zero]
      exact (le_of_lt hε)
    · simpa using le_of_lt hε
  have h1 := hlim x hx hAx
  refine ⟨h1.symm.trans (hlim y hy hAy), fun X hX hXx => ?_⟩
  obtain ⟨w, hw, hwx⟩ := h1
  have huw := fun t => mul_mem (hug t) hw
  obtain ⟨U, hU, hUj⟩ : ∃ U ∈ gaugeGroup I q, ∀ t y, U (j (t, y)) = u t y * w y :=
    ⟨_, h.mem_gaugeGroup (w := fun p => u p.1 p.2 * w p.2)
      (contDiff_mul.comp_contMDiff (hu.prodMk_space (hw.1.comp contMDiff_snd)))
      (fun p => (huw p.1).2.1 p.2) fun g t y => (huw t).2.2 g y, fun t y => by
        rw [j.left_inv (h.mem_source (mem_univ _))]⟩
  refine ⟨U, hU, ?_⟩
  have hd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) U := hU.1.mdifferentiable (by simp)
  have h2 : ∀ i p, productForm R j (gaugeTransform e U A) i p = productForm R j X i p := by
    rintro i ⟨t, y⟩
    have hd' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p => U (j p)) (t, y) :=
      (hd _).comp (t, y) ((h.contMDiffAt (mem_univ _)).mdifferentiableAt (by simp))
    rw [← h.gaugeTransform_productForm f.isFrame (mem_univ _) (hd _), gaugeTransform]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [frameDeriv_cylinderFrame_zero hd', (hXx t y).1]
      simp only [hUj]
      rw [((hud t y).mul_const _).deriv]
      noncomm_ring
    · rw [frameDeriv_cylinderFrame_succ hd', (hXx t y).2, ← hwx, ← hconst t,
        ← gaugeTransform_mul ((hug t).1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
          (ne_zero_of_mem_gaugeGroup (hug t))]
      simp only [hUj]
      rfl
  funext i z
  obtain ⟨y, hyz⟩ := h.exists_eq (mem_univ (τ z))
  have h3 : ∀ i, productForm R j (gaugeTransform e U A - X) i (τ z, y) = 0 := fun i => by
    rw [← sub_eq_zero.2 (h2 i (τ z, y))]
    simp [productForm, smul_sub, Finset.sum_sub_distrib]
  have h4 := h.norm_toForm (gaugeTransform e U A - X) (τ z, y)
  simp only [h3, norm_zero, hyz] at h4
  have h5 : toForm (gaugeTransform e U A - X) z = 0 := by simpa using h4
  exact sub_eq_zero.1 (congrArg (fun a : FormSpace => a i) h5)

end FurtherProofs.PropertyP
