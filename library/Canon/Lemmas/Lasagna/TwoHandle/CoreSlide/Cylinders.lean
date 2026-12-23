/-
Standard fillings by discs which are moved inside the 0-handle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell

/-!
# Diagrams of swept discs

If the surface of a standard filling consists of discs whose second coordinate in the handle chart
depends only on the radius in the 0-handle, then the surface of its diagram consists of the
cylinders swept by the corresponding points of the tube, with the parallel framing.

## Main results

* `Lasagna.HandleChart.IsStandard.surface_eq_of_swept`: the surface of the diagram.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

/-- **The diagram of swept discs.**  If the surface of a standard filling is made of the points
`(w, c a (2 - ‖w‖))` of the charts, `‖w‖ ≤ 2 - r₀`, framed by `I`, then that of its diagram is
made of the points `ρ • T (t, c a (r ρ))`, `r₀ / r ≤ ρ ≤ 1`, with the parallel framing. -/
theorem IsStandard.surface_eq_of_swept {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    {D : Diagram Ls (cable T k)} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (hF : H.IsStandard r D F) (h : IsHandleMaps o T g η) {r₀ : ℝ} (h0 : 0 < r₀)
    {c : Strand k → ℝ → ℂ} (hc : ∀ a ρ, ‖c a ρ‖ < 1)
    (hcar : F.surface.carrier =
      {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r₀ ∧ x = H a.1 (w, c a (2 - ‖w‖))})
    (hn : F.surface.normal = {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r₀ ∧
      x = H.push a.1 (w, c a (2 - ‖w‖)) (0, Complex.I)}) :
    D.surface.carrier = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (r₀ / r) 1,
        x = ρ • (T a.1 (t, c a (r * ρ)) : EuclideanSpace ℝ (Fin 4))} ∧
      D.surface.normal = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (r₀ / r) 1,
        x = radialField ρ (T.parallelField (c a (r * ρ)) Complex.I a.1 t)} := by
  have hr := hF.1
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  obtain ⟨hDc, -, hDn⟩ := hF.inter_image h hb
  have hb' : ∀ p, b.toFun p = g (r • p) := congrFun hb
  have hρ : ∀ {ρ : ℝ}, ρ ∈ Icc (r₀ / r) 1 → 0 < ρ ∧ r * ρ < 1 ∧ r₀ ≤ r * ρ := fun {ρ} hρ =>
    ⟨(div_pos h0 hr.1).trans_le hρ.1,
      (mul_le_of_le_one_right hr.1.le hρ.2).trans_lt hr.2, by
        have := (div_le_iff₀ hr.1).1 hρ.1; linarith⟩
  have hball : ∀ {ρ : ℝ}, ρ ∈ Icc (r₀ / r) 1 → ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ρ • (p : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun {ρ} hρ' p => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hρ hρ').1.le]
      exact hρ'.2
  have hfield : ∀ {ρ : ℝ}, ρ ∈ Icc (r₀ / r) 1 →
      ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (radialField ρ v).proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun {ρ} hρ' v => hball hρ' v.proj
  -- the point of the disc over a point of the shell
  have hcyl : ∀ (a : Strand k) (t : ℝ), ∀ ρ ∈ Icc (r₀ / r) 1,
      ‖shellArg (r * ρ) t‖ ≤ 2 - r₀ ∧ 2 - ‖shellArg (r * ρ) t‖ = r * ρ ∧
      b.toFun (ρ • (T a.1 (t, c a (r * ρ)) : EuclideanSpace ℝ (Fin 4))) =
        H a.1 (shellArg (r * ρ) t, c a (r * ρ)) := fun a t ρ hρ' => by
    obtain ⟨h1, h2, h3⟩ := hρ hρ'
    have hn' := norm_shellArg (ρ := r * ρ) (by linarith) t
    refine ⟨by rw [hn']; linarith, by rw [hn', sub_sub_cancel], ?_⟩
    rw [H.apply_shellArg a.1 (mul_pos hr.1 h1) h2.le t (hc _ _), hb', smul_smul]
  -- the shell point under a point of a disc in the ball
  have hinv : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r₀ →
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, H a.1 (w, c a (2 - ‖w‖)) = b.toFun p →
      ‖p‖ ∈ Icc (r₀ / r) 1 ∧ shellArg (r * ‖p‖) w.arg = w ∧
        c a (2 - ‖w‖) = c a (r * ‖p‖) ∧
        p = ‖p‖ • (T a.1 (w.arg, c a (r * ‖p‖)) : EuclideanSpace ℝ (Fin 4)) := by
    intro a w hw p hp e
    rw [hb'] at e
    have hp1 := mem_closedBall_zero_iff.1 hp
    have hrp : ‖r • p‖ = r * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    have hlt : r * ‖p‖ < 1 := (mul_le_of_le_one_right hr.1.le hp1).trans_lt hr.2
    obtain ⟨hw1, he, hwn⟩ := H.radialTube_of_eq h a.1
      (q := (w, c a (2 - ‖w‖)))
      ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (hc _ _)⟩ (hrp ▸ hlt) e
    dsimp only at hw1 hwn
    rw [hrp] at hwn
    have hsh : shellArg (r * ‖p‖) w.arg = w := by
      rw [show r * ‖p‖ = 2 - ‖w‖ by linarith, shellArg_arg]
    refine ⟨⟨(div_le_iff₀ hr.1).2 (by linarith), hp1⟩, hsh, by rw [hwn, sub_sub_cancel], ?_⟩
    refine smul_right_injective (EuclideanSpace ℝ (Fin 4)) hr.1.ne' ?_
    show r • p = r • (‖p‖ • (T a.1 (w.arg, c a (r * ‖p‖)) : EuclideanSpace ℝ (Fin 4)))
    rw [← he, smul_smul]
    show (2 - ‖w‖) • (T a.1 (w.arg, c a (2 - ‖w‖)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hwn, sub_sub_cancel]
  refine ⟨Subset.antisymm (fun p hp => ?_) ?_, Subset.antisymm (fun v hv => ?_) ?_⟩
  · obtain ⟨a, w, hw, e⟩ := hcar.subset (hDc.symm.subset (mem_image_of_mem _ hp)).1
    obtain ⟨hpI, -, -, hpe⟩ := hinv a w hw p (D.carrier_subset' hp) e.symm
    exact ⟨a, _, _, hpI, hpe⟩
  · rintro _ ⟨a, t, ρ, hρ', rfl⟩
    obtain ⟨hw, hw', e⟩ := hcyl a t ρ hρ'
    have hm : b.toFun (ρ • (T a.1 (t, c a (r * ρ)) : EuclideanSpace ℝ (Fin 4))) ∈
        b.toFun '' D.surface.carrier := hDc.subset
      ⟨hcar.symm.subset ⟨a, _, hw, by rw [hw', e]⟩, mem_image_of_mem _ (hball hρ' _)⟩
    obtain ⟨p, hp, hpe⟩ := hm
    exact b.injOn_closedBall (D.carrier_subset' hp) (hball hρ' _) hpe ▸ hp
  · have hvc := D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)
    obtain ⟨a, w, hw, e⟩ := hn.subset (hDn.symm.subset (mem_image_of_mem _ hv)).1
    obtain ⟨hpI, hsh, hce, -⟩ := hinv a w hw v.proj hvc
      (congrArg Bundle.TotalSpace.proj e).symm
    refine ⟨a, w.arg, _, hpI, b.injOn_tangentMap hvc (hfield hpI _) (e.trans ?_)⟩
    rw [hb, tangentMap_radialField H h a.1 (mul_pos hr.1 (hρ hpI).1) (hρ hpI).2.1 _ (hc _ _),
      hsh, hce]
  · rintro _ ⟨a, t, ρ, hρ', rfl⟩
    obtain ⟨hw, hw', -⟩ := hcyl a t ρ hρ'
    have hT : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
        (radialField ρ (T.parallelField (c a (r * ρ)) Complex.I a.1 t)) =
          H.push a.1 (shellArg (r * ρ) t, c a (r * ρ)) (0, Complex.I) := by
      rw [hb]
      exact tangentMap_radialField H h a.1 (mul_pos hr.1 (hρ hρ').1) (hρ hρ').2.1 t (hc _ _) _
    have hm : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
        (radialField ρ (T.parallelField (c a (r * ρ)) Complex.I a.1 t)) ∈
          tangentMap (𝓡 4) (𝓡∂ 4) b.toFun '' D.surface.normal := hDn.subset
      ⟨hn.symm.subset ⟨a, _, hw, by rw [hT, hw']⟩, mem_image_of_mem b.toFun (hfield hρ' _)⟩
    obtain ⟨v, hv, hve⟩ := hm
    exact b.injOn_tangentMap (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv))
      (hfield hρ' _) hve ▸ hv

end Lasagna.HandleChart

end
