/-
The knot of a tube frame is the core dual to the meridian.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CoreAnnulus

/-!
# The discs of the cores and the annulus of the knot

The cores of a tube frame bound discs in the tube with tunnels: the meridian a disc across the tube
and the other ones discs across the tunnels.  The annulus in the tube between the knot and the
longitude meets the disc of the meridian in one radius and misses the other discs, and its outer end
crosses the meridian once.  So the knot is the core dual to the meridian.

## Main results

* `FloerAnalysis.Surgery.isDualCore_of_range_eq`: circles with the images of the cores.
* `FloerAnalysis.Surgery.IsTubeFrame.isDualCore`: the cores of a tube frame.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **The knot is the core dual to the meridian** among the circles around the tunnels and a
meridian of the tube, if a parallel on the surface of the tube with tunnels crosses the meridian. -/
theorem isDualCore_of_range_eq (hφ : IsTunnelCharts T.closedTube φ) {c : Fin (t + 1) → Circle → Y}
    (hc : ∀ j, Topology.IsEmbedding (c j))
    (hr : ∀ j, range (c j) = range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j)) {θ : ℝ}
    (hfr : (range fun u => tubeAnnulus T θ (1, u)) ⊆ frontier (tunnelBody T φ))
    (hcross : ∃ e, IsCrossingChart (frontier (tunnelBody T φ)) (range (c (Fin.last t)))
      (range fun u => tubeAnnulus T θ (1, u)) (tubeAnnulus T θ (1, Circle.exp a₀)) e) :
    TurnedTwoHandleTriple.IsDualCore (tunnelBody T φ) c (range (K 0)) := by
  -- a disc of each core: that of the meridian is a slice of the tube, the others miss the tube
  have hdisc : ∀ j, ∃ D : closedBall (0 : ℂ) 1 → Y, (Topology.IsEmbedding D ∧
      range D ⊆ tunnelBody T φ ∧ ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = c j u) ∧
      (j ≠ Fin.last t → Disjoint (range D) T.closedTube) ∧
      (j = Fin.last t → range D = range fun z : closedBall (0 : ℂ) 1 => T 0 (a₀, (z : ℂ))) := by
    intro j
    induction j using Fin.lastCases with
    | cast i =>
      obtain ⟨E, hE, hEi, hEm, -, hEe⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const
        fun _ => by simp
      have hD : Topology.IsEmbedding fun z => φ i (E z) :=
        (((continuous_chart hφ i).comp hE).isClosedEmbedding ((hφ.1 i).2.comp hEi)).isEmbedding
      obtain ⟨D, hD1, hD2, -, hD3⟩ := exists_disc_of_range_eq
        (isSmoothEmbedding_sideCircle hφ i (z := 0) (by simp)).isEmbedding (hc i.castSucc)
        ((hr i.castSucc).trans (by simp [upperCircle])) hD fun z u hz => congrArg (φ i) (hEe z u hz)
      refine ⟨D, ⟨hD1, ?_, hD3⟩, fun _ => ?_, fun h => absurd h (Fin.castSucc_ne_last i)⟩
      · rw [hD2, tunnelBody_eq hφ]
        rintro _ ⟨z, rfl⟩
        exact Or.inr (mem_iUnion.2 ⟨i, E z, ⟨(hEm z).2, (hEm z).1⟩, rfl⟩)
      · rw [hD2, disjoint_left]
        rintro _ ⟨z, rfl⟩ hz
        have h1 : E z ∈ φ i ⁻¹' T.closedTube := hz
        rw [hφ.2.2 i] at h1
        exact (hEm z).1.not_ge h1
    | last =>
      have hD : Topology.IsEmbedding fun z : closedBall (0 : ℂ) 1 => T 0 (a₀, (z : ℂ)) :=
        (((T.continuous 0).comp (continuous_const.prodMk
          continuous_subtype_val)).isClosedEmbedding fun z z' h =>
            Subtype.ext (T.disc_eq_of_apply_eq h)).isEmbedding
      have he : Topology.IsEmbedding fun u : Circle => T 0 (a₀, (u : ℂ)) :=
        hD.comp (f := fun u : Circle => (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
          closedBall (0 : ℂ) 1)) (Topology.IsEmbedding.subtypeVal.codRestrict _ _)
      have hs : slopeLoop T 1 0 0 1 (fun _ => a₀) = fun u : Circle => T 0 (a₀, (u : ℂ)) :=
        funext fun u => by simp [slopeLoop]
      obtain ⟨D, hD1, hD2, -, hD3⟩ := exists_disc_of_range_eq he (hc (Fin.last t))
        ((hr (Fin.last t)).trans (by simp [upperCircle, hs])) hD fun z u hz => by rw [hz]
      refine ⟨D, ⟨hD1, ?_, hD3⟩, fun h => absurd rfl h, fun _ => hD2⟩
      rw [hD2]
      rintro _ ⟨z, rfl⟩
      exact Or.inl (T.apply_mem_closedTube_iff.2 (mem_closedBall_zero_iff.1 z.2))
  choose D hD hD0 hD1 using hdisc
  have hA : range (tubeAnnulus T θ) ⊆ T.closedTube := by
    rintro _ ⟨⟨r, u⟩, rfl⟩
    refine T.apply_mem_closedTube_iff.2 ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    exact r.2.2
  refine ⟨D, tubeAnnulus T θ, hD, isEmbedding_tubeAnnulus T _, hA.trans subset_union_left, ?_,
    hfr, Fin.last t, Circle.exp a₀, fun i hi => (hD0 i hi).mono_right hA, ?_, hcross⟩
  · rw [← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun a => by simp [tubeAnnulus_exp, T.core])
  · rw [hD1 _ rfl]
    refine subset_antisymm ?_ (range_subset_iff.2 fun r => ⟨⟨⟨(r : ℝ) * Circle.exp θ, ?_⟩, ?_⟩,
      mem_range_self _⟩)
    · rintro _ ⟨⟨z, rfl⟩, ⟨r, u⟩, h⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective u
      obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq ((tubeAnnulus_exp T _ r a).symm.trans h)
      exact ⟨r, h ▸ congrArg (fun v => tubeAnnulus T θ (r, v))
        (Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩)⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg r.2.1]
      exact r.2.2
    · exact (tubeAnnulus_exp T _ r a₀).symm

/-- **The knot is the core dual to the meridian** of a tube frame whose surface is the boundary of
the tube with tunnels. -/
theorem IsTubeFrame.isDualCore (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Topology.IsEmbedding ι)
    (hφ : IsTunnelCharts T.closedTube φ) (hfr : range ι = frontier (tunnelBody T φ)) :
    TurnedTwoHandleTriple.IsDualCore (tunnelBody T φ) (fun j => ι ∘ F.core j) (range (K 0)) := by
  have hlong : (range fun u => tubeAnnulus T F.s₀ (1, u)) = ι '' range F.long := by
    rw [← range_comp]
    refine Eq.trans ?_ W.level_long.symm
    rw [← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun a => by simp [tubeAnnulus_exp])
  obtain ⟨c, hc⟩ := F.exists_isCrossingChart_long
  have hcross := hc.exists_image hι
  have hp : ι (F.band F.μ (F.s₀, 0)) = tubeAnnulus T F.s₀ (1, Circle.exp a₀) := by
    rw [W.level_band _ (by simp), tubeAnnulus_exp]
    simp [W.angle_zero]
  rw [hp, image_univ, hfr, ← hlong, ← range_comp, W.index_eq] at hcross
  exact isDualCore_of_range_eq hφ (fun j => hι.comp (F.isSmoothEmbedding_core j).isEmbedding)
    (fun j => by rw [range_comp, WindingFrame.core, W.level_core])
    (hlong.trans_subset ((image_subset_range _ _).trans_eq hfr)) hcross

end FloerAnalysis.Surgery

end
