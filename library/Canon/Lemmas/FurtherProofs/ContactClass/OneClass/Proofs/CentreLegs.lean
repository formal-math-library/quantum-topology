/-
Legs from the centre of a page that stay away from the middles of the bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.SkeletonCharts
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.FreeLegs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageInverse

/-!
# Free legs at the centre

Curves leave the centre of a page between the radii that lead to the bands.  Then the legs from
their first points run between the bands, and for thin tubes they stay away from a closed set in the
middles of the bands.

## Main results

* `FurtherProofs.ContactClass.exists_isLegFlow_of_centre`: the legs.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
  FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y}

/-- A point of small size lies in the disc. -/
theorem HasDirection.exists_disc_eq {q : Y} {y v : ℝ} (h : HasDirection B q y v) (hv : v < 9 / 2) :
    ∃ ζ, Complex.normSq ζ = v ∧ B.disc ζ = q := by
  obtain ⟨j, z, hz, -, rfl, rfl, rfl⟩ := h
  refine ⟨_, ?_, rfl⟩
  rw [normSq_endMap hz.2, exitSize_of_le (le_of_not_gt fun h => ?_) hz.2]
  exact (le_exitSize hz.1.le h.le).not_gt hv

/-- The direction of a curve that leaves the centre. -/
theorem exists_direction [IsManifold (𝓡 2) ∞ Y] {q : ℝ → Y}
    (hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 1 q 0) (hq0 : q 0 = B.disc 0)
    (hdir : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) q 0 (1 : ℝ)) ≠ 0 ∧
      ∀ (i : Fin (2 * d)) (r : ℝ), 0 < r →
        (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) q 0 (1 : ℝ)) ≠
          r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
            (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I)))) :
    ∃ y : Real.Angle, (∀ i : Fin (2 * d), y ≠ (Real.pi * i / d : ℝ)) ∧ ∀ O ∈ 𝓝 y,
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ ζ, ζ ≠ 0 ∧ Complex.normSq ζ < 1 ∧ (ζ.arg : Real.Angle) ∈ O ∧
        q u = B.disc ζ := by
  have h0 := B.isLocalDiffeomorphAt_disc 0 (by simp)
  set g := h0.localInverse
  have hg0 : g (q 0) = 0 := by
    rw [hq0]
    exact h0.localInverse_left_inv h0.localInverse_mem_target
  have hgq : ∀ᶠ u in 𝓝 0, q u = B.disc (g (q u)) := by
    filter_upwards [hq.continuousAt.eventually (hq0 ▸ g.open_source.mem_nhds
      h0.localInverse_mem_source)] with u hu
    exact (h0.localInverse_right_inv hu).symm
  have hz : HasDerivAt (fun u => g (q u)) (deriv (fun u => g (q u)) 0) 0 := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g (q 0) := hq0 ▸ h0.localInverse_contMDiffAt
    exact (((h1.of_le (by simp)).comp 0 hq).contDiffAt.differentiableAt (by simp)).hasDerivAt
  generalize deriv (fun u => g (q u)) 0 = a at hz
  have hv : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) q 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0 a := (mfderiv_curve hz (hg0 ▸ h0) hgq).trans
    (congrArg (fun w => (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc w a)) hg0)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hdir.1 (hv.trans (map_zero _))
  refine ⟨a.arg, fun i hi => hdir.2 i ‖a‖ (norm_pos_iff.2 ha) (hv.trans ?_), fun O hO => ?_⟩
  · have h1 : Complex.exp (a.arg * Complex.I) =
        Complex.exp ((Real.pi * i / d : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, hi,
        Real.Angle.cos_coe, Real.Angle.sin_coe]
    have h2 : a = ‖a‖ • Complex.exp ((Real.pi * i / d : ℝ) * Complex.I) := by
      rw [← h1, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0 w) h2).trans (map_smul _ _ _)
  · have h1 : ∀ᶠ ζ in 𝓝 a, ζ ≠ 0 ∧ (ζ.arg : Real.Angle) ∈ O :=
      (eventually_ne_nhds ha).and ((Complex.continuousAt_arg_coe_angle ha).eventually hO)
    have h2 := ((hasDerivAt_iff_tendsto_slope_zero.1 hz).mono_left
      (nhdsWithin_mono 0 fun t ht => ne_of_gt ht : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)).eventually h1
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), Complex.normSq (g (q u)) < 1 :=
      (Complex.continuous_normSq.continuousAt.comp hz.continuousAt).eventually
        (gt_mem_nhds (by simp [hg0]))
    filter_upwards [h2, self_mem_nhdsWithin, hgq.filter_mono nhdsWithin_le_nhds,
      h3.filter_mono nhdsWithin_le_nhds] with u h4 h5 h6 h7
    rw [zero_add, hg0, sub_zero, Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 h5)] at h4
    exact ⟨g (q u), right_ne_zero_of_mul h4.1, h7, h4.2, h6⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡 2) ∞ Y] {o : Manifold.Orientation (𝓡 3) M}
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **Free legs at the centre.**  Finitely many curves leave the centre of a page off the radii of
the skeleton.  Then the tubes about the binding may be made so thin that there is a leg flow whose
legs from the first points of these curves stay away from a closed set in the middles of the
bands. -/
theorem exists_isLegFlow_of_centre [T2Space M] [CompactSpace M] [CompactSpace P] [T2Space Y]
    (h : IsBookPage o π T H j B lam φ) {p : P} (hp : φ p = B.disc 0)
    (hpT : j p ∉ (T.scale (1 / 2) (by norm_num)).closedTube) {κ : Type*} [Finite κ]
    {q : κ → ℝ → Y} (hq : ∀ k, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 1 (q k) 0) (hq0 : ∀ k, q k 0 = B.disc 0)
    (hdir : ∀ k, (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q k) 0 (1 : ℝ)) ≠ 0 ∧
      ∀ (i : Fin (2 * d)) (r : ℝ), 0 < r →
        (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q k) 0 (1 : ℝ)) ≠
          r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
            (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))))
    {E : Set M} (hE : IsClosed E) (hEB : ∀ p, j p ∈ E → φ p ∈ B.cocores) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 ∧ ∃ V Φ S r c,
      IsLegFlow π (T.scale ρ hρ.ne') j B lam φ V Φ S r c ∧ ∃ U C : Set M, IsClosed C ∧
        Disjoint C E ∧ (∀ x ∈ U, ∀ s, 0 ≤ s → Φ s x ∈ C) ∧
        ∀ k, ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ p, φ p = q k u → j p ∈ U := by
  have : Nonempty P := ⟨p⟩
  choose y hyd hyq using fun k => exists_direction (hq k) (hq0 k) (hdir k)
  -- the directions near those of the curves
  obtain ⟨O, hO, hyO, hOd⟩ := normal_exists_closure_subset (finite_range y).isClosed
    (finite_range fun i : Fin (2 * d) => ((Real.pi * i / d : ℝ) : Real.Angle)).isClosed.isOpen_compl
    (by
      rintro _ ⟨k, rfl⟩ ⟨i, hi⟩
      exact hyd k i hi.symm)
  -- the part of the page in these directions
  have hball : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, Complex.normSq ζ < 5 := fun ζ hζ => by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ, mem_closedBall_zero_iff.1 hζ]
  have hD : IsClosed (φ ⁻¹' (B.disc '' Metric.closedBall 0 1 ∪ {q | 0 ≤ B.height q ∧
      ∃ y' v', HasDirection B q y' v' ∧ (y' : Real.Angle) ∈ closure O ∧ 1 ≤ v'})) :=
    (((isCompact_closedBall 0 1).image_of_continuousOn fun ζ hζ => (B.isLocalDiffeomorphAt_disc ζ
      (hball ζ hζ)).contMDiffAt.continuousAt.continuousWithinAt).isClosed.union
        (isClosed_setOf_hasDirection B isClosed_closure (fun i hi => hOd hi ⟨i, rfl⟩)
          one_pos)).preimage h.contMDiff_coord.continuous
  obtain ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, C, hC, hCE, hleg⟩ :=
    exists_isLegFlow_of_disjoint h hD hE <| by
      refine disjoint_left.2 ?_
      rintro _ ⟨p', ⟨ζ, hζ, he⟩ | ⟨-, y', v', h1, -⟩, rfl⟩ h2
      · exact B.disc_notMem_cocores (hball ζ hζ) (he ▸ hEB p' h2)
      · obtain ⟨i, z, ⟨hz, h0⟩, he⟩ := mem_iUnion.1 (hEB p' h2)
        exact not_hasDirection_strip hz h0 (he ▸ h1)
  -- the first points of the curves
  have hpL : j p ∉ ⋃ i, range (L i) := fun hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hpT (ht ▸ T.core i t ▸ T.apply_mem_closedTube_scale _ i t (by simp))
  have hqp : ∀ k, Tendsto (q k) (𝓝[>] 0) (𝓝 (φ p)) := fun k => by
    rw [hp, ← hq0 k]
    exact (hq k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΘ : ∀ k, Tendsto (fun u => j (invFun φ (q k u))) (𝓝[>] 0) (𝓝 (j p)) := fun k => by
    have h1 := (contMDiffAt_pagePoint h hpL).1.continuousAt.tendsto.comp (hqp k)
    rwa [comp_apply, leftInverse_invFun h.injective_coord p] at h1
  have hU : ∀ k, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ p, φ p = q k u → ∀ s, 0 ≤ s → Φ s (j p) ∈ C := fun k => by
    filter_upwards [hyq k O (hO.mem_nhds (hyO ⟨k, rfl⟩)), (hΘ k).eventually
      ((T.scale (1 / 2) (by norm_num)).isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hpT)]
      with u ⟨ζ, hζ0, hζ1, hζO, hζ⟩ h1 p' hp'
    rw [← hp', leftInverse_invFun h.injective_coord p'] at h1
    refine hleg p' ζ.arg (Complex.normSq ζ) h1 (hp'.trans hζ ▸ hasDirection_disc hζ0
        (hζ1.trans_le (by norm_num)))
      fun p'' y' v' h2 h3 _ => ?_
    rcases le_or_gt 1 v' with h4 | h4
    · exact .inr ⟨h.range_coord.subset ⟨p'', rfl⟩, y', v', h2, subset_closure (h3 ▸ hζO), h4⟩
    · obtain ⟨ζ', h5, h6⟩ := h2.exists_disc_eq (h4.trans_le (by norm_num))
      refine .inl ⟨ζ', mem_closedBall_zero_iff.2 ?_, h6⟩
      rw [Complex.normSq_eq_norm_sq] at h5
      nlinarith [norm_nonneg ζ']
  refine ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, {x | ∀ s, 0 ≤ s → Φ s x ∈ C}, C, hC, hCE,
    fun x hx => hx, fun k => ?_⟩
  rw [← Ioi_insert, nhdsWithin_insert, eventually_sup, eventually_pure]
  refine ⟨fun p' hp' s hs => ?_, hU k⟩
  obtain rfl := h.injective_coord (hp'.trans ((hq0 k).trans hp.symm))
  have h0 : 0 < B.height (φ p') := (h.range_coord.subset ⟨p', rfl⟩).lt_of_ne' fun h0 =>
    hpL ((h.height_eq_zero_iff p').1 h0)
  refine hC.mem_of_tendsto (((hΦ.contMDiff.continuous.comp (continuous_const.prodMk
    continuous_id)).tendsto (j p')).comp (hΘ k)) ?_
  filter_upwards [hU k, (hqp k).eventually (B.contMDiff_height.continuous.continuousAt.eventually
    (lt_mem_nhds h0))] with u h1 h2
  exact h1 _ (invFun_eq (h.range_coord.ge h2.le)) s hs

end FurtherProofs.ContactClass
