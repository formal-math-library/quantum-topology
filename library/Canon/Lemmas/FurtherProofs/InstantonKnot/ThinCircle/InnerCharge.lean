/-
The charge in the tube of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.LocalVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Filling
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumEnergy

/-!
# The inner side of a sum along a circle

A connection on the sum is read on the closed four-manifold off the tube.  If its energy is not
larger than the charge there, then the charge in the tube bounds the energy of the connection on the
other parts of the sum.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_inner`: the connection on the closed
  four-manifold.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.integral_add_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] [CompactSpace L] [T2Space L]
  {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r : ℝ}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B : L → FormSpace}
  {U : FlatTube T' ℓ c (-1) ρ}

/-- **The inner side.**  Off the tube a connection on the sum is a connection on the closed
four-manifold. -/
theorem IsSplit.exists_inner (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hc : c ≠ 0)
    (hr : S.radius 0 < r) (hρ : r ≤ ρ) (hA : F.IsConnection A) : ∃ B, F'.IsConnection B ∧
      ∀ p ∉ U.core r, B =ᶠ[𝓝 p] G.components A ∘ S.inner := by
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hball {v : ℝ × EuclideanSpace ℝ (Fin 3)} : v.2 ∈ Metric.ball 0 r ↔ ‖v.2‖ < r :=
    mem_ball_zero_iff
  have h1 : (U.map '' {v | v.2 ∈ Metric.ball 0 r})ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact image_mono fun v hv => hball.2 (lt_of_le_of_lt hv hr)
  have hA₁ : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_comp (F := F.stretch G) (F' := F')
    h.isIdentification_inner hA₁ (U.isOpen_image_ball hc hρ).isClosed_compl h1
  refine ⟨B, hB, fun p hp => hBA p fun hp' => hp ?_⟩
  obtain ⟨v, hv, rfl⟩ := hp'
  exact mem_image_of_mem _ (hball.1 hv).le

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [I'.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L]

/-- **The charge in the tube** bounds the energy on the other parts of the sum, up to the error of
the equation. -/
theorem IsSplit.integral_add_le (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hr : S.radius 0 ≤ r) (hr' : r ≤ S.radius 2) (hρ : r < ρ) (hQ : ∀ p ∈ U.core r, Q' B p = 0)
    (hA : F.IsConnection A) (hB : F'.IsConnection B)
    (hBA : ∀ p ∉ U.core r, B p = G.components A (S.inner p)) {ε : ℝ}
    (hi : Integrable (fun x => ∑ i : Fin 3,
      ‖(F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ‖ ^ 2)
        (T.stretch G).volume)
    (hε : ∫ x, ∑ i : Fin 3,
      ‖(F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ‖ ^ 2
        ∂(T.stretch G).volume ≤ ε)
    (hE : ∀ᶠ R in atTop, W.energy A R ≤ ∫ p, F'.chargeDensity B p ∂T'.volume + ε) {R : ℝ}
    (hR : 0 < R) :
    (∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2
        ∂T.volume) / 2 +
        (∫ x in (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ,
          (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume) / 2 ≤
      (∫ p in U.core r, F'.chargeDensity B p ∂T'.volume) + 3 / 2 * ε := by
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
    W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
      mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  set V := S.inner '' (U.core r)ᶜ
  have hcore : IsClosed (U.core r) := (U.isCompact_core hℓ (by norm_num) hρ).isClosed
  have hin : (U.core r)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact image_mono fun v hv => le_trans hv hr
  have hV : IsOpen V := S.inner.isOpen_image_of_subset_source hcore.isOpen_compl hin
  have hP := S.isOpen_cylinderPart
  have hVP : Disjoint S.cylinderPart V := disjoint_left.2 <| by
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩
    exact S.outer_notMem hq (hpq ▸ S.inner.map_source (hin hp))
  have hA₁ : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
  have hK (R : ℝ) : IsCompact {x | W.time x ≤ R} := W.isEndSystem.isCompact_le R
  have hPc {R : ℝ} (hR : 0 < R) : S.cylinderPartᶜ ⊆ {x | W.time x ≤ R} :=
    fun x hx => (not_lt.1 fun h' => hx (h.mem_cylinderPart h')).trans hR.le
  have hint {f : M → ℝ} (hf : Continuous f) {s : Set M} (hs : s ⊆ S.cylinderPartᶜ) :
      IntegrableOn f s (T.stretch G).volume :=
    (hf.continuousOn.integrableOn_compact (hK 1)).mono_set (hs.trans (hPc one_pos))
  obtain ⟨R', hR', hRR'⟩ := (hE.and (eventually_ge_atTop R)).exists
  have h1 := h.le_energy_add hA (hR.trans_le hRR')
  set e : M → ℝ := fun x => ∑ i : Fin 3,
    ‖(F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ‖ ^ 2
  have he (x : M) : 0 ≤ e x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ : (S.cylinderPart ∪ V)ᶜ ⊆ S.cylinderPartᶜ := compl_subset_compl.2 subset_union_left
  have hZm : MeasurableSet (S.cylinderPart ∪ V)ᶜ := (hP.union hV).measurableSet.compl
  have hPm (R : ℝ) : MeasurableSet ({x | W.time x ≤ R} ∩ S.cylinderPart) :=
    (hK R).measurableSet.inter hP.measurableSet
  -- the term vanishes between the sides
  have hQZ {x : M} (hx : x ∈ (S.cylinderPart ∪ V)ᶜ) : Q A x = 0 := by
    by_cases hx' : x ∈ S.inner.target
    · have hp : S.inner.symm x ∈ U.core r :=
        not_not.1 fun hp => hx (.inr ⟨_, hp, S.inner.right_inv hx'⟩)
      rw [← S.inner.right_inv hx', h.term_inner hA hB (fun p hp => (hBA p fun hp' =>
        hp (image_mono (fun v hv => le_trans hv hr') hp')).symm) (S.inner.map_target hx'), hQ _ hp]
    · exact h.term_eq_zero hA (fun q hq hqx => hx (.inl ⟨q, hq, hqx⟩)) hx'
  -- the charge off the side of the cylinder
  have h2 : ∫ x in S.cylinderPartᶜ, F.chargeDensity A x ∂T.volume =
      (∫ p in (U.core r)ᶜ, F'.chargeDensity B p ∂T'.volume) +
        ((∫ x in (S.cylinderPart ∪ V)ᶜ, (F.stretch G).energyDensity (G.components A) x
          ∂(T.stretch G).volume) -
            ∫ x in (S.cylinderPart ∪ V)ᶜ, e x ∂(T.stretch G).volume) / 2 := by
    have hc := QuaternionBundle.continuous_chargeDensity hA₁
    have hg := QuaternionBundle.continuous_energyDensity hA₁
    have h7 : S.cylinderPartᶜ = V ∪ (S.cylinderPart ∪ V)ᶜ := by
      ext x
      by_cases hx : x ∈ V
      · simp [hx, disjoint_right.1 hVP hx]
      · simp [hx]
    have h8 : ∫ x in (S.cylinderPart ∪ V)ᶜ, e x ∂(T.stretch G).volume =
        ∫ x in (S.cylinderPart ∪ V)ᶜ, ((F.stretch G).energyDensity (G.components A) x -
          2 * (F.stretch G).chargeDensity (G.components A) x) ∂(T.stretch G).volume :=
      setIntegral_congr_fun hZm fun x hx => by
        simp [e, hQZ hx, (F.stretch G).energyDensity_eq]
    rw [← QuaternionBundle.setIntegral_chargeDensity_stretch G hA hP.measurableSet.compl, h8,
      integral_sub (hint hg hZ) ((hint hc hZ).const_mul 2), integral_const_mul, sub_sub_cancel,
      mul_div_cancel_left₀ _ two_ne_zero]
    conv_lhs => rw [h7]
    rw [setIntegral_union (disjoint_compl_right_iff_subset.2 subset_union_right) hZm
      (hint hc (subset_compl_iff_disjoint_left.2 hVP)) (hint hc hZ), add_left_inj]
    refine (h.isIdentification_inner.toIsIdentification.setIntegral_image hin _).trans
      (setIntegral_congr_fun hcore.measurableSet.compl fun p hp => ?_)
    refine ((QuaternionBundle.chargeDensity_congr ?_).trans (QuaternionBundle.chargeDensity_comp
      (F := F.stretch G) (F' := F') h.isIdentification_inner (hin hp) (hA₁.1.isDiffAt _))).symm
    filter_upwards [hcore.isOpen_compl.mem_nhds hp] with p hp using hBA p hp
  have h3 : ∫ x in {x | W.time x ≤ R'} ∩ S.cylinderPart,
      ∑ i : Fin 3, ‖F.selfDualCurvature A i x + Q A x i.succ‖ ^ 2 ∂T.volume =
        ∫ x in {x | W.time x ≤ R'} ∩ S.cylinderPart, e x ∂(T.stretch G).volume := by
    rw [G.restrict_volume (hPm R')]
    · refine setIntegral_congr_fun (hPm R') fun x hx => ?_
      simp only [e, h.selfDualCurvature_eq hA hx.2]
    · rintro _ ⟨-, q, hq, rfl⟩
      exact h.metric_eq_one hq
  have h4 : (∫ x in {x | W.time x ≤ R'} ∩ S.cylinderPart, e x ∂(T.stretch G).volume) +
      ∫ x in (S.cylinderPart ∪ V)ᶜ, e x ∂(T.stretch G).volume ≤ ε := by
    rw [← setIntegral_union (disjoint_compl_right_iff_subset.2 (inter_subset_right.trans
      subset_union_left)) hZm hi.integrableOn hi.integrableOn]
    exact (setIntegral_le_integral hi (.of_forall he)).trans hε
  have h5 : ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart, ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2
      ∂T.volume ≤ ∫ x in {x | W.time x ≤ R'} ∩ S.cylinderPart,
        ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume := by
    obtain ⟨C, a, hC, ha, hCA, h7⟩ := h.exists_cylinder hA
    rw [(h7 R hR).1, (h7 R' (hR.trans_le hRR')).1]
    refine setIntegral_mono_set ?_ (.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (sdiff_subset_sdiff_left (prod_mono_left (Icc_subset_Icc (by linarith)
        (by linarith)))).eventuallyLE
    refine ((hC.continuous_sum_sq_curvature_zero.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set sdiff_subset).congr_fun (fun q hq => ?_)
        ((measurableSet_Icc.prod .univ).diff (S.isTube.isCompact_tubeBox _).measurableSet)
    have h8 := hCA q fun h => hq.2 (interior_subset (S.isTube.tubeBox_subset_interior
      (S.strictMono_size (by decide)) h))
    simp only [QuaternionBundle.curvature_congr h8, QuaternionBundle.curvature_comp
      (F' := N.bundle.cylinder) h.isIdentification_outer (S.compl_tubeBox_subset hq.2)
      (hA.1.isDiffAt _)]
  have h6 := integral_add_compl (μ := T'.volume) hcore.measurableSet
    ((QuaternionBundle.continuous_chargeDensity hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [h2, h3] at h1
  linarith

end CircleSum

end FurtherProofs.InstantonKnot
