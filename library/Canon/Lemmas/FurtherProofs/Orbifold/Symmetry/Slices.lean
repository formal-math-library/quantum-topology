/-
Slices of solutions over an orbifold with ends which an automorphism of the bundle keeps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderFibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines

/-!
# Symmetric slices of solutions

On an end a solution of the perturbed equation of anti-self-duality is a path of connections on the
slices.  Let an automorphism of the bundle over the slices commute with the terms of the equation.
If it carries one connection of the path to an equivalent one, then it does so with all of them, by
unique continuation, and with the limit.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.isGaugeEquivalent_carry`: slices of a
  solution on a neck or an end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isGaugeEquivalent_carry_of_slice`: the limit.
-/

open scoped Quaternion NNReal
open Set MeasureTheory WithLp
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_one_apply timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {y : N} {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The velocity of the image of a path under an automorphism. -/
private theorem hasDerivAt_carry (h : F.IsTurn F U b) (hA : F.IsConnectionPath A)
    (hA' : HasDerivAt (fun s => A s y)
      (-toLp 2 fun i => F.curvature (A t) (i + 1) (i + 2) y + v i) t) :
    HasDerivAt (fun s => h.carry (A s) y) (-toLp 2 fun i =>
      F.curvature (h.carry (A t)) (i + 1) (i + 2) y + formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v i)
      t := by
  refine (((formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t hA').add_const
    (b y)).congr_deriv (PiLp.ext fun i => ?_)
  have h1 : F.curvature (h.carry (A t)) (i + 1) (i + 2) y =
      (U y).symm (F.curvature (A t) (i + 1) (i + 2) y) := by
    refine (h.isBundleMap.curvature_eq (fun _ _ => one_mem _) trivial
      ((hA.isConnection t).1.isDiffAt y) (i + 1) (i + 2)).trans ?_
    simp [Matrix.one_apply]
  rw [formMap_one_apply, PiLp.neg_apply, PiLp.neg_apply, map_neg]
  exact congrArg Neg.neg ((map_add _ _ _).trans
    (congrArg₂ (· + ·) h1.symm (formMap_one_apply _ v i).symm))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] {O : Set ℝ}
  {q : ℝ → (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {C : ℝ≥0}

/-- A path of connections, one of which an automorphism carries to an equivalent one. -/
private theorem isGaugeEquivalent_carry_path (h : F.IsTurn F U b)
    (hqh : ∀ t ∈ O, h.Keeps (q t)) (hqu : ∀ t ∈ O, ∀ a, F.IsConnection a → ∀ u ∈ F.gaugeGroup,
      ∀ y i, q t (F.gaugeTransform u a) y i = (u y)⁻¹ * q t a y i * u y)
    (hqC : ∀ t ∈ O, ∀ a b, F.IsConnection a → F.IsConnection b →
      eLpNorm (q t a - q t b) 2 T.volume ≤ C * eLpNorm (a - b) 2 T.volume)
    (hO : O.OrdConnected) (hA : F.IsConnectionPath A) (hA' : ∀ t ∈ O, ∀ y, HasDerivAt
      (fun s => A s y) (-toLp 2 fun i => F.curvature (A t) (i + 1) (i + 2) y + q t (A t) y i) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ O) (h0 : F.IsGaugeEquivalent (h.carry (A t₀)) (A t₀)) {t : ℝ}
    (ht : t ∈ O) : F.IsGaugeEquivalent (h.carry (A t)) (A t) := by
  obtain ⟨u, hu, hu0⟩ := h0
  have hB : F.IsConnectionPath fun t => h.carry (A t) := h.isBundleMap.isConnectionPath rfl hA
  have hB' : F.IsConnectionPath fun t => F.gaugeTransform u (h.carry (A t)) :=
    hB.gaugeTransform (u := fun p => u p.2) ⟨hu.1.comp_snd, fun p => hu.2 p.2⟩
  refine ⟨u, hu, hB'.eqOn_of_hasDerivAt hO hA
    (p := fun t => q t (F.gaugeTransform u (h.carry (A t)))) (fun t ht y => ?_) hA'
    (fun _ _ => ⟨C, .of_forall fun r hr => hqC r hr _ _ (hB'.isConnection r) (hA.isConnection r)⟩)
    ht₀ hu0 ht⟩
  refine (hB.hasDerivAt_gaugeTransform hu (hasDerivAt_carry h hA (hA' t ht y))).congr_deriv ?_
  simp only [hqu t ht _ (hB.isConnection t) u hu, hqh t ht _ (hA.isConnection t)]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I' M] [I'.Boundaryless]
  {T' : MetricFrame I' M 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : (M → FormSpace) → M → FormSpace} {A : M → FormSpace} {O' : Set ℝ}

/-- **Slices of a solution on a neck or an end**: if an automorphism which commutes with the terms
carries one slice to an equivalent connection, then also the others. -/
theorem IsSolution.isGaugeEquivalent_carry (hA : F'.IsSolution P A)
    (hj : F.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j)
    (hj' : j.source = O' ×ˢ univ) (h : F.IsTurn F U b) (hO : O.OrdConnected) (hOO' : O ⊆ O')
    (hqh : ∀ t ∈ O, h.Keeps (q t)) (hqu : ∀ t ∈ O, ∀ a, F.IsConnection a → ∀ u ∈ F.gaugeGroup,
      ∀ y i, q t (F.gaugeTransform u a) y i = (u y)⁻¹ * q t a y i * u y)
    (hqC : ∀ t ∈ O, ∀ a b, F.IsConnection a → F.IsConnection b →
      eLpNorm (q t a - q t b) 2 T.volume ≤ C * eLpNorm (a - b) 2 T.volume)
    (hP : ∀ t ∈ O, ∀ y, ∀ i : Fin 3, P A (j (t, y)) i.succ = q t (timeSlice (A ∘ j) t) y i)
    {t₀ : ℝ} (ht₀ : t₀ ∈ O) (h0 : F.IsGaugeEquivalent (h.carry (timeSlice (A ∘ j) t₀))
      (timeSlice (A ∘ j) t₀)) {t : ℝ} (ht : t ∈ O) :
    F.IsGaugeEquivalent (h.carry (timeSlice (A ∘ j) t)) (timeSlice (A ∘ j) t) := by
  have hK : uIcc t₀ t ⊆ O := hO.uIcc_subset ht₀ ht
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder hj hj' hA.isConnection isClosed_Icc
    (hK.trans hOO')
  have h1 (r : ℝ) (hr : r ∈ uIcc t₀ t) : timeSlice D r = timeSlice (A ∘ j) r := funext fun y => by
    rw [timeSlice, (hDA (r, y) hr).eq_of_nhds, timeSlice]
  obtain ⟨v, hv, -, hv0⟩ := F.exists_temporalGauge hD
  have h2 (r : ℝ) (hr : r ∈ uIcc t₀ t) : timeSlice (F.cylinder.gaugeTransform v D) r =
      F.gaugeTransform (fun y => v (r, y)) (timeSlice (A ∘ j) r) := by
    rw [← h1 r hr]
    exact timeSlice_gaugeTransform hv.1 D r
  have h3 (r : ℝ) (hr : r ∈ uIcc t₀ t) : F.IsGaugeEquivalent (timeSlice (A ∘ j) r)
      (timeSlice (F.cylinder.gaugeTransform v D) r) :=
    ⟨_, slice_mem_gaugeGroup hv r, (h2 r hr).symm⟩
  have h4 {r : ℝ} (hr : r ∈ uIcc t₀ t) : F.IsGaugeEquivalent
      (h.carry (timeSlice (F.cylinder.gaugeTransform v D) r))
        (timeSlice (F.cylinder.gaugeTransform v D) r) ↔
          F.IsGaugeEquivalent (h.carry (timeSlice (A ∘ j) r)) (timeSlice (A ∘ j) r) :=
    ⟨fun h5 => ((h.isGaugeEquivalent_carry.2 (h3 r hr)).trans h5).trans (h3 r hr).symm,
      fun h5 => ((h.isGaugeEquivalent_carry.2 (h3 r hr).symm).trans h5).trans (h3 r hr)⟩
  refine (h4 right_mem_uIcc).1 (isGaugeEquivalent_carry_path h (fun r hr => hqh r (hK hr))
    (fun r hr => hqu r (hK hr)) (fun r hr => hqC r (hK hr)) ordConnected_Icc
      (hD.gaugeTransform hv).isConnectionPath_timeSlice (fun r hr y => ?_) left_mem_uIcc
        ((h4 left_mem_uIcc).2 h0) right_mem_uIcc)
  refine (hD.gaugeTransform hv).hasDerivAt_timeSlice hv0 fun i => ?_
  have h5 : F.cylinder.selfDualCurvature D i (r, y) = F'.selfDualCurvature A i (j (r, y)) := by
    rw [← selfDualCurvature_comp (F' := F.cylinder) hj (hj' ▸ ⟨hOO' (hK hr), mem_univ _⟩)
      (hA.isConnection.1.isDiffAt _)]
    simp only [selfDualCurvature, curvature_congr (hDA (r, y) hr)]
  have h6 := h1 r hr ▸ hD.isConnectionPath_timeSlice.isConnection r
  rw [selfDualCurvature_gaugeTransform (hD.1.isDiffAt _) (hv.1.isSmoothAt _)
    (ne_zero_of_mem_gaugeGroup hv _), h5, h2 r hr, hqu r (hK hr) _ h6 _ (slice_mem_gaugeGroup hv r),
    ← hP r (hK hr), ← add_mul, ← mul_add, hA.selfDualCurvature_add, mul_zero, zero_mul]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M] [BorelSpace M]

/-- **The limit of a connection** whose slices an automorphism carries to equivalent ones. -/
theorem End.IsConstantAfter.isGaugeEquivalent_carry {e : F'.End I} {A₀ : M → FormSpace}
    {x : e.term.CriticalClass} {R R' : ℝ} (hx : e.IsConstantAfter A₀ x R) (hA : F'.InClass A₀ A)
    {u : e.toEnd.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : e.bundle.IsTurn e.bundle u c) (h' : ∀ s, R' < e.toEnd.sign * s →
      e.bundle.IsGaugeEquivalent (h.carry (e.slice A s)) (e.slice A s))
    {B : {B // e.term.IsCritical B}} (hB : (⟦B⟧ : e.term.CriticalClass) = x) :
    e.bundle.IsGaugeEquivalent (h.carry B.1) B.1 := by
  obtain ⟨B₀, hB₀, h1⟩ := hx.exists_eLpNorm_sub_lt hA
  have h2 : e.bundle.IsGaugeEquivalent B.1 B₀.1 := Quotient.exact (hB.trans hB₀.symm)
  refine ((h.isGaugeEquivalent_carry.2 h2).trans ?_).trans h2.symm
  by_contra hne
  obtain ⟨K, δ, -, hδ, h3⟩ := exists_le_eLpNorm_gaugeTransform_sub
    (h.isConnection_carry.2 B₀.2.1).1 B₀.2.1.1 hne
  obtain ⟨s, hs, w, hw, h4⟩ := h1 R' (ENNReal.coe_ne_zero.2 (half_pos hδ).ne')
  set a := e.bundle.gaugeTransform w (e.slice A s)
  have ha : e.bundle.IsGaugeEquivalent (e.slice A s) a := ⟨w, hw, rfl⟩
  obtain ⟨g, hg, hga⟩ := ((h.isGaugeEquivalent_carry.2 ha.symm).trans (h' s hs)).trans ha
  have h5 (y : e.toEnd.Slice) : ‖e.bundle.gaugeTransform g (h.carry B₀.1) y - B₀.1 y‖ ≤
      2 * ‖a y - B₀.1 y‖ := by
    have h6 := norm_gaugeTransform_sub_gaugeTransform (F := e.bundle) (hg.2 y) (h.carry B₀.1)
      (h.carry a)
    rw [hga, h.norm_carry_sub, norm_sub_rev (B₀.1 y)] at h6
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (e.bundle.gaugeTransform g (h.carry B₀.1) y) (a y) (B₀.1 y)]
  have h6 := (h3 g fun y _ => ⟨hg.1.isSmoothAt y, hg.2 y⟩).trans
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 2)
        (ae_of_all _ fun y => NNReal.coe_le_coe.1 (h5 y)) 2))
  refine h6.not_gt ((ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top h4).trans_eq ?_)
  rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero]

variable {κ : Type*} {N : κ → SliceDatum I} {ε : κ → ℝ} {W : F'.Ends N ε}

/-- **Solutions with a slice which an automorphism keeps**, up to gauge transformations, have limits
which it keeps. -/
theorem Ends.isGaugeEquivalent_carry_of_slice {Q : (M → FormSpace) → M → FormSpace}
    (hA : F'.IsSolution Q A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) {k : κ}
    {R : ℝ} (hR : 0 ≤ R) {u : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : (N k).bundle.IsTurn (N k).bundle u c)
    (hQ : ∀ t, R < ε k * t → ∃ q : ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
        (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], hu.Keeps q ∧
      (∀ a, (N k).bundle.IsConnection a → ∀ v ∈ (N k).bundle.gaugeGroup, ∀ y i,
        q ((N k).bundle.gaugeTransform v a) y i = (v y)⁻¹ * q a y i * v y) ∧
      (∀ a b, (N k).bundle.IsConnection a → (N k).bundle.IsConnection b →
        eLpNorm (q a - q b) 2 (N k).frame.volume ≤ C * eLpNorm (a - b) 2 (N k).frame.volume) ∧
      ∀ y, Q A ((W.endAt k).map (t, y)) = liftForm (q ((W.toEnd k).slice A t) y))
    {t : ℝ} (ht : R < ε k * t) (h : (N k).bundle.IsGaugeEquivalent
      (hu.carry ((W.toEnd k).slice A t)) ((W.toEnd k).slice A t))
    {B : {B // (N k).term.IsCritical B}} (hB : (⟦B⟧ : (N k).CriticalClass) = x k) :
    (N k).bundle.IsGaugeEquivalent (hu.carry B.1) B.1 := by
  choose! q hqh hqu hqC hqQ using hQ
  have h1 {s : ℝ} (hs : R < ε k * s) : (N k).bundle.IsGaugeEquivalent
      (hu.carry ((W.toEnd k).slice A s)) ((W.toEnd k).slice A s) := by
    refine hA.isGaugeEquivalent_carry (W.endAt k).isIdentification (O := {s | R < ε k * s})
      (O' := {s | 0 < ε k * s}) (Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp))
        hu ⟨fun a ha b hb c hc => ?_⟩ (fun s hs => hR.trans_lt hs) hqh hqu hqC (fun s hs y i => ?_)
          ht h hs
    · rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;>
        simp only [mem_ofPred_eq, h, one_mul, neg_one_mul] at ha hb ⊢ <;> linarith [hc.1, hc.2]
    · exact congrArg (fun v : FormSpace => v i.succ) (hqQ s hs y)
  obtain ⟨A₀, R', -, hn, hA₀⟩ := hx
  exact (hA₀ k).isGaugeEquivalent_carry hn hu (fun s hs => h1 hs) hB

end FurtherProofs.Orbifold.QuaternionBundle
