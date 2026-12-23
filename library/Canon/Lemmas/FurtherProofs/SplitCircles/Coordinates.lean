/-
Connections of an orbifold in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Connection
import Canon.Lemmas.FurtherProofs.SplitCircles.Frame
import Canon.Lemmas.FurtherProofs.SplitCircles.Plane
import Canon.Lemmas.FurtherProofs.SplitCircles.SheetForms
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice

/-!
# Connections in split coordinates

Let the regular part of an orbifold have split coordinates.  Then connections of its bundle are
twisted one-forms on the space of the coordinates, and critical points of the Chern-Simons function,
perturbed by the holonomies through the discs, are critical there.

## Main results

* `FurtherProofs.SplitCircles.IsFrame.eq_angleTransport_mul`: frames and transport along the loops
  through the discs.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isConnection`: connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isCritical`: critical connections.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs

namespace SplitCircles

variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {x : ℝ × ℝ}

/-- The connection along a loop through the discs. -/
theorem IsConnection.isImaginaryPath (hA : IsConnection D A) (hD : IsOpen D) (hx : x ∈ D) :
    PropertyP.IsImaginaryPath fun s => A (s, x) (1, 0) := by
  have hw (s : ℝ) : (s, x) ∈ wide D := .inr fun h => (hD.frontier_eq ▸ h).2 hx
  exact ⟨continuousOn_univ.1 ((hA.isTwisted (1, 0)).contDiffOn.continuousOn.comp (by fun_prop)
    fun s _ => hw s), fun s => hA.re (hw s) _⟩

/-- Frames along a loop through the discs. -/
theorem IsFrame.eq_angleTransport_mul {w : ℝ × ℝ × ℝ → ℍ[ℝ]} (hw : IsFrame A w)
    (hA : IsConnection D A) (hD : IsOpen D) (hx : x ∈ D) {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) :
    w (s, x) = angleTransport A x s * w (0, x) := by
  have hb := hA.isImaginaryPath hD hx
  have hc : ContinuousOn (fun s => star (angleTransport A x s) * w (s, x))
      (Icc 0 (2 * Real.pi)) :=
    (PropertyP.conjugation.continuous.comp (PropertyP.continuous_transport hb.continuous)
      ).continuousOn.mul (hw.continuousOn.comp (by fun_prop) fun s hs => ⟨hs, trivial⟩)
  have h1 : EqOn (fun s => star (angleTransport A x s) * w (s, x))
      (fun _ => star (angleTransport A x Real.pi) * w (Real.pi, x)) (Icc 0 (2 * Real.pi)) := by
    refine EqOn.of_subset_closure (s := Ioo 0 (2 * Real.pi)) (fun t ht => ?_) hc
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo Real.two_pi_pos.ne).ge
    exact star_mul_eq_of_hasDerivAt isOpen_Ioo isPreconnected_Ioo (fun s _ => hb.re s)
      (fun s _ => PropertyP.hasDerivAt_transport hb.continuous s)
      (fun s hs => hw.hasDerivAt x hs) ht ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have h2 := (h1 hs).trans (h1 ⟨le_rfl, Real.two_pi_pos.le⟩).symm
  simp only [angleTransport, PropertyP.transport_zero hb.continuous, star_one, one_mul] at h2
  rw [← h2, ← mul_assoc]
  simp only [angleTransport, hb.transport_mul_star, one_mul]

end SplitCircles

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val sheetAt isSheet_sheetAt mem_source_sheetAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ} {q : ℝ × ℝ × ℝ → RegularPart I X}
  {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace QuaternionBundle.IsSplit

variable {D : Set (ℝ × ℝ)}

omit [I.Boundaryless] in
/-- Forms in coordinates after some turns. -/
theorem pullForm_eq_of_turns (h : F.IsSplit D q U) {p p' : ℝ × ℝ × ℝ} (hp : p ∈ wide D)
    (hp' : p' ∈ wide D) (k l : ℤ) (he : p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0))
    {L : ℍ[ℝ] → ℍ[ℝ]} (hL : ∀ a, U p' a = L (U p a))
    (a : RegularPart I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (v : ℝ × ℝ × ℝ) :
    T.onRegular.pullForm q U a p' v = L (T.onRegular.pullForm q U a p v) := by
  set e : ℝ × ℝ × ℝ := (k * (2 * Real.pi), l * (2 * Real.pi), 0)
  subst he
  have h1 : q ∘ (· + e) =ᶠ[𝓝 p] q := by
    filter_upwards [h.isOpen.mem_nhds hp,
      (h.isOpen.preimage (continuous_add_const e)).mem_nhds hp'] with z hz hz'
    exact ((h.eq_iff hz hz').2 ⟨k, l, rfl⟩).symm
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I q (p + e) :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp')).mdifferentiableAt (by simp)
  have h3 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (p + e) v : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v := by
    rw [← h1.mfderiv_eq]
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (· + e) p (.id ℝ (ℝ × ℝ × ℝ)) :=
      ((hasFDerivAt_id p).add_const e).hasMFDerivAt
    rw [(h2.hasMFDerivAt.comp p h4).mfderiv]
    rfl
  show U (p + e) _ = L (U p _)
  rw [hL]
  exact congrArg (fun a => L (U p a)) (congrArg₂ (fun (y : RegularPart I X) (w : E) =>
    T.onRegular.value (a y) y w) h1.eq_of_nhds h3)

end QuaternionBundle.IsSplit

variable [CompactSpace X]

/-- **Connections in split coordinates.** -/
theorem QuaternionBundle.IsSplit.isConnection {D : Set (ℝ × ℝ)} (h : F.IsSplit D q U)
    (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (hA : F.IsConnection A) :
    SplitCircles.IsConnection D (T.onRegular.pullForm q U (A ∘ val)) := by
  have hfr {x : ℝ × ℝ} (hx : x ∈ D) (t : ℝ) : (t, x) ∈ wide D :=
    .inr fun h => (hD.frontier_eq ▸ h).2 hx
  have hfr' {x : ℝ × ℝ} (hx : x ∉ closure D) (t : ℝ) : (t, x) ∈ wide D :=
    .inr fun h => hx (frontier_subset_closure h)
  have hw {t y z : ℝ} (hp : (t, y, z) ∈ wide D) : (t, y + 2 * Real.pi, z) ∈ wide D := by
    rcases hp with h1 | h1
    · exact .inl ⟨h1.1, trivial⟩
    · refine .inr fun h2 => h1 ?_
      have h3 : Homeomorph.addRight ((2 * Real.pi, 0) : ℝ × ℝ) ⁻¹' D = D :=
        Set.ext fun ⟨y, z⟩ => by simpa using hD' y z
      rw [← h3, ← (Homeomorph.addRight _).preimage_frontier]
      simpa using h2
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    hA.1.continuous_norm.continuousOn
  refine ⟨fun v => ⟨(h.toIsFlatSheet.contDiffOn_pullForm hA.comp_val.1).clm_apply contDiffOn_const,
    fun {t x} hx => ?_, fun {t x} hx => ?_, fun {t y z} hp => ?_⟩, fun {p} hp v => ?_,
    fun {C} hC => ?_⟩
  · exact h.pullForm_eq_of_turns (hfr hx t) (hfr hx _) 1 0 (by ext <;> simp) (L := id)
      (fun a => h.apply_add_of_mem a hx) _ v
  · let L (a : ℍ[ℝ]) : ℍ[ℝ] := star ⟨0, 1, 0, 0⟩ * a * ⟨0, 1, 0, 0⟩
    have hL (a : ℍ[ℝ]) : U (t + 2 * Real.pi, x) a = L (U (t, x) a) := h.apply_add_of_notMem a hx
    exact h.pullForm_eq_of_turns (hfr' hx t) (hfr' hx _) 1 0 (by ext <;> simp) hL _ v
  · let L (a : ℍ[ℝ]) : ℍ[ℝ] := star ⟨0, 0, 1, 0⟩ * a * ⟨0, 0, 1, 0⟩
    have hL (a : ℍ[ℝ]) : U (t, y + 2 * Real.pi, z) a = L (U (t, y, z) a) := h.apply_turn a hp
    exact h.pullForm_eq_of_turns hp (hw hp) 0 1 (by ext <;> simp) hL _ v
  · refine (InstantonKnot.re_apply_of_map_mul (fun a b => h.map_mul a b hp) _).trans ?_
    show (T.onRegular.value ((A ∘ val) (q p)) (q p) _).re = 0
    rw [InstantonKnot.MetricFrame.value_apply, ← PropertyP.realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, PropertyP.realPart_apply, hA.comp_val.2, smul_zero]
  · obtain ⟨M, hM⟩ := h.abs_coeff_le hC
    refine ⟨3 * (|M| * B), fun t ht x hx => ?_⟩
    have hA' (i : Fin 3) : ‖A (val (q (t, x))) i‖ ≤ B :=
      (PiLp.norm_apply_le _ i).trans (by simpa using hB (val (q (t, x))) trivial)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hA' 0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ((U (t, x)).norm_map _).trans_le ?_
    show ‖T.onRegular.value (A (val (q (t, x)))) (q (t, x)) _‖ ≤ _
    rw [InstantonKnot.MetricFrame.value_apply]
    refine (norm_sum_le_of_le (f := fun i => _) _ fun i _ => (norm_smul_le _ _).trans
      (mul_le_mul (hM t ht x hx i v) (hA' i) (norm_nonneg _) ((abs_nonneg _).trans
        (hM t ht x hx i v)))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self M) (show 0 ≤ ((√t)⁻¹ +
      (√(2 * Real.pi - t))⁻¹) * ‖v‖ * B by positivity)
    push_cast
    linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
  {ψ : ℝ × ℝ → ℝ}

/-- **Critical connections in split coordinates.** -/
theorem QuaternionBundle.IsSplit.isCritical (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
    (hS : S.IsDiscTerm q U ψ) (hψD : tsupport ψ ⊆ discs K r) (hA : S.IsCritical A) :
    SplitCircles.IsCritical (discs K r) ψ (T.onRegular.pullForm q U (A ∘ val)) := by
  have hD := isOpen_discs K r
  have h1 {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v w : ℝ × ℝ × ℝ) :
      SplitCircles.curvature (T.onRegular.pullForm q U (A ∘ val)) p v w =
        -T.onRegular.pullArea q U (S.toFun A ∘ val) p v w := by
    have h2 : (fun x => WithLp.toLp 2 fun i : Fin 3 =>
        F.onRegular.curvature (A ∘ val) (i + 1) (i + 2) x) = fun x => -(S.toFun A (val x)) :=
      funext fun x => PiLp.ext fun i =>
        (curvature_comp_val hA.1 _ _ x).trans (eq_neg_iff_add_eq_zero.2 (hA.2 i x.val))
    rw [h.toIsFlatSheet.curvature_pullForm hA.1.comp_val (.inl hp), h2]
    simp [InstantonKnot.MetricFrame.pullArea]
  have hA' := h.isConnection hD (fun y z => hK.add_mem_discs_iff) hA.1
  refine ⟨hA', fun {p} hp v => ?_, fun {w p} hw hp => ?_⟩
  · rw [h1 hp, (hS A hA.1 p.1 hp.1 p.2).1 v, neg_zero]
  rw [h1 hp, (hS A hA.1 p.1 hp.1 p.2).2, neg_neg]
  by_cases hx : p.2 ∈ discs K r
  · have h2 {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) := hw.eq_angleTransport_mul hA' hD hx hs
    have h3 : w (0, p.2) * star (w (0, p.2)) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        hw.norm p.2 ⟨le_rfl, Real.two_pi_pos.le⟩]
      simp
    have h4 : w p = _ := h2 (Ioo_subset_Icc_self hp.1)
    refine congrArg (fun q : ℍ[ℝ] => ψ p.2 • q.im) ?_
    rw [h4, holonomy, h2 ⟨Real.two_pi_pos.le, le_rfl⟩, star_mul]
    set w₀ := w (0, p.2)
    calc _ = angleTransport (T.onRegular.pullForm q U (A ∘ val)) p.2 p.1 * 1 *
          angleTransport (T.onRegular.pullForm q U (A ∘ val)) p.2 (2 * Real.pi) * 1 *
            star (angleTransport (T.onRegular.pullForm q U (A ∘ val)) p.2 p.1) := by
          rw [mul_one, mul_one]
      _ = _ := by
          rw [← h3]
          noncomm_ring
  · rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hψD hx'), zero_smul, zero_smul]

end Orbifold

end FurtherProofs
