/-
Charts round the zeros of a section with common cut-off functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.PointChart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# Charts round the zeros of a section

A section of a bundle of quaternion algebras over a four-manifold, which has length one off a
compact set, has finitely many zeros, none of them degenerate.  In charts round the zeros its length
is the distance to the zero, so functions of the length are cut-offs round all zeros.

## Main definitions

* `FurtherProofs.InstantonKnot.innerCut`, `FurtherProofs.InstantonKnot.outerCut`: the functions
  of the length.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_pointCharts`: the charts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module
open FurtherProofs.PropertyP (quaternionBasis neckLeft neckRight)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function of the distance which is one near zero and zero from `δ` on. -/
def innerCut (δ t : ℝ) : ℝ := neckLeft (4 * t ^ 2 / δ ^ 2 - 2)

/-- A function of the distance which is zero near zero and one from `δ` on. -/
def outerCut (δ t : ℝ) : ℝ := neckRight (4 * t ^ 2 / δ ^ 2 - 2)

theorem outerCut_sq_add (δ t : ℝ) : outerCut δ t ^ 2 + innerCut δ t ^ 2 = 1 := by
  rw [add_comm, sq, sq]
  exact PropertyP.neckLeft_mul_self_add _

theorem innerCut_eq_zero {δ t : ℝ} (hδ : 0 < δ) (h : 4 / 5 * δ ≤ t) : innerCut δ t = 0 := by
  refine PropertyP.neckLeft_eq_zero ?_
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

theorem outerCut_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (h : t ≤ 1 / 2 * δ) :
    outerCut δ t = 0 := by
  refine PropertyP.neckRight_eq_zero ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

theorem outerCut_eq_one {δ t : ℝ} (hδ : 0 < δ) (h : 4 / 5 * δ ≤ t) : outerCut δ t = 1 := by
  refine PropertyP.neckRight_eq_one ?_
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : M → ℝ}

theorem contMDiff_innerCut (ht : ContMDiff I 𝓘(ℝ) ∞ fun x => t x ^ 2) (δ : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => innerCut δ (t x) := by
  have h : ContDiff ℝ ∞ fun s => neckLeft (4 * s / δ ^ 2 - 2) :=
    PropertyP.contDiff_neckLeft.comp (by fun_prop)
  exact h.contMDiff.comp ht

theorem contMDiff_outerCut (ht : ContMDiff I 𝓘(ℝ) ∞ fun x => t x ^ 2) (δ : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => outerCut δ (t x) := by
  have h : ContDiff ℝ ∞ fun s => neckRight (4 * s / δ ^ 2 - 2) :=
    PropertyP.contDiff_neckRight.comp (by fun_prop)
  exact h.contMDiff.comp ht

theorem eventually_outerCut_eq_zero {δ : ℝ} (hδ : 0 < δ) (ht : Continuous t) (h0 : ∀ x, 0 ≤ t x)
    {x : M} (hx : t x = 0) : ∀ᶠ y in 𝓝 x, outerCut δ (t y) = 0 := by
  filter_upwards [(ht.tendsto x).eventually_lt_const (u := 1 / 2 * δ) (by rw [hx]; positivity)]
    with y hy
  exact outerCut_eq_zero hδ (h0 y) hy.le

theorem hasCompactSupport_one_sub_outerCut [T2Space M] {δ : ℝ} (hδ : 0 < δ)
    (ht : IsCompact {x | t x ≤ 4 / 5 * δ}) : HasCompactSupport fun x => 1 - outerCut δ (t x) :=
  .of_support_subset_isCompact ht fun x hx => le_of_not_gt fun h : 4 / 5 * δ < t x =>
    hx (sub_eq_zero.2 (outerCut_eq_one hδ h.le).symm)

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {w : M → ℍ[ℝ]}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
/-- Smooth functions with compact support are cut-offs. -/
private theorem isBoundedCutoff_of_isLocalFrameOn {e : Fin 4 → (x : X) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {θ : X → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hc : HasCompactSupport θ) : IsBoundedCutoff e θ := by
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hc
  choose C hC using fun i => (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he
    i).continuous hθ (by simp)).bounded_above_of_compact_support (hc.mono' fun x hx =>
      by_contra fun h => hx (frameDeriv_eq_zero_of_notMem_tsupport e i h))
  refine ⟨hθ, B + ∑ i, |C i|, fun x => ⟨?_, fun i => ?_⟩⟩
  · exact (hB x).trans (le_add_of_nonneg_right (by positivity))
  · refine ((hC i x).trans (le_abs_self _)).trans ?_
    exact (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hB x)))

variable [T2Space M] [BoundarylessManifold I M]

/-- Charts round the zeros of a section with the same cut-off. -/
theorem QuaternionBundle.exists_pointCharts (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ])
    (hE : finrank ℝ E = 4) (hw : F.IsSmooth w) (hr : ∀ x, F.IsRegularAt w x)
    (hfin : {x | w x = 0}.Finite) {L : Set M} (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1) :
    ∃ (P : PointCharts T X {x // w x = 0}) (u : {x // w x = 0} → X → ℍ[ℝ])
      (O : {x // w x = 0} → Matrix (Fin 4) (Fin 4) ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (∀ p y, P.cutoff p y = innerCut δ ‖Λ y‖) ∧
      (∀ x, (∀ p, ∀ y ∈ (P.chart p).source, (P.chart p y : M) ≠ x) → δ ≤ ‖w x‖) ∧
      ∀ p, (∀ y ∈ (P.chart p).source, F.read (P.index p) w (P.chart p y) = u p y) ∧
        O p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
        (∀ y, 1 ≤ ‖Λ y‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ y (P.frame p i y) : ℍ[ℝ]) =
          ‖Λ y‖ • ∑ l, O p i l • quaternionBasis l) ∧
        ((∀ y, u p y = Λ y) ∧ SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = 1 ∨
          (∀ y, u p y = star (Λ y)) ∧
            SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = -1) := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose k e c u O r he hc hcU hr0 hcs hc0 hu hO hend hσ using fun p : {x // w x = 0} =>
    F.exists_pointChart Λ hE hw p.2 (hr p) ((hU p).2.mem_nhds (hU p).1)
  have : Finite {x // w x = 0} := hfin.to_subtype
  let W (p : {x // w x = 0}) : Set M := Subtype.val '' (c p).target
  have hW (p) : IsOpen (W p) :=
    (T.isOpen_source (k p)).isOpenMap_subtype_val _ (c p).open_target
  have hW' {p x} (hx : x ∈ W p) : ∃ y ∈ (c p).source, (c p y : M) = x := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨(c p).symm z, (c p).map_target hz, congrArg _ ((c p).right_inv hz)⟩
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := (hL.diff (isOpen_iUnion hW)).exists_forall_le' (a := 0)
    hw.continuous_norm.continuousOn fun x hx => norm_pos_iff.2 fun h => hx.2 (mem_iUnion.2
      ⟨⟨x, h⟩, c ⟨x, h⟩ (Λ.symm 0), (c _).map_source (by simp [hcs, hr0]), hc0 _⟩)
  obtain ⟨⟨δ₁, hδ₁⟩, hδ₁'⟩ := Finite.exists_ge fun p => (⟨r p, hr0 p⟩ : Ioi (0 : ℝ))
  set δ := min (min δ₀ δ₁) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) one_pos
  have hδr (p) : δ ≤ r p := ((min_le_left _ _).trans (min_le_right _ _)).trans (hδ₁' p)
  have := Λ.symm.toHomeomorph.t2Space
  have hΛ : IsCompact {y | ‖Λ y‖ ≤ 4 / 5 * δ} := by
    have h := Λ.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (0 : ℍ[ℝ]) (4 / 5 * δ))
    refine (congrArg IsCompact (Set.ext fun y => ?_)).mp h
    exact mem_closedBall_zero_iff
  have hsupp : Function.support (fun y => innerCut δ ‖Λ y‖) ⊆ {y | ‖Λ y‖ ≤ 4 / 5 * δ} :=
    fun y hy => le_of_not_gt fun h => hy (innerCut_eq_zero hδ h.le)
  have hsm : ContMDiff I 𝓘(ℝ) ∞ fun y => innerCut δ ‖Λ y‖ :=
    contMDiff_innerCut ((contDiff_norm_sq ℝ).contMDiff.comp Λ.contMDiff) δ
  have hcs' := HasCompactSupport.of_support_subset_isCompact hΛ hsupp
  refine ⟨⟨k, e, he, c, hc, fun _ y => innerCut δ ‖Λ y‖, fun p => ?_, fun p => ?_, fun p => ?_,
    fun {p q} hpq y hy y' hy' h => ?_⟩, u, O, δ, hδ, min_le_right _ _, fun _ _ => rfl,
    fun x hx => ?_, fun p => ⟨hu p, hO p, hend p, hσ p⟩⟩
  · exact isBoundedCutoff_of_isLocalFrameOn (he p) hsm hcs'
  · exact hcs'
  · rw [hcs]
    exact (closure_minimal hsupp hΛ.isClosed).trans fun y hy =>
      (show ‖Λ y‖ ≤ _ from hy).trans_lt (lt_of_lt_of_le (by linarith) (hδr p))
  · exact (hdis p.2 q.2 fun h' => hpq (Subtype.ext h')).le_bot
      ⟨hcU p y hy, (congrArg (· ∈ U q) h).mpr (hcU q y' hy')⟩
  · by_cases hxL : x ∈ L
    · refine ((min_le_left _ _).trans (min_le_left _ _)).trans (hδ₀' x ⟨hxL, fun h => ?_⟩)
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      obtain ⟨y, hy, hyx⟩ := hW' hp
      exact hx p y hy hyx
    · exact (min_le_right _ _).trans_eq (hwL x hxL).symm

end FurtherProofs.InstantonKnot
