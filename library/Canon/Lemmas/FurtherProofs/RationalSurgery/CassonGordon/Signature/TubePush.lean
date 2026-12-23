/-
Maps homotopic to the identity which move classes along a tube.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.FindSyntax

/-!
# Pushes along a tube

A homotopy of the source of an open embedding with compact support extends by the identity.  On a
tube `F × D` around a compact surface this gives maps homotopic to the identity which push an
annulus outwards and which displace a thinner tube.  A cocycle which is a coboundary on an open
set is one on every set which such a map pushes into it.

## Main results

* `AlgebraicTopology.exists_homotopic_radial_push`.
* `AlgebraicTopology.exists_homotopic_displacement`.
* `AlgebraicTopology.mem_coboundariesOn_of_homotopic`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X D : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace D]

/-- A homotopy from the identity of the source of an open embedding, supported in a compact set,
extends by the identity. -/
theorem exists_homotopic_id_extend {T : C(D, X)} (hT : IsOpenEmbedding T) (Ψ : C(I × D, D))
    (h0 : ∀ d, Ψ (0, d) = d) {K : Set D} (hK : IsCompact K)
    (hsupp : ∀ t, ∀ d ∉ K, Ψ (t, d) = d) :
    ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧ (∀ d, h (T d) = T (Ψ (1, d))) ∧
      ∀ x ∉ T '' K, h x = x := by
  let P : I × X → X := fun p => Function.extend T (fun d => T (Ψ (p.1, d))) id p.2
  have hin : ∀ t d, P (t, T d) = T (Ψ (t, d)) := fun t d => hT.injective.extend_apply _ _ _
  have hout : ∀ t, ∀ x ∉ T '' K, P (t, x) = x := by
    intro t x hx
    by_cases hr : ∃ d, T d = x
    · obtain ⟨d, rfl⟩ := hr
      rw [hin, hsupp t d fun h => hx ⟨d, h, rfl⟩]
    · exact Function.extend_apply' _ _ _ hr
  have hP : Continuous P := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ T '' K
    · obtain ⟨d, -, hd⟩ := hp
      have hemb : IsOpenEmbedding (Prod.map (id : I → I) T) := IsOpenEmbedding.id.prodMap hT
      rw [show p = Prod.map (id : I → I) T (p.1, d) from Prod.ext rfl hd.symm,
        ← hemb.continuousAt_iff]
      refine (T.continuous.comp Ψ.continuous).continuousAt.congr ?_
      exact Filter.Eventually.of_forall fun q => (hin q.1 q.2).symm
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [((hK.image T.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds hp] with q hq
      exact (hout q.1 q.2 hq).symm
  let H : C(I × X, X) := ⟨P, hP⟩
  refine ⟨H.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X)), ⟨?_⟩, fun d => hin 1 d,
    fun x hx => hout 1 x hx⟩
  refine ContinuousMap.Homotopy.symm ⟨H, fun x => ?_, fun x => rfl⟩
  by_cases hx : x ∈ T '' K
  · obtain ⟨d, -, rfl⟩ := hx
    exact (hin 0 d).trans (congrArg T (h0 d))
  · exact hout 0 x hx

variable {F : Type*} [TopologicalSpace F] [CompactSpace F]

/-- A map homotopic to the identity pushes the annulus `1/5 < |z| < 3/10` of a tube beyond
`|z| = 1/4`, keeping every point outside it. -/
theorem exists_homotopic_radial_push {T : C(F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}, X)}
    (hT : IsOpenEmbedding T) :
    ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      ∀ (x : F) (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}), 1 / 5 < ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < 3 / 10 →
        ∃ z' : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}, 1 / 4 < ‖(z' : ℂ)‖ ∧ h (T (x, z)) = T (x, z') := by
  let b : ℝ → ℝ := fun r => max 0 (min 1 (min (10 * (2 / 5 - r)) (20 * (r - 1 / 10))))
  have hb0 : ∀ r, 0 ≤ b r := fun r => le_max_left _ _
  have hb1 : ∀ r, b r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
  have hbz : ∀ r, r ≤ 1 / 10 ∨ 2 / 5 ≤ r → b r = 0 := by
    intro r hr
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases hr with hr | hr
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have hbc : Continuous b := by fun_prop
  let f : I → ℂ → ℂ := fun t z => ((1 + (t : ℝ) * b ‖z‖ / 2 : ℝ) : ℂ) * z
  have hfn : ∀ t z, ‖f t z‖ = (1 + (t : ℝ) * b ‖z‖ / 2) * ‖z‖ := fun t z => by
    have h1 : 0 ≤ (1 + (t : ℝ) * b ‖z‖ / 2) := by nlinarith [hb0 ‖z‖, t.2.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
  have hmem : ∀ t (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}), f t z ≠ 0 ∧ ‖f t z‖ < 1 := by
    intro t z
    have h1 : 0 < 1 + (t : ℝ) * b ‖(z : ℂ)‖ / 2 := by nlinarith [hb0 ‖(z : ℂ)‖, t.2.1]
    have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2.1
    have h2 : ‖f t z‖ = _ := hfn t z
    refine ⟨norm_pos_iff.1 (by rw [h2]; positivity), ?_⟩
    rw [h2]
    rcases le_or_gt (2 / 5) ‖(z : ℂ)‖ with h | h
    · rw [hbz _ (Or.inr h)]
      simpa using z.2.2
    · nlinarith [mul_le_one₀ t.2.2 (hb0 ‖(z : ℂ)‖) (hb1 _)]
  let Ψ : C(I × (F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}), F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}) :=
    ⟨fun p => (p.2.1, ⟨f p.1 p.2.2, hmem p.1 p.2.2⟩), by fun_prop⟩
  have h0 : ∀ d, Ψ (0, d) = d := fun d => Prod.ext rfl (Subtype.ext (by simp [Ψ, f]))
  let K : Set (F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}) :=
    univ ×ˢ (Subtype.val ⁻¹' {z : ℂ | 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / 5})
  have hK : IsCompact K := by
    refine isCompact_univ.prod (IsInducing.subtypeVal.isCompact_preimage' ?_ ?_)
    · refine (isCompact_closedBall (0 : ℂ) (2 / 5)).of_isClosed_subset ?_ fun z hz => by
        simpa using hz.2
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      refine ⟨⟨z, ?_, by linarith [hz.2]⟩, rfl⟩
      rintro rfl
      simp only [mem_ofPred_eq, norm_zero] at hz
      linarith [hz.1]
  have hsupp : ∀ t, ∀ d ∉ K, Ψ (t, d) = d := by
    intro t d hd
    have : ‖(d.2 : ℂ)‖ ≤ 1 / 10 ∨ 2 / 5 ≤ ‖(d.2 : ℂ)‖ := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      exact hd ⟨mem_univ _, h.1.le, h.2.le⟩
    exact Prod.ext rfl (Subtype.ext (by simp [Ψ, f, hbz _ this]))
  obtain ⟨h, hh, hhT, -⟩ := exists_homotopic_id_extend hT Ψ h0 hK hsupp
  refine ⟨h, hh, fun x z hz1 hz2 => ⟨_, ?_, hhT (x, z)⟩⟩
  show 1 / 4 < ‖f 1 z‖
  have hb : b ‖(z : ℂ)‖ = 1 := by
    refine le_antisymm (hb1 _) (le_max_of_le_right (le_min le_rfl (le_min ?_ ?_)))
    · linarith
    · linarith
  rw [hfn, hb]
  norm_num
  linarith

/-- A map homotopic to the identity displaces the thin tube `|z| < 1/4`. -/
theorem exists_homotopic_displacement {T : C(F × Metric.ball (0 : ℂ) 1, X)}
    (hT : IsOpenEmbedding T) :
    ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      Disjoint (T '' {p | ‖(p.2 : ℂ)‖ < 1 / 4}) (h ⁻¹' (T '' {p | ‖(p.2 : ℂ)‖ < 1 / 4})) := by
  let b : ℝ → ℝ := fun r => max 0 (min 1 (10 * (7 / 20 - r)))
  have hb0 : ∀ r, 0 ≤ b r := fun r => le_max_left _ _
  have hb1 : ∀ r, b r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
  have hbz : ∀ r, 7 / 20 ≤ r → b r = 0 := fun r hr =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  let f : I → ℂ → ℂ := fun t z => z + (((t : ℝ) * b ‖z‖ * (3 / 5) : ℝ) : ℂ)
  have hmem : ∀ t (z : Metric.ball (0 : ℂ) 1), f t z ∈ Metric.ball (0 : ℂ) 1 := by
    intro t z
    have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
    rw [mem_ball_zero_iff]
    rcases le_or_gt (7 / 20) ‖(z : ℂ)‖ with h | h
    · simp [f, hbz _ h, hz]
    · refine (norm_add_le _ _).trans_lt ?_
      have h1 : 0 ≤ (t : ℝ) * b ‖(z : ℂ)‖ := mul_nonneg t.2.1 (hb0 _)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [mul_le_one₀ t.2.2 (hb0 ‖(z : ℂ)‖) (hb1 _)]
  let Ψ : C(I × (F × Metric.ball (0 : ℂ) 1), F × Metric.ball (0 : ℂ) 1) :=
    ⟨fun p => (p.2.1, ⟨f p.1 p.2.2, hmem p.1 p.2.2⟩), by fun_prop⟩
  have h0 : ∀ d, Ψ (0, d) = d := fun d => Prod.ext rfl (Subtype.ext (by simp [Ψ, f]))
  let K : Set (F × Metric.ball (0 : ℂ) 1) :=
    univ ×ˢ (Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) (7 / 20))
  have hK : IsCompact K := by
    refine isCompact_univ.prod
      (IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) ?_)
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨⟨z, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
  have hsupp : ∀ t, ∀ d ∉ K, Ψ (t, d) = d := by
    intro t d hd
    have : 7 / 20 ≤ ‖(d.2 : ℂ)‖ := by
      by_contra h
      exact hd ⟨mem_univ _, by simpa using (not_le.1 h).le⟩
    exact Prod.ext rfl (Subtype.ext (by simp [Ψ, f, hbz _ this]))
  obtain ⟨h, hh, hhT, -⟩ := exists_homotopic_id_extend hT Ψ h0 hK hsupp
  refine ⟨h, hh, disjoint_left.2 ?_⟩
  rintro _ ⟨⟨x, z⟩, hz, rfl⟩ ⟨⟨x', z'⟩, hz', heq⟩
  rw [hhT] at heq
  have h2 : (z' : ℂ) = f 1 z := congrArg (fun p => (p.2 : ℂ)) (hT.injective heq)
  have hz1 : ‖(z : ℂ)‖ < 1 / 4 := hz
  have hb : b ‖(z : ℂ)‖ = 1 :=
    le_antisymm (hb1 _) (le_max_of_le_right (le_min le_rfl (by linarith)))
  have h3 : (3 / 5 : ℝ) ≤ ‖f 1 (z : ℂ)‖ + ‖(z : ℂ)‖ := by
    have h4 := norm_sub_le (f 1 (z : ℂ)) (z : ℂ)
    simp only [f, hb, add_sub_cancel_left, Complex.norm_real] at h4
    norm_num [hb, f] at h4 ⊢
    linarith
  have hz1' : ‖(z' : ℂ)‖ < 1 / 4 := hz'
  rw [← h2] at h3
  linarith

/-- A cocycle which is a coboundary on `U` is one on every set that a map homotopic to the
identity carries into `U`. -/
theorem mem_coboundariesOn_of_homotopic {M : Type} [TopologicalSpace M] {k : ℕ} {U N : Set M}
    {b : singularCochain M ℚ k} (hb : b ∈ singularCocyclesB ℚ M ℚ k)
    (hbU : b ∈ coboundariesOn U k) {h : C(M, M)} (hh : h.Homotopic (ContinuousMap.id M))
    (hN : MapsTo h N U) : b ∈ coboundariesOn N k := by
  have h1 : singularCochainMap ℚ ℚ k h b ∈ coboundariesOn N k := by
    cases k with
    | zero => exact IsVanishingOn.mono (IsVanishingOn.singularCochainMap ℚ h hbU) hN
    | succ m =>
      obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hbU
      refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ m h β, ?_⟩
      rw [← singularCochainMap_singularCoboundary, ← map_sub]
      exact IsVanishingOn.mono (IsVanishingOn.singularCochainMap ℚ h hβ) hN
  obtain ⟨H⟩ := hh
  have h2 : singularCochainMap ℚ ℚ k h b - b ∈ coboundariesOn N k := by
    have h3 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ k H ⟨b, hb⟩
    rw [singularCochainMap_id, LinearMap.id_apply] at h3
    cases k with
    | zero =>
      rw [(Submodule.mem_bot ℚ).1 h3]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨β, hβ⟩ := h3
      rw [← hβ]
      exact singularCoboundary_mem_coboundariesOn N β
  simpa using Submodule.sub_mem _ h1 h2

end FurtherProofs.RationalSurgery.AlgebraicTopology
