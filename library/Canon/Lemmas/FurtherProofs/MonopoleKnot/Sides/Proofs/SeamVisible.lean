/-
The surface of a closure is visible if the fibre of a map that turns outside the side is.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.VisibleClosures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.HandleSeam
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamContext
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SidePieces
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.GaugeAnalysis.Closure.Loop

/-!
# Taut sutured manifolds have visible closures

The dual map of a closure is in the class of the map that turns outside the sutured manifold, and
has the same fibre, the surface of the closure.  If the sutured manifold is taut, then the induction
over a hierarchy shows that this fibre is visible.

## Main results

* `MonopoleKnot.Sides.IsSide.isVisible`
* `MonopoleKnot.Sides.exists_closure_isVisible`
* `MonopoleKnot.Sides.hasVisibleClosures`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k : S.Y → ℝ} {F : S.Y → ℂ} {δ : ℝ}

/-- The dual map of the closure is on the same side of the fibre as the angle. -/
theorem im_dual_mul_im_turn (S : Seam B E E' h) (y : S.Y) :
    0 ≤ (S.dual y).im * (turn S y).im := by
  have him : (S.dual y).im = -Real.sin (π * S.height y) := by
    rw [GaugeAnalysis.Closure.Seam.dual, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  by_cases hy : ∃ u ∈ bandOpens E.S, S.jS u = y
  · obtain ⟨⟨u, x⟩, hu, rfl⟩ := hy
    have hu' := mem_bandOpens.1 hu
    rw [him, S.height_jS hu, turn_jS S hu, Complex.exp_ofReal_mul_I_im]
    dsimp only at hu' ⊢
    rcases lt_trichotomy u 0 with h1 | rfl | h1
    · obtain ⟨h2, h3⟩ := (seamHeight_sign u).1 h1
      have h4 : 0 ≤ Real.sin (π * seamHeight u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hu'.1])).le
    · simp [seamHeight_of_abs_le]
    · obtain ⟨h2, h3⟩ := (seamHeight_sign u).2 h1
      have h4 : Real.sin (π * seamHeight u) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      exact mul_nonneg (by linarith)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu'.2])).le
  · rw [him, show S.height y = 0 from extend_apply' _ _ _ fun ⟨u, e⟩ => hy ⟨u, u.2, e⟩]
    simp

/-- The fibre of the map that turns outside the side is the surface of the closure. -/
theorem IsSide.dual_eq_one_iff (H : IsSide S k F δ) {y : S.Y} : S.dual y = 1 ↔ F y = 1 :=
  (S.dual_eq_one_iff.trans (turn_eq_one_iff S).symm).trans (H.eq_one_iff y).symm

/-- The dual map of the closure is in the class of the map that turns outside the side. -/
theorem IsSide.exists_dual_eq (H : IsSide S k F δ) : ∃ f : S.Y → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, S.dual y = F y * exp (f y * I) := by
  have hF : IsCircleMap F := ⟨H.contMDiff, H.norm_eq_one⟩
  have hD : IsCircleMap fun y => S.dual y * conj (F y) :=
    IsCircleMap.mul ⟨S.contMDiff_dual, S.norm_dual⟩ hF.star
  have h1 : ∀ y, F y * conj (F y) = 1 := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, H.norm_eq_one]
    norm_num
  have hne : ∀ y, -(S.dual y * conj (F y)) ≠ 1 := fun y h2 => by
    have h3 : S.dual y = -F y := by linear_combination -F y * h2 - S.dual y * h1 y
    have h4 : F y ≠ 1 := fun h4 => by
      rw [H.dual_eq_one_iff.2 h4, h4] at h3
      norm_num at h3
    refine h4 (H.dual_eq_one_iff.1 ?_)
    rw [h3, (eq_neg_one_iff_im_eq_zero (H.norm_eq_one y)).2 ⟨?_, h4⟩, neg_neg]
    obtain ⟨r, hr, h5⟩ := H.exists_im_eq y
    have h6 := im_dual_mul_im_turn S y
    rw [h3, Complex.neg_im, h5] at h6
    have h7 : r * ((turn S y).im * (turn S y).im) = 0 :=
      le_antisymm (by linarith) (mul_nonneg hr (mul_self_nonneg _))
    rcases mul_eq_zero.1 h7 with h8 | h8
    · rw [h5, h8, zero_mul]
    · rw [h5, mul_self_eq_zero.1 h8, mul_zero]
  refine ⟨fun y => Complex.arg (S.dual y * conj (F y)), fun y => ?_, fun y => ?_⟩
  · refine (Manifold.contDiffAt_arg ?_).contMDiffAt.comp y (hD.contMDiff y)
    simpa using neg_mem_slitPlane (by rw [norm_neg, hD.norm_eq_one]) (hne y)
  · have h2 := Complex.norm_mul_exp_arg_mul_I (S.dual y * conj (F y))
    rw [hD.norm_eq_one, Complex.ofReal_one, one_mul] at h2
    rw [h2]
    linear_combination -S.dual y * h1 y

/-- The surface of the closure is visible if the fibre of the map that turns outside the side is. -/
theorem IsSide.isVisible [CompactSpace S.Y] [ConnectedSpace S.Y] (H : IsSide S k F δ)
    (hT : γ.tori = ∅)
    (hv : ∀ {B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop}
    {odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop}, IsSurfaceTheory B odd → IsCrossingTheory B odd →
    ∀ w, odd S.Y w F → ∃ K, B S.Y S.orientation w K ∧ K F = complexity F) :
    IsVisible (S.closure hT) := by
  intro B odd hB hX w hw
  have hF : IsCircleMap F := ⟨H.contMDiff, H.norm_eq_one⟩
  obtain ⟨f, hf, hdf⟩ := H.exists_dual_eq
  have hd : S.dual = fun y => F y * exp (f y * I) := funext hdf
  change odd S.Y w S.dual at hw
  change ∃ K, B S.Y S.orientation w K ∧ K S.dual = complexity S.dual
  obtain ⟨K, hK, hKF⟩ := hv hB hX w (hB.odd_of_mul (F := fun _ => 1) hF
    ⟨contMDiff_const, fun _ => norm_one⟩ hf (by simpa [← hd] using hw))
  refine ⟨K, hK, ?_⟩
  have h1 : {y | S.dual y = 1} = {y | F y = 1} := ext fun y => H.dual_eq_one_iff
  rw [complexity, h1, ← complexity, ← hKF, hd, (hB.isAdditive hK).mul hF (.exp hf),
    (hB.isAdditive hK).exp hf, add_zero]

/-- **A taut balanced sutured manifold has a closure with a visible surface** and a standard curve,
for every large genus of the auxiliary surface. -/
theorem exists_closure_isVisible (hγ : γ.IsBalanced) (ht : γ.IsTaut) {n : ℕ}
    (hn : (AlgebraicTopology.eulerCharacteristic γ.rPlus).toNat + 2 ≤ n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y), C.genusT = n ∧
        2 ≤ C.genus ∧ InstantonFloer.Admissible.IsStandardCurve C w ∧ IsVisible C := by
  have hT := tori_eq_empty_of_meets_annuli hγ.2.2
  obtain ⟨K⟩ := exists_boundaryCollar M
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, B, E, E', φ, S, Q, a, b, c, hH, hQd, hQ⟩ := exists_seam_isHandle K hγ m
  have := S.compactSpace hT
  have := E.compactSpace γ.isSide_rPlus
  have := connectedSpace_of_isBalanced (S.closure hT) hγ
  have h2 := ((S.closure hT).two_le_genus_and_hasNonseparatingCurve hγ (by
    change 1 ≤ m + 1
    omega) (by
    change _ + 4 ≤ 2 * ((m + 1 : ℕ) : ℤ) + _
    omega)).1
  obtain ⟨g, hg, hgt⟩ := exists_isOfType_dual hγ (S.closure hT)
  obtain ⟨k, s, e, F, δ, H, he, hs⟩ := exists_isSide S hT
  have h1 : {y | F y = 1} = {y | (S.closure hT).dual y = 1} := ext fun y => H.dual_eq_one_iff.symm
  have hC := H.isContext hH hQd hQ (h1 ▸ hgt) (by omega)
  -- a point of the handle gives a standard curve
  obtain ⟨q, hq⟩ : Q.Nonempty := by
    obtain ⟨q, hq⟩ := ncard_eq_one.1 hH.ncard_eq_one
    obtain ⟨C, hCQ, -, hC⟩ := hH.exists_isCompact
    refine ⟨q, hCQ (not_not.1 fun h => ?_)⟩
    have h3 := (hq.superset rfl).1.symm.trans (hC q h).1
    norm_num at h3
  exact ⟨S.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S.orientation, S.closure hT, _, rfl, h2,
    S.isStandardCurve_range_loop (hQ q hq) hT (d.mem_body.2 fun i u h => absurd hq (h ▸ hQd i u))
      fun i z h => hQd i _ (h ▸ hq), H.isVisible hT fun hB _ w hw =>
      hB.isVisibility.apply_of_isTaut ht hγ hC he hs S.orientation w hw⟩

/-- **A taut balanced sutured manifold has closures with a visible surface** for every large genus
of the auxiliary surface. -/
theorem hasVisibleClosures (hγ : γ.IsBalanced) (ht : γ.IsTaut) : HasVisibleClosures γ :=
  ⟨_, fun _ hn => by
    obtain ⟨Y, i1, i2, i3, i4, i5, oY, C, -, hC, -, -, h⟩ := exists_closure_isVisible hγ ht hn
    exact ⟨Y, i1, i2, i3, i4, i5, oY, C, hC, h⟩⟩

end FurtherProofs.MonopoleKnot.Sides
