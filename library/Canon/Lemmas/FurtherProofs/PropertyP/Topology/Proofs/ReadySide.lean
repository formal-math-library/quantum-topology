/-
Sides that are ready to be cut.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutFactors
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.NormalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy

/-!
# Sides that are ready to be cut

A map to the circle that is a sheet in a side becomes ready to be cut along when it is turned by an
angle that vanishes far from the side.  The map that cuts the side differs from it by an angle too.

## Main results

* `FurtherProofs.PropertyP.exists_sheetTurn_eq`, `FurtherProofs.PropertyP.exists_edgePower_eq`
* `FurtherProofs.PropertyP.IsSideSheet.exists_isReady_mul`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- Only `1` goes to `1`, and no point next to it moves. -/
theorem narrow_eq_one_iff {c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) : narrow c z = 1 ↔ z = 1 := by
  refine ⟨fun h => eq_one_of_exp_narrowAngle (c := c) (t := 1) hz (right_mem_Icc.2 zero_le_one)
    (by simpa [narrow] using h), ?_⟩
  rintro rfl
  have h1 := (narrowAngle_eventuallyEq (c := c) (z := 1) (by simp) (by simp)).self_of_nhds
  rw [narrow, h1]
  simp

/-- The map `-1` is a sheet of every piece, which is empty. -/
theorem isSheet_neg_one {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (P : Piece M) :
    P.IsSheet (fun _ => -1) ∧ P.HasReachingRim fun _ => -1 := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨⟨contMDiff_const, fun _ _ => by simp, fun _ _ h => absurd h h1, fun _ _ h => absurd h h1,
    fun _ _ _ h => absurd h h1, fun _ _ => h1⟩, fun a _ W hW ⟨x, hx⟩ _ => absurd (hW.1 hx).2 h1⟩

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {E ψ Φ Ψ : N → ℂ} {d : ℝ}

/-- The first factor of the new map is homotopic to `Φ`. -/
theorem exists_sheetTurn_eq (hh : Continuous h) (hE : Continuous E) (hΦ : Continuous Φ)
    (hΦ1 : ∀ x, ‖Φ x‖ = 1) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ α : N → ℝ, Continuous α ∧ ∀ x, sheetTurn h E Φ d m δ x = Φ x * exp (α x * I) := by
  have hpos := fun x => sheetTurn_pos (d := d) hm hδ (h x)
  refine ⟨fun x => 2 * arg (cutRoot (Real.smoothTransition (4 * h x / d + 2) * (m * -(E x).im))
    (1 - Real.smoothTransition (4 * h x / d + 2) * (1 - m / 2 * raise δ (h x))) (Φ x) *
      conj (Φ x)), ?_, fun x => cutMap_eq_mul_exp (hpos x) (hΦ1 x)⟩
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
    (g := arg) (continuousAt_arg (cutRoot_mul_conj_mem_slitPlane (hpos x) (hΦ1 x))) ?_)
  have h1 : Continuous fun x => Real.smoothTransition (4 * h x / d + 2) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h2 : Continuous fun x => raise δ (h x) := contDiff_raise.continuous.comp hh
  have h3 : Continuous fun x => (E x).im := continuous_im.comp hE
  exact (Continuous.mul (contDiff_cutRoot.continuous.comp ((h1.mul (continuous_const.mul
    h3.neg)).prodMk ((continuous_const.sub (h1.mul (continuous_const.sub
    (continuous_const.mul h2)))).prodMk hΦ))) (continuous_conj.comp hΦ)).continuousAt

/-- The second factor is homotopic to the power of any map that agrees with `E` where one of them
is `1`. -/
theorem exists_edgePower_eq {F : N → ℂ} (hd : 0 < d) (hh : Continuous h) (hE : Continuous E)
    (hF : Continuous F) (hE1 : ∀ x, ‖E x‖ = 1) (hF1 : ∀ x, ‖F x‖ = 1)
    (hre : ∀ x, -d ≤ h x → (E x).re < 0) (hEF : ∀ x, E x = 1 ∨ F x = 1 → E =ᶠ[𝓝 x] F) (k : ℕ) :
    ∃ v : N → ℝ, Continuous v ∧ ∀ x, edgePower h E d k x = (-F x) ^ k * exp (v x * I) := by
  refine ⟨fun x => k * (unwind d (h x) * arg (-E x) - arg (-F x)), ?_, fun x => ?_⟩
  · refine continuous_const.mul (continuous_iff_continuousAt.2 fun x => ?_)
    by_cases hx : E x = 1 ∨ F x = 1
    · have h1 : h x < -d := not_le.1 fun h2 => by
        have h3 : E x = 1 := hx.elim id fun h4 => (hEF x hx).self_of_nhds.trans h4
        have := hre x h2
        rw [h3] at this
        norm_num at this
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hEF x hx, hh.continuousAt.eventually_lt_const h1] with y hy h2
      rw [hy, unwind_of_le hd (by linarith), one_mul, sub_self]
    · rw [not_or] at hx
      exact ((contDiff_unwind.continuous.comp hh).continuousAt.mul (ContinuousAt.comp (g := arg)
        (continuousAt_arg (neg_mem_slitPlane (hE1 x) hx.1)) hE.neg.continuousAt)).sub
        (ContinuousAt.comp (g := arg) (continuousAt_arg (neg_mem_slitPlane (hF1 x) hx.2))
          hF.neg.continuousAt)
  · rw [edgePower_eq hd (hE1 x)]
    nth_rw 1 [neg_eq_exp_arg (hF1 x)]
    rw [← exp_nat_mul, ← exp_add]
    push_cast
    ring_nf

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Only the sign of `Im E` on the edge counts. -/
theorem HasSheetCopies.congr {A : Set (Σ P : PlacedPiece, P.space → ℂ)}
    (hc : HasSheetCopies A h E ψ) {E' : N → ℂ} (hE : ∀ x, ∃ r > 0, (E' x).im = r * (E x).im) :
    HasSheetCopies A h E' ψ := by
  intro y hy
  obtain ⟨p, hp, W, j, a, hj, hyj⟩ := hc y hy
  refine ⟨p, hp, W, j, a, ⟨⟨hj.side_subset, hj.isLocalDiffeomorph, hj.injective, hj.sq_eq_one,
    hj.nonneg_iff, fun x hx => ?_⟩, hj.re_eq, hj.im_eq⟩, hyj⟩
  obtain ⟨r, hr, h1⟩ := hE (j x)
  obtain ⟨h2, h3⟩ := hj.sign_iff x hx
  rw [h1, h2, h3, mul_left_comm, mul_eq_zero, or_iff_right hr.ne']
  exact ⟨(smul_neg_iff_of_pos_left hr).symm, Iff.rfl⟩

variable [IsManifold (𝓡 3) ∞ N] {X Z : N → EuclideanSpace ℝ (Fin 3)}

/-- In a ready side the map turns outside. -/
theorem IsReady.turnsOutside (R : IsReady h E ψ X Z d) : TurnsOutside h E :=
  ⟨R.isCompactSide, R.contMDiff_map, R.norm_map, fun x hx => R.re_map x (by linarith [R.pos]),
    fun x hx => ⟨X x, R.turn_along x (hx.trans R.pos.le), fun h0 => R.height_along x (by
      rw [h0, abs_zero]
      exact R.pos.le)⟩⟩

/-- Only the sheet next to the side counts. -/
theorem IsReady.congr (R : IsReady h E ψ X Z d) {d₁ d' : ℝ} (hd' : 0 < d') (h' : d' < d₁)
    (hd : d₁ ≤ d) (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ) (hΦψ : ∀ x, -d₁ < h x → Φ x = ψ x) :
    IsReady h E Φ X Z d' := by
  have h1 : ∀ x, -d' ≤ h x → Φ =ᶠ[𝓝 x] ψ := fun x hx => by
    filter_upwards [R.isCompactSide.contMDiff.continuous.continuousAt.eventually_const_lt
      (show -d₁ < h x by linarith)] with y hy using hΦψ y hy
  have h2 : ∀ x, |h x| ≤ d' → |h x| ≤ d := fun x hx => by linarith
  have h3 : ∀ x, |h x| ≤ d' → -d' ≤ h x := fun x hx => (abs_le.1 hx).1
  refine ⟨R.isCompactSide, R.contMDiff_map, R.norm_map, fun x hx => R.re_map x (by linarith), hΦ,
    fun x hx => ?_, R.contMDiff_along, R.contMDiff_across, hd',
    fun x hx => R.turn_along x (by linarith), fun x hx => R.height_along x (h2 x hx),
    fun x hx => ?_, fun x hx h4 => ?_, fun x hx h4 => ?_⟩
  · rw [(h1 x hx).self_of_nhds, R.norm_sheet x (by linarith)]
  · rw [turnRate_congr (h1 x (h3 x hx)), R.sheet_along x (h2 x hx)]
  · rw [turnRate_congr (h1 x hx)]
    exact R.sheet_across x (by linarith) (by rwa [← (h1 x hx).self_of_nhds])
  · exact R.edge_across x (h2 x hx) (by rwa [← (h1 x (h3 x hx)).self_of_nhds])

variable [T2Space N] [CompactSpace N]

/-- **A sheet becomes ready to cut** in a neighbourhood of the side. -/
theorem IsSideSheet.exists_isReady_mul {Ψ : N → ℂ} (Hφ : IsSideSheet h E Ψ) (T : TurnsOutside h E)
    {O : Set N} (hO : IsOpen O) (hhO : {x | 0 ≤ h x} ⊆ O) :
    ∃ (E₁ : N → ℂ) (X Z : N → EuclideanSpace ℝ (Fin 3)) (c d : ℝ) (β : N → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β ∧ (∀ x, x ∉ O → β x = 0) ∧
      IsReady h E₁ (fun x => Ψ x * exp (β x * I)) X Z d ∧ (∀ x, -d ≤ h x → x ∈ O) ∧
      (∀ x, 0 ≤ h x → Ψ x * exp (β x * I) = narrow c (Ψ x)) ∧
      (∀ x, x ∉ O ∨ 0 ≤ (E₁ x).re → E₁ =ᶠ[𝓝 x] E) ∧ (∀ x, E₁ x = -1 ↔ E x = -1) ∧
      ∀ x, ∃ r > 0, (E₁ x).im = r * (E x).im := by
  have hh := T.isCompactSide.contMDiff
  obtain ⟨E₁, X, Z, c, d, -, -, R, h1, h2, h3⟩ := Hφ.exists_isReady T (hO.mem_nhdsSet.2 hhO) 1
  -- the angle is cut off
  obtain ⟨κ, hκ0, hκ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl (isClosed_le continuous_const hh.continuous : IsClosed {x | 0 ≤ h x})
    (disjoint_left.2 fun x hx hx0 => hx (hhO hx0))
  obtain ⟨d₁, hd₁, hd₁O⟩ := exists_subset_of_le (f := fun x => -h x) hh.continuous.neg
    (R := O ∩ interior {x | κ x = 1}) (hO.inter isOpen_interior) fun x hx => by
      have hx' : 0 ≤ h x := neg_nonpos.1 hx
      exact ⟨hhO hx', mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hκ1 x hx')⟩
  set β : N → ℝ := fun x => κ x * narrowAngle c (Ψ x)
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β :=
    κ.contMDiff.mul (contDiff_narrowAngle.contMDiff.comp Hφ.contMDiff)
  have hexp : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => Ψ x * exp (β x * I) := by
    have h4 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * exp (q.2 * I) :=
      contDiff_fst.mul ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    exact h4.contMDiff.comp (Hφ.contMDiff.prodMk_space hβ)
  have hone : ∀ x, -d₁ ≤ h x → Ψ x * exp (β x * I) = narrow c (Ψ x) := fun x hx => by
    have h4 : x ∈ {x | κ x = 1} := interior_subset (hd₁O x (by linarith)).2
    simp only [β, show κ x = 1 from h4, one_mul, narrow]
    rw [mul_comm]
  have hm : 0 < min d d₁ := lt_min R.pos hd₁
  refine ⟨E₁, X, Z, c, min d d₁ / 2, β, hβ, fun x hx => ?_, R.congr (half_pos hm) (half_lt_self hm)
    (min_le_left _ _) hexp fun x hx => hone x ?_, fun x hx => (hd₁O x ?_).1,
    fun x hx => hone x (by linarith), h1, h2, h3⟩
  · simp [β, (eventually_nhdsSet_iff_forall.1 hκ0 x hx).self_of_nhds]
  · linarith [min_le_right d d₁]
  · linarith [min_le_right d d₁]

end FurtherProofs.PropertyP

end
