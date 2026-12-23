import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.FrameLimit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology

/-!
# Limits of the coordinates along an arc

Along an arc the coordinates of a positive map increase, so below a point whose coordinates
converge they converge, and above a point whose limit has non-zero corner minors so has the limit.
Translation by an element that fixes the two ends is conjugation by a diagonal element, which
keeps both properties.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_tendsto_coordinate`
* `GarsideBaxter.HigherTeichmuller.cornerMinor_ne_zero_of_le`
* `GarsideBaxter.HigherTeichmuller.cornerMinor_conj_ne_zero`
* `GarsideBaxter.HigherTeichmuller.isTransverse_plusFlag_smul_minusFlag`
-/

open Matrix FockGoncharov Filter Topology GarsideBaxter.Anosov
open scoped MatrixGroups
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg)

namespace GarsideBaxter.HigherTeichmuller

variable {ι : Type*} {m : ℕ}

/-- A limit of totally positive unitriangular matrices is unitriangular. -/
theorem isUpperTriangular_of_tendsto (U : Ultrafilter ι) {u : ι → GL (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ}
    (hu : ∀ᶠ i in (U : Filter ι), IsTotallyPositiveUnipotent (u i))
    (h : Tendsto (fun i => (u i : Matrix (Fin m) (Fin m) ℝ)) U (𝓝 V)) :
    V.BlockTriangular id ∧ ∀ a, V a a = 1 := by
  have he : ∀ a b, Tendsto (fun i => u i a b) U (𝓝 (V a b)) := fun a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) b
  exact ⟨fun a b hab => tendsto_nhds_unique (he a b)
      (tendsto_const_nhds.congr' (hu.mono fun i hi => (hi.2.1 hab).symm)),
    fun a => tendsto_nhds_unique (he a a)
      (tendsto_const_nhds.congr' (hu.mono fun i hi => (hi.1 a).symm))⟩

/-- **Below a converging coordinate.**  If `u i w i`, all totally positive, has a limit, so has
`u i`, in `GL_m(ℝ)`. -/
theorem exists_tendsto_coordinate (U : Ultrafilter ι) {u w : ι → GL (Fin m) ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    (hu : ∀ᶠ i in (U : Filter ι), IsTotallyPositiveUnipotent (u i))
    (hw : ∀ᶠ i in (U : Filter ι), IsTotallyPositiveUnipotent (w i))
    (h : Tendsto (fun i => ((u i * w i : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)) U (𝓝 W)) :
    ∃ V : GL (Fin m) ℝ, Tendsto u U (𝓝 V) ∧ (V : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id ∧
      ∀ a, V a a = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hu.exists
  -- a family with bounded entries that agrees with `u` along the ultrafilter
  have hub : ∀ᶠ i in (U : Filter ι), ∀ a b, |u i a b| ≤ |W a b| + 1 := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have hlt := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) b).abs.eventually_le_const
      (lt_add_one |W a b|)
    filter_upwards [hu, hw, hlt] with i hi hi' hle
    have h0 : 0 ≤ u i a b := by
      rcases le_or_gt a b with hab | hab
      · exact (IsTotallyPositiveUnipotent.apply_pos hi hab).le
      · exact (hi.2.1 hab).ge
    rw [abs_of_nonneg h0]
    refine (le_trans ?_ ((le_abs_self _).trans hle))
    simpa using (entry_le_mul hi.2 hi.1 hi'.2 hi'.1 a b).1
  obtain ⟨V, -, hV⟩ := exists_tendsto_of_forall_abs_le U
    (u := fun i => if ∀ a b, |u i a b| ≤ |W a b| + 1 then (u i : Matrix (Fin m) (Fin m) ℝ) else 0)
    (C := Matrix.of fun a b => |W a b| + 1) fun i a b => by
      split_ifs with hi
      · exact hi a b
      · simp only [Matrix.zero_apply, abs_zero, Matrix.of_apply]
        positivity
  have hV' := hV.congr' (hub.mono fun i hi => if_pos hi)
  obtain ⟨htri, hdiag⟩ := isUpperTriangular_of_tendsto U hu hV'
  have hdet : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular htri,
      Finset.prod_eq_one fun a _ => hdiag a]
    exact isUnit_one
  exact ⟨hdet.unit, isInducing_coe.tendsto_nhds_iff.2 hV', htri, hdiag⟩

/-- **The flag of a limit coordinate.** -/
theorem smul_eq_of_tendsto (U : Ultrafilter ι) {g u : ι → GL (Fin m) ℝ}
    {F : ι → RealFlag m} {g₀ V : GL (Fin m) ℝ} {F₀ : RealFlag m} (hg : Tendsto g U (𝓝 g₀))
    (hF : Tendsto F U (𝓝 F₀)) (hu : Tendsto u U (𝓝 V))
    (h : ∀ᶠ i in (U : Filter ι), g i • F i = u i • minusFlag m) :
    g₀ • F₀ = V • minusFlag m :=
  tendsto_nhds_unique ((hg.smul hF).congr' h) (hu.smul tendsto_const_nhds)

/-- **Above a limit with non-zero corner minors.**  If `u i` and `u i w i`, all totally positive,
tend to `V` and `V'` and a corner minor of `V` is not zero, that of `V'` is not zero. -/
theorem cornerMinor_ne_zero_of_le (U : Ultrafilter ι) {u w : ι → GL (Fin m) ℝ}
    {V V' : GL (Fin m) ℝ}
    (hu : ∀ᶠ i in (U : Filter ι), IsTotallyPositiveUnipotent (u i))
    (hw : ∀ᶠ i in (U : Filter ι), IsTotallyPositiveUnipotent (w i))
    (hV : Tendsto u U (𝓝 V)) (hV' : Tendsto (fun i => u i * w i) U (𝓝 V'))
    {k : ℕ} (hk : k ≤ m)
    (hne : ((V : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det ≠ 0) :
    ((V' : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det ≠ 0 := by
  have hc : Continuous fun A : GL (Fin m) ℝ =>
      ((A : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det :=
    (Units.continuous_val.matrix_submatrix _ _).matrix_det
  have hr := Fin.strictMono_castLE hk
  have hs := strictMono_trailing hk
  refine (lt_of_lt_of_le ((Ne.symm hne).lt_of_le ?_)
    (le_of_tendsto_of_tendsto ((hc.tendsto V).comp hV) ((hc.tendsto V').comp hV') ?_)).ne'
  · exact ge_of_tendsto ((hc.tendsto V).comp hV) (hu.mono fun i hi => minor_nonneg hi.2 hr hs)
  · filter_upwards [hu, hw] with i hi hi'
    simpa using minor_le_minor_mul_left hi.2 hi'.2 hi'.1 hr hs

/-- Conjugation by a diagonal element keeps the corner minors non-zero. -/
theorem cornerMinor_conj_ne_zero {t V : GL (Fin m) ℝ}
    (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag) {k : ℕ} (hk : k ≤ m)
    (hne : ((V : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det ≠ 0) :
    (((t * V * t⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
      (Fin.castLE hk) (trailing hk)).det ≠ 0 := by
  rw [show ((t * V * t⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
      (Fin.castLE hk) (trailing hk) =
      diagonal (fun a => t (Fin.castLE hk a) (Fin.castLE hk a)) *
        (V : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk) *
        diagonal (fun b => (t (trailing hk b) (trailing hk b))⁻¹) by
    ext a b
    rw [mul_diagonal, diagonal_mul, submatrix_apply, submatrix_apply, conj_apply_of_isDiag ht,
      div_eq_mul_inv], det_mul, det_mul, det_diagonal, det_diagonal]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => ?_) hne)
    (Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero ?_) <;>
    exact apply_self_ne_zero_of_isDiag ht _

/-- A frame whose trailing minors are not zero carries `E⁻` to a flag transverse to `E⁺`. -/
theorem isTransverse_plusFlag_smul_minusFlag {G : GL (Fin m) ℝ}
    (h : ∀ (k : ℕ) (hk : k ≤ m),
      ((G : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing hk) (trailing hk)).det ≠ 0) :
    IsTransverse (plusFlag m) (G • minusFlag m) := by
  rw [minusFlag_eq, smul_mk]
  refine isTransverse_plusFlag_iff.2 (exists_eq_smul_minusFlag fun k hk => ?_)
  rw [leadingMinor, Units.val_mul, mul_coe_revFrame, submatrix_submatrix, submatrix_submatrix,
    ← det_submatrix_equiv_self Fin.revPerm]
  exact h k hk

end GarsideBaxter.HigherTeichmuller
