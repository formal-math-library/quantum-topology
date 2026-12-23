import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.FrameLimit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard

/-!
# Gaps of the eigenvalues from one translate

If a power of a diagonal element carries the coordinate `u` of a point of an arc beyond that,
`u w`, of a second one, the ratios of neighbouring eigenvalues have their power at least
`1 + s(w) / s(u)`, with `s` the entries next to the diagonal.  When these gaps stay above one along
an ultrafilter the frames, rescaled by positive diagonal elements, converge.

## Main statements

* `GarsideBaxter.HigherTeichmuller.gap_of_translate`
* `GarsideBaxter.HigherTeichmuller.exists_tendsto_positive_frame`
-/

open Matrix FockGoncharov Filter Topology
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The powers of an element that is a diagonal matrix. -/
theorem coe_pow_of_diagonal {D : GL (Fin m) ℝ} {d : Fin m → ℝ}
    (hD : (D : Matrix (Fin m) (Fin m) ℝ) = diagonal d) (K : ℕ) :
    ((D ^ K : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal (d ^ K) := by
  rw [Units.val_pow_eq_pow_val, hD, diagonal_pow]

/-- **One translate bounds a gap.**  If `D ^ K` carries `u E⁻` to `u w v E⁻`, with `u`, `w`, `v`
totally positive, then `(1 + s(w) / s(u))` is at most the `K`-th power of the ratio of the
neighbouring entries of `D`. -/
theorem gap_of_translate {D u w v : GL (Fin m) ℝ} {d : Fin m → ℝ}
    (hD : (D : Matrix (Fin m) (Fin m) ℝ) = diagonal d)
    (hu : IsTotallyPositiveUnipotent u) (hw : IsTotallyPositiveUnipotent w)
    (hv : IsTotallyPositiveUnipotent v) {K : ℕ}
    (h : D ^ K • u • minusFlag m = (u * w * v) • minusFlag m) {k l : Fin m}
    (hkl : (k : ℕ) + 1 = l) : 1 + w k l / u k l ≤ |d k / d l| ^ K := by
  have hp := coe_pow_of_diagonal hD K
  have ht : ((D ^ K : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
    rw [hp]
    exact isDiag_diagonal _
  have huwv := IsTotallyPositiveUnipotent.mul (IsTotallyPositiveUnipotent.mul hu hw) hv
  have key := congrArg (fun x : GL (Fin m) ℝ => x k l)
    (conj_eq_of_smul_eq ht hu.2.1 hu.1 huwv.2.1 huwv.1 h)
  simp only [conj_apply_of_isDiag ht, mul_apply_succ (IsTotallyPositiveUnipotent.mul hu hw) hv hkl,
    mul_apply_succ hu hw hkl, hp, diagonal_apply_eq, Pi.pow_apply] at key
  have hle : k ≤ l := Fin.le_def.2 (Nat.le_of_succ_le hkl.le)
  have hupos := IsTotallyPositiveUnipotent.apply_pos hu hle
  have h1 : u k l + w k l ≤ (d k / d l) ^ K * u k l := by
    rw [mul_div_right_comm, ← div_pow] at key
    linarith [key, (IsTotallyPositiveUnipotent.apply_pos hv hle)]
  rw [← abs_pow, one_add_div hupos.ne', div_le_iff₀ hupos]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hupos.le)

/-- A number above one is above a power of another one above one. -/
theorem exists_one_lt_forall_le {a : ℝ} (ha : 1 < a) (K : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ x : ℝ, 0 ≤ x → a ≤ x ^ K → c ≤ x := by
  have h : ∀ᶠ c in 𝓝 (1 : ℝ), c ^ K < a :=
    (continuous_pow K).continuousAt.eventually_lt_const (by simpa using ha)
  obtain ⟨c, hc, hc1⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 1))).exists
  exact ⟨c, hc1, fun x hx hax => le_of_not_gt fun hxc =>
    (pow_le_pow_left₀ hx hxc.le K).trans_lt hc |>.not_ge hax⟩

/-- **Converging frames.**  Lifts `A i → A₀` diagonalised by frames `g i`, with gaps above some
`c > 1` along the ultrafilter: positive diagonal elements rescale the frames to converging ones,
which still diagonalise. -/
theorem exists_tendsto_positive_frame {ι : Type*} (U : Ultrafilter ι) {A g : ι → GL (Fin m) ℝ}
    {A₀ : GL (Fin m) ℝ} (hA : Tendsto A U (𝓝 A₀)) {d : ι → Fin m → ℝ}
    (hdiag : ∀ i, ((g i * A i * (g i)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
      diagonal (d i))
    {c : ℝ} (hc : 1 < c)
    (hgap : ∀ᶠ i in (U : Filter ι), ∀ k l : Fin m, (k : ℕ) + 1 = l → c * |d i l| ≤ |d i k|) :
    ∃ (t : ι → GL (Fin m) ℝ) (h : GL (Fin m) ℝ) (e : Fin m → ℝ),
      (∀ i, (t i : Matrix (Fin m) (Fin m) ℝ).IsDiag ∧ ∀ k, 0 < t i k k) ∧
      Tendsto (fun i => t i * g i) U (𝓝 h) ∧ Tendsto d U (𝓝 e) ∧ (∀ k, e k ≠ 0) ∧
      StrictAnti (fun k => |e k|) ∧
      (∀ i, ((t i * g i * A i * (t i * g i)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        diagonal (d i)) ∧
      ((h * A₀ * h⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal e := by
  classical
  set P : ι → Prop := fun i => ∀ k l : Fin m, (k : ℕ) + 1 = l → c * |d i l| ≤ |d i k|
  obtain ⟨i₀, hi₀⟩ := hgap.exists
  set j : ι → ι := fun i => if P i then i else i₀
  have hj : ∀ i, P (j i) := fun i => by
    simp only [j]
    split_ifs with h
    exacts [h, hi₀]
  have hje : ∀ᶠ i in (U : Filter ι), j i = i := hgap.mono fun i hi => if_pos hi
  obtain ⟨t, h, e, ht, hlim, hd, he, -, hanti, hh⟩ := exists_tendsto_frame_of_gap U
    (A := A ∘ j) (h := fun i => (g (j i))⁻¹) (d := d ∘ j)
    (hA.congr' (hje.mono fun i hi => by simp [hi])) (fun i => by simpa using hdiag (j i)) hc hj
  simp only [inv_inv] at hlim
  have ht' : ∀ i, (t i : Matrix (Fin m) (Fin m) ℝ).IsDiag ∧ ∀ k, 0 < t i k k := fun i => by
    obtain ⟨s, hs, hts⟩ := ht i
    exact ⟨hts ▸ isDiag_diagonal s, fun k => by simpa [hts] using hs k⟩
  refine ⟨t, h, e, ht', hlim.congr' (hje.mono fun i hi => by simp [hi]),
    hd.congr' (hje.mono fun i hi => by simp [hi]), he, hanti, fun i => ?_, hh⟩
  ext a b
  rw [show t i * g i * A i * (t i * g i)⁻¹ = t i * (g i * A i * (g i)⁻¹) * (t i)⁻¹ by group,
    conj_apply_of_isDiag (ht' i).1, hdiag]
  rcases eq_or_ne a b with rfl | hab
  · field_simp [((ht' i).2 a).ne']
  · simp [diagonal_apply_ne _ hab]

end GarsideBaxter.HigherTeichmuller
