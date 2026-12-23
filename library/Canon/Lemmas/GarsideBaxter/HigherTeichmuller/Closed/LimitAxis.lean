import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.GapBound
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.GapInequality
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.StepMinors
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame

/-!
# The frame of an axis in the limit

Positive representations tend, along an ultrafilter, to a representation.  An element of the axis
moves the points of an arc, and a second element carries the axis to one linked with it.  The
linked element bounds the gaps of the eigenvalues from below, uniformly along the ultrafilter, so
the frames of the axis, suitably rescaled, converge.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_limit_axis`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-- A frame carries the flag of a translate to the translate of the flag in the frame. -/
theorem smul_translate {m : ℕ} {g A : GL (Fin m) ℝ} {F F' G : RealFlag m} (hF : g • F = G)
    (hA : F' = A • F) : g • F' = (g * A * g⁻¹) • G := by
  rw [hA, ← hF, smul_smul, smul_smul, inv_mul_cancel_right]

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {a b : ℙ ℝ (Fin 2 → ℝ)}

/-- A positive diagonal element keeps the coordinates totally positive. -/
theorem IsArcCoordinates.diag_mul {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} {g t : GL (Fin m) ℝ}
    (h : IsArcCoordinates ρ₀ Ψ g a b) (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    (hpos : ∀ k, 0 < t k k) : IsArcCoordinates ρ₀ Ψ (t * g) a b := by
  intro x hx hxa
  obtain ⟨u, hu, hgu, hy⟩ := h x hx hxa
  have hs : ∀ i j, 0 < t i i * t j j := fun i j => mul_pos (hpos i) (hpos j)
  refine ⟨t * u * t⁻¹, isTotallyPositiveUnipotent_conj ht hs hu,
    by rw [mul_smul, hgu, smul_smul_minusFlag_of_isDiag ht], fun y hy' hxy => ?_⟩
  obtain ⟨v, hv, hgv⟩ := hy y hy' hxy
  refine ⟨t * v * t⁻¹, isTotallyPositiveUnipotent_conj ht hs hv, ?_⟩
  rw [mul_smul, hgv, smul_smul_minusFlag_of_isDiag ht]
  group

variable {ι : Type*} {U : Ultrafilter ι} {ρs : ι → Γ →* RealPGL m}
  {Ψ : ι → ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- The product of the traces of two complementary compounds over the determinant. -/
noncomputable def collarBound (B : GL (Fin m) ℝ) (n : ℕ) : ℝ :=
  |(SUnitEquation.compound (n + 1) (B : Matrix (Fin m) (Fin m) ℝ)).trace *
      (SUnitEquation.compound (m - (n + 1)) (B : Matrix (Fin m) (Fin m) ℝ)).trace| /
    |(B : Matrix (Fin m) (Fin m) ℝ).det|

/-- The bound is continuous in the matrix. -/
theorem continuous_collarBound (n : ℕ) : Continuous fun B : GL (Fin m) ℝ => collarBound B n := by
  have hc : ∀ k, Continuous fun B : GL (Fin m) ℝ =>
      SUnitEquation.compound k (B : Matrix (Fin m) (Fin m) ℝ) := fun k =>
    continuous_matrix fun I J => (Units.continuous_val.matrix_submatrix _ _).matrix_det
  exact ((hc (n + 1)).matrix_trace.mul (hc (m - (n + 1))).matrix_trace).abs.div
    Units.continuous_val.matrix_det.abs
    fun B => abs_ne_zero.2 ((isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero

/-- **The collar bound.**  The ratio `s(w) / s(u)` of a linked translate is above the inverse of
the bound of the translating element. -/
theorem one_lt_mul_collarBound {g B u w : GL (Fin m) ℝ} (hu : IsTotallyPositiveUnipotent u)
    (hw : IsTotallyPositiveUnipotent w) (hminus : (g * B * g⁻¹) • minusFlag m = u • minusFlag m)
    (hplus : (g * B * g⁻¹) • plusFlag m = (u * w) • minusFlag m) {s : ℝ}
    (hs : (s • ((g * B * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive)
    {k l : Fin m} (hkl : (k : ℕ) + 1 = l) :
    0 < collarBound B k ∧ 1 < (w k l / u k l) * collarBound B k := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨l, hl⟩ := l
  obtain rfl : l = k + 1 := hkl.symm
  have hn : k + 2 ≤ m := hl
  have h := abs_det_mul_le_abs_trace_compound hu hw hminus hplus hs hn
  rw [trace_compound_conj, trace_compound_conj,
    show ((g * B * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det =
      (B : Matrix (Fin m) (Fin m) ℝ).det from
      det_units_conj g (B : Matrix (Fin m) (Fin m) ℝ)] at h
  have hle : (⟨k, hk⟩ : Fin m) ≤ ⟨k + 1, hn⟩ := Fin.le_def.2 (by simp)
  have hu' := IsTotallyPositiveUnipotent.apply_pos hu hle
  have hw' := IsTotallyPositiveUnipotent.apply_pos hw hle
  have hd : 0 < |(B : Matrix (Fin m) (Fin m) ℝ).det| :=
    abs_pos.2 ((isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  have h' : w ⟨k, hk⟩ ⟨k + 1, hn⟩ + u ⟨k, hk⟩ ⟨k + 1, hn⟩ ≤
      collarBound B k * w ⟨k, hk⟩ ⟨k + 1, hn⟩ := by
    rw [collarBound, div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ (|_|)]
    exact h
  refine ⟨pos_of_mul_pos_left ((add_pos hw' hu').trans_le h') hw'.le, ?_⟩
  rw [div_mul_eq_mul_div, one_lt_div hu', mul_comm]
  linarith

/-- **The frames of an axis converge.**  Along the ultrafilter the lifts of the axis element and
of a linked element converge; then there are converging frames of the two ends in which the
coordinates are totally positive on the arc. -/
theorem exists_limit_axis
    (hequiv : ∀ i (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρs i γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ i (M • x) = A • Ψ i x)
    (hpos : ∀ i (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ j, x j ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ i ∘ x))
    {η γ : Γ} {M N : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ η) (hN : (N : PSL(2, ℝ)) = ρ₀ γ)
    {A B : ι → GL (Fin m) ℝ} {A₀ B₀ : GL (Fin m) ℝ} (hA : ∀ i, (A i : RealPGL m) = ρs i η)
    (hB : ∀ i, (B i : RealPGL m) = ρs i γ) (hA₀ : Tendsto A U (𝓝 A₀))
    (hB₀ : Tendsto B U (𝓝 B₀))
    (ha : a ∈ geodesicEndpoints ρ₀) (hb : b ∈ geodesicEndpoints ρ₀) (hMa : M • a = a)
    (hMb : M • b = b) {z : ℙ ℝ (Fin 2 → ℝ)} (hz : z ∈ geodesicEndpoints ρ₀) {K : ℕ}
    (hbz : IsInPositiveOrder ![b, z, a]) (hmove : IsInPositiveOrder ![b, N • b, M • N • b, a])
    (hlink : IsInPositiveOrder ![b, N • b, N • z, N • a, M ^ K • N • b, a]) :
    ∃ (g : ι → GL (Fin m) ℝ) (g₀ : GL (Fin m) ℝ), Tendsto g U (𝓝 g₀) ∧
      ∀ i, g i • Ψ i a = plusFlag m ∧ g i • Ψ i b = minusFlag m ∧
        IsArcCoordinates ρ₀ (Ψ i) (g i) a b := by
  have hNzz : IsInPositiveOrder ![b, N • b, N • z, N • a, a] := by
    convert isInPositiveOrder_comp hlink (f := ![0, 1, 2, 3, 5])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have hNab : IsInPositiveOrder ![b, N • b, N • a, a] := by
    convert isInPositiveOrder_comp hlink (f := ![0, 1, 3, 5])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have hNaK : IsInPositiveOrder ![b, N • a, M ^ K • N • b, a] := by
    convert isInPositiveOrder_comp hlink (f := ![0, 3, 4, 5])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have hbw : IsInPositiveOrder ![b, M⁻¹ • N • b, N • b, a] := by
    convert IsInPositiveOrder.smul hmove M⁻¹ using 1
    funext i
    fin_cases i <;> simp [inv_smul_eq_iff.2 hMa.symm, inv_smul_eq_iff.2 hMb.symm]
  have hw := smul_mem_endpoints (δ := η⁻¹) (N := M⁻¹) (by rw [map_inv, ← hM]; rfl)
    (smul_mem_endpoints hN hb)
  have hMK : ((M ^ K : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ (η ^ K) := by
    rw [map_pow, ← hM]
    rfl
  have hNb := smul_mem_endpoints hN hb
  have hNa := smul_mem_endpoints hN ha
  choose g d hga hgb hd hsign hanti harc using fun i =>
    exists_arcFrame (hequiv i) (hpos i) hM (hA i) ha hb hNb hMa hMb hmove
  have hgap : ∀ i (k l : Fin m), (k : ℕ) + 1 = l →
      0 < collarBound (B i) k ∧ 1 + (collarBound (B i) k)⁻¹ ≤ |d i k / d i l| ^ K := by
    intro i k l hkl
    obtain ⟨u, w, hu, hw, hgu, hgw, hminus, hplus, s, -, hs⟩ :=
      exists_smul_isTotallyPositive_arc (hequiv i) (hga i) (hgb i) (harc i) ha hb hz hw hN (hB i)
        hbz hNzz hbw
    obtain ⟨u', hu', hgu', hy⟩ := harc i _ hNa (isInPositiveOrder_right hNab)
    obtain ⟨v, hv, hgv⟩ := hy _ (smul_mem_endpoints hMK hNb) hNaK
    obtain ⟨hpos', hlt⟩ := one_lt_mul_collarBound hu hw hminus hplus hs hkl
    refine ⟨hpos', le_trans ?_ (gap_of_translate (D := g i * A i * (g i)⁻¹) (hd i) hu hw hv ?_ hkl)⟩
    · rw [add_le_add_iff_left, inv_le_iff_one_le_mul₀ hpos']
      exact hlt.le
    · rw [conj_pow, ← smul_translate hgu (hequiv i _ _ (A i ^ K) hMK
        (by rw [map_pow, ← hA i]; rfl) _ hNb), hgv,
        eq_of_smul_minusFlag_eq hu'.2.1 hu'.1 (IsTotallyPositiveUnipotent.mul hu hw).2.1
          (IsTotallyPositiveUnipotent.mul hu hw).1 (hgu'.symm.trans hgw)]
  -- one bound for the gaps along the ultrafilter
  set C := 1 + ∑ n : Fin m, |collarBound B₀ n| with hC
  have hC0 : 0 < C := by positivity
  have hbd : ∀ k : Fin m, ∀ᶠ i in (U : Filter ι), collarBound (B i) k ≤ C := fun k => by
    refine (((continuous_collarBound k).tendsto B₀).comp hB₀).eventually_le_const ?_
    have := Finset.single_le_sum (f := fun n : Fin m => |collarBound B₀ n|)
      (fun n _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self (collarBound B₀ k)]
  obtain ⟨c, hc, hcle⟩ := exists_one_lt_forall_le
    (show 1 < 1 + C⁻¹ by simpa using hC0) K
  have hev : ∀ᶠ i in (U : Filter ι), ∀ k l : Fin m, (k : ℕ) + 1 = l → c * |d i l| ≤ |d i k| := by
    filter_upwards [eventually_all.2 hbd] with i hi k l hkl
    obtain ⟨hp, hle⟩ := hgap i k l hkl
    have := hcle _ (abs_nonneg _) (le_trans (by gcongr; exact hi k) hle)
    rwa [abs_div, le_div_iff₀ (abs_pos.2 fun h => by simpa [h] using hsign i l l)] at this
  obtain ⟨t, g₀, -, ht, hlim, -⟩ := exists_tendsto_positive_frame U hA₀ hd hc hev
  refine ⟨fun i => t i * g i, g₀, hlim, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [mul_smul, hga, smul_plusFlag_of_isDiag (ht i).1]
  · rw [mul_smul, hgb, smul_minusFlag_of_isDiag (ht i).1]
  · exact IsArcCoordinates.diag_mul (harc i) (ht i).1 (ht i).2

end GarsideBaxter.HigherTeichmuller
