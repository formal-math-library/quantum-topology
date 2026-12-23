/-
The frame of a positive representation along the axis of a deck transformation.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Linking
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard

/-!
# The frame of an axis

Let `Ψ` be the positive equivariant map of a positive representation, and let a lift `M` of the
image of `η` move the points of the arc from `b` to `a` towards `a`.  In a frame in which the
flags of `a` and `b` are `E⁺` and `E⁻`, the flags of the arc have totally positive coordinates
that increase along it, and every lift of the image of `η` is diagonal, with entries of one sign
and decreasing absolute values.  Hence the flag of an attracting point is determined by the
representation.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsArcCoordinates`: totally positive increasing coordinates
* `GarsideBaxter.HigherTeichmuller.exists_arcFrame`
* `GarsideBaxter.HigherTeichmuller.exists_axis`
* `GarsideBaxter.HigherTeichmuller.eqOn_geodesicEndpoints`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-! ### The arc between two points -/

variable {a b x y : ℙ ℝ (Fin 2 → ℝ)}

/-- The first of two points of an arc lies on it. -/
theorem isInPositiveOrder_left (h : IsInPositiveOrder ![b, x, y, a]) :
    IsInPositiveOrder ![b, x, a] := by
  convert isInPositiveOrder_comp h (f := ![0, 1, 3]) (Fin.strictMono_iff_lt_succ.2 (by decide))
    using 1
  funext i
  fin_cases i <;> rfl

/-- The second of two points of an arc lies on it. -/
theorem isInPositiveOrder_right (h : IsInPositiveOrder ![b, x, y, a]) :
    IsInPositiveOrder ![b, y, a] := by
  convert isInPositiveOrder_comp h (f := ![0, 2, 3]) (Fin.strictMono_iff_lt_succ.2 (by decide))
    using 1
  funext i
  fin_cases i <;> rfl

/-- The points of the arc, in vectors: both areas against fixed representatives of its ends are
negative. -/
theorem exists_arc_rep {va vb : Fin 2 → ℝ} {hva : va ≠ 0} {hvb : vb ≠ 0}
    (hab : crossValue vb va < 0) (ha : a = mk ℝ va hva) (hb : b = mk ℝ vb hvb)
    (h : IsInPositiveOrder ![b, x, a]) :
    ∃ (w : Fin 2 → ℝ) (hw : w ≠ 0), x = mk ℝ w hw ∧ crossValue vb w < 0 ∧ crossValue w va < 0 := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff _).1 h
  obtain ⟨h0, e0⟩ := hw 0
  obtain ⟨h1, e1⟩ := hw 1
  obtain ⟨h2, e2⟩ := hw 2
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ vb (w 0) hvb h0).1 (hb.symm.trans e0)
  obtain ⟨e, he⟩ := (mk_eq_mk_iff' ℝ va (w 2) hva h2).1 (ha.symm.trans e2)
  have d01 := hdet 0 1 (by decide)
  have d12 := hdet 1 2 (by decide)
  have d02 := hdet 0 2 (by decide)
  simp only [crossValue] at *
  subst hc he
  simp only [Pi.smul_apply, smul_eq_mul] at hab
  have hce : 0 < c * e := by nlinarith
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have he : e < 0 := by nlinarith
    refine ⟨-w 1, neg_ne_zero.2 h1, e1.trans (mk_eq_of_eq_smul _ _ (-1) (by simp)), ?_, ?_⟩ <;>
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  · simp at hce
  · have he : 0 < e := by nlinarith
    refine ⟨w 1, h1, e1, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;> nlinarith

/-- Vectors of the arc with negative areas in pairs give the cyclic order of their lines. -/
theorem isInPositiveOrder_of_reps {va vb w w' : Fin 2 → ℝ} {hva : va ≠ 0} {hvb : vb ≠ 0}
    {hw : w ≠ 0} {hw' : w' ≠ 0} (hab : crossValue vb va < 0) (ha : a = mk ℝ va hva)
    (hb : b = mk ℝ vb hvb) (hx : x = mk ℝ w hw) (hy : y = mk ℝ w' hw')
    (h1 : crossValue vb w < 0) (h2 : crossValue w w' < 0) (h3 : crossValue w' va < 0)
    (h1' : crossValue vb w' < 0) (h2' : crossValue w va < 0) :
    IsInPositiveOrder ![b, x, y, a] := by
  refine (isInPositiveOrder_iff _).2 ⟨![vb, w, w', va], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> first | exact ⟨hvb, hb⟩ | exact ⟨hw, hx⟩ | exact ⟨hw', hy⟩ | exact ⟨hva, ha⟩
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Two points of an arc follow each other in one of the two orders. -/
theorem isInPositiveOrder_or (hx : IsInPositiveOrder ![b, x, a])
    (hy : IsInPositiveOrder ![b, y, a]) :
    x = y ∨ IsInPositiveOrder ![b, x, y, a] ∨ IsInPositiveOrder ![b, y, x, a] := by
  obtain ⟨v, hv, hdet⟩ := (isInPositiveOrder_iff _).1 hx
  obtain ⟨hvb, hb⟩ := hv 0
  obtain ⟨hva, ha⟩ := hv 2
  have hab := hdet 0 2 (by decide)
  obtain ⟨w, hw, ex, h1, h2⟩ := exists_arc_rep hab ha hb hx
  obtain ⟨w', hw', ey, h1', h2'⟩ := exists_arc_rep hab ha hb hy
  rcases lt_trichotomy (crossValue w w') 0 with h | h | h
  · exact .inr (.inl (isInPositiveOrder_of_reps hab ha hb ex ey h1 h h2' h1' h2))
  · refine .inl ?_
    have hc : crossValue w (v 2) ≠ 0 := h2.ne
    subst ex ey
    refine (mk_eq_of_eq_smul hw' hw (crossValue w' (v 2) / crossValue w (v 2)) ?_).symm
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc]
    simp only [crossValue] at h ⊢
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination (v 2 0) * h
    · simp only [Fin.mk_one]
      linear_combination (v 2 1) * h
  · refine .inr (.inr (isInPositiveOrder_of_reps hab ha hb ey ex h1' ?_ h2 h1 h2'))
    simp only [crossValue] at h ⊢
    linarith

/-! ### The frame -/

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- The coordinates of a positive map in a frame of `a` and `b`: totally positive on the arc from
`b` to `a`, increasing along it. -/
def IsArcCoordinates (ρ₀ : Γ →* PSL(2, ℝ)) (Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m)
    (g : GL (Fin m) ℝ) (a b : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ geodesicEndpoints ρ₀, IsInPositiveOrder ![b, x, a] →
    ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ g • Ψ x = u • minusFlag m ∧
      ∀ y ∈ geodesicEndpoints ρ₀, IsInPositiveOrder ![b, x, y, a] →
        ∃ v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent v ∧ g • Ψ y = (u * v) • minusFlag m

/-- A positive map gives four flags of the form `E⁺, E⁻, v E⁻, v v' E⁻`. -/
theorem exists_frame_four
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x))
    (ha : a ∈ geodesicEndpoints ρ₀) (hb : b ∈ geodesicEndpoints ρ₀)
    (hx : x ∈ geodesicEndpoints ρ₀) (hy : y ∈ geodesicEndpoints ρ₀)
    (h : IsInPositiveOrder ![b, x, y, a]) :
    ∃ (g : GL (Fin m) ℝ) (v v' : GL (Fin m) ℝ), IsTotallyPositiveUnipotent v ∧
      IsTotallyPositiveUnipotent v' ∧ g • Ψ a = plusFlag m ∧ g • Ψ b = minusFlag m ∧
      g • Ψ x = v • minusFlag m ∧ g • Ψ y = (v * v') • minusFlag m := by
  obtain ⟨g, u, hu, hgu⟩ := hpos 4 ![a, b, x, y] (by norm_num)
    (fun i => by fin_cases i <;> simpa) (by
      convert isInPositiveOrder_cons_last h using 1
      funext i
      fin_cases i <;> rfl)
  refine ⟨g, u 0, u 1, hu 0, hu 1, ?_, ?_, ?_, ?_⟩
  · simpa using hgu 0
  · simpa using hgu 1
  · simpa [List.range_succ] using hgu 2
  · simpa [List.range_succ] using hgu 3

/-- Frames of one pair differ by a torus element; if some point has totally positive coordinates
in both, so has every point that has them in one. -/
theorem exists_change_frame {g g' : GL (Fin m) ℝ} {F₁ F₂ F : RealFlag m}
    (h1 : g • F₁ = plusFlag m) (h2 : g • F₂ = minusFlag m) (h1' : g' • F₁ = plusFlag m)
    (h2' : g' • F₂ = minusFlag m) {u u' : GL (Fin m) ℝ} (hu : IsTotallyPositiveUnipotent u)
    (hu' : IsTotallyPositiveUnipotent u') (hF : g • F = u • minusFlag m)
    (hF' : g' • F = u' • minusFlag m) :
    ∃ s : GL (Fin m) ℝ, s * g' = g ∧ s * u' * s⁻¹ = u ∧
      (∀ v, IsTotallyPositiveUnipotent v → IsTotallyPositiveUnipotent (s * v * s⁻¹)) ∧
      ∀ v, s • v • minusFlag m = (s * v * s⁻¹) • minusFlag m := by
  have hs : ((g * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
    apply isDiag_of_smul_eq_self
    · rw [mul_smul, show g'⁻¹ • plusFlag m = F₁ by rw [← h1', inv_smul_smul], h1]
    · rw [mul_smul, show g'⁻¹ • minusFlag m = F₂ by rw [← h2', inv_smul_smul], h2]
  have hsu : (g * g'⁻¹) • u' • minusFlag m = u • minusFlag m := by
    rw [← hF', smul_smul, inv_mul_cancel_right, hF]
  exact ⟨g * g'⁻¹, inv_mul_cancel_right g g', conj_eq_of_smul_eq hs hu'.2.1 hu'.1 hu.2.1 hu.1 hsu,
    fun v => isTotallyPositiveUnipotent_conj hs (mul_pos_of_smul_eq hs hu' hu hsu),
    smul_smul_minusFlag_of_isDiag hs⟩

/-- **The frame of an axis.** -/
theorem exists_arcFrame
    (hequiv : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x))
    {η : Γ} {M : SL(2, ℝ)} {A : GL (Fin m) ℝ} (hM : (M : PSL(2, ℝ)) = ρ₀ η)
    (hA : (A : RealPGL m) = ρ η) {x₀ : ℙ ℝ (Fin 2 → ℝ)} (ha : a ∈ geodesicEndpoints ρ₀)
    (hb : b ∈ geodesicEndpoints ρ₀) (hx₀ : x₀ ∈ geodesicEndpoints ρ₀) (hMa : M • a = a)
    (hMb : M • b = b) (hord : IsInPositiveOrder ![b, x₀, M • x₀, a]) :
    ∃ (g : GL (Fin m) ℝ) (d : Fin m → ℝ), g • Ψ a = plusFlag m ∧ g • Ψ b = minusFlag m ∧
      ((g * A * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal d ∧
      (∀ i j, 0 < d i * d j) ∧ StrictAnti (fun i => |d i|) ∧ IsArcCoordinates ρ₀ Ψ g a b := by
  obtain ⟨g, u₀, w₀, hu₀, hw₀, hga, hgb, hgx, hgy⟩ :=
    exists_frame_four hpos ha hb hx₀ (smul_mem_endpoints hM hx₀) hord
  set t := g * A * g⁻¹
  have ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
    apply isDiag_of_smul_eq_self
    · rw [mul_smul, mul_smul, show g⁻¹ • plusFlag m = Ψ a by rw [← hga, inv_smul_smul],
        ← hequiv η M A hM hA a ha, hMa, hga]
    · rw [mul_smul, mul_smul, show g⁻¹ • minusFlag m = Ψ b by rw [← hgb, inv_smul_smul],
        ← hequiv η M A hM hA b hb, hMb, hgb]
  have htu : t • u₀ • minusFlag m = (u₀ * w₀) • minusFlag m := by
    rw [← hgx, smul_smul, inv_mul_cancel_right, mul_smul, ← hequiv η M A hM hA x₀ hx₀, hgy]
  have hsign := mul_pos_of_smul_eq ht hu₀ (IsTotallyPositiveUnipotent.mul hu₀ hw₀) htu
  refine ⟨g, fun i => t i i, hga, hgb, ht.diagonal_diag.symm, hsign, ?_, fun x hx hxarc => ?_⟩
  · rcases m with _ | m
    · exact fun i => i.elim0
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    have h1 := conj_apply_of_isDiag ht u₀ i.castSucc i.succ
    rw [conj_eq_of_smul_eq ht hu₀.2.1 hu₀.1
        (IsTotallyPositiveUnipotent.mul hu₀ hw₀).2.1
        (IsTotallyPositiveUnipotent.mul hu₀ hw₀).1 htu,
      mul_apply_succ hu₀ hw₀ (by simp), eq_div_iff (apply_self_ne_zero_of_isDiag ht _)] at h1
    have hlt : (i.castSucc : Fin (m + 1)) ≤ i.succ := (Fin.castSucc_lt_succ).le
    have hu := IsTotallyPositiveUnipotent.apply_pos hu₀ hlt
    have hw := IsTotallyPositiveUnipotent.apply_pos hw₀ hlt
    have hij := hsign i.castSucc i.succ
    rcases lt_or_gt_of_ne (apply_self_ne_zero_of_isDiag ht i.succ) with h | h
    · have hneg : t i.castSucc i.castSucc < 0 := by nlinarith
      rw [abs_of_neg h, abs_of_neg hneg]
      nlinarith
    · have hp : 0 < t i.castSucc i.castSucc := by nlinarith
      rw [abs_of_pos h, abs_of_pos hp]
      nlinarith
  · obtain ⟨u, hu, hgu⟩ : ∃ u, IsTotallyPositiveUnipotent u ∧ g • Ψ x = u • minusFlag m := by
      rcases isInPositiveOrder_or hxarc (isInPositiveOrder_left hord) with rfl | h | h
      · exact ⟨u₀, hu₀, hgx⟩
      · obtain ⟨g', v, v', hv, hv', h1, h2, h3, h4⟩ := exists_frame_four hpos ha hb hx hx₀ h
        obtain ⟨s, hs, -, hconj, hsmul⟩ :=
          exists_change_frame hga hgb h1 h2 hu₀ (IsTotallyPositiveUnipotent.mul hv hv') hgx h4
        exact ⟨_, hconj v hv, by rw [← hs, mul_smul, h3, hsmul]⟩
      · obtain ⟨g', v, v', hv, hv', h1, h2, h3, h4⟩ := exists_frame_four hpos ha hb hx₀ hx h
        obtain ⟨s, hs, -, hconj, hsmul⟩ := exists_change_frame hga hgb h1 h2 hu₀ hv hgx h3
        exact ⟨_, hconj _ (IsTotallyPositiveUnipotent.mul hv hv'),
          by rw [← hs, mul_smul, h4, hsmul]⟩
    refine ⟨u, hu, hgu, fun y hy hxy => ?_⟩
    obtain ⟨g', v, v', hv, hv', h1, h2, h3, h4⟩ := exists_frame_four hpos ha hb hx hy hxy
    obtain ⟨s, hs, hsu, hconj, hsmul⟩ := exists_change_frame hga hgb h1 h2 hu hv hgu h3
    refine ⟨_, hconj v' hv', ?_⟩
    rw [← hs, mul_smul, h4, hsmul, ← hsu]
    simp only [mul_assoc, inv_mul_cancel_left]

/-! ### Uniqueness -/

/-- Two frames that diagonalise a matrix with decreasing absolute values give the same flags. -/
theorem inv_smul_eq_of_diagonal {A g g' : GL (Fin m) ℝ} {d d' : Fin m → ℝ}
    (hd : ((g * A * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal d)
    (hd' : ((g' * A * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal d')
    (ha : StrictAnti fun i => |d i|) (ha' : StrictAnti fun i => |d' i|) :
    d = d' ∧ g⁻¹ • plusFlag m = g'⁻¹ • plusFlag m ∧ g⁻¹ • minusFlag m = g'⁻¹ • minusFlag m := by
  set B := g' * g⁻¹
  have hentry : ∀ i j, B i j * d j = d' i * B i j := fun i j => by
    rw [← mul_diagonal (d := d) (M := (B : Matrix (Fin m) (Fin m) ℝ)),
      ← diagonal_mul (d := d') (M := (B : Matrix (Fin m) (Fin m) ℝ)), ← hd, ← hd',
      ← Units.val_mul, ← Units.val_mul]
    simp [B, mul_assoc]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin m), ∀ j, B (σ j) j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine (B.isUnit.map Matrix.detMonoidHom).ne_zero ?_
    rw [show Matrix.detMonoidHom (B : Matrix (Fin m) (Fin m) ℝ) =
      (B : Matrix (Fin m) (Fin m) ℝ).det from rfl, det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨j, hj⟩ := hcon σ
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hdσ : ∀ j, d j = d' (σ j) := fun j =>
    mul_left_cancel₀ (hσ j) ((hentry (σ j) j).trans (mul_comm _ _))
  have hmono : StrictMono σ := fun i j hij => by
    have h : |d' (σ j)| < |d' (σ i)| := by simpa [hdσ] using ha hij
    exact lt_of_not_ge fun hle => (ha'.antitone hle).not_gt h
  have hid : ∀ j, σ j = j := fun j => by
    rw [show (σ : Fin m → Fin m) = id from (hmono.range_inj strictMono_id).1 (by simp)]
    rfl
  have hdd : d = d' := funext fun j => by rw [hdσ, hid]
  have hB : (B : Matrix (Fin m) (Fin m) ℝ).IsDiag := fun i j hij => by
    by_contra h
    refine hij (ha.injective ?_)
    show |d i| = |d j|
    rw [show d j = d' i from mul_left_cancel₀ h ((hentry i j).trans (mul_comm _ _)), hdd]
  refine ⟨hdd, ?_, ?_⟩
  · rw [inv_smul_eq_iff, smul_smul, show g * g'⁻¹ = B⁻¹ by simp [B], eq_inv_smul_iff,
      smul_plusFlag_of_isDiag hB]
  · rw [inv_smul_eq_iff, smul_smul, show g * g'⁻¹ = B⁻¹ by simp [B], eq_inv_smul_iff,
      smul_minusFlag_of_isDiag hB]

variable {C : Set SL(2, ℝ)}

/-- The axis of an endpoint: the other fixed point and a point of the arc between them, with its
translate towards the endpoint. -/
theorem exists_axis (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (ha : a ∈ geodesicEndpoints ρ₀) :
    ∃ (η : Γ) (M : SL(2, ℝ)), ∃ b ∈ geodesicEndpoints ρ₀, ∃ x₀ ∈ geodesicEndpoints ρ₀,
      (M : PSL(2, ℝ)) = ρ₀ η ∧ M • a = a ∧ M • b = b ∧
        IsInPositiveOrder ![b, x₀, M • x₀, a] := by
  obtain ⟨η, M, P, lam, hM, hP, rfl⟩ := exists_isAxisFrame_of_mem ha
  obtain ⟨v, hv, hmem, hv1, hlo, -⟩ :=
    exists_endpoint_slope hC hcov P (show (1 : ℝ) < 2 by norm_num)
  set r := ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
  have hvr : mk ℝ v hv = P • slopePoint (r 0 / r 1) := by
    rw [eq_comm, ← eq_inv_smul_iff, smul_mk_eq, slopePoint]
    exact (mk_eq_of_eq_smul _ _ (r 1) (funext fun i => by
      fin_cases i
      exacts [(mul_div_cancel₀ (r 0) hv1).symm, (mul_one (r 1)).symm])).symm
  have h3 : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, mk ℝ v hv] := by
    rw [hvr]
    convert isInPositiveOrder_slopes P (t := ![r 0 / r 1]) (Subsingleton.strictMono _)
      (fun i => by simpa using one_pos.trans hlo) using 1
    funext i
    fin_cases i <;> rfl
  refine ⟨η, M, _, hP.zero_mem hM, _, hmem, hM, hP.smul_infty,
    by rw [hP.smul_slopePoint, mul_zero], ?_⟩
  convert isInPositiveOrder_cons_last (isInPositiveOrder_cons_last
    (isInPositiveOrder_cons_last (hP.isInPositiveOrder_smul h3))) using 1
  funext i
  fin_cases i <;> rfl

/-- **Uniqueness of the positive map**: two positive equivariant maps agree on the endpoints. -/
theorem eqOn_geodesicEndpoints (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {Ψ' : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hequiv : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x))
    (hequiv' : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ' (M • x) = A • Ψ' x)
    (hpos' : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ' ∘ x)) :
    Set.EqOn Ψ Ψ' (geodesicEndpoints ρ₀) := by
  intro a ha
  obtain ⟨η, M, b, hb, x₀, hx₀, hM, hMa, hMb, hord⟩ := exists_axis hC hcov ha
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ η)
  obtain ⟨g, d, hga, -, hd, -, hd', -⟩ :=
    exists_arcFrame hequiv hpos hM hA ha hb hx₀ hMa hMb hord
  obtain ⟨g', d₂, hga', -, hd₂, -, hd₂', -⟩ :=
    exists_arcFrame hequiv' hpos' hM hA ha hb hx₀ hMa hMb hord
  have := (inv_smul_eq_of_diagonal hd hd₂ hd' hd₂').2.1
  rwa [← eq_inv_smul_iff.2 hga, ← eq_inv_smul_iff.2 hga'] at this

end GarsideBaxter.HigherTeichmuller
