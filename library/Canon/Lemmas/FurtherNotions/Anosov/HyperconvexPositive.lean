/-
Borel–Anosov representations with a hyperconvex curve are positive.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Canon.Lemmas.FurtherNotions.Anosov.BoundaryFlag
import Canon.Lemmas.FurtherNotions.Anosov.ClusterFlag

/-!
# Hyperconvex curves and positivity

Let a Borel–Anosov representation of the group of a closed hyperbolic surface have a continuous
equivariant hyperconvex curve.  The flags spanned by neighbouring points of the curve are positive,
and the elements of the group carry them to the boundary flags; so the representation is positive.

## Main results

* `FurtherNotions.Anosov.isPositiveRep_of_hyperconvex`
-/

open Matrix Topology Filter FockGoncharov GarsideBaxter.Anosov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FurtherNotions.Anosov

/-- The slopes of one frame in another one: near the infinite slope of the first they increase to
its slope in the second. -/
theorem exists_slopePoint_eq {N M₀ : SL(2, ℝ)} {τ : ℝ} (h : N • slopeInfty = M₀ • slopePoint τ) :
    ∃ p q : ℝ, 0 < p ∧ ∀ s, 0 < p * s + q →
      N • slopePoint s = M₀ • slopePoint (τ - (p * s + q)⁻¹) := by
  let L : SL(2, ℝ) := M₀⁻¹ * N
  have hL : L • slopeInfty = slopePoint τ := by rw [mul_smul, h, inv_smul_smul]
  have h10 : L.1 1 0 ≠ 0 := fun h0 => slopePoint_ne_slopeInfty τ
    (hL.symm.trans ((smul_slopeInfty_eq_self_iff L).2 h0))
  have hτ : τ = L.1 0 0 / L.1 1 0 := slopePoint_injective (hL.symm.trans (smul_slopeInfty L h10))
  have hdet := L.2
  rw [det_fin_two] at hdet
  refine ⟨L.1 1 0 ^ 2, L.1 1 0 * L.1 1 1, by positivity, fun s hs => ?_⟩
  have hs' : L.1 1 0 ^ 2 * s + L.1 1 0 * L.1 1 1 = L.1 1 0 * (L.1 1 0 * s + L.1 1 1) := by ring
  have h1 : L.1 1 0 * s + L.1 1 1 ≠ 0 := right_ne_zero_of_mul (hs' ▸ hs.ne')
  have h2 : L • slopePoint s = slopePoint (τ - (L.1 1 0 ^ 2 * s + L.1 1 0 * L.1 1 1)⁻¹) := by
    rw [slopePoint, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (L.1 1 0 * s + L.1 1 1) (funext fun i => ?_)
    rw [hs', hτ]
    fin_cases i
    · have key : ∀ a b c d : ℝ, a * d - b * c = 1 → c ≠ 0 → c * s + d ≠ 0 →
          a * s + b = (c * s + d) * (a / c - (c * (c * s + d))⁻¹) := fun a b c d h1 h2 h3 => by
        generalize hD : c * s + d = D at h3 ⊢
        field_simp
        linear_combination a * hD - h1
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using key _ _ _ _ hdet h10 h1
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [← h2, mul_smul, smul_inv_smul]

variable {m : ℕ}

theorem exists_rep_smul (A : GL (Fin m) ℝ) (x : ℙ ℝ (Fin m → ℝ)) :
    ∃ c : ℝ, c ≠ 0 ∧ (A • x).rep = c • A.val *ᵥ x.rep := by
  have h1 : A.val *ᵥ x.rep ≠ 0 := fun h => x.rep_nonzero (by
    have h2 := congrArg (A⁻¹.val *ᵥ ·) h
    simpa [mulVec_mulVec] using h2)
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ h1
  refine ⟨a, a.ne_zero, ?_⟩
  conv_lhs => rw [← x.mk_rep]
  exact ha.symm

/-- Matrices with proportional columns have one flag. -/
theorem smul_plusFlag_eq_of_col {X Y : GL (Fin m) ℝ}
    (h : ∀ j, ∃ c : ℝ, X.val.col j = c • Y.val.col j) : X • plusFlag m = Y • plusFlag m := by
  choose c hc using h
  have h1 : (Y⁻¹ * X).val = diagonal c := by
    have h2 : X.val = Y.val * diagonal c := by
      ext i j
      rw [mul_diagonal, mul_comm]
      exact congrFun (hc j) i
    rw [Units.val_mul, h2, ← mul_assoc, Units.inv_mul, one_mul]
  have h2 := smul_plusFlag_of_isDiag (g := Y⁻¹ * X) (h1 ▸ isDiag_diagonal c)
  rwa [mul_smul, inv_smul_eq_iff] at h2

/-- **Clusters at an attracting point.**  Near the attracting point of an element there are clusters
of points, in increasing order, such that the flags that a lift of the curve spans along them, taken
in the order `σ`, tend to the attracting flag. -/
theorem exists_cluster {ξ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin m → ℝ)}
    (hconv : ∀ x : Fin m → ℙ ℝ (Fin 2 → ℝ), Function.Injective x →
      Projectivization.Independent (ξ ∘ x)) {M N M₀ : SL(2, ℝ)} {lam : ℝ} (h : IsAxisFrame M N lam)
    {A g : GL (Fin m) ℝ} (hA : ∀ x, ξ (M • x) = A • ξ x) {d : Fin m → ℝ}
    (hd : (g * A * g⁻¹).val = diagonal d) (hanti : StrictAnti fun i => |d i|) {τ b : ℝ}
    (hτ : N • slopeInfty = M₀ • slopePoint τ) (hb : τ < b) {f : ℝ → Fin m → ℝ}
    (hf : ∀ t < b, ∃ c : ℝ, c ≠ 0 ∧ f t = c • (ξ (M₀ • slopePoint t)).rep) {σ : Fin m → Fin m}
    (hσ : Function.Involutive σ) :
    ∃ c : ℕ → Fin m → ℝ, (∀ᶠ k in atTop, StrictMono (c k) ∧ ∀ i, c k i < b) ∧
      (∀ i, Tendsto (c · i) atTop (𝓝 τ)) ∧ ∀ X : ℕ → GL (Fin m) ℝ,
        (∀ᶠ k in atTop, (X k).val = (curveMatrix f (c k)).submatrix id σ) →
          Tendsto (fun k => X k • plusFlag m) atTop (𝓝 (g⁻¹ • plusFlag m)) := by
  let w : ℝ → Fin m → ℝ := fun t => (ξ (N • slopePoint t)).rep
  let I : ℕ → Set ℝ := fun j =>
    if hj : j < m then Set.Ioo ((σ ⟨j, hj⟩ : ℕ) + 1 : ℝ) ((σ ⟨j, hj⟩ : ℕ) + 2) else Set.univ
  obtain ⟨t, ht, hmin⟩ := exists_generic_points (w := w) (J := Set.univ) (I := I) (fun t ht _ =>
    det_ne_zero_of_independent (hconv (fun j => N • slopePoint (t j)) fun i j hij =>
      ht (slopePoint_injective (MulAction.injective N hij))) fun j => ⟨1, one_ne_zero, by
        rw [one_smul]; rfl⟩) g (fun j => by
          simp only [I]
          split_ifs
          · exact Set.Ioo_infinite (by linarith)
          · exact Set.infinite_univ) (fun j => Set.subset_univ _) m le_rfl
  have hW : (curveMatrix w fun j : Fin m => t j).det ≠ 0 := fun h0 => hmin m le_rfl (by
    rw [show Fin.castLE (le_refl m) = id from rfl, submatrix_id_id, det_mul, h0, mul_zero])
  let B := GeneralLinearGroup.mkOfDetNeZero _ hW
  have hlim := tendsto_pow_smul hd hanti (B := B) fun k hk => hmin k hk
  have hs : ∀ i : Fin m, ((i : ℕ) + 1 : ℝ) < t (σ i) ∧ t (σ i) < (i : ℕ) + 2 := fun i => by
    have h1 := ht (σ i)
    simpa only [I, dif_pos (σ i).2, Fin.eta, hσ i, Set.mem_Ioo] using h1
  obtain ⟨p, q, hp, hpq⟩ := exists_slopePoint_eq hτ
  have hlam := h.one_lt_sq
  have hinf : ∀ i, Tendsto (fun k : ℕ => p * ((lam ^ 2) ^ k * t (σ i)) + q) atTop atTop := by
    intro i
    have h1 : 0 < t (σ i) := lt_trans (by positivity) (hs i).1
    exact tendsto_atTop_add_const_right _ _
      (((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const h1).const_mul_atTop hp)
  have hpos : ∀ᶠ k in atTop, ∀ i, 0 < p * ((lam ^ 2) ^ k * t (σ i)) + q :=
    eventually_all.2 fun i => (hinf i).eventually_gt_atTop 0
  refine ⟨fun k i => τ - (p * ((lam ^ 2) ^ k * t (σ i)) + q)⁻¹, hpos.mono fun k hk =>
    ⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_, fun X hX => ?_⟩
  · have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h2 : t (σ i) < t (σ j) := by linarith [(hs i).2, (hs j).1]
    refine sub_lt_sub_left (inv_strictAnti₀ (hk i) ?_) τ
    gcongr
  · exact (sub_lt_self _ (inv_pos.2 (hk i))).trans hb
  · simpa using tendsto_const_nhds.sub (hinf i).inv_tendsto_atTop
  · refine hlim.congr' ?_
    filter_upwards [hX, hpos] with k hXk hk
    refine (smul_smul _ _ _).trans (smul_plusFlag_eq_of_col fun j => ?_)
    have hAk : ∀ (k : ℕ) x, ξ (M ^ k • x) = A ^ k • ξ x := fun k x => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, hA, ih, ← mul_smul, ← pow_succ']
    obtain ⟨c, hc, hfc⟩ := hf _ ((sub_lt_self _ (inv_pos.2 (hk (σ j)))).trans hb)
    rw [← hpq _ (hk (σ j)), hσ j, ← h.pow_smul_slopePoint, hAk] at hfc
    obtain ⟨c', hc', hcr⟩ := exists_rep_smul (A ^ k) (ξ (N • slopePoint (t j)))
    refine ⟨(c * c')⁻¹, ?_⟩
    have h1 : (X k).val.col j = f (τ - (p * ((lam ^ 2) ^ k * t (σ (σ j))) + q)⁻¹) := by
      rw [hXk]
      rfl
    rw [h1, hσ j, hfc, hcr, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hc'),
      one_smul]
    rfl

/-- Points in positive order have increasing finite slopes in some frame. -/
theorem exists_slopePoint_of_isInPositiveOrder {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) :
    ∃ (M : SL(2, ℝ)) (τ : Fin n → ℝ), StrictMono τ ∧ ∀ i, x i = M • slopePoint (τ i) := by
  obtain ⟨θ, hθ, hspan, hxθ⟩ := isInPositiveOrder_iff_exists_angle.1 hx
  rcases n with _ | n
  · exact ⟨1, 0, fun i => i.elim0, fun i => i.elim0⟩
  let φ := (θ 0 + θ (Fin.last n)) / 2
  have h : ∀ i, θ i - φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun i => by
    have h1 := hθ.monotone (Fin.zero_le i)
    have h2 := hθ.monotone (Fin.le_last i)
    have h3 := hspan 0 (Fin.last n)
    constructor <;> simp only [φ] <;> linarith
  refine ⟨planeRotation (-φ), fun i => Real.tan (θ i - φ), fun i j hij =>
    Real.strictMonoOn_tan (h i) (h j) (sub_lt_sub_right (hθ hij) _), fun i => ?_⟩
  have h1 : circlePoint (θ i - φ) = slopePoint (Real.tan (θ i - φ)) := by
    have h2 := (Real.cos_pos_of_mem_Ioo (h i)).ne'
    refine mk_eq_of_eq_smul _ _ (Real.cos (θ i - φ)) (funext fun j => ?_)
    fin_cases j
    · simp [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ h2]
    · simp
  rw [← h1, planeRotation_smul_circlePoint, sub_neg_eq_add, sub_add_cancel, hxθ]

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m} {S : Set Γ}

/-- **Borel–Anosov representations with a hyperconvex curve are positive.** -/
theorem isPositiveRep_of_hyperconvex (h₀ : IsDiscreteFaithful ρ₀) (hc : IsCocompactRep ρ₀)
    (h : IsBorelAnosov S ρ)
    {ξ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin m → ℝ)} (hξ : Continuous ξ)
    (hequiv : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x, ξ (M • x) = A • ξ x)
    (hconv : ∀ x : Fin m → ℙ ℝ (Fin 2 → ℝ), Function.Injective x →
      Projectivization.Independent (ξ ∘ x)) : IsPositiveRep ρ₀ ρ := by
  obtain ⟨K, hK, hcov⟩ := hc
  obtain ⟨Ψ, hΨ, htr, hΨa⟩ := exists_boundaryFlag h₀
    (hK.image (QuotientGroup.continuous_mk (N := Subgroup.center SL(2, ℝ)))) (fun u => by
      obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨γ, N, hN, hNM⟩ := hcov M
      exact ⟨γ, _, hNM, by rw [← hN, QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩) h
  refine isPositiveRep_iff.2 ⟨Ψ, hΨ, fun n x hn hx hord => ?_⟩
  obtain ⟨M₀, τ, hτ, hxτ⟩ := exists_slopePoint_of_isInPositiveOrder hord
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, τ i < b :=
    ⟨τ ⟨n - 1, by omega⟩ + 1, fun i => lt_add_of_le_of_pos
      (hτ.monotone (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.2))) one_pos⟩
  obtain ⟨f, ε, hf, hfξ⟩ := exists_isConvexCurve hξ hconv M₀ b
  have hcl : ∀ i : Fin n, ∃ c : ℕ → Fin m → ℝ,
      (∀ᶠ k in atTop, StrictMono (c k) ∧ ∀ j, c k j < b) ∧
      (∀ j, Tendsto (c · j) atTop (𝓝 (τ i))) ∧ ∀ C : ℕ → GL (Fin m) ℝ,
        (∀ᶠ k in atTop, (C k).val = curveMatrix f (c k)) →
          Tendsto (fun k => if (i : ℕ) = 0 then C k • plusFlag m else C k • minusFlag m) atTop
            (𝓝 (Ψ (x i))) := fun i => by
    obtain ⟨η, M, N, lam, hM, hN, hNx⟩ := exists_isAxisFrame_of_mem (hx i)
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ η)
    obtain ⟨g, d, hd, hanti, hg⟩ := hΨa η M N lam A hM hN hA
    rw [← hNx, eq_inv_smul_iff.2 hg]
    by_cases hi : (i : ℕ) = 0
    · obtain ⟨c, hc, hlim, hX⟩ := exists_cluster hconv hN (hequiv η M A hM hA) hd hanti
        (hNx.trans (hxτ i)) (hb i) hfξ (σ := id) fun _ => rfl
      exact ⟨c, hc, hlim, fun C hC => by simpa only [if_pos hi] using hX C hC⟩
    · obtain ⟨c, hc, hlim, hX⟩ := exists_cluster hconv hN (hequiv η M A hM hA) hd hanti
        (hNx.trans (hxτ i)) (hb i) hfξ (σ := Fin.rev) Fin.rev_rev
      refine ⟨c, hc, hlim, fun C hC => ?_⟩
      simp only [if_neg hi, minusFlag_eq_smul_plusFlag, smul_smul]
      exact hX (fun k => C k * revFrame) (hC.mono fun k hk => by
        rw [Units.val_mul, mul_coe_revFrame, hk])
  choose c hc hlim hC using hcl
  have hev : ∀ᶠ k in atTop, (∀ i, StrictMono (c i k) ∧ ∀ j, c i k j < b) ∧
      ∀ i i', i < i' → ∀ j j', c i k j < c i' k j' :=
    (eventually_all.2 hc).and <| eventually_all.2 fun i => eventually_all.2 fun i' =>
      eventually_imp_distrib_left.2 fun hii => eventually_all.2 fun j => eventually_all.2 fun j' =>
        (hlim i j).eventually_lt (hlim i' j') (hτ hii)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  have hdet : ∀ i k, ∃ C : GL (Fin m) ℝ, k₀ ≤ k → C.val = curveMatrix f (c i k) := fun i k => by
    by_cases hk : k₀ ≤ k
    · exact ⟨GeneralLinearGroup.mkOfDetNeZero _ (right_ne_zero_of_mul
        (hf _ ((hk₀ k hk).1 i).1 ((hk₀ k hk).1 i).2).ne'), fun _ => rfl⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose C hCf using hdet
  refine isPositiveTuple_of_tendsto (hyperfilter ℕ) (F := fun k i => if (i : ℕ) = 0 then
    C i (k + k₀) • plusFlag m else C i (k + k₀) • minusFlag m) (fun k => ?_) (fun i => ?_)
      fun i j hij => htr _ (hx i) _ (hx j) (ne_of_isInPositiveOrder hord hij)
  · have hk := hk₀ (k + k₀) (Nat.le_add_left _ _)
    exact hf.isPositiveTuple (by omega) (fun i => (hk.1 i).1) (fun i => (hk.1 i).2) hk.2
      fun i => hCf i _ (Nat.le_add_left _ _)
  · exact ((hC i (C i) (eventually_atTop.2 ⟨k₀, fun k hk => hCf i k hk⟩)).comp
      (tendsto_add_atTop_nat k₀)).mono_left Nat.hyperfilter_le_atTop

end FurtherNotions.Anosov
