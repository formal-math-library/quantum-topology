/-
The limit curve of a positive representation in the projective space.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.Openness
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.ShortTuple
import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# The limit curve of a positive representation

The map of the endpoints of closed geodesics to flags that belongs to a positive representation
extends to a continuous positive curve of flags.  The lines of these flags form a hyperconvex curve
in the projective space of `ℝᵐ`: at any `m` distinct points they span `ℝᵐ`.

## Main definitions

* `FurtherNotions.Anosov.flagLine`: the line of a flag.

## Main results

* `FurtherNotions.Anosov.independent_flagLine`: the lines of a positive tuple of flags.
* `FurtherNotions.Anosov.exists_hyperconvex_of_isPositiveRep`: the curve.
-/

noncomputable section

open Matrix Projectivization FockGoncharov GarsideBaxter GarsideBaxter.Anosov
  GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FurtherNotions.Anosov

variable {k : ℕ}

/-! ### The last columns of products of totally positive matrices -/

/-- The product of the first `j` members of `u`. -/
def stepProd (u : ℕ → GL (Fin (k + 1)) ℝ) (j : ℕ) : GL (Fin (k + 1)) ℝ :=
  ((List.range j).map u).prod

theorem stepProd_zero (u : ℕ → GL (Fin (k + 1)) ℝ) : stepProd u 0 = 1 := rfl

theorem stepProd_succ (u : ℕ → GL (Fin (k + 1)) ℝ) (j : ℕ) :
    stepProd u (j + 1) = u 0 * stepProd (fun i => u (i + 1)) j := by
  rw [stepProd, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- The last columns of the products of the first `n - 1, …, 1, 0` members of `u`. -/
def lastColumns (u : ℕ → GL (Fin (k + 1)) ℝ) (n : ℕ) : Matrix (Fin (k + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => (stepProd u j.rev).val i (Fin.last k)

/-- A minor of the last columns, expanded along the last one, which is a vector of the basis. -/
theorem det_lastColumns_succ (u : ℕ → GL (Fin (k + 1)) ℝ) {n : ℕ} {r : Fin (n + 1) → Fin (k + 1)}
    (hr : StrictMono r) : ((lastColumns u (n + 1)).submatrix r id).det =
      if r (Fin.last n) = Fin.last k then
        (((u 0).val * lastColumns (fun i => u (i + 1)) n).submatrix (r ∘ Fin.castSucc) id).det
      else 0 := by
  have hcol : ∀ i, ((lastColumns u (n + 1)).submatrix r id) i (Fin.last n) =
      if r i = Fin.last k then 1 else 0 := fun i => by
    simp [lastColumns, stepProd_zero, Matrix.one_apply]
  have hlt : ∀ i : Fin n, r i.castSucc ≠ Fin.last k := fun i h =>
    absurd (hr (Fin.castSucc_lt_last i)) (by rw [h]; exact not_lt.2 (Fin.le_last _))
  rw [det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => by
    rw [hcol, if_neg (hlt i), mul_zero, zero_mul], zero_add, hcol]
  split_ifs with h
  · rw [mul_one, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    congr 1
    ext i j
    have hj : n - (j : ℕ) = n - (j + 1) + 1 := by omega
    simp [lastColumns, Matrix.mul_apply, Fin.succAbove_last, hj, stepProd_succ]
  · simp

/-- The maximal minors of the last columns are not negative, and those that contain the last row
are positive. -/
theorem minor_lastColumns (n : ℕ) : ∀ {u : ℕ → GL (Fin (k + 1)) ℝ},
    (∀ i, IsTotallyPositiveUnipotent (u i)) → ∀ {r : Fin n → Fin (k + 1)}, StrictMono r →
      0 ≤ ((lastColumns u n).submatrix r id).det ∧
        ((∀ i : Fin n, (i : ℕ) + 1 = n → r i = Fin.last k) →
          0 < ((lastColumns u n).submatrix r id).det) := by
  induction n with
  | zero => intro u _ r _; simp
  | succ n ih =>
    intro u hu r hr
    have hu' : ∀ i, IsTotallyPositiveUnipotent (u (i + 1)) := fun i => hu _
    have hr' : StrictMono (r ∘ Fin.castSucc) := hr.comp (Fin.strictMono_castSucc)
    rw [det_lastColumns_succ u hr]
    have hsum := det_submatrix_mul_eq_sum_orderEmbedding (u 0).val
      (lastColumns (fun i => u (i + 1)) n) (r ∘ Fin.castSucc) id
    have hnonneg : ∀ s : Fin n ↪o Fin (k + 1), 0 ≤ ((u 0).val.submatrix (r ∘ Fin.castSucc) s).det *
        ((lastColumns (fun i => u (i + 1)) n).submatrix s id).det := fun s =>
      mul_nonneg (IsTotallyPositiveUpperTriangular.minor_nonneg (hu 0).2 hr' s.strictMono)
        (ih hu' s.strictMono).1
    refine ⟨?_, fun h => ?_⟩
    · split_ifs
      · rw [hsum]
        exact Finset.sum_nonneg fun s _ => hnonneg s
      · exact le_rfl
    · rw [if_pos (h (Fin.last n) rfl), hsum]
      -- the rows of `r` but the last one moved to the end
      let s : Fin n → Fin (k + 1) := fun i => if (i : ℕ) + 1 = n then Fin.last k else r i.castSucc
      have hlt : ∀ i : Fin n, r i.castSucc < Fin.last k := fun i =>
        (hr (Fin.castSucc_lt_last i)).trans_le (Fin.le_last _)
      have hs : StrictMono s := fun i j hij => by
        have hi : (i : ℕ) + 1 ≠ n := by have := j.2; omega
        by_cases hj : (j : ℕ) + 1 = n
        · simp [s, hi, hj, hlt]
        · simpa [s, hi, hj] using hr (Fin.castSucc_lt_castSucc_iff.2 hij)
      refine Finset.sum_pos' (fun s _ => hnonneg s) ⟨OrderEmbedding.ofStrictMono s hs,
        Finset.mem_univ _, mul_pos (IsTotallyPositiveUpperTriangular.minor_pos (hu 0).2 hr' hs
          fun i => ?_) ((ih hu' hs).2 fun i hi => if_pos hi)⟩
      by_cases hi : (i : ℕ) + 1 = n
      · simp [s, hi, Fin.le_last]
      · simp [s, hi]

/-! ### The line of a flag -/

theorem col_zero_ne_zero (g : GL (Fin (k + 1)) ℝ) : g.val.col 0 ≠ 0 := fun h => by
  have h1 : g.val *ᵥ Pi.single 0 1 = g.val *ᵥ 0 := by rw [mulVec_single_one, mulVec_zero, h]
  simpa using congrFun (mulVec_injective_iff_isUnit.2 g.isUnit h1) 0

/-- The line of a flag. -/
def flagLine (F : RealFlag (k + 1)) : ℙ ℝ (Fin (k + 1) → ℝ) :=
  Quotient.liftOn' F (fun g => mk ℝ (g.val.col 0) (col_zero_ne_zero g)) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    have hM : (a⁻¹ * b).val.IsUpperTriangular := h
    refine ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(a⁻¹ * b).val 0 0, ?_⟩).symm
    funext i
    have hb : b.val = a.val * (a⁻¹ * b).val := by rw [← Units.val_mul, mul_inv_cancel_left]
    show _ = b.val i 0
    rw [hb, Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro j _ hj
      rw [hM (Fin.pos_iff_ne_zero.2 hj), mul_zero]
    · simp

theorem flagLine_smul (A : GL (Fin (k + 1)) ℝ) (F : RealFlag (k + 1)) :
    flagLine (A • F) = A • flagLine F := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    rw [one_smul]
    funext i
    simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.col, Units.smul_def]

theorem flagLine_plusFlag (h : (Pi.single 0 1 : Fin (k + 1) → ℝ) ≠ 0) :
    flagLine (plusFlag (k + 1)) = mk ℝ (Pi.single 0 1) h := by
  refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
  funext i
  simp [Matrix.col, Matrix.one_apply, Pi.single_apply]

theorem flagLine_smul_minusFlag (A : GL (Fin (k + 1)) ℝ) (h : A.val.col (Fin.last k) ≠ 0) :
    flagLine (A • minusFlag (k + 1)) = mk ℝ (A.val.col (Fin.last k)) h := by
  refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
  funext i
  simp [Matrix.col, Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]

/-- **The lines of a positive tuple of flags are independent**: as many of them as the dimension
span the space. -/
theorem independent_flagLine {F : Fin (k + 1) → RealFlag (k + 1)} (hF : IsPositiveTuple F) :
    Independent fun i => flagLine (F i) := by
  obtain ⟨g, u, hu, hg⟩ := hF
  set w : Fin (k + 1) → Fin (k + 1) → ℝ :=
    Fin.cons (Pi.single 0 1) fun j => (stepProd u j).val.col (Fin.last k) with hw
  have hdet := (minor_lastColumns k hu (r := Fin.succ) Fin.strictMono_succ).2 fun i hi =>
    Fin.ext (by simpa using hi)
  have hli : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hrow : ((lastColumns u k).submatrix Fin.succ id) *ᵥ (fun j => c j.rev.succ) = 0 := by
      funext i
      have := congrFun hc i.succ
      rw [Fin.sum_univ_succ] at this
      simp [hw, Matrix.col] at this
      rw [← Equiv.sum_comp Fin.revPerm] at this
      simpa [mulVec, dotProduct, lastColumns, mul_comm] using this
    have h0 := eq_zero_of_mulVec_eq_zero hdet.ne' hrow
    have h1 : ∀ j : Fin k, c j.succ = 0 := fun j => by simpa using congrFun h0 j.rev
    refine Fin.cases ?_ h1
    have := congrFun hc 0
    rw [Fin.sum_univ_succ] at this
    simpa [hw, h1] using this
  have hne : ∀ i, g⁻¹.val *ᵥ w i ≠ 0 := fun i h => hli.ne_zero i
    (mulVec_injective_iff_isUnit.2 g⁻¹.isUnit (h.trans (mulVec_zero _).symm))
  have hline : (fun i => flagLine (F i)) = fun i => mk ℝ (g⁻¹.val *ᵥ w i) (hne i) := by
    funext i
    have h1 : flagLine (F i) = g⁻¹ • flagLine (g • F i) := by rw [flagLine_smul, inv_smul_smul]
    rw [h1, hg]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [if_pos (Fin.val_zero _)]
      exact congrArg (g⁻¹ • ·) (flagLine_plusFlag (hli.ne_zero 0))
    · rw [if_neg (by simp)]
      exact congrArg (g⁻¹ • ·) (flagLine_smul_minusFlag (stepProd u j) (hli.ne_zero j.succ))
  rw [hline]
  exact Independent.mk _ _ (hli.map' (Matrix.toLin' g⁻¹.val) (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 g⁻¹.isUnit)))

/-- Distinct points of the circle are in positive order after a permutation. -/
theorem exists_perm_isInPositiveOrder {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : Function.Injective x) : ∃ σ : Equiv.Perm (Fin n), IsInPositiveOrder (x ∘ σ) := by
  have h : ∀ i, ∃ θ ∈ Set.Ico 0 Real.pi, circlePoint θ = x i := fun i => by
    obtain ⟨θ, hθ⟩ := exists_circlePoint_eq (x i)
    refine ⟨toIcoMod Real.pi_pos 0 θ, by simpa using toIcoMod_mem_Ico Real.pi_pos 0 θ, ?_⟩
    rw [← hθ, ← circlePoint_add_int_mul_pi _ (toIcoDiv Real.pi_pos 0 θ), ← zsmul_eq_mul,
      toIcoMod_add_toIcoDiv_zsmul]
  choose θ hθ hxθ using h
  have hinj : Function.Injective θ := fun i j h => hx (by rw [← hxθ, ← hxθ, h])
  refine ⟨Tuple.sort θ, isInPositiveOrder_iff_exists_angle.2 ⟨θ ∘ Tuple.sort θ,
    (Tuple.monotone_sort θ).strictMono_of_injective (hinj.comp (Tuple.sort θ).injective),
    fun i j => ?_, fun i => (hxθ _).symm⟩⟩
  show θ _ < θ _ + Real.pi
  linarith [(hθ (Tuple.sort θ j)).2, (hθ (Tuple.sort θ i)).1]

/-! ### The curve -/

/-- The quotient topology of the projective space. -/
abbrev projectiveTopology (n : ℕ) : TopologicalSpace (ℙ ℝ (Fin n → ℝ)) :=
  .coinduced (mk' ℝ) inferInstance

attribute [local instance] projectiveTopology

theorem continuous_flagLine : Continuous (flagLine : RealFlag (k + 1) → _) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <| continuous_coinduced_rng.comp
    (f := fun g : GL (Fin (k + 1)) ℝ =>
      (⟨g.val.col 0, col_zero_ne_zero g⟩ : {v : Fin (k + 1) → ℝ // v ≠ 0})) <|
    Continuous.subtype_mk (continuous_pi fun i => Units.continuous_val.matrix_elem i 0) _

/-- A map of the projective line is continuous when it is so in the angle. -/
theorem continuous_of_circlePoint {X : Type*} [TopologicalSpace X] {f : ℙ ℝ (Fin 2 → ℝ) → X}
    (hf : Continuous fun θ => f (circlePoint θ)) : Continuous f := by
  refine continuous_coinduced_dom.2 (continuous_iff_continuousAt.2 fun v => ?_)
  obtain ⟨θ, hθ, hev⟩ := exists_continuousAt_angle (x₀ := v) continuous_subtype_val fun v => v.2
  exact (hf.continuousAt.comp hθ).congr (hev.mono fun w hw => congrArg f hw.symm)

/-- **The limit curve of a positive representation**: a continuous equivariant curve of lines over
the absolute, such that the lines at any distinct points, as many as the dimension, span the
space. -/
theorem exists_hyperconvex_of_isPositiveRep {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    (h₀ : IsDiscreteFaithful ρ₀) (hc : IsCocompactRep ρ₀) {ρ : Γ →* RealPGL (k + 1)}
    (hρ : IsPositiveRep ρ₀ ρ) : ∃ ξ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin (k + 1) → ℝ), Continuous ξ ∧
      (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin (k + 1)) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL (k + 1)) = ρ γ → ∀ x, ξ (M • x) = A • ξ x) ∧
      ∀ x : Fin (k + 1) → ℙ ℝ (Fin 2 → ℝ), Function.Injective x →
        Independent fun i => ξ (x i) := by
  have hc' := hc
  obtain ⟨C, hC, hcov⟩ := hc
  obtain ⟨Ψ, heq, hpos⟩ := isPositiveRep_iff.1 hρ
  obtain ⟨U, Ξ, hU, hΞ, hequiv, hΞΨ⟩ := exists_limitMap h₀ hC hcov ρ heq hpos
  set f₀ : RepSubspace fun _ : Γ →* RealPGL (k + 1) => True := ⟨ρ, ρ, trivial, rfl⟩
  have hcont : Continuous fun θ => Ξ f₀ (circlePoint θ) :=
    hΞ.comp_continuous (continuous_const.prodMk continuous_id) fun θ =>
      ⟨mem_of_mem_nhds hU, Set.mem_univ θ⟩
  have htri : ∀ a b c, a < b → b < c → c < a + Real.pi →
      IsPositiveTuple ![Ξ f₀ (circlePoint a), Ξ f₀ (circlePoint b), Ξ f₀ (circlePoint c)] := by
    intro a b c hab hbc hca
    refine isPositiveTuple_of_dense hcont (dense_setOf_circlePoint_mem hC hcov)
      (fun n θ hn hθ hspan hmem => ?_) hab hbc hca
    have := hpos n (circlePoint ∘ θ) hn hmem
      (isInPositiveOrder_iff_exists_angle.2 ⟨θ, hθ, hspan, fun i => rfl⟩)
    rwa [show Ψ ∘ circlePoint ∘ θ = (fun t => Ξ f₀ (circlePoint t)) ∘ θ from
      funext fun i => (hΞΨ _ (hmem i)).symm] at this
  have htup : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
      IsPositiveTuple (Ξ f₀ ∘ x) := fun n x hx => by
    refine isPositiveTuple_of_three_le (E := Set.univ)
      ((infinite_geodesicEndpoints hc').mono (Set.subset_univ _)) (fun n x hn _ hx => ?_)
      (fun _ => Set.mem_univ _) hx
    obtain ⟨θ, hθ, hspan, hxθ⟩ := isInPositiveOrder_iff_exists_angle.1 hx
    rw [show Ξ f₀ ∘ x = (fun t => Ξ f₀ (circlePoint t)) ∘ θ from
      funext fun i => congrArg (Ξ f₀) (hxθ i)]
    exact isPositiveTuple_of_triples hcont htri hn hθ hspan
  refine ⟨fun x => flagLine (Ξ f₀ x), continuous_of_circlePoint (continuous_flagLine.comp hcont),
    fun γ M A hM hA x => ?_, fun x hx => ?_⟩
  · exact (congrArg flagLine (hequiv f₀ (mem_of_mem_nhds hU) γ M A hM hA x)).trans
      (flagLine_smul A _)
  · obtain ⟨σ, hσ⟩ := exists_perm_isInPositiveOrder hx
    have h := independent_iff.1 (independent_flagLine (htup _ _ hσ))
    refine independent_iff.2 ?_
    simpa [Function.comp_def] using h.comp σ.symm σ.symm.injective

end FurtherNotions.Anosov
