/-
Anti-self-dual connections in coordinates satisfy the equations of the curvature estimates.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Coefficients
import Canon.Lemmas.Gauge.CurvatureEstimates.System
import Mathlib.Algebra.BigOperators.Fin

/-!
# Anti-self-duality and the divergence equation

In coordinates with inverse Gram matrix `G` and volume density `ρ` the equation of anti-self-duality
expresses `ρ G^pr G^qs F_rs` by the Euclidean dual of `F`.  Its divergence vanishes by the Bianchi
identity, which is a first order equation of the kind the curvature estimates start from.  On a
relatively compact part of the chart the coefficients are uniformly smooth and elliptic.

## Main definitions

* `Gauge.CurvatureEstimates.alternator`: the alternating symbol in four indices.
* `Gauge.CurvatureEstimates.dualForm`: the Euclidean dual of an array of two indices.
* `Gauge.CurvatureEstimates.divCoeff`: the coefficients of the divergence equation.

## Main results

* `Gauge.CurvatureEstimates.divEq_of_algebraic`: the divergence equation, in any dimension.
* `Gauge.CurvatureEstimates.exists_isSystem_of_antiSelfDual`: anti-self-dual connections form a
  system.
-/

open scoped ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {β : InvariantBracket V}

/-- The alternating symbol in four indices: the Vandermonde product of the indices, normalised to
one at `(0, 1, 2, 3)`. -/
def alternator (p q i j : Fin 4) : ℝ :=
  ((q : ℕ) - (p : ℕ) : ℝ) * ((i : ℕ) - (p : ℕ)) * ((j : ℕ) - (p : ℕ)) *
    ((i : ℕ) - (q : ℕ)) * ((j : ℕ) - (q : ℕ)) * ((j : ℕ) - (i : ℕ)) / 12

/-- The alternating symbol is invariant under the cycles of its last three indices. -/
theorem alternator_cycle (p q i j : Fin 4) : alternator p i j q = alternator p q i j := by
  unfold alternator
  ring

/-- The Euclidean dual of an array `F` in two indices, half the contraction with the alternating
symbol. -/
def dualForm {W : Type*} [AddCommGroup W] [Module ℝ W] (F : Fin 4 → Fin 4 → W)
    (p q : Fin 4) : W :=
  ∑ i, ∑ j, (alternator p q i j / 2) • F i j

/-- The dual exchanges `01` and `23`, `02` and `31`, `03` and `12`. -/
theorem dualForm_values {W : Type*} [AddCommGroup W] [Module ℝ W]
    {F : Fin 4 → Fin 4 → W} (hF : ∀ i j, F j i = -F i j) :
    dualForm F 0 1 = F 2 3 ∧ dualForm F 0 2 = F 3 1 ∧ dualForm F 0 3 = F 1 2 ∧
      dualForm F 2 3 = F 0 1 ∧ dualForm F 3 1 = F 0 2 ∧ dualForm F 1 2 = F 0 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dualForm, alternator, Fin.sum_univ_four] <;> norm_num <;>
    rw [hF _ _] <;> module

/-- Linear maps commute with the dual. -/
theorem map_dualForm {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (L : W →ₗ[ℝ] W') (F : Fin 4 → Fin 4 → W) (p q : Fin 4) :
    L (dualForm F p q) = dualForm (fun i j => L (F i j)) p q := by
  simp [dualForm]

/-- The coefficients `b_k^pq = ρ⁻¹ H_kj ∂_l(ρ G^jp G^lq)` of the divergence equation. -/
def divCoeff (G H : Fin n → Fin n → Space n → ℝ) (ρ : Space n → ℝ) (k p q : Fin n)
    (x : Space n) : ℝ :=
  ∑ j, ∑ l, (ρ x)⁻¹ * H k j x * pd l (fun y => ρ y * (G j p y * G l q y)) x

/-- The coefficients of the divergence equation are smooth. -/
theorem contDiffOn_divCoeff {W : Set (Space n)} (hW : IsOpen W)
    {G H : Fin n → Fin n → Space n → ℝ} {ρ : Space n → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) W) (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hρ0 : ∀ x ∈ W, ρ x ≠ 0) (k p q : Fin n) :
    ContDiffOn ℝ ∞ (divCoeff G H ρ k p q) W :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
    ((hρ.inv hρ0).mul (hH k j)).mul (contDiffOn_pd hW (hρ.mul ((hG j p).mul (hG l q))) l)

/-- **The divergence equation.**  If `ρ G^pr G^qs F_rs = E^pqij F_ij` for a constant array `E`
which is invariant under the cycles of its last three indices, then `G^il D_l F_ik` is the
combination of the curvature with the coefficients `divCoeff`. -/
theorem divEq_of_algebraic {U : Set (Space n)} (hU : IsOpen U) {a : Fin n → Space n → V}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {G H : Fin n → Fin n → Space n → ℝ} {ρ : Space n → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hsymm : ∀ i j, ∀ x ∈ U, G i j x = G j i x) (hρ0 : ∀ x ∈ U, ρ x ≠ 0)
    (hHG : ∀ x ∈ U, ∀ k p, ∑ j, H k j x * G j p x = if k = p then 1 else 0)
    {E : Fin n → Fin n → Fin n → Fin n → ℝ} (hE : ∀ p q i j, E p i j q = E p q i j)
    (hF : ∀ x ∈ U, ∀ p q, ∑ r, ∑ s, (ρ x * (G p r x * G q s x)) • curv β a r s x =
      ∑ i, ∑ j, E p q i j • curv β a i j x)
    (k : Fin n) {x : Space n} (hx : x ∈ U) :
    ∑ i, ∑ l, G i l x • covD β a l (curv β a i k) x =
      ∑ p, ∑ q, divCoeff G H ρ k p q x • curv β a p q x := by
  have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  have hdR : ∀ {φ : Space n → ℝ}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  have hC : ∀ r s, ContDiffOn ℝ ∞ (curv β a r s) U := fun r s => contDiffOn_curv hU ha r s
  set w : Fin n → Fin n → Fin n → Fin n → Space n → ℝ :=
    fun p q r s y => ρ y * (G p r y * G q s y) with hw
  have hwc : ∀ p q r s, ContDiffOn ℝ ∞ (w p q r s) U :=
    fun p q r s => hρ.mul ((hG p r).mul (hG q s))
  -- the right hand side has vanishing divergence
  have hbianchi : ∀ p, ∑ l, ∑ i, ∑ j, E p l i j • covD β a l (curv β a i j) x = 0 := by
    intro p
    set T : Fin n → Fin n → Fin n → V :=
      fun l i j => E p l i j • covD β a l (curv β a i j) x with hT
    have e1 : ∑ l, ∑ i, ∑ j, T l i j = ∑ l, ∑ i, ∑ j, T i j l := by
      calc ∑ l, ∑ i, ∑ j, T l i j = ∑ j, ∑ l, ∑ i, T l i j := by
            rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
            exact Finset.sum_comm
        _ = _ := rfl
    have e2 : ∑ l, ∑ i, ∑ j, T i j l = ∑ l, ∑ i, ∑ j, T j l i := by
      calc ∑ l, ∑ i, ∑ j, T i j l = ∑ j, ∑ l, ∑ i, T i j l := by
            rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
            exact Finset.sum_comm
        _ = _ := rfl
    have h3 : ∑ l, ∑ i, ∑ j, (T l i j + T i j l + T j l i) = 0 := by
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_
      simp only [hT, hE p l i j]
      rw [show E p j l i = E p l i j from (hE p j l i).symm, ← smul_add, ← smul_add,
        covD_curv_cyclic hU ha hx l i j, smul_zero]
    simp only [Finset.sum_add_distrib, ← e2, ← e1] at h3
    have : (3 : ℝ) • ∑ l, ∑ i, ∑ j, T l i j = 0 := by linear_combination (norm := module) h3
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  -- the divergence of the left hand side
  have hdiv : ∀ p, ∑ l, ∑ r, ∑ s,
      (pd l (w p l r s) x • curv β a r s x + w p l r s x • covD β a l (curv β a r s) x) = 0 := by
    intro p
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (hbianchi p)
    have e : EqOn (fun y => ∑ r, ∑ s, w p l r s y • curv β a r s y)
        (fun y => ∑ i, ∑ j, E p l i j • curv β a i j y) U := fun y hy => hF y hy p l
    have h := covD_congr (β := β) (a := a) hU e hx l
    have hwC : ∀ r s, ContDiffOn ℝ ∞ (fun y => w p l r s y • curv β a r s y) U :=
      fun r s => (hwc p l r s).smul (hC r s)
    have hEC : ∀ i j, ContDiffOn ℝ ∞ (fun y => E p l i j • curv β a i j y) U :=
      fun i j => contDiffOn_const.smul (hC i j)
    rw [covD_sum (f := fun r y => ∑ s, w p l r s y • curv β a r s y) Finset.univ
        (fun r _ => hd (ContDiffOn.sum fun s _ => hwC r s)),
      covD_sum (f := fun i y => ∑ j, E p l i j • curv β a i j y) Finset.univ
        (fun i _ => hd (ContDiffOn.sum fun j _ => hEC i j))] at h
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [covD_sum (β := β) (a := a) _ fun s _ => hd (hwC r s)]
      exact Finset.sum_congr rfl fun s _ => (covD_smul (hdR (hwc p l r s)) (hd (hC r s)) l).symm
    · rw [covD_sum (β := β) (a := a) _ fun j _ => hd (hEC i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [covD_smul (w := fun _ => E p l i j) (hdR contDiffOn_const) (hd (hC i j)), pd_const,
        zero_smul, zero_add]
  -- contract with the Gram matrix
  set Q : Fin n → V := fun r => ∑ l, ∑ s, G l s x • covD β a l (curv β a r s) x with hQ
  have hB : ∀ p, ∑ l, ∑ r, ∑ s, pd l (w p l r s) x • curv β a r s x =
      -(ρ x • ∑ r, G p r x • Q r) := by
    intro p
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (hdiv p))
    simp only [Finset.sum_add_distrib, hQ, hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun r l => ∑ s, (ρ x * (G p r x * G l s x)) •
      covD β a l (curv β a r s) x)]
  have hk : ∑ j, ((ρ x)⁻¹ * H k j x) •
      ∑ l, ∑ r, ∑ s, pd l (w j l r s) x • curv β a r s x = -Q k := by
    simp only [hB, smul_neg, Finset.sum_neg_distrib, smul_smul]
    rw [neg_inj]
    calc ∑ j, ((ρ x)⁻¹ * H k j x * ρ x) • ∑ r, G j r x • Q r
        = ∑ j, ∑ r, (H k j x * G j r x) • Q r := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum, show (ρ x)⁻¹ * H k j x * ρ x = H k j x by
            field_simp [hρ0 x hx]]
          exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _
      _ = ∑ r, (if k = r then (1 : ℝ) else 0) • Q r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_smul, hHG x hx]
      _ = Q k := by simp
  calc ∑ i, ∑ l, G i l x • covD β a l (curv β a i k) x = -Q k := by
        rw [hQ, Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hsymm l i x hx, ← smul_neg, ← covD_neg]
        exact congrArg (fun f => G i l x • covD β a l f x) (funext (curv_swap i k))
    _ = _ := by
        rw [← hk]
        simp only [divCoeff, Finset.smul_sum, Finset.sum_smul, smul_smul]
        refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => ?_)
        refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm

/-- A continuous field of positive definite forms is uniformly positive on compact sets. -/
theorem exists_elliptic_bound {K : Set (Space n)} (hK : IsCompact K)
    {G : Fin n → Fin n → Space n → ℝ} (hG : ∀ i j, ContinuousOn (G i j) K)
    (hpos : ∀ x ∈ K, ∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ l, G i l x * ξ i * ξ l) :
    ∃ μ > 0, ∀ x ∈ K, ∀ ξ : Fin n → ℝ,
      μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ l, G i l x * ξ i * ξ l := by
  set S := K ×ˢ Metric.sphere (0 : Space n) 1
  set q : Space n × Space n → ℝ := fun p => ∑ i, ∑ l, G i l p.1 * p.2 i * p.2 l with hq
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hqc : ContinuousOn q S := continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun l _ =>
      (((hG i l).comp continuousOn_fst fun p hp => hp.1).mul
        ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn).mul
        ((EuclideanSpace.proj l).continuous.comp continuous_snd).continuousOn
  obtain ⟨μ, hμ, hle⟩ : ∃ μ > 0, ∀ p ∈ S, μ ≤ q p := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h hqc
      refine ⟨q p, hpos p.1 hp.1 _ fun h0 => ?_, fun r hr => hmin hr⟩
      exact ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩ (by ext i; exact congrFun h0 i)
  refine ⟨μ, hμ, fun x hx ξ => ?_⟩
  set v : Space n := WithLp.toLp 2 ξ with hv
  rcases eq_or_ne v 0 with h0 | h0
  · have hξ : ξ = 0 := funext fun i => congrArg (fun u : Space n => u i) h0
    simp [hξ]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have h1 := hle (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hn.ne']⟩
    have h2 : q (x, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * ∑ i, ∑ l, G i l x * ξ i * ξ l := by
      simp only [hq, Finset.mul_sum, hv, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h2, le_inv_mul_iff₀ (by positivity)] at h1
    rw [mul_comm, show ∑ i, ξ i ^ 2 = ‖v‖ ^ 2 from (EuclideanSpace.real_norm_sq_eq v).symm]
    exact h1

/-- **Anti-self-dual connections form a system.**  On a chart `W` with inverse Gram matrix `G`,
Gram matrix `H` and volume density `ρ`, a family of connection forms on an open part `U` with
compact closure in `W` which satisfy the equation of anti-self-duality
`ρ G^pr G^qs F_rs = -(dual F)_pq` is a system. -/
theorem exists_isSystem_of_antiSelfDual {W K U : Set (Space 4)} (hW : IsOpen W) (hU : IsOpen U)
    (hK : IsCompact K) (hUK : U ⊆ K) (hKW : K ⊆ W)
    {G H : Fin 4 → Fin 4 → Space 4 → ℝ} {ρ : Space 4 → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) W) (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hρ0 : ∀ x ∈ W, ρ x ≠ 0)
    (hsymm : ∀ i j, ∀ x ∈ W, G i j x = G j i x)
    (hpos : ∀ x ∈ W, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ l, G i l x * ξ i * ξ l)
    (hHG : ∀ x ∈ W, ∀ k p, ∑ j, H k j x * G j p x = if k = p then 1 else 0)
    {a : ι → Fin 4 → Space 4 → V} (ha : ∀ c i, ContDiffOn ℝ ∞ (a c i) U)
    (hASD : ∀ c, ∀ x ∈ U, ∀ p q, ρ x • ∑ r, ∑ s, (G p r x * G q s x) • curv β (a c) r s x =
      -dualForm (fun i j => curv β (a c) i j x) p q) :
    ∃ μ, IsSystem β U (fun _ => G) (fun _ => divCoeff G H ρ) a μ := by
  have hUW := hUK.trans hKW
  obtain ⟨μ, hμ, hell⟩ := exists_elliptic_bound hK (fun i j => (hG i j).continuousOn.mono hKW)
    fun x hx => hpos x (hKW hx)
  refine ⟨μ, hU, ha, fun i l => unifSmooth_of_isCompact hK hUK hKW hW (hG i l),
    fun k p q => unifSmooth_of_isCompact hK hUK hKW hW
      (contDiffOn_divCoeff hW hG hH hρ hρ0 k p q),
    fun _ i l x hx => hsymm i l x (hUW hx), hμ, fun _ x hx => hell x (hUK hx),
    fun c k x hx => ?_⟩
  refine divEq_of_algebraic (E := fun p q i j => -(alternator p q i j / 2)) hU (ha c)
    (fun i j => (hG i j).mono hUW) (hρ.mono hUW) (fun i j y hy => hsymm i j y (hUW hy))
    (fun y hy => hρ0 y (hUW hy)) (fun y hy => hHG y (hUW hy))
    (fun p q i j => by rw [alternator_cycle]) (fun y hy p q => ?_) k hx
  simpa only [Finset.smul_sum, smul_smul, dualForm, neg_smul, Finset.sum_neg_distrib] using
    hASD c y hy p q

end Gauge.CurvatureEstimates

end
