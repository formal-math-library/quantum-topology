/-
The second order equations satisfied by the covariant derivatives of the curvature.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Terms

/-!
# The equations for the covariant derivatives of the curvature

A connection whose curvature satisfies the Bianchi identity and a divergence equation
`G^il D_l F_ik = b_k^pq F_pq`, such as an anti-self-dual connection for the metric with inverse
matrix `G`, satisfies for every `k` an equation `G^il D_l D_i (D^k F) = Top k`.

## Main definitions

* `Gauge.CurvatureEstimates.covLap`, `Gauge.CurvatureEstimates.lap`: the operators
  `G^il D_l D_i` and `G^il ∂_l ∂_i`.
* `Gauge.CurvatureEstimates.IsSystem`: a family of such connections with uniformly bounded
  coefficients and uniformly elliptic `G`.

## Main results

* `Gauge.CurvatureEstimates.IsSystem.top_covLap`: the equations.
* `Gauge.CurvatureEstimates.lap_covNormSq`: the resulting formula for `G^il ∂_l ∂_i |D^k F|²`.
-/

open scoped ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator `G^il D_l D_i` on sections. -/
def covLap (β : InvariantBracket V) (G : Fin n → Fin n → Space n → ℝ) (a : Fin n → Space n → V)
    (f : Space n → V) (x : Space n) : V :=
  ∑ i, ∑ l, G i l x • covD β a l (covD β a i f) x

/-- The operator `G^il ∂_l ∂_i` on functions. -/
def lap (G : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, ∑ l, G i l x * pd l (pd i f) x

/-- A family of connection forms on `U` which satisfy `G^il D_l F_ik = b_k^pq F_pq`, for
coefficients with uniformly bounded derivatives, `G` symmetric and elliptic with constant
`μ`. -/
structure IsSystem (β : InvariantBracket V) (U : Set (Space n))
    (G : ι → Fin n → Fin n → Space n → ℝ) (b : ι → Fin n → Fin n → Fin n → Space n → ℝ)
    (a : ι → Fin n → Space n → V) (μ : ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The connection forms are smooth. -/
  smooth : ∀ c i, ContDiffOn ℝ ∞ (a c i) U
  /-- The second order coefficients have uniformly bounded derivatives. -/
  unifG : ∀ i l, UnifSmooth U fun c => G c i l
  /-- The coefficients of the divergence have uniformly bounded derivatives. -/
  unifb : ∀ k p q, UnifSmooth U fun c => b c k p q
  /-- The second order coefficients are symmetric. -/
  symm : ∀ c i l, ∀ x ∈ U, G c i l x = G c l i x
  /-- The ellipticity constant is positive. -/
  pos : 0 < μ
  /-- The second order coefficients are uniformly elliptic. -/
  elliptic : ∀ c, ∀ x ∈ U, ∀ ξ : Fin n → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ l, G c i l x * ξ i * ξ l
  /-- The divergence equation. -/
  divEq : ∀ c k, ∀ x ∈ U, ∑ i, ∑ l, G c i l x • covD β (a c) l (curv β (a c) i k) x =
    ∑ p, ∑ q, b c k p q x • curv β (a c) p q x

variable {β : InvariantBracket V} {U : Set (Space n)} {G : ι → Fin n → Fin n → Space n → ℝ}
  {b : ι → Fin n → Fin n → Fin n → Space n → ℝ} {a : ι → Fin n → Space n → V} {μ : ℝ}

/-- A component of a pair of indices. -/
theorem covTensor_pair (a : Fin n → Space n → V) (p q : Fin n) :
    covTensor β a 0 ![p, q] = curv β a p q := by
  simp [covTensor]

/-- The covariant derivative of a curvature component is a component of the first tensor. -/
theorem covTensor_triple (a : Fin n → Space n → V) (l p q : Fin n) :
    covTensor β a 1 (Fin.cons l ![p, q]) = covD β a l (curv β a p q) := by
  funext x
  rw [covTensor_cons, covTensor_pair]

/-- The curvature as an expression. -/
theorem lower_curv (p q : Fin n) (k : ℕ) : Lower U β a k fun c => curv β (a c) p q :=
  .congr (fun c x _ => by rw [covTensor_pair]) (.term (Nat.zero_le k) ![p, q])

namespace IsSystem

variable (hs : IsSystem β U G b a μ)
include hs

/-- Sums over the coefficients `G` are smooth. -/
theorem contDiffOn_term (c : ι) {f : Space n → V} (hf : ContDiffOn ℝ ∞ f U) (i l : Fin n) :
    ContDiffOn ℝ ∞ (fun x => G c i l x • f x) U :=
  ((hs.unifG i l).1 c).smul hf

/-- The equation for the curvature. -/
theorem top_covLap_zero (j k : Fin n) :
    Top U β a 0 fun c => covLap β (G c) (a c) (curv β (a c) j k) := by
  have hU := hs.isOpen
  have hF : ∀ c p q, ContDiffOn ℝ ∞ (curv β (a c) p q) U :=
    fun c p q => contDiffOn_curv hU (hs.smooth c) p q
  have hD : ∀ c l p q, ContDiffOn ℝ ∞ (covD β (a c) l (curv β (a c) p q)) U :=
    fun c l p q => contDiffOn_covD hU (hs.smooth c) (hF c p q) l
  -- the divergence `-b F` differentiated in the direction `j`, for the second index `k`
  have key : ∀ j k : Fin n, Top U β a 0 fun c x =>
      ∑ i, ∑ l, G c i l x • covD β (a c) l (covD β (a c) j (curv β (a c) k i)) x := by
    intro j k
    have h1 : Top U β a 0 fun c x =>
        ∑ i, ∑ l, G c i l x • β.toCLM (curv β (a c) l j x) (curv β (a c) k i x) :=
      Top.sum _ fun i _ => Top.sum _ fun l _ =>
        .base (show Lower U β a 0 _ from
          .coeff (hs.unifG i l) (.bracket (lower_curv l j 0) (lower_curv k i 0)))
    have h2 : Top U β a 0 fun c x =>
        ∑ i, ∑ l, -pd j (G c i l) x • covD β (a c) l (curv β (a c) k i) x :=
      Top.sum _ fun i _ => Top.sum _ fun l _ => by
        refine .congr (fun c x _ => ?_)
          (.top (w := fun c x => -pd j (G c i l) x) ((hs.unifG i l).pd hU j).neg
            (Fin.cons l ![k, i]))
        rw [covTensor_triple]
    have h3 : Top U β a 0 fun c => covD β (a c) j
        (fun y => ∑ p, ∑ q, (b c k p q y • -curv β (a c) p q y)) := by
      have hlow : Lower U β a 0 fun c y => ∑ p, ∑ q, (b c k p q y • -curv β (a c) p q y) :=
        Lower.sum _ fun p _ => Lower.sum _ fun q _ =>
          .coeff (hs.unifb k p q) (lower_curv p q 0).neg
      refine .congr (fun c x hx => ?_) (Top.sum Finset.univ fun p _ =>
        Top.sum Finset.univ fun q _ =>
          Top.add (.base (show Lower U β a 0 _ from
            .coeff ((hs.unifb k p q).pd hU j) (lower_curv p q 0).neg))
            (.top (w := fun c x => -b c k p q x) (hs.unifb k p q).neg (Fin.cons j ![p, q])))
      have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
        fun hφ => differentiableAt_of_contDiffOn hU hφ hx
      have hbF : ∀ p q, ContDiffOn ℝ ∞ (fun y => b c k p q y • -curv β (a c) p q y) U :=
        fun p q => ((hs.unifb k p q).1 c).smul (hF c p q).neg
      rw [covD_sum _ fun p _ => hd (ContDiffOn.sum fun q _ => hbF p q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [covD_sum (β := β) (a := a c) _ fun q _ => hd (hbF p q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [covD_smul (f := fun y => -curv β (a c) p q y)
        (differentiableAt_of_contDiffOn hU ((hs.unifb k p q).1 c) hx) (hd (hF c p q).neg),
        covD_neg, covTensor_triple, neg_smul, smul_neg, smul_neg]
    refine .congr (fun c x hx => ?_) (h1.add (h2.add h3))
    have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
      fun hφ => differentiableAt_of_contDiffOn hU hφ hx
    have e : EqOn (fun y => ∑ p, ∑ q, b c k p q y • -curv β (a c) p q y)
        (fun y => ∑ i, ∑ l, G c i l y • covD β (a c) l (curv β (a c) k i) y) U := by
      intro y hy
      have hk : ∀ i l, covD β (a c) l (curv β (a c) k i) y =
          -covD β (a c) l (curv β (a c) i k) y := by
        intro i l
        rw [← covD_neg]
        exact congrArg (fun f => covD β (a c) l f y) (funext (curv_swap k i))
      simp only [hk, smul_neg, Finset.sum_neg_distrib, hs.divEq c k y hy]
    show _ + (_ + covD β (a c) j _ x) = _
    rw [covD_congr hU e hx, covD_sum _ fun i _ => hd (ContDiffOn.sum fun l _ =>
      hs.contDiffOn_term c (hD c l k i) i l), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covD_sum (β := β) (a := a c) _ fun l _ => hd (hs.contDiffOn_term c (hD c l k i) i l),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [covD_smul (differentiableAt_of_contDiffOn hU ((hs.unifG i l).1 c) hx) (hd (hD c l k i)),
      covD_comm hU (hs.smooth c) (hF c k i) hx l j, smul_add, neg_smul]
    abel
  refine .congr (fun c x hx => ?_) (Top.add (key j k).neg (key k j))
  show _ + _ = covLap β (G c) (a c) (curv β (a c) j k) x
  rw [covLap, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : EqOn (covD β (a c) i (curv β (a c) j k))
      (fun y => -(covD β (a c) j (curv β (a c) k i) y + covD β (a c) k (curv β (a c) i j) y)) U :=
    fun y hy => eq_neg_of_add_eq_zero_left
      ((add_assoc _ _ _).symm.trans (covD_curv_cyclic hU (hs.smooth c) hy i j k))
  have hswap : covD β (a c) k (curv β (a c) i j) = fun y => -covD β (a c) k (curv β (a c) j i) y :=
    funext fun y => by
      rw [← covD_neg]
      exact congrArg (fun f => covD β (a c) k f y) (funext (curv_swap i j))
  rw [covD_congr hU e hx, covD_neg, covD_add
    (differentiableAt_of_contDiffOn hU (hD c j k i) hx)
    (differentiableAt_of_contDiffOn hU (hD c k i j) hx), hswap, covD_neg, neg_add, neg_neg,
    smul_add, smul_neg]

/-- The equation for the covariant derivative of order `k` of the curvature. -/
theorem top_covLap : ∀ (k : ℕ) (I : Fin (k + 2) → Fin n),
    Top U β a k fun c => covLap β (G c) (a c) (covTensor β (a c) k I)
  | 0, I => hs.top_covLap_zero (I 0) (I 1)
  | k + 1, I => by
    have hU := hs.isOpen
    obtain ⟨m, J, rfl⟩ : ∃ m J, I = Fin.cons m J := ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    have hT : ∀ c, ContDiffOn ℝ ∞ (covTensor β (a c) k J) U :=
      fun c => contDiffOn_covTensor hU (hs.smooth c) k J
    have hD : ∀ c i, ContDiffOn ℝ ∞ (covD β (a c) i (covTensor β (a c) k J)) U :=
      fun c i => contDiffOn_covD hU (hs.smooth c) (hT c) i
    have hDD : ∀ c l i, ContDiffOn ℝ ∞ (covD β (a c) l (covD β (a c) i (covTensor β (a c) k J))) U :=
      fun c l i => contDiffOn_covD hU (hs.smooth c) (hD c i) l
    -- the terms from commuting the derivatives
    have h1 : Top U β a (k + 1) fun c x => ∑ i, ∑ l, G c i l x •
        (β.toCLM (curv β (a c) l m x) (covTensor β (a c) (k + 1) (Fin.cons i J) x) +
          covD β (a c) l (fun y => β.toCLM (curv β (a c) i m y) (covTensor β (a c) k J y)) x) :=
      Top.sum _ fun i _ => Top.sum _ fun l _ => .base (show Lin U β a k _ from
        .coeff (hs.unifG i l) (.add (.bracket (lower_curv l m k) (.top (Fin.cons i J)))
          ((Lower.bracket (lower_curv i m k) (.term le_rfl J)).exists_lin_covD hU hs.smooth l)))
    have h2 : Top U β a (k + 1) fun c x => ∑ i, ∑ l, -pd m (G c i l) x •
        covTensor β (a c) (k + 1 + 1) (Fin.cons l (Fin.cons i J)) x :=
      Top.sum _ fun i _ => Top.sum _ fun l _ => .top
        ((hs.unifG i l).pd hU m).neg _
    refine .congr (fun c x hx => ?_) (h1.add (h2.add ((top_covLap k J).covD hU hs.smooth m)))
    have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
      fun hφ => differentiableAt_of_contDiffOn hU hφ hx
    have hJ : covTensor β (a c) (k + 1) (Fin.cons m J) =
        covD β (a c) m (covTensor β (a c) k J) := funext fun y => by rw [covTensor_cons]
    show _ + (_ + covD β (a c) m (fun y => covLap β (G c) (a c) (covTensor β (a c) k J) y) x) =
      covLap β (G c) (a c) (covTensor β (a c) (k + 1) (Fin.cons m J)) x
    simp only [covLap, hJ, covTensor_cons]
    rw [covD_sum _ fun i _ => hd (ContDiffOn.sum fun l _ => hs.contDiffOn_term c (hDD c l i) i l),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covD_sum (β := β) (a := a c) _ fun l _ => hd (hs.contDiffOn_term c (hDD c l i) i l),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : EqOn (covD β (a c) i (covD β (a c) m (covTensor β (a c) k J)))
        (fun y => covD β (a c) m (covD β (a c) i (covTensor β (a c) k J)) y +
          β.toCLM (curv β (a c) i m y) (covTensor β (a c) k J y)) U :=
      fun y hy => covD_comm hU (hs.smooth c) (hT c) hy i m
    rw [covD_smul (differentiableAt_of_contDiffOn hU ((hs.unifG i l).1 c) hx) (hd (hDD c l i)),
      covD_congr hU e hx, covD_add (hd (contDiffOn_covD hU (hs.smooth c) (hD c i) m))
        (hd (contDiffOn_bracket (contDiffOn_curv hU (hs.smooth c) i m) (hT c))),
      covD_comm hU (hs.smooth c) (hD c i) hx l m]
    simp only [smul_add, neg_smul]
    abel

end IsSystem

variable {a : Fin n → Space n → V} {G : Fin n → Fin n → Space n → ℝ}

/-- The operator `G^il ∂_l ∂_i` on the squared norm of a section. -/
theorem lap_inner_self (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {f : Space n → V}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) :
    lap G (fun y => ‖f y‖ ^ 2) x =
      2 * ∑ i, ∑ l, G i l x * ⟪covD β a i f x, covD β a l f x⟫ + 2 * ⟪covLap β G a f x, f x⟫ := by
  have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → ∀ {y}, y ∈ U → DifferentiableAt ℝ φ y :=
    fun hφ _ hy => differentiableAt_of_contDiffOn hU hφ hy
  have h1 : ∀ i, EqOn (pd i fun y => ‖f y‖ ^ 2)
      (fun y => ⟪covD β a i f y, f y⟫ + ⟪f y, covD β a i f y⟫) U := by
    intro i y hy
    simp only [← real_inner_self_eq_norm_sq]
    exact pd_inner (hd hf hy) (hd hf hy) i
  simp only [lap, covLap, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hi := hd (contDiffOn_covD (β := β) hU ha hf i) hx
  rw [pd_congr hU (h1 i) hx,
    pd_add (hi.inner ℝ (hd hf hx)) ((hd hf hx).inner ℝ hi),
    pd_inner (β := β) (a := a) hi (hd hf hx), pd_inner (β := β) (a := a) (hd hf hx) hi,
    real_inner_smul_left, real_inner_comm (covD β a i f x) (covD β a l f x),
    real_inner_comm (covD β a l (covD β a i f) x) (f x)]
  ring

/-- The operator `G^il ∂_l ∂_i` on the squared norm of the tensor of order `k`. -/
theorem lap_covNormSq (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (k : ℕ) {x : Space n}
    (hx : x ∈ U) :
    lap G (covNormSq β a k) x = ∑ I, (2 * ∑ i, ∑ l, G i l x *
        ⟪covD β a i (covTensor β a k I) x, covD β a l (covTensor β a k I) x⟫ +
      2 * ⟪covLap β G a (covTensor β a k I) x, covTensor β a k I x⟫) := by
  have hT : ∀ I : Fin (k + 2) → Fin n, ContDiffOn ℝ ∞ (fun y => ‖covTensor β a k I y‖ ^ 2) U :=
    fun I => (contDiffOn_covTensor hU ha k I).norm_sq ℝ
  simp only [← lap_inner_self hU ha (contDiffOn_covTensor hU ha k _) hx, lap,
    Finset.sum_comm (γ := Fin (k + 2) → Fin n)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h1 : EqOn (pd i (covNormSq β a k))
      (fun y => ∑ I, pd i (fun z => ‖covTensor β a k I z‖ ^ 2) y) U :=
    fun y hy => pd_sum Finset.univ (fun I _ => differentiableAt_of_contDiffOn hU (hT I) hy) i
  rw [pd_congr hU h1 hx,
    pd_sum Finset.univ fun I _ => differentiableAt_of_contDiffOn hU (contDiffOn_pd hU (hT I) i) hx]

/-- A quadratic form bounded below on scalars is bounded below on tuples of vectors. -/
theorem mul_sum_norm_sq_le [FiniteDimensional ℝ V] {H : Fin n → Fin n → ℝ} {μ : ℝ}
    (h : ∀ ξ : Fin n → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ l, H i l * ξ i * ξ l) (p : Fin n → V) :
    μ * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ l, H i l * ⟪p i, p l⟫ := by
  set e := stdOrthonormalBasis ℝ V
  set q : Fin n → Fin (Module.finrank ℝ V) → ℝ := fun i j => ⟪p i, e j⟫
  have h1 : ∀ i l, ⟪p i, p l⟫ = ∑ j, q i j * q l j := fun i l => by
    rw [← e.sum_inner_mul_inner (p i) (p l)]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (p l) (e j)]
  have h2 : ∀ i, ‖p i‖ ^ 2 = ∑ j, q i j ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq, h1]
    exact Finset.sum_congr rfl fun j _ => (pow_two _).symm
  calc μ * ∑ i, ‖p i‖ ^ 2 = ∑ j, μ * ∑ i, q i j ^ 2 := by
        simp only [h2, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ j, ∑ i, ∑ l, H i l * q i j * q l j := Finset.sum_le_sum fun j _ => h _
    _ = _ := by
        simp only [h1, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The sum of the squares of the derivatives of the tensor of order `k` is the squared norm of
the tensor of order `k + 1`. -/
theorem sum_norm_covD_sq (k : ℕ) (x : Space n) :
    ∑ I, ∑ i, ‖covD β a i (covTensor β a k I) x‖ ^ 2 = covNormSq β a (k + 1) x := by
  rw [covNormSq, ← (Fin.consEquiv fun _ : Fin (k + 1 + 2) => Fin n).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ =>
    congrArg (fun f => ‖f x‖ ^ 2) (covTensor_cons (β := β) (a := a) k i I).symm

end Gauge.CurvatureEstimates
