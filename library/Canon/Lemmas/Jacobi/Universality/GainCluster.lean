/-
The gain at a cluster of vertices that are close compared with the radius of the windows.
-/
import Canon.Lemmas.Jacobi.Universality.GainBall
import Canon.Lemmas.Jacobi.Universality.Pointwise
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The gain at a small cluster

If some weight of a closest tree is below the radius `r`, then in a gap `(a, b)` of the weights
below `r` the steps of weight at most `a` form clusters, each hanging from a vertex of weight at
least `b`.  The dilation of a cluster about this vertex, followed along the curve by the legs,
moves every difference inside the cluster by a multiple of itself up to `a / b` times its length,
and it moves no other vertex.  Put in place of one vector of the frame of the tree it shows that
the product of the direction forms is small.

## Main definitions

* `Jacobi.Universality.offset`: the smallest representative of a difference of parameters.
* `Jacobi.Universality.Tree.InCluster`: the vertices joined to a vertex by small steps.

## Main results

* `Jacobi.Universality.Tree.Valid.exists_cluster_column`: the dilation of a cluster.
* `Jacobi.Universality.exists_smallWeight_gain`: the gain.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Universality

open Diagram (knotPosition vertexOf)
open Convergence (pairForm velocity configBasis pair_involutive mem_iff_pair_notMem)

/-! ### Representatives of differences of parameters -/

/-- The representative in `(-π, π]` of a difference of parameters. -/
def offset (d : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos (-Real.pi) d

theorem coe_offset (d : ℝ) : ((offset d : ℝ) : AddCircle (2 * Real.pi)) = d := by
  rw [offset, ← self_sub_toIocDiv_zsmul, AddCircle.coe_sub, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, sub_zero]

theorem abs_offset_le (d : ℝ) : |offset d| ≤ Real.pi := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) d
  rw [Set.mem_Ioc] at h
  exact abs_le.2 ⟨h.1.le, h.2.trans_eq (by ring)⟩

theorem offset_zero : offset 0 = 0 := by
  rw [offset, toIocMod_eq_self]
  exact ⟨neg_neg_of_pos Real.pi_pos, by linarith [Real.pi_pos]⟩

/-- A short representative of a difference measures the distance. -/
theorem circleDist_eq_abs_of_coe_eq {u v x : ℝ}
    (hx : (x : AddCircle (2 * Real.pi)) = ((u - v : ℝ) : AddCircle (2 * Real.pi)))
    (hle : |x| ≤ Real.pi) : circleDist u v = |x| := by
  rw [circleDist, ← hx, AddCircle.norm_coe_eq_abs_iff _ (by positivity)]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

theorem abs_offset (u v : ℝ) : |offset (u - v)| = circleDist u v :=
  (circleDist_eq_abs_of_coe_eq (coe_offset _) (abs_offset_le _)).symm

/-- A parameter moved by the representative gives the same value of a periodic function. -/
theorem periodic_apply_add_offset {A : Type*} {f : ℝ → A}
    (hf : Function.Periodic f (2 * Real.pi)) (u v : ℝ) : f (v + offset (u - v)) = f u := by
  rw [offset, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul,
    show v + (u - v - (toIocDiv Real.two_pi_pos (-Real.pi) (u - v) : ℤ) * (2 * Real.pi)) =
      u + ((-toIocDiv Real.two_pi_pos (-Real.pi) (u - v) : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring]
  exact periodic_apply_add_turns hf u _

/-- Some coordinate is at least half the norm. -/
theorem exists_norm_le_two_mul_abs (x : Space) : ∃ i, ‖x‖ ≤ 2 * |x i| := by
  by_contra! h
  have hsq : ∀ i, x i ^ 2 ≤ (‖x‖ / 2) ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [h i]) 2
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 := h 0
  nlinarith [hsq 0, hsq 1, hsq 2, abs_nonneg (x 0)]

/-- Away from the origin of the dilation a point of the curve and its velocity agree to first
order with small constant. -/
theorem CurveBounds.norm_taylor_sub_le {γ : ℝ → Space} {P : Finset ℝ} {r η C : ℝ}
    (hγ : CurveBounds γ P r η C) (A : ℝ) {L x y : ℝ} (hL : 2 * L ≤ r) (hx : |x| ≤ L)
    (hy : |y| ≤ L) :
    ‖(γ (A + x) - x • deriv γ (A + x)) - (γ (A + y) - y • deriv γ (A + y))‖ ≤
      2 * C * L / r * |x - y| := by
  have h1 : Differentiable ℝ γ := hγ.smooth.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv γ) :=
    (contDiff_infty_iff_deriv.1 hγ.smooth).2.differentiable (by simp)
  have hd : ∀ z, HasDerivAt (fun z => γ (A + z) - z • deriv γ (A + z))
      (-(z • deriv (deriv γ) (A + z))) z := fun z => by
    have e1 := HasDerivAt.comp_const_add A z (h1 (A + z)).hasDerivAt
    have e2 := (hasDerivAt_id z).smul (HasDerivAt.comp_const_add A z (h2 (A + z)).hasDerivAt)
    refine (e1.sub e2).congr_deriv ?_
    simp
  have hbound : ∀ z ∈ Set.Icc (-L) L, ‖-(z • deriv (deriv γ) (A + z))‖ ≤ 2 * C * L / r := by
    intro z hz
    have hzL : |z| ≤ L := abs_le.2 hz
    have hr := r_le_scaleAt P r A
    have h3 : ‖deriv (deriv γ) (A + z)‖ ≤ 2 * C / r := by
      refine (hγ.norm_deriv_deriv_le (v := A) ?_).trans
        (div_le_div_of_nonneg_left (by linarith [hγ.one_le]) hγ.r_pos hr)
      rw [add_sub_cancel_left]
      linarith
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hzL h3 (norm_nonneg _) ((abs_nonneg z).trans hzL)).trans_eq (by ring)
  have h := (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hbound (abs_le.1 hy) (abs_le.1 hx)
  rwa [Real.norm_eq_abs] at h

namespace Tree

variable {t s : ℕ} (S : Tree t s)

/-- The vertices joined to `T` by steps of weight at most `a`. -/
abbrev InCluster (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ) (c : (Fin s → ℝ) × (Fin t → Space))
    (a : ℝ) (T v : Fin t ⊕ Fin s) : Prop :=
  S.Linked (fun z => S.weight γ P r c z ≤ a) T v

variable {S} {a : ℝ} {T v : Fin t ⊕ Fin s}

namespace Valid

variable {γ : ℝ → Space} {P : Finset ℝ} {r η C : ℝ} {c : (Fin s → ℝ) × (Fin t → Space)}

theorem step_le_norm (hc : S.IsClosest γ c) {x y : Fin t ⊕ Fin s} (h : S.index y < S.index x) :
    ‖knotPosition γ c x - knotPosition γ c (S.parent x)‖ ≤
      ‖knotPosition γ c x - knotPosition γ c y‖ :=
  (hc x (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt h)) y x h le_rfl).trans_eq (norm_sub_rev _ _)

variable (hS : S.Valid)

include hS

/-- The weight is at most a multiple of the step. -/
theorem weight_le_step (hγ : CurveBounds γ P r η C) {x : Fin t ⊕ Fin s} (hx : S.index x ≠ 0) :
    S.weight γ P r c x ≤ C * ‖knotPosition γ c x - knotPosition γ c (S.parent x)‖ := by
  rcases x with v | l
  · exact le_mul_of_one_le_left (norm_nonneg _) hγ.one_le
  · exact weight_le_mul_stepLength hS hγ hx

section Cluster

variable (hγ : CurveBounds γ P r η C) (hc : S.IsClosest γ c) {b : ℝ}

include hγ

/-- A small step moves the parameter by at most its size and by at most a multiple of the
difference of the points. -/
theorem anchorParam_step (ha : a < r) {x : Fin t ⊕ Fin s} (hx : S.weight γ P r c x ≤ a) :
    S.index x ≠ 0 ∧ circleDist (c.1 (anchor hS x)) ((c.1 (anchor hS (S.parent x)))) ≤ a ∧
      circleDist (c.1 (anchor hS x)) ((c.1 (anchor hS (S.parent x)))) ≤
        C * ‖knotPosition γ c x - knotPosition γ c (S.parent x)‖ ∧
      ‖knotPosition γ c x - knotPosition γ c (S.parent x)‖ ≤ C * a := by
  have hC := hγ.one_le
  rcases x with v | l
  · refine ⟨fun h0 => by simpa using hS.root_leg _ h0, ?_, ?_, ?_⟩
    · rw [anchor_parent hS (fun h0 => by simpa using hS.root_leg _ h0) rfl, circleDist_self]
      exact (norm_nonneg _).trans hx
    · rw [anchor_parent hS (fun h0 => by simpa using hS.root_leg _ h0) rfl, circleDist_self]
      have := hγ.nonneg
      positivity
    · exact hx.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx) hC)
  · have hr := r_le_scaleAt P r (c.1 l)
    have hx0 : S.index (Sum.inr l) ≠ 0 := fun h0 => by
      simp only [weight, h0, if_true] at hx
      linarith
    obtain ⟨m, hm⟩ := Sum.isRight_iff.1 (hS.parent_leg _ hx0 rfl)
    simp only [weight, hx0, if_false, hm, Sum.elim_inr] at hx
    have hd : circleDist (c.1 l) (c.1 m) ≤ a :=
      (min_le_iff.1 hx).resolve_right fun h => by linarith
    refine ⟨hx0, ?_⟩
    rw [hm, anchor_inr, anchor_inr]
    simp only [knotPosition, Sum.elim_inr]
    refine ⟨hd, ?_, (hγ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hd hγ.nonneg)⟩
    have hl := hγ.long (c.1 l) (c.1 m)
    rwa [min_eq_left (by linarith [hγ.scaleAt_pos (c.1 m)])] at hl

variable (ha : a < r) (hab : a < b) (hT : b ≤ S.weight γ P r c T)

include ha

/-- The parameters and points of a cluster lie within a multiple of `a` of its top. -/
theorem dist_top_le (ha0 : 0 ≤ a) {x : Fin t ⊕ Fin s} (hx : S.InCluster γ P r c a T x) :
    circleDist (c.1 (anchor hS x)) (c.1 (anchor hS T)) ≤ S.index x * a ∧
      ‖knotPosition γ c x - knotPosition γ c T‖ ≤ (t + s : ℕ) * (C * a) := by
  refine ⟨?_, Linked.norm_sub_le hS (mul_nonneg hγ.nonneg ha0) hx fun z _ hz _ _ =>
    (hS.anchorParam_step hγ ha hz).2.2.2⟩
  induction hx with
  | refl =>
    rw [circleDist_self]
    positivity
  | @step x h0 hsmall _ ih =>
    have hn : (S.index (S.parent x) : ℝ) + 1 ≤ S.index x := by
      exact_mod_cast hS.parent_lt x h0
    exact ((circleDist_triangle _ (c.1 (anchor hS (S.parent x))) _).trans
      (add_le_add (hS.anchorParam_step hγ ha hsmall).2.1 ih)).trans (by nlinarith)

include hc

/-- Inside a cluster the parameters are at most a multiple of the differences of the points
apart. -/
theorem anchorParam_dist_le {x y : Fin t ⊕ Fin s}
    (hx : S.InCluster γ P r c a T x) (hy : S.InCluster γ P r c a T y) :
    circleDist (c.1 (anchor hS x)) (c.1 (anchor hS y)) ≤
      C * 3 ^ (S.index x + S.index y) * ‖knotPosition γ c x - knotPosition γ c y‖ := by
  induction h : S.index x + S.index y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    wlog hle : S.index y ≤ S.index x generalizing x y
    · rw [circleDist_comm, norm_sub_rev]
      exact this hy hx (by omega) (le_of_not_ge hle)
    have hC := hγ.nonneg
    rcases hle.eq_or_lt with he | hlt
    · obtain rfl := S.index_injective he
      rw [circleDist_self]
      positivity
    · have hxT : x ≠ T := fun e => by
        have := Linked.index_le hS hy
        rw [← e] at this
        omega
      obtain ⟨-, hsmall, hpar⟩ := (Linked.eq_or hx).resolve_left hxT
      obtain ⟨h0, -, hd, -⟩ := hS.anchorParam_step hγ ha hsmall
      have hstep := step_le_norm hc hlt
      have hidx := hS.parent_lt x h0
      have hih := ih (S.index (S.parent x) + S.index y) (by omega) hpar hy rfl
      have htri := norm_sub_le_norm_sub_add_norm_sub (knotPosition γ c (S.parent x))
        (knotPosition γ c x) (knotPosition γ c y)
      rw [norm_sub_rev (knotPosition γ c (S.parent x)) (knotPosition γ c x)] at htri
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hpow : (3 : ℝ) ^ (S.index (S.parent x) + S.index y) ≤ 3 ^ m :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      set D := ‖knotPosition γ c x - knotPosition γ c y‖
      have hD : 0 ≤ D := norm_nonneg _
      calc circleDist (c.1 (anchor hS x)) (c.1 (anchor hS y))
          ≤ C * D + C * 3 ^ m * (2 * D) := (circleDist_triangle _ _ _).trans
            (add_le_add (hd.trans (mul_le_mul_of_nonneg_left hstep hC)) (hih.trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) (by linarith) (norm_nonneg _)
                (by positivity))))
        _ ≤ C * 3 ^ (m + 1) * D := by
          rw [pow_succ]
          nlinarith [mul_nonneg hC hD]

include hT

omit ha in
/-- A vertex of a cluster is apart from all vertices outside by a multiple of `b`. -/
theorem le_dist_of_not_inCluster (hgap : ∀ v, S.weight γ P r c v ≤ a ∨ b ≤ S.weight γ P r c v)
    {x y : Fin t ⊕ Fin s} (hx : S.InCluster γ P r c a T x)
    (hy : ¬S.InCluster γ P r c a T y) :
    b ≤ C * 3 ^ (S.index x + S.index y) * ‖knotPosition γ c x - knotPosition γ c y‖ := by
  induction h : S.index x + S.index y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    have hC := hγ.nonneg
    set D := ‖knotPosition γ c x - knotPosition γ c y‖
    have hD : 0 ≤ D := norm_nonneg _
    have hne : S.index x ≠ S.index y := fun e => hy (S.index_injective e ▸ hx)
    have hbig : ∀ z, S.index z ≠ 0 → b ≤ S.weight γ P r c z →
        ‖knotPosition γ c z - knotPosition γ c (S.parent z)‖ ≤ D → b ≤ C * 3 ^ n * D := by
      intro z hz hbz hstep
      refine (hbz.trans (hS.weight_le_step hγ hz)).trans ?_
      refine (mul_le_mul_of_nonneg_left hstep hC).trans ?_
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (one_le_pow₀ (by norm_num))) hD
    have hrec : ∀ m : ℕ, ∀ x' y', S.InCluster γ P r c a T x' →
        ¬S.InCluster γ P r c a T y' → S.index x' + S.index y' = m → m < n →
        ‖knotPosition γ c x' - knotPosition γ c y'‖ ≤ 2 * D → b ≤ C * 3 ^ n * D := by
      intro m x' y' hx' hy' hm hmn hd
      refine (ih m hmn hx' hy' hm).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
      have : (3 : ℝ) ^ m * 3 ≤ 3 ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) hmn
      nlinarith [mul_nonneg hC hD,
        mul_nonneg (mul_nonneg hC hD) (pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) m)]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hy0 : S.index y ≠ 0 := by omega
      have hstep : ‖knotPosition γ c y - knotPosition γ c (S.parent y)‖ ≤ D :=
        (step_le_norm hc hlt).trans_eq (norm_sub_rev _ _)
      rcases hgap y with hw | hw
      · refine hrec _ x (S.parent y) hx (fun hp => hy (Linked.step hy0 hw hp)) rfl
          (by have := hS.parent_lt y hy0; omega) ?_
        refine (norm_sub_le_norm_sub_add_norm_sub _ (knotPosition γ c y) _).trans ?_
        rw [two_mul]
        exact add_le_add le_rfl hstep
      · exact hbig y hy0 hw hstep
    · have hx0 : S.index x ≠ 0 := by omega
      have hstep : ‖knotPosition γ c x - knotPosition γ c (S.parent x)‖ ≤ D :=
        step_le_norm hc hlt
      by_cases hxT : x = T
      · exact hbig x hx0 (hxT ▸ hT) hstep
      · refine hrec _ (S.parent x) y ((Linked.eq_or hx).resolve_left hxT).2.2 hy rfl
          (by have := hS.parent_lt x hx0; omega) ?_
        refine (norm_sub_le_norm_sub_add_norm_sub _ (knotPosition γ c x) _).trans ?_
        rw [two_mul, norm_sub_rev (knotPosition γ c (S.parent x))]
        exact add_le_add hstep le_rfl

include hab

/-- **The dilation of a cluster**: it is carried by the cluster, its size at a vertex next to the
top is at least half the weight, and it moves every difference by a multiple of itself up to
`a / b` times the length. -/
theorem exists_cluster_column (hgap : ∀ v, S.weight γ P r c v ≤ a ∨ b ≤ S.weight γ P r c v)
    (hbr : b ≤ r) (haN : 8 * (t + s : ℝ) * a ≤ b) {v₀ : Fin t ⊕ Fin s}
    (hv₀ : S.InCluster γ P r c a T v₀) (hv₀T : v₀ ≠ T) :
    ∃ (w : Convergence.Config t s) (a₀ : HalfEdge (Fin t) (Fin s)),
      (∀ a', configBasis.repr w a' ≠ 0 → a' = a₀ ∨
        S.index (vertexOf a₀) < S.index (vertexOf a') ∨
          vertexOf a' = vertexOf a₀) ∧
      S.weight γ P r c (vertexOf a₀) ≤ 2 * |configBasis.repr w a₀| ∧
      ∀ x y, ∃ l : ℝ, ‖(velocity γ c y w - velocity γ c x w) -
          l • (knotPosition γ c y - knotPosition γ c x)‖ ≤
        4 * C ^ 2 * (t + s : ℝ) * 9 ^ (t + s) * (a / b) *
          ‖knotPosition γ c y - knotPosition γ c x‖ := by
  classical
  set N : ℕ := t + s with hN
  have hNr : (N : ℝ) = t + s := by simp [hN]
  rw [← hNr] at haN ⊢
  set In := S.InCluster γ P r c a T with hIn
  set pos := knotPosition γ c with hpos
  set E := fun x => c.1 (anchor hS x) with hE
  set D : Fin t ⊕ Fin s → ℝ := fun x => offset (E x - E T) with hD
  set ψ : ℝ → Space := Sum.elim (fun v _ => c.2 v)
    (fun A d => γ (c.1 A + d) - d • deriv γ (c.1 A + d)) T with hψ
  have ha0 : 0 ≤ a := by
    obtain ⟨-, hsmall, -⟩ := (Linked.eq_or hv₀).resolve_left hv₀T
    exact (circleDist_nonneg _ _).trans (hS.anchorParam_step hγ ha hsmall).2.1
  have hC := hγ.one_le
  have hb0 : 0 < b := ha0.trans_lt hab
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.zero_lt_of_lt (S.index_lt T)
  set L := (N : ℝ) * a with hL
  have hL0 : 0 ≤ L := by positivity
  have hLr : 8 * L ≤ r := by rw [hL, ← mul_assoc]; exact haN.trans hbr
  have hidx : ∀ x, (S.index x : ℝ) ≤ N := fun x => by exact_mod_cast (S.index_lt x).le
  have hDle : ∀ x, In x → |D x| ≤ L := fun x hx => by
    rw [hD, abs_offset]
    exact (hS.dist_top_le hγ ha ha0 hx).1.trans (mul_le_mul_of_nonneg_right (hidx x) ha0)
  have hposle : ∀ x, In x → ‖pos x - pos T‖ ≤ C * L := fun x hx =>
    (hS.dist_top_le hγ ha ha0 hx).2.trans_eq (by rw [hL]; ring)
  have hDT : D T = 0 := by simp [hD, offset_zero]
  have hψ0 : ψ 0 = pos T := by
    rw [hψ, hpos]
    rcases T with v | A <;> simp [knotPosition]
  have hψle : ∀ p q, |p| ≤ L → |q| ≤ L → ‖ψ p - ψ q‖ ≤ 2 * C * L / r * |p - q| := by
    intro p q hp hq
    rw [hψ]
    rcases T with v | A
    · have := hγ.r_pos
      simp only [Sum.elim_inl, sub_self, norm_zero]
      positivity
    · exact hγ.norm_taylor_sub_le _ (by linarith) hp hq
  set w : Convergence.Config t s :=
    (fun l => if In (Sum.inr l) then D (Sum.inr l) else 0,
      fun v => if In (Sum.inl v) then pos (Sum.inl v) - ψ (D (Sum.inl v)) else 0) with hw
  -- a leg of a cluster hangs from a leg
  have hlegT : ∀ l, In (Sum.inr l) → T.isRight = true := fun l hl => Linked.isRight hS hl rfl
  have hvel : ∀ x, velocity γ c x w = if In x then pos x - ψ (D x) else 0 := by
    rintro (v | l)
    · simp [velocity, hw]
    · by_cases hl : In (Sum.inr l)
      · obtain ⟨A, hA⟩ := Sum.isRight_iff.1 (hlegT l hl)
        simp only [velocity, hw, hl, if_true, Sum.elim_inr, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.proj_apply]
        rw [hψ, hA, Sum.elim_inr, hpos, hD, hE, hA]
        simp only [anchor_inr, knotPosition, Sum.elim_inr]
        rw [periodic_apply_add_offset hγ.periodic, periodic_apply_add_offset hγ.periodic_deriv]
        abel
      · simp [velocity, hw, hl]
  -- a vertex next to the top
  obtain ⟨x₁, hx₁, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x => In x ∧ x ≠ T) S.index
    ⟨v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀, hv₀T⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hmin
  have hpar₁ : S.parent x₁ = T := by
    by_contra hne
    obtain ⟨-, hsmall, hpar⟩ := (Linked.eq_or hx₁.1).resolve_left hx₁.2
    have h0 := (hS.anchorParam_step hγ ha hsmall).1
    have := hS.parent_lt x₁ h0
    have := hmin _ ⟨hpar, hne⟩
    omega
  obtain ⟨a₀, ha₀v, ha₀⟩ : ∃ a₀, vertexOf a₀ = x₁ ∧
      S.weight γ P r c x₁ ≤ 2 * |configBasis.repr w a₀| := by
    rcases x₁ with v | l
    · obtain ⟨i, hi⟩ := exists_norm_le_two_mul_abs (c.2 v - pos T)
      refine ⟨Sum.inl (v, i), rfl, ?_⟩
      have hEv : E (Sum.inl v) = E T := by
        simp only [hE]
        rw [anchor_parent hS (fun h0 => by simpa using hS.root_leg _ h0) rfl, hpar₁]
      have hr : configBasis.repr w (Sum.inl (v, i)) = (c.2 v - pos T) i := by
        simp [configBasis_repr, hw, hx₁.1, hD, hEv, offset_zero, hψ0, hpos, knotPosition]
      rw [hr]
      simpa [weight, hpar₁, hpos] using hi
    · refine ⟨Sum.inr l, rfl, ?_⟩
      obtain ⟨-, hsmall, -⟩ := (Linked.eq_or hx₁.1).resolve_left hx₁.2
      have h0 := (hS.anchorParam_step hγ ha hsmall).1
      obtain ⟨A, hA⟩ := Sum.isRight_iff.1 (hlegT l hx₁.1)
      have hr : configBasis.repr w (Sum.inr l) = offset (c.1 l - c.1 A) := by
        simp [configBasis_repr, hw, hx₁.1, hD, hE, hA]
      rw [hr, abs_offset]
      simp only [weight, h0, if_false, hpar₁, hA, Sum.elim_inr]
      linarith [min_le_left (circleDist (c.1 l) (c.1 A)) (scaleAt P r (c.1 l)),
        circleDist_nonneg (c.1 l) (c.1 A)]
  refine ⟨w, a₀, fun a' ha' => ?_, ha₀v ▸ ha₀, ?_⟩
  · rw [ha₀v]
    have hIn' : In (vertexOf a') ∧ vertexOf a' ≠ T := by
      rcases a' with ⟨v, i⟩ | l
      · have hv : In (Sum.inl v) := by
          by_contra hv
          simp [configBasis_repr, hw, hv] at ha'
        refine ⟨hv, fun e => ha' ?_⟩
        simp only [vertexOf] at e
        subst e
        simp [configBasis_repr, hw, hv, hD, offset_zero, hψ0, hpos]
      · have hl : In (Sum.inr l) := by
          by_contra hl
          simp [configBasis_repr, hw, hl] at ha'
        refine ⟨hl, fun e => ha' ?_⟩
        simp only [vertexOf] at e
        subst e
        simp [configBasis_repr, hw, hl, hD, offset_zero]
    rcases (hmin _ hIn').lt_or_eq with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (S.index_injective h).symm)
  -- the differences
  set G := 4 * C ^ 2 * (N : ℝ) * 9 ^ N * (a / b) with hG
  have h9 : ∀ x y, C * 3 ^ (S.index x + S.index y) ≤ C * 9 ^ N := fun x y => by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by
      have := S.index_lt x
      have := S.index_lt y
      omega)
  have hmixed : ∀ x y, In x → ¬In y → ‖pos x - ψ (D x)‖ ≤ G * ‖pos y - pos x‖ := by
    intro x y hx hy
    have h1 : ‖pos x - ψ (D x)‖ ≤ 2 * C * L := by
      have h2 := hψle (D x) 0 (hDle x hx) (by simpa using hL0)
      rw [hψ0, sub_zero] at h2
      have h3 : 2 * C * L / r * |D x| ≤ C * L := by
        refine (mul_le_mul_of_nonneg_left (hDle x hx) (by positivity [hγ.r_pos])).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hγ.r_pos]
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ C by linarith) hL0)
          (show 0 ≤ r - 2 * L by linarith)]
      calc ‖pos x - ψ (D x)‖ = ‖(pos x - pos T) - (ψ (D x) - pos T)‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ 2 * C * L := (norm_sub_le _ _).trans (by linarith [hposle x hx])
    have h4 : b ≤ C * 9 ^ N * ‖pos y - pos x‖ := by
      rw [norm_sub_rev]
      exact (hS.le_dist_of_not_inCluster hγ hc hT hgap hx hy).trans
        (mul_le_mul_of_nonneg_right (h9 x y) (norm_nonneg _))
    refine h1.trans ?_
    have h5 : G * ‖pos y - pos x‖ = 4 * C * L * ((C * 9 ^ N * ‖pos y - pos x‖) / b) := by
      rw [hG, hL]; ring
    rw [h5]
    have h6 : 1 ≤ C * 9 ^ N * ‖pos y - pos x‖ / b := (one_le_div hb0).2 h4
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ C by linarith) hL0]
  intro x y
  by_cases hx : In x <;> by_cases hy : In y
  · refine ⟨1, ?_⟩
    rw [hvel, hvel, if_pos hx, if_pos hy, one_smul,
      show pos y - ψ (D y) - (pos x - ψ (D x)) - (pos y - pos x) = ψ (D x) - ψ (D y) by abel]
    refine (hψle _ _ (hDle x hx) (hDle y hy)).trans ?_
    have hdd : |D x - D y| = circleDist (E x) (E y) := by
      refine (circleDist_eq_abs_of_coe_eq ?_ ?_).symm
      · simp only [hD, AddCircle.coe_sub, coe_offset]
        abel
      · refine (abs_sub _ _).trans ?_
        linarith [hDle x hx, hDle y hy, hγ.r_le, Real.two_le_pi]
    rw [hdd]
    have h1 : circleDist (E x) (E y) ≤ C * 9 ^ N * ‖pos y - pos x‖ := by
      rw [norm_sub_rev]
      exact (hS.anchorParam_dist_le hγ hc ha hx hy).trans
        (mul_le_mul_of_nonneg_right (h9 x y) (norm_nonneg _))
    have h2 : 2 * C * L / r ≤ 4 * C * (N : ℝ) * (a / b) := by
      rw [show 2 * C * L / r = 2 * C * (N : ℝ) * (a / r) by rw [hL]; ring]
      have : a / r ≤ a / b := div_le_div_of_nonneg_left ha0 hb0 hbr
      have : 0 ≤ a / b := div_nonneg ha0 hb0.le
      have h2C : 0 ≤ 2 * C * (N : ℝ) := by positivity
      nlinarith
    refine (mul_le_mul h2 h1 (circleDist_nonneg _ _) (by positivity)).trans_eq ?_
    rw [hG]; ring
  · refine ⟨0, ?_⟩
    rw [hvel, hvel, if_pos hx, if_neg hy, zero_smul, sub_zero, zero_sub, norm_neg]
    exact hmixed x y hx hy
  · refine ⟨0, ?_⟩
    rw [hvel, hvel, if_neg hx, if_pos hy, zero_smul, sub_zero, sub_zero,
      norm_sub_rev (pos y) (pos x)]
    exact hmixed y x hy hx
  · refine ⟨0, ?_⟩
    rw [hvel, hvel, if_neg hx, if_neg hy, zero_smul, sub_zero, sub_zero, norm_zero]
    positivity

end Cluster

/-- A small vertex lies below the top of a cluster. -/
theorem exists_top (hγ : CurveBounds γ P r η C) {b : ℝ} (ha : a < r)
    (hgap : ∀ v, S.weight γ P r c v ≤ a ∨ b ≤ S.weight γ P r c v) {v : Fin t ⊕ Fin s}
    (hv : S.weight γ P r c v ≤ a) :
    ∃ T, b ≤ S.weight γ P r c T ∧ S.InCluster γ P r c a T v := by
  induction h : S.index v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have h0 := (hS.anchorParam_step hγ ha hv).1
    rcases hgap (S.parent v) with hp | hp
    · obtain ⟨T, hT, hin⟩ := ih _ (h ▸ hS.parent_lt v h0) hp rfl
      exact ⟨T, hT, Linked.step h0 hv hin⟩
    · exact ⟨S.parent v, hp, Linked.step h0 hv Linked.refl⟩

end Valid

end Tree

open Jacobi.Universality.Tree in
/-- **The gain at a small weight.**  The density times the volume of a closest tree is at most a
power of any weight over the radius. -/
theorem exists_smallWeight_gain {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    {E : Finset (HalfEdge (Fin t) (Fin s))} (hE : D.IsEdgeDirection E) (η C : ℝ) :
    ∃ C' β : ℝ, 0 < β ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ), CurveBounds γ P r η C →
      ∀ (S : Tree t s) (c : (Fin s → ℝ) × (Fin t → Space)), S.Valid →
        Function.Injective (knotPosition γ c) → S.IsClosest γ c → ∀ v,
          |D.knotConfigurationDensity E γ c| * S.volume γ P r c ≤
            C' * min 1 (S.weight γ P r c v / r) ^ β := by
  classical
  set Λ := frameConst t s η C
  set k := Fintype.card (HalfEdge (Fin t) (Fin s))
  set K₁ := 4 * C ^ 2 * (t + s : ℝ) * 9 ^ (t + s) with hK₁
  set F : ℝ := (k.factorial : ℝ) * max 1 (max Λ K₁) ^ (2 * k) with hF
  have hF0 : 0 ≤ F := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨F * (1 + 8 * (t + s : ℝ) + 2 * K₁), ((t + s + 1 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  intro γ P r hγ S c hS hinj hc v
  have hone : F ≤ F * (1 + 8 * (t + s : ℝ) + 2 * K₁) :=
    le_mul_of_one_le_right hF0 (by linarith [(by positivity : (0 : ℝ) ≤ 8 * (t + s : ℝ))])
  rcases le_or_gt r (S.weight γ P r c v) with hv | hv
  · rw [min_eq_left ((one_le_div hγ.r_pos).2 hv), Real.one_rpow, mul_one]
    refine (S.abs_density_mul_volume_le hγ D hE hS hinj hc).trans (le_trans ?_ hone)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
      (max_le_max le_rfl (le_max_left _ _)) _) (Nat.cast_nonneg _)
  rw [S.abs_density_mul_volume hγ D hE hS hinj, min_eq_right ((div_lt_one hγ.r_pos).2 hv).le]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans ?_
  set y := fun h => knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)
  set Lm := fun h => ((velocity γ c (vertexOf (D.pair h)) - velocity γ c (vertexOf h) :
    Convergence.Config t s →L[ℝ] Space) : Convergence.Config t s →ₗ[ℝ] Space)
  set Pq := pairForm (pair_involutive D) (mem_iff_pair_notMem hE) y Lm with hPq
  set q := S.frame hS γ P r η c with hqdef
  have hq : ∀ a a', configBasis.repr (q a) a' ≠ 0 →
      a' = a ∨ S.index (vertexOf a) < S.index (vertexOf a') := fun a a' h =>
    or_iff_not_imp_left.2 fun hne => not_le.1 fun hle => h (frame_repr_eq_zero hS hne hle)
  have hdiag : ∀ a, configBasis.repr (q a) a = S.weight γ P r c (vertexOf a) :=
    frame_repr_self hS
  have htri := pairForm_triangular (pair_involutive D) (mem_iff_pair_notMem hE) y Lm configBasis
    (fun h => S.index (vertexOf h)) q hq
  have hpos := weight_pos hS hγ hinj v
  obtain ⟨a, hma, hbr, hgap⟩ := exists_gap (S.weight γ P r c) hpos hv.le (N := t + s + 1)
    (by simp)
  set ρ := (r / S.weight γ P r c v) ^ ((t + s + 1 : ℕ) : ℝ)⁻¹ with hρ
  have hρ1 : 1 < ρ := Real.one_lt_rpow ((one_lt_div hpos).2 hv) (by positivity)
  have hab : a < a * ρ := lt_mul_of_one_lt_right (hpos.trans_le hma) hρ1
  have hratio : (S.weight γ P r c v / r) ^ ((t + s + 1 : ℕ) : ℝ)⁻¹ = a / (a * ρ) := by
    rw [div_mul_cancel_left₀ (hpos.trans_le hma).ne', hρ,
      ← Real.inv_rpow (div_pos hγ.r_pos hpos).le, inv_div]
  rw [hratio]
  set b := a * ρ
  have ha0 : 0 < a := hpos.trans_le hma
  have hb0 : 0 < b := ha0.trans hab
  have hab0 : 0 ≤ a / b := (div_pos ha0 hb0).le
  have hbase : ∀ w, (∀ h a, ∃ l : ℝ, ‖Lm h (w a) - l • y h‖ ≤ max Λ K₁ * ‖y h‖) →
      |Pq w| ≤ F := fun w hw => abs_pairForm_le _ _ hw
  have hq' : ∀ h a, ∃ l : ℝ, ‖Lm h (q a) - l • y h‖ ≤ max Λ K₁ * ‖y h‖ := fun h a => by
    refine ⟨0, ?_⟩
    simp only [Lm, y, hqdef, ContinuousLinearMap.coe_coe, sub_apply,
      velocity_frame, zero_smul, sub_zero]
    exact (norm_frameVel_sub_le hS hγ hinj hc a _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  by_cases haN : 8 * (t + s : ℝ) * a ≤ b
  swap
  · have h8 : 1 ≤ 8 * (t + s : ℝ) * (a / b) := by
      rw [mul_div_assoc', one_le_div hb0]
      linarith [not_le.1 haN]
    calc |Pq q| ≤ F := hbase q hq'
      _ ≤ F * (8 * (t + s : ℝ) * (a / b)) := le_mul_of_one_le_right hF0 h8
      _ ≤ F * (1 + 8 * (t + s : ℝ) + 2 * K₁) * (a / b) := by
        nlinarith [mul_nonneg (mul_nonneg hF0 hK₁0) hab0, mul_nonneg hF0 hab0]
  have ha : a < r := hab.trans_le hbr
  obtain ⟨T, hT, hin⟩ := hS.exists_top hγ ha hgap hma
  have hvT : v ≠ T := fun e => by subst e; linarith
  obtain ⟨w, a₀, hwtri, hwdiag, hwbound⟩ :=
    hS.exists_cluster_column hγ hc ha hab hT hgap hbr haN hin hvT
  set q' := Function.update q a₀ w with hq'def
  set idx' := fun h : HalfEdge (Fin t) (Fin s) =>
    2 * S.index (vertexOf h) + if h = a₀ then 0 else 1
  have htri' := pairForm_triangular (pair_involutive D) (mem_iff_pair_notMem hE) y Lm configBasis
    idx' q' fun h h' hne => by
      by_cases hh : h = a₀
      · subst hh
        rw [hq'def, Function.update_self] at hne
        refine or_iff_not_imp_left.2 fun hh' => ?_
        rcases hwtri h' hne with h1 | h1 | h1
        · exact absurd h1 hh'
        · simp only [idx', if_pos, if_neg hh']
          omega
        · simp only [idx', if_pos, if_neg hh', h1]
          omega
      · rw [hq'def, Function.update_of_ne hh] at hne
        refine (hq h h' hne).imp_right fun h1 => ?_
        simp only [idx', if_neg hh]
        split_ifs <;> omega
  set d := configBasis.repr w a₀
  set d₀ := S.weight γ P r c (vertexOf a₀)
  have hprod : Pq q * d = d₀ * Pq q' := by
    rw [htri, htri', ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
      ← Finset.mul_prod_erase _ (fun h => configBasis.repr (q' h) h) (Finset.mem_univ a₀)]
    have he : ∏ h ∈ Finset.univ.erase a₀, configBasis.repr (q' h) h =
        ∏ h ∈ Finset.univ.erase a₀, configBasis.repr (q h) h :=
      Finset.prod_congr rfl fun h hh => by
        rw [hq'def, Function.update_of_ne (Finset.mem_erase.1 hh).1]
    rw [he, hq'def, Function.update_self, hdiag a₀]
    ring
  have hwv : ∀ h, ∃ l : ℝ, ‖Lm h w - l • y h‖ ≤ K₁ * (a / b) * ‖y h‖ := fun h => hwbound _ _
  have hmain : |Pq q'| ≤ F * (K₁ * (a / b)) := by
    refine abs_pairForm_le_of_column _ _ (fun h b' => ?_) (by positivity) a₀ fun h => ?_
    · by_cases hb : b' = a₀
      · subst hb
        obtain ⟨l, hl⟩ := hwv h
        refine ⟨l, ?_⟩
        rw [hq'def, Function.update_self]
        refine hl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (mul_le_of_le_one_right hK₁0 ((div_le_one hb0).2 hab.le)).trans (le_max_right _ _)
      · rw [hq'def, Function.update_of_ne hb]
        exact hq' h b'
    · rw [hq'def, Function.update_self]
      exact hwv h
  have hle : |Pq q| ≤ 2 * |Pq q'| := by
    have hpos' := weight_pos hS hγ hinj (vertexOf a₀)
    refine le_of_mul_le_mul_left ?_ hpos'
    calc d₀ * |Pq q| ≤ 2 * |d| * |Pq q| := by gcongr
      _ = 2 * |d₀ * Pq q'| := by rw [← hprod, abs_mul]; ring
      _ = d₀ * (2 * |Pq q'|) := by rw [abs_mul, abs_of_pos hpos']; ring
  calc |Pq q| ≤ 2 * (F * (K₁ * (a / b))) := hle.trans (by linarith)
    _ ≤ F * (1 + 8 * (t + s : ℝ) + 2 * K₁) * (a / b) := by
      have : 0 ≤ F * (8 * (t + s : ℝ)) * (a / b) := by positivity
      have : 0 ≤ F * (a / b) := by positivity
      linarith

end Jacobi.Universality

end
