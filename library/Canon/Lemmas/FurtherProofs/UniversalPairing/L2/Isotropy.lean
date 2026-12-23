/-
The pairing of square summable vectors which are limits of vectors in isotropic subspaces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cut
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Isotropy in the limit

Let `P` be a group with finite quotients `G k`.  A chain `c` with coefficients in `P` gives a
pairing of families of functions on `P`, and one of families of functions on each `G k`.

## Main definitions

* `Canon.ProfiniteBoundary.pairing f c a b`: the pairing along a homomorphism `f`.
* `Canon.ProfiniteBoundary.length a`: the length of a square summable function.

## Main results

* `Canon.ProfiniteBoundary.pairing_indicator_eq_zero`: if the subspaces of families of functions on
  the quotients are isotropic and their projections are local, then limits of vectors close to them
  are orthogonal over every union of classes.
-/

open Filter

noncomputable section

namespace Canon.ProfiniteBoundary

variable {P M : Type*} [Group P]

/-- The pairing of two families of functions on a group `G` given by a chain with coefficients in
`P` and a homomorphism `P → G`. -/
def pairing {G : Type*} [Group G] (f : P →* G) (c : M × M × P →₀ ℝ) (a b : M × G → ℝ) : ℝ :=
  c.sum fun t r => r * ∑' x, a (t.1, x) * b (t.2.1, x * f t.2.2)

/-- The length of a square summable function. -/
def length {U : Type*} (a : U → ℝ) : ℝ :=
  √(∑' x, a x ^ 2)

section Length

variable {U V : Type*} {a b : U → ℝ}

theorem memℓp_of_summable_sq (ha : Summable fun x => a x ^ 2) : Memℓp a 2 :=
  memℓp_gen (by simpa using ha)

theorem norm_eq_length (ha : Summable fun x => a x ^ 2) :
    ‖(⟨a, memℓp_of_summable_sq ha⟩ : lp (fun _ : U => ℝ) 2)‖ = length a := by
  rw [length, eq_comm, Real.sqrt_eq_iff_mul_self_eq (tsum_nonneg fun _ => sq_nonneg _)
    (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm, lp.inner_eq_tsum]
  simp [sq]

theorem length_nonneg (a : U → ℝ) : 0 ≤ length a :=
  Real.sqrt_nonneg _

/-- The Cauchy–Schwarz inequality for square summable functions. -/
theorem abs_tsum_mul_le (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2) :
    Summable (fun x => a x * b x) ∧ |∑' x, a x * b x| ≤ length a * length b := by
  have hs := lp.hasSum_inner (𝕜 := ℝ)
    (⟨b, memℓp_of_summable_sq hb⟩ : lp (fun _ : U => ℝ) 2) ⟨a, memℓp_of_summable_sq ha⟩
  simp only [RCLike.inner_apply, conj_trivial] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, ← norm_eq_length ha, ← norm_eq_length hb, mul_comm]
  exact abs_real_inner_le_norm _ _

theorem summable_sq_sub (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2) :
    Summable fun x => (a - b) x ^ 2 := by
  have h := ((memℓp_of_summable_sq ha).sub (memℓp_of_summable_sq hb)).summable (by norm_num)
  simpa using h

/-- The triangle inequality. -/
theorem length_sub_le (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2) :
    length (a - b) ≤ length a + length b := by
  rw [← norm_eq_length ha, ← norm_eq_length hb, ← norm_eq_length (summable_sq_sub ha hb)]
  exact norm_sub_le (⟨a, memℓp_of_summable_sq ha⟩ : lp (fun _ : U => ℝ) 2) ⟨b, _⟩

/-- Restriction along an injective map makes a function shorter. -/
theorem length_comp_le (ha : Summable fun x => a x ^ 2) {i : V → U} (hi : i.Injective) :
    length (a ∘ i) ≤ length a :=
  Real.sqrt_le_sqrt (tsum_comp_le_tsum_of_inj ha (fun _ => sq_nonneg _) hi)

/-- A pointwise smaller function is shorter. -/
theorem length_mono (hb : Summable fun x => b x ^ 2) (h : ∀ x, |a x| ≤ |b x|) :
    length a ≤ length b :=
  Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun x => sq_le_sq.2 (h x))
    (hb.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => sq_le_sq.2 (h x)) hb)

end Length

section Pairing

variable {G : Type*} [Group G] (f : P →* G) (c : M × M × P →₀ ℝ) {a a' b b' : M × G → ℝ}

theorem injective_mk_mul (m : M) (g : G) : (fun x : G => (m, x * g)).Injective :=
  fun _ _ h => mul_right_cancel (Prod.mk.inj h).2

theorem summable_pairing (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2)
    (t : M × M × P) : Summable fun x => a (t.1, x) * b (t.2.1, x * f t.2.2) :=
  (abs_tsum_mul_le (a := fun x => a (t.1, x)) (b := fun x => b (t.2.1, x * f t.2.2))
    (ha.comp_injective (Prod.mk_right_injective t.1))
    (hb.comp_injective (injective_mk_mul t.2.1 (f t.2.2)))).1

/-- The pairing is bounded. -/
theorem abs_pairing_le (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2) :
    |pairing f c a b| ≤ (c.sum fun _ r => |r|) * (length a * length b) := by
  rw [pairing, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := (abs_tsum_mul_le (a := fun x => a (t.1, x)) (b := fun x => b (t.2.1, x * f t.2.2))
    (ha.comp_injective (Prod.mk_right_injective t.1))
    (hb.comp_injective (injective_mk_mul t.2.1 (f t.2.2)))).2
  exact h.trans (mul_le_mul (length_comp_le ha (Prod.mk_right_injective t.1))
    (length_comp_le hb (injective_mk_mul t.2.1 (f t.2.2))) (length_nonneg _) (length_nonneg _))

theorem pairing_add_left (ha : Summable fun x => a x ^ 2) (ha' : Summable fun x => a' x ^ 2)
    (hb : Summable fun x => b x ^ 2) :
    pairing f c (a + a') b = pairing f c a b + pairing f c a' b := by
  rw [pairing, pairing, pairing, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [← mul_add, ← (summable_pairing f ha hb t).tsum_add (summable_pairing f ha' hb t)]
  simp only [Pi.add_apply, add_mul]

theorem pairing_add_right (ha : Summable fun x => a x ^ 2) (hb : Summable fun x => b x ^ 2)
    (hb' : Summable fun x => b' x ^ 2) :
    pairing f c a (b + b') = pairing f c a b + pairing f c a b' := by
  rw [pairing, pairing, pairing, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [← mul_add, ← (summable_pairing f ha hb t).tsum_add (summable_pairing f ha hb' t)]
  simp only [Pi.add_apply, mul_add]

@[simp]
theorem pairing_zero_left : pairing f c 0 b = 0 := by
  simp [pairing]

@[simp]
theorem pairing_zero_right : pairing f c a 0 = 0 := by
  simp [pairing]

/-- The pairing of two basis vectors. -/
theorem pairing_single [DecidableEq M] [DecidableEq G] (m n : M × G) (r s : ℝ) :
    pairing f c (fun x => if x = m then r else 0) (fun x => if x = n then s else 0) =
      c.sum fun t e =>
        if t.1 = m.1 ∧ t.2.1 = n.1 ∧ m.2 * f t.2.2 = n.2 then e * (r * s) else 0 := by
  refine Finsupp.sum_congr fun t _ => ?_
  dsimp only
  rw [tsum_eq_single m.2 fun x hx => ?_]
  · simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  · rw [if_neg fun h : (t.1, x) = m => hx (congrArg Prod.snd h), zero_mul]

end Pairing

section Limit

variable {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, Fintype (G k)] {π : ∀ k, P →* G k}

theorem pushVec_single_apply {N Q : Type*} [DecidableEq Q] (f : N → Q) (n : N) (a : ℝ) (q : Q) :
    pushVec f (Finsupp.single n a) q = if q = f n then a else 0 := by
  rw [pushVec_single]
  simp

theorem summable_sq_finsupp {U : Type*} (y : U →₀ ℝ) : Summable fun x => y x ^ 2 :=
  summable_of_hasFiniteSupport (y.hasFiniteSupport.subset fun x hx h => hx (by simp [h]))

/-- The pairing of finitely supported functions is that of their images in a deep quotient. -/
theorem eventually_pairing_pushVec [Finite M] (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (c : M × M × P →₀ ℝ) (y z : M × P →₀ ℝ) :
    ∀ᶠ k in atTop, pairing (π k) c (pushVec (Prod.map id (π k)) y)
      (pushVec (Prod.map id (π k)) z) = pairing (MonoidHom.id P) c y z := by
  classical
  have hfin (k : ℕ) (v : EuclideanSpace ℝ (M × G k)) : Summable fun x => v x ^ 2 := by
    have := Fintype.ofFinite M
    exact (hasSum_fintype _).summable
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with k h h'
    rw [map_add, WithLp.ofLp_add, Finsupp.coe_add, pairing_add_left _ _ (hfin k _) (hfin k _)
      (hfin k _), h, h', pairing_add_left _ _ (summable_sq_finsupp y) (summable_sq_finsupp y')
      (summable_sq_finsupp z)]
  | single a s =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' =>
      filter_upwards [hz, hz'] with k h h'
      rw [map_add, WithLp.ofLp_add, Finsupp.coe_add, pairing_add_right _ _ (hfin k _) (hfin k _)
        (hfin k _), h, h', pairing_add_right _ _ (summable_sq_finsupp _) (summable_sq_finsupp z)
        (summable_sq_finsupp z')]
    | single b t =>
      have h (u : M × M × P) :
          ∀ᶠ k in atTop, a.2 * u.2.2 ≠ b.2 → π k a.2 * π k u.2.2 ≠ π k b.2 := by
        by_cases hu : a.2 * u.2.2 = b.2
        · exact .of_forall fun _ h => absurd hu h
        · filter_upwards [hπ (a.2 * u.2.2 * b.2⁻¹) (mul_inv_eq_one.not.2 hu)] with k hk _ h'
          exact hk (by rw [map_mul, map_mul, map_inv, h', mul_inv_cancel])
      filter_upwards [(Finset.eventually_all c.support).2 fun u _ => h u] with k hk
      have h1 (a : M × P) (s : ℝ) : (pushVec (Prod.map id (π k)) (Finsupp.single a s)).ofLp =
          fun x => if x = (a.1, π k a.2) then s else 0 :=
        funext fun q => pushVec_single_apply _ _ _ _
      have h2 (a : M × P) (s : ℝ) : ⇑(Finsupp.single a s) = fun x => if x = a then s else 0 :=
        funext fun q => by rw [Finsupp.single_apply]; congr 1; exact propext eq_comm
      rw [h1, h1, h2, h2, pairing_single, pairing_single]
      refine Finsupp.sum_congr fun u hu => if_congr ?_ rfl rfl
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hne
        exact hk u hu hne h
      · rw [← map_mul]
        exact congrArg (π k) h

theorem summable_sq_of_finite {U : Type*} [Finite U] (v : U → ℝ) : Summable fun x => v x ^ 2 := by
  have := Fintype.ofFinite U
  exact (hasSum_fintype _).summable

theorem norm_eq_length_ofLp {U : Type*} [Fintype U] (v : EuclideanSpace ℝ U) :
    ‖v‖ = length v.ofLp := by
  rw [EuclideanSpace.norm_eq, length, tsum_fintype]
  simp

omit [∀ k, Fintype (G k)] in
theorem eventually_injOn_prodMap (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1) (s : Finset (M × P)) :
    ∀ᶠ k in atTop, Set.InjOn (Prod.map id (π k)) (s : Set (M × P)) := by
  have h (x y : M × P) : ∀ᶠ k in atTop, π k x.2 = π k y.2 → x.2 = y.2 := by
    by_cases hxy : x.2 = y.2
    · exact .of_forall fun _ _ => hxy
    · filter_upwards [hπ (x.2 * y.2⁻¹) (mul_inv_eq_one.not.2 hxy)] with k hk h
      exact absurd (by rw [map_mul, map_inv, h, mul_inv_cancel]) hk
  filter_upwards [(Finset.eventually_all s).2 fun x _ => (Finset.eventually_all s).2 fun y _ =>
    h x y] with k hk x hx y hy hxy
  exact Prod.ext (Prod.mk.inj hxy).1 (hk x hx y hy (Prod.mk.inj hxy).2)

theorem length_finsupp {U : Type*} (y : U →₀ ℝ) : length y = √(∑ x ∈ y.support, y x ^ 2) := by
  rw [length, tsum_eq_sum fun x hx => by rw [Finsupp.notMem_support_iff.1 hx]; simp]

theorem norm_pushVec {N Q : Type*} [Fintype Q] {f : N → Q} {y : N →₀ ℝ}
    (hf : Set.InjOn f y.support) : ‖pushVec f y‖ = length y := by
  rw [length_finsupp, eq_comm, Real.sqrt_eq_iff_mul_self_eq
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm,
    inner_pushVec hf subset_rfl subset_rfl]
  simp only [sq]

/-- **Isotropy in the limit.**  Let subspaces of families of functions on the quotients be
isotropic for a pairing, and let their projections be approximated on every basis vector by
functions supported in its class.  Then square summable functions which are limits of functions
close to the subspaces are orthogonal for the pairing over any union of classes. -/
theorem pairing_indicator_eq_zero [Fintype M] (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    {E : ∀ k, Submodule ℝ (EuclideanSpace ℝ (M × G k))} {r : Setoid (M × P)}
    (hE : ∀ n : M × P, ∀ ε > 0, ∃ u : M × P →₀ ℝ, (∀ m ∈ u.support, r n m) ∧ ∀ᶠ k in atTop,
      ‖(E k).starProjection (pushVec (Prod.map id (π k)) (Finsupp.single n 1)) -
        pushVec (Prod.map id (π k)) u‖ ≤ ε)
    {c : M × M × P →₀ ℝ} (hc : ∀ k, ∀ a ∈ E k, ∀ b ∈ E k, pairing (π k) c a b = 0)
    {H : Set (M × P)} (hH : ∀ m n, r m n → (m ∈ H ↔ n ∈ H)) {z : Fin 2 → M × P → ℝ}
    (hz : ∀ i, Summable fun x => z i x ^ 2)
    (hzE : ∀ i, ∀ η > 0, ∃ y : M × P →₀ ℝ, length (z i - ⇑y) ≤ η ∧ ∀ᶠ k in atTop,
      ‖pushVec (Prod.map id (π k)) y -
        (E k).starProjection (pushVec (Prod.map id (π k)) y)‖ ≤ η) :
    pairing (MonoidHom.id P) c (H.indicator (z 0)) (H.indicator (z 1)) = 0 := by
  classical
  set C : ℝ := c.sum fun _ r => |r| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set L : ℝ := length (z 0) + length (z 1) + 2 with hL
  have hz0 := length_nonneg (z 0)
  have hz1 := length_nonneg (z 1)
  -- the value is at most a multiple of every positive number
  have key (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
      |pairing (MonoidHom.id P) c (H.indicator (z 0)) (H.indicator (z 1))| ≤ 6 * C * L * η := by
    choose y hy hyE using fun i => hzE i η hη
    have hcut (i : Fin 2) : ∀ᶠ k in atTop, ‖pushVec (Prod.map id (π k)) ((y i).filter (· ∈ H)) -
        (E k).starProjection (pushVec (Prod.map id (π k)) ((y i).filter (· ∈ H)))‖ ≤ 2 * η :=
      eventually_norm_filter_sub_starProjection_le (eventually_injOn_prodMap hπ) hE (by linarith)
        (hyE i) hH
    set w : Fin 2 → M × P →₀ ℝ := fun i => (y i).filter (· ∈ H) with hw
    have hzi (i : Fin 2) : Summable fun x => H.indicator (z i) x ^ 2 :=
      (hz i).of_nonneg_of_le (fun _ => sq_nonneg _) fun x =>
        sq_le_sq.2 (by by_cases hx : x ∈ H <;> simp [hx])
    have hwy (i : Fin 2) : length (w i) ≤ length (z i) + 1 := by
      have h1 : ⇑(y i) = z i - (z i - ⇑(y i)) := (sub_sub_cancel _ _).symm
      have h2 := length_sub_le (hz i) (summable_sq_sub (hz i) (summable_sq_finsupp (y i)))
      rw [← h1] at h2
      have h3 : length (w i) ≤ length (y i) := length_mono (summable_sq_finsupp (y i)) fun x => by
        by_cases hx : x ∈ H <;> simp [hw, hx]
      linarith [hy i]
    have hwz (i : Fin 2) : length (H.indicator (z i) - ⇑(w i)) ≤ η :=
      (length_mono (summable_sq_sub (hz i) (summable_sq_finsupp (y i))) fun x => by
        by_cases hx : x ∈ H <;> simp [hw, hx]).trans (hy i)
    obtain ⟨k, h0, h1, hk, hk0, hk1⟩ := (((hcut 0).and ((hcut 1).and
      ((eventually_pairing_pushVec hπ c (w 0) (w 1)).and
      ((eventually_injOn_prodMap hπ (w 0).support).and
      (eventually_injOn_prodMap hπ (w 1).support)))))).exists
    set a := pushVec (Prod.map id (π k)) (w 0) with ha
    set b := pushVec (Prod.map id (π k)) (w 1) with hb
    have hna : length a.ofLp ≤ L := by
      rw [← norm_eq_length_ofLp, ha, norm_pushVec hk0]
      linarith [hwy 0]
    have hnb : length b.ofLp ≤ L := by
      rw [← norm_eq_length_ofLp, hb, norm_pushVec hk1]
      linarith [hwy 1]
    have hs (v : M × G k → ℝ) := summable_sq_of_finite v
    -- the images are close to the isotropic subspace
    have e1 : pairing (π k) c a.ofLp b.ofLp =
        pairing (π k) c (a - (E k).starProjection a).ofLp b.ofLp +
        pairing (π k) c ((E k).starProjection a).ofLp (b - (E k).starProjection b).ofLp := by
      have h2 := pairing_add_left (π k) c (hs (a - (E k).starProjection a).ofLp)
        (hs ((E k).starProjection a).ofLp) (hs b.ofLp)
      have h3 := pairing_add_right (π k) c (hs ((E k).starProjection a).ofLp)
        (hs (b - (E k).starProjection b).ofLp) (hs ((E k).starProjection b).ofLp)
      rw [← WithLp.ofLp_add, sub_add_cancel] at h2 h3
      rw [h2, h3, hc k _ ((E k).starProjection_apply_mem a) _ ((E k).starProjection_apply_mem b),
        add_zero]
    have e2 : pairing (MonoidHom.id P) c (H.indicator (z 0)) (H.indicator (z 1)) =
        pairing (MonoidHom.id P) c (H.indicator (z 0) - ⇑(w 0)) (H.indicator (z 1)) +
          (pairing (MonoidHom.id P) c (w 0) (H.indicator (z 1) - ⇑(w 1)) +
          pairing (MonoidHom.id P) c (w 0) (w 1)) := by
      rw [← pairing_add_right _ _ (summable_sq_finsupp _)
        (summable_sq_sub (hzi 1) (summable_sq_finsupp _)) (summable_sq_finsupp _), sub_add_cancel,
        ← pairing_add_left _ _ (summable_sq_sub (hzi 0) (summable_sq_finsupp _))
        (summable_sq_finsupp _) (hzi 1), sub_add_cancel]
    have hle (i : Fin 2) : length (H.indicator (z i)) ≤ length (z i) :=
      length_mono (hz i) fun x => by by_cases hx : x ∈ H <;> simp [hx]
    have b1 := abs_pairing_le (π k) c (hs (a - (E k).starProjection a).ofLp) (hs b.ofLp)
    have b2 := abs_pairing_le (π k) c (hs ((E k).starProjection a).ofLp)
      (hs (b - (E k).starProjection b).ofLp)
    have b3 := abs_pairing_le (MonoidHom.id P) c
      (summable_sq_sub (hzi 0) (summable_sq_finsupp (w 0))) (hzi 1)
    have b4 := abs_pairing_le (MonoidHom.id P) c (summable_sq_finsupp (w 0))
      (summable_sq_sub (hzi 1) (summable_sq_finsupp (w 1)))
    rw [← norm_eq_length_ofLp] at b1
    have b2' := (E k).norm_starProjection_apply_le a
    rw [norm_eq_length_ofLp, norm_eq_length_ofLp] at b2'
    rw [← norm_eq_length_ofLp (b - _)] at b2
    have c1 : ‖a - (E k).starProjection a‖ * length b.ofLp ≤ 2 * η * L :=
      mul_le_mul h0 hnb (length_nonneg _) (by linarith)
    have c2 : length ((E k).starProjection a).ofLp * ‖b - (E k).starProjection b‖ ≤ L * (2 * η) :=
      mul_le_mul (b2'.trans hna) h1 (norm_nonneg _) (by positivity)
    have c3 : length (H.indicator (z 0) - ⇑(w 0)) * length (H.indicator (z 1)) ≤ η * L :=
      mul_le_mul (hwz 0) ((hle 1).trans (by linarith)) (length_nonneg _) hη.le
    have c4 : length (w 0) * length (H.indicator (z 1) - ⇑(w 1)) ≤ L * η :=
      mul_le_mul ((hwy 0).trans (by linarith)) (hwz 1) (length_nonneg _) (by positivity)
    rw [e2, ← hk, e1]
    refine (abs_add_le _ _).trans ((add_le_add b3 ((abs_add_le _ _).trans (add_le_add b4
      ((abs_add_le _ _).trans (add_le_add b1 b2))))).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left c1 hC0, mul_le_mul_of_nonneg_left c2 hC0,
      mul_le_mul_of_nonneg_left c3 hC0, mul_le_mul_of_nonneg_left c4 hC0]
  by_contra h
  have hpos := abs_pos.2 h
  set B := |pairing (MonoidHom.id P) c (H.indicator (z 0)) (H.indicator (z 1))| with hB
  have hK : 0 ≤ 6 * C * L := by positivity
  have h1 := key (min 1 (B / (2 * (6 * C * L + 1)))) (lt_min one_pos (by positivity))
    (min_le_left _ _)
  have h2 : 6 * C * L * min 1 (B / (2 * (6 * C * L + 1))) ≤ B / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end Limit

end Canon.ProfiniteBoundary
