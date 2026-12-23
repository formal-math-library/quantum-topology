/-
The gauge action of unitary Sobolev loops on connections.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TangentProjection
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Transport

/-!
# The gauge action

For `s > 1/2` a unitary loop `u` of class `H^s` acts on connections `a` of class `H^(s-1)` by
`u • a = u a u⁻¹ - u' u⁻¹`.  This is an action, smooth in both variables; parallel transport is
equivariant; and loops in a compact group keep the connections with values in its Lie algebra.

## Main definitions

* `LoopGauge.act`: the action.

## Main results

* `LoopGauge.act_mul`: the law of an action.
* `LoopGauge.isConstantGauge_iff`: gauge fixing is transforming a constant.
* `LoopGauge.transport_act`: equivariance of the transport.
* `LoopGauge.map_act_eq_zero`: values in the Lie algebra are kept.
-/

open Filter Function Topology NormedSpace SobolevCircle
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s t : ℝ}

variable (T) in
/-- The gauge transform `u a u⁻¹ - u' u⁻¹` of the connection `a`. -/
def act (hs : 1 / 2 < s) (u : Vec A s) (a : Vec A (s - 1)) : Vec A (s - 1) :=
  Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) (Vec.map (starMap A) u)
    (Vec.bilin (mulMap A) hs (abs_sub_one_le hs) u a - Vec.deriv T u)

/-- The action is smooth. -/
theorem contDiff_act (hs : 1 / 2 < s) :
    ContDiff ℝ ∞ fun p : Vec A s × Vec A (s - 1) => act T hs p.1 p.2 :=
  ((Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs)).contDiff.comp
      ((Vec.map (starMap A)).contDiff.comp contDiff_fst)).clm_apply
    ((((Vec.bilin (mulMap A) hs (abs_sub_one_le hs)).contDiff.comp contDiff_fst).clm_apply
      contDiff_snd).sub ((Vec.deriv T).contDiff.comp contDiff_fst))

variable (T) in
/-- A product of unitary loops is the product of the values. -/
theorem vals_mul (hs : 1 / 2 < s) (u v : Vec A s) (x : AddCircle T) :
    Vec.vals hs (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) x =
      Vec.vals hs u x * Vec.vals hs v x := by
  simp

/-- Left multiplication by a product. -/
theorem mul_left_mul (hs : 1 / 2 < s) (ht : |t| ≤ s) (u v : Vec A s) (x : Vec A t) :
    Vec.bilin (mulMap A) hs ht (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) x =
      Vec.bilin (mulMap A) hs ht u (Vec.bilin (mulMap A) hs ht v x) :=
  Vec.bilin_bilin (fun a b c => by simp [mul_assoc]) hs (abs_self_le hs) ht u v x

/-- Right multiplication by a product. -/
theorem mul_right_mul (hs : 1 / 2 < s) (ht : |t| ≤ s) (u v : Vec A s) (x : Vec A t) :
    Vec.bilin (mulMap A).flip hs ht (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) x =
      Vec.bilin (mulMap A).flip hs ht v (Vec.bilin (mulMap A).flip hs ht u x) := by
  have h : Vec.bilin (mulMap A) hs (abs_self_le hs) u v =
      Vec.bilin (mulMap A).flip hs (abs_self_le hs) v u :=
    Vec.ext_vals (T := 1) hs fun x => by simp
  rw [h]
  exact Vec.bilin_bilin (fun a b c => by simp [mul_assoc]) hs (abs_self_le hs) ht v u x

/-- Left and right multiplications commute. -/
theorem mul_left_right (hs : 1 / 2 < s) (ht : |t| ≤ s) (u v : Vec A s) (x : Vec A t) :
    Vec.bilin (mulMap A) hs ht u (Vec.bilin (mulMap A).flip hs ht v x) =
      Vec.bilin (mulMap A).flip hs ht v (Vec.bilin (mulMap A) hs ht u x) :=
  Vec.bilin_bilin_comm (fun a b c => by simp [mul_assoc]) hs ht u v x

/-- Left multiplication by the constant one. -/
theorem mul_left_one (hs : 1 / 2 < s) (ht : |t| ≤ s) (x : Vec A t) :
    Vec.bilin (mulMap A) hs ht (Vec.const T 1) x = x := by
  have hts : t ≤ s := (le_abs_self t).trans ht
  refine congrFun (Vec.eq_of_forall_incl (F := fun x =>
      Vec.bilin (mulMap A) hs ht (Vec.const T 1) x)
    (G := fun x => x) (Vec.bilin (mulMap A) hs ht (Vec.const T 1)).continuous continuous_id hts
    fun x => ?_) x
  rw [← Vec.incl_bilin (mulMap A) hs ht (abs_self_le hs) hts]
  exact congrArg _ (Vec.ext_vals (T := T) hs fun x => by simp)

/-- Right multiplication by the constant one. -/
theorem mul_right_one (hs : 1 / 2 < s) (ht : |t| ≤ s) (x : Vec A t) :
    Vec.bilin (mulMap A).flip hs ht (Vec.const T 1) x = x := by
  have hts : t ≤ s := (le_abs_self t).trans ht
  refine congrFun (Vec.eq_of_forall_incl (F := fun x =>
      Vec.bilin (mulMap A).flip hs ht (Vec.const T 1) x)
    (G := fun x => x) (Vec.bilin (mulMap A).flip hs ht (Vec.const T 1)).continuous continuous_id hts
    fun x => ?_) x
  rw [← Vec.incl_bilin (mulMap A).flip hs ht (abs_self_le hs) hts]
  exact congrArg _ (Vec.ext_vals (T := T) hs fun x => by simp)

variable {hs : 1 / 2 < s} {u v : Vec A s}

/-- A unitary loop times its adjoint. -/
theorem mul_star_eq_one (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) :
    Vec.bilin (mulMap A) hs (abs_self_le hs) u (Vec.map (starMap A) u) = Vec.const T 1 :=
  Vec.ext_vals (T := T) hs fun x => by simp [(Unitary.mem_iff.1 (hu x)).2]

/-- The adjoint of a unitary loop times the loop. -/
theorem star_mul_eq_one (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) :
    Vec.bilin (mulMap A) hs (abs_self_le hs) (Vec.map (starMap A) u) u = Vec.const T 1 :=
  Vec.ext_vals (T := T) hs fun x => by simp [(Unitary.mem_iff.1 (hu x)).1]

/-- The derivative of the adjoint of a unitary loop. -/
theorem mul_deriv_star (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) :
    Vec.bilin (mulMap A) hs (abs_sub_one_le hs) u (Vec.map (starMap A) (Vec.deriv T u)) =
      -Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) (Vec.map (starMap A) u)
        (Vec.deriv T u) := by
  have h := congrArg (Vec.deriv T) (mul_star_eq_one hu)
  rw [Vec.deriv_const T hs (abs_sub_one_le hs),
    Vec.deriv_bilin T (mulMap A) hs _ (abs_sub_one_le hs),
    Vec.deriv_map] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The law of an action.** -/
theorem act_mul (hv : ∀ x : AddCircle T, Vec.vals hs v x ∈ unitary A) (a : Vec A (s - 1)) :
    act T hs (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) a = act T hs u (act T hs v a) := by
  set h1 := abs_sub_one_le hs
  have hstar : Vec.map (starMap A) (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) =
      Vec.bilin (mulMap A) hs (abs_self_le hs) (Vec.map (starMap A) v) (Vec.map (starMap A) u) :=
    Vec.ext_vals (T := T) hs fun x => by simp
  have hR : Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) v)
      (Vec.bilin (mulMap A).flip hs h1 v (Vec.deriv T u)) = Vec.deriv T u := by
    rw [← mul_right_mul hs h1, mul_star_eq_one hv, mul_right_one]
  simp only [act, hstar, mul_right_mul hs h1, mul_left_mul hs h1,
    Vec.deriv_bilin T (mulMap A) hs _ h1,
    map_sub, map_add, mul_left_right hs h1, hR]
  abel

/-- The constant one acts trivially. -/
theorem act_one (hs : 1 / 2 < s) (a : Vec A (s - 1)) :
    act T hs (Vec.const T 1 : Vec A s) a = a := by
  have h : Vec.map (starMap A) (Vec.const T 1 : Vec A s) = Vec.const T 1 :=
    Vec.ext_vals (T := T) hs fun x => by simp
  rw [act, h, mul_right_one, mul_left_one, Vec.deriv_const T hs (abs_sub_one_le hs), sub_zero]

/-- Transforms of skew-adjoint connections are skew-adjoint. -/
theorem map_star_act (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) {a : Vec A (s - 1)}
    (ha : Vec.map (starMap A) a = -a) :
    Vec.map (starMap A) (act T hs u a) = -act T hs u a := by
  set h1 := abs_sub_one_le hs
  have hinv : Vec.map (starMap A) (Vec.map (starMap A) u) = u :=
    Vec.ext_vals (T := T) hs fun x => by simp
  rw [act, Vec.map_bilin (B := (mulMap A).flip) (B' := (mulMap A)) (P := starMap A) (Q := starMap A)
      (fun v w => by simp), hinv, map_sub,
    Vec.map_bilin (B := (mulMap A)) (B' := (mulMap A).flip) (P := starMap A) (Q := starMap A)
      (fun v w => by simp), ha, map_neg, map_sub, map_neg, mul_deriv_star hu,
    mul_left_right hs h1, map_sub]
  abel

/-- **Gauge fixing is transforming a constant.** -/
theorem isConstantGauge_iff (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) {ξ : A}
    {a : Vec A (s - 1)} : IsConstantGauge T hs u ξ a ↔
      act T hs u (Vec.incl (sub_le_self s zero_le_one) (Vec.const T ξ : Vec A s)) = a := by
  set h1 := abs_sub_one_le hs
  rw [IsConstantGauge, Vec.incl_bilin (mulMap A) hs h1 (abs_self_le hs)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [act, h, sub_sub_cancel, ← mul_right_mul hs h1, mul_star_eq_one hu, mul_right_one]
  · conv_rhs => rw [← h, act, ← mul_right_mul hs h1, star_mul_eq_one hu, mul_right_one]
    abel

/-- **The transport is equivariant.** -/
theorem transport_act (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A) {a : Vec A (s - 1)}
    (ha : Vec.map (starMap A) a = -a) (t : ℝ) :
    transport T hs (act T hs u a) t = Vec.vals hs u (0 : AddCircle T) * transport T hs a t *
      star (Vec.vals hs u (t : AddCircle T)) := by
  obtain ⟨g, ξ, hξ, -, hg, -, heq⟩ := exists_isConstantGauge (T := T) hs a ha
  have hug : ∀ x : AddCircle T,
      Vec.vals hs (Vec.bilin (mulMap A) hs (abs_self_le hs) u g) x ∈ unitary A := fun x => by
    rw [vals_mul]
    exact mul_mem (hu x) (hg x)
  have heq' : IsConstantGauge T hs (Vec.bilin (mulMap A) hs (abs_self_le hs) u g) ξ
      (act T hs u a) :=
    (isConstantGauge_iff hug).2 (by rw [act_mul hg, (isConstantGauge_iff hg).1 heq])
  rw [transport_eq_of_isConstantGauge (map_star_act hu ha) hξ hug heq',
    transport_eq_of_isConstantGauge ha hξ hg heq, vals_mul, vals_mul, star_mul]
  simp only [mul_assoc]

/-- **Values in the Lie algebra are kept** by loops in a compact group of unitary elements, the
Lie algebra being the kernel of `Q`. -/
theorem map_act_eq_zero {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
    (hι : Continuous ι) (hinj : Injective ι) (hιu : ∀ g, ι g ∈ unitary A) {Q : A →L[ℝ] A}
    (hQQ : ∀ X, Q (Q X) = Q X)
    (hQ : ∀ X, Q X = 0 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ Set.range ι) {a : Vec A (s - 1)}
    (ha : Vec.map Q a = 0) : Vec.map Q (act T hs u a) = 0 := by
  set h1 := abs_sub_one_le hs
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨P, hP, hPι, hPt⟩ := exists_tangentExtension hι hinj hιu
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hconj : ∀ g X, Q X = 0 → Q (ι g * X * star (ι g)) = 0 := fun g X hX => by
    rw [hQ] at hX ⊢
    intro δ
    obtain ⟨k, hk⟩ := hX δ
    refine ⟨g * k * g⁻¹, ?_⟩
    have hstar : star (ι g) = ι g⁻¹ := left_inv_eq_right_inv (Unitary.mem_iff.1 (hιu g)).1
      (by rw [← map_mul, mul_inv_cancel, map_one])
    let w : Aˣ := ⟨ι g, star (ι g), (Unitary.mem_iff.1 (hιu g)).2, (Unitary.mem_iff.1 (hιu g)).1⟩
    rw [show δ • (ι g * X * star (ι g)) = (w : A) * (δ • X) * (↑w⁻¹ : A) by
      simp [w, mul_assoc], exp_units_conj, map_mul, map_mul, hk]
    simp [w, hstar]
  have hA : Vec.map Q (Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) u)
      (Vec.bilin (mulMap A) hs h1 u a)) = 0 := by
    have hsplit : Vec.map (ContinuousLinearMap.id ℝ A - Q) a = a := by
      have h := congrFun (Vec.eq_of_forall_incl
        (F := fun a : Vec A (s - 1) => Vec.map (ContinuousLinearMap.id ℝ A - Q) a + Vec.map Q a)
        (G := fun a => a) ((Vec.map _).continuous.add (Vec.map _).continuous) continuous_id hts
        fun a => by
          rw [← Vec.incl_map, ← Vec.incl_map, ← map_add]
          exact congrArg _ (Vec.ext_vals (T := T) hs fun x => by simp)) a
      simpa [ha] using h
    rw [← hsplit]
    refine congrFun (Vec.eq_of_forall_incl
      (F := fun a : Vec A (s - 1) => Vec.map Q (Vec.bilin (mulMap A).flip hs h1
        (Vec.map (starMap A) u)
        (Vec.bilin (mulMap A) hs h1 u (Vec.map (ContinuousLinearMap.id ℝ A - Q) a))))
      (G := fun _ => 0) ((Vec.map Q).continuous.comp ((Vec.bilin _ hs h1 _).continuous.comp
        ((Vec.bilin _ hs h1 u).continuous.comp (Vec.map _).continuous))) continuous_const hts
      fun a => ?_) a
    rw [← Vec.incl_map, ← Vec.incl_bilin (mulMap A) hs h1 (abs_self_le hs) hts,
      ← Vec.incl_bilin (mulMap A).flip hs h1 (abs_self_le hs) hts, ← Vec.incl_map,
      ← map_zero (Vec.incl (V := A) hts)]
    refine congrArg _ (Vec.ext_vals (T := T) hs fun x => ?_)
    obtain ⟨g, hg⟩ := hu x
    simpa [← hg] using hconj g (Vec.vals hs a x - Q (Vec.vals hs a x)) (by simp [hQQ])
  have hB : Vec.map Q (Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) u)
      (Vec.deriv T u)) = 0 := by
    have hPu : Vec.compMap (T := T) hs hP u = u := Vec.ext_vals (T := T) hs fun x => by
      obtain ⟨g, hg⟩ := hu x
      rw [Vec.vals_compMap, ← hg, hPι]
    conv_lhs => arg 2; arg 2; rw [← hPu, Vec.deriv_compMap hs h1]
    set D := Vec.compMap (T := T) hs
      (show ContDiff ℝ ∞ (fderiv ℝ P) from hP.fderiv_right (m := ∞) le_rfl) u with hD
    refine congrFun (Vec.eq_of_forall_incl
      (F := fun w : Vec A (s - 1) => Vec.map Q (Vec.bilin (mulMap A).flip hs h1
        (Vec.map (starMap A) u)
        (Vec.bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] A)) hs h1 D w)))
      (G := fun _ => 0) ((Vec.map Q).continuous.comp ((Vec.bilin _ hs h1 _).continuous.comp
        (Vec.bilin _ hs h1 D).continuous)) continuous_const hts fun w => ?_) _
    rw [← Vec.incl_bilin _ hs h1 (abs_self_le hs) hts,
      ← Vec.incl_bilin (mulMap A).flip hs h1 (abs_self_le hs) hts, ← Vec.incl_map,
      ← map_zero (Vec.incl (V := A) hts)]
    refine congrArg _ (Vec.ext_vals (T := T) hs fun x => ?_)
    obtain ⟨g, hg⟩ := hu x
    simpa [hD, ← hg] using (hQ _).2 (hPt g (Vec.vals hs w x))
  rw [act, map_sub, map_sub, hA, hB, sub_zero]

end LoopGauge
