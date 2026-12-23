/-
Splittings of bundles over orbifolds which are changed over a part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Splitting

/-!
# Splittings which are changed over a part

Let a bundle of quaternion algebras be split by the automorphisms `A` and `B` of order two.  Over a
part of the orbifold `B` may be replaced by `A * B`, if the part ends in a simply connected set
without singular points.  There `A` is the half turn about a section, and `B` turns this section
around.  So the product of `B` and any turn about the section has order two as well.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.exists_mul_right`
-/

open scoped Manifold Quaternion Real Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Of two commuting automorphisms of order two the second one turns the axis of the first one
around. -/
private theorem apply_eq_neg {a b : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ p q, b (p * q) = b p * b q)
    (hb : b * b = 1) (hab : a * b = b * a) (hb1 : b ≠ 1) (h : a ≠ b) {s : ℍ[ℝ]} (hs : s * s = -1)
    (hs1 : ‖s‖ = 1) (ha : ∀ q, a q = s * q * s⁻¹) : b s = -s := by
  have hs0 : s ≠ 0 := norm_ne_zero_iff.1 (by simp [hs1])
  obtain ⟨d, hd, hbd⟩ := InstantonKnot.exists_isUnitPair_of_involution hmul (DFunLike.congr_fun hb)
    (by
      by_contra! h1
      exact hb1 (LinearIsometryEquiv.ext h1))
  have hd0 : d 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hd.norm_eq_one])
  refine (InstantonKnot.eq_or_eq_neg_of_forall_conj (p := b s) (by simp [hs1]) hs1
    fun v => ?_).resolve_left fun h1 => ?_
  · obtain ⟨w, rfl⟩ := b.surjective v
    have h1 : a (b w) = b (a w) := DFunLike.congr_fun hab w
    rw [← ha, h1, ha, mul_inv_eq_iff_eq_mul₀ (by simpa using hs0), ← hmul, ← hmul,
      inv_mul_cancel_right₀ hs0]
  · rw [hbd, mul_inv_eq_iff_eq_mul₀ hd0] at h1
    have h2 : (d 0 - s) * (d 0 + s) = 0 := by
      rw [sub_mul, mul_add, mul_add, hd.mul_self, hs, h1]
      abel
    refine h (LinearIsometryEquiv.ext fun q => ?_)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [ha, hbd, sub_eq_zero.1 h3]
    · rw [ha, hbd, eq_neg_of_add_eq_zero_left h3]
      simp

/-- The product of the second automorphism and a turn `t` about the axis of the first one. -/
private theorem mul_self_turn_mul {a b t : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ p q, b (p * q) = b p * b q) (hb : b * b = 1) (hab : a * b = b * a) {s : ℍ[ℝ]}
    (hs : s * s = -1) (ha : ∀ q, a q = s * q * s⁻¹) (hbs : b s = -s) {τ : ℝ}
    (ht : ∀ q, t q = Join.rotor τ s * q * (Join.rotor τ s)⁻¹) :
    t * b * (t * b) = 1 ∧ a * (t * b) = t * b * a ∧ (t * b) s = -s := by
  set w := Join.rotor τ s with hw
  have hsw : s * w = w * s := by
    rw [hw, Join.rotor, mul_add, add_mul, Quaternion.coe_commutes, mul_smul_comm, smul_mul_assoc]
  have hb1 : b 1 = 1 := (mul_eq_left₀ (show b 1 ≠ 0 by simp)).1 (by rw [← hmul, mul_one])
  have hbw : b w * w = 1 := by
    refine Eq.trans ?_ ((congrArg (· • (1 : ℍ[ℝ])) (Real.cos_sq_add_sin_sq (π * τ))).trans
      (one_smul ℝ 1))
    rw [hw, Join.rotor, ← mul_one (Real.cos _ : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_add,
      map_smul, map_smul, hb1, hbs, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, neg_mul, hs, one_mul, mul_one]
    module
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one hbw
  have hbt (q : ℍ[ℝ]) : b (t q) = w⁻¹ * b q * w := by
    rw [← mul_inv_eq_iff_eq_mul₀ hw0, ← eq_inv_of_mul_eq_one_left hbw, ht, ← hmul,
      inv_mul_cancel_right₀ hw0, hmul]
  refine ⟨LinearIsometryEquiv.ext fun q => ?_, LinearIsometryEquiv.ext fun q => ?_, ?_⟩
  · show t (b (t (b q))) = q
    rw [hbt, show b (b q) = q from DFunLike.congr_fun hb q, ht]
    simp [mul_assoc, hw0]
  · show a (t (b q)) = t (b (a q))
    have h1 := congrArg (fun p => p * b q * p⁻¹) hsw
    rw [← show a (b q) = b (a q) from DFunLike.congr_fun hab q, ha, ha, ht, ht]
    simpa [mul_assoc] using h1
  · show t (b s) = -s
    rw [hbs, ht, mul_neg, ← hsw, neg_mul, mul_inv_cancel_right₀ hw0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace QuaternionBundle

/-- Conjugation with a smooth section is an automorphism near points which are not singular. -/
private theorem isAutomorphismAt_conj {O : Set M} (hO : IsOpen O) {w : M → ℍ[ℝ]}
    (hw : ∀ x ∈ O, F.IsSmoothAt w x ∧ w x ≠ 0 ∧ ∀ q, A x q = w x * q * (w x)⁻¹) {x : M}
    (hx : x ∈ O) (hxs : x ∉ singularSet I M) : F.IsAutomorphismAt A x := by
  obtain ⟨e, W, he⟩ := F.isCovered_conj hO hw x hx
  obtain ⟨S, hS, hi⟩ : ∃ S ∈ 𝓝 (lift x : Cover I M), InjOn (proj : Cover I M → M) S := by
    simpa [singularSet] using hxs
  obtain ⟨s, hs, h1⟩ := MetricBundle.IsCoveredLift.exists_ofSet he (by
    filter_upwards [hS, he.tendsto_lift hS, e.open_source.mem_nhds he.lift_mem_source]
      with y hy hey hy' using hi hey hy (he.proj_apply hy'))
  exact ⟨fun p q => by simp [hw x hx, mul_assoc], s, hs, W, h1⟩

/-- **Splittings are changed over a part** of the orbifold, where `1 ≤ χ`. -/
theorem IsSplitting.exists_mul_right (h : F.IsSplitting A B) {χ : M → ℝ}
    (hχ : IsSmoothFunction I χ) [SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1}]
    (hχs : Disjoint {x | 0 < χ x ∧ χ x < 1} (singularSet I M)) :
    ∃ t ∈ F.automorphisms, (∀ x, χ x ≤ 0 → t x = 1) ∧ (∀ x, 1 ≤ χ x → t x = A x) ∧
      F.IsSplitting A (t * B) := by
  have hO : IsOpen {x | 0 < χ x ∧ χ x < 1} := (isOpen_lt continuous_const hχ.continuous).inter
    (isOpen_lt hχ.continuous continuous_const)
  obtain ⟨a, ha⟩ := h.mem_left
  obtain ⟨b, hb⟩ := h.mem_right
  obtain ⟨r, hr1, hr, hrA⟩ := F.exists_isSmoothAt_conj hO hχs ha.map_mul
    (.of_forall fun x _ => ⟨A, .rfl, .refl M, mem_univ x, .rfl, ha.isCovered⟩)
  -- the axes of the first automorphism
  have h1 (x : M) : ∃ s : ℍ[ℝ], (s * s = -1 ∧ ‖s‖ = 1 ∧ s.re = 0) ∧ (0 < χ x ∧ χ x < 1 → s = r x) ∧
      ∀ q, A x q = s * q * s⁻¹ := by
    obtain ⟨d, hd, hA⟩ := InstantonKnot.exists_isUnitPair_of_involution (ha.map_mul x)
      (DFunLike.congr_fun (congrFun h.mul_self_left x)) (by
        by_contra! h1
        exact h.ne_left x (LinearIsometryEquiv.ext h1))
    by_cases hx : 0 < χ x ∧ χ x < 1
    · refine ⟨r x, ?_, fun _ => rfl, hrA x hx⟩
      rcases InstantonKnot.eq_or_eq_neg_of_forall_conj (hr1 x) (hd.norm_eq_one 0) fun v => by
        rw [← hrA x hx, ← hA] with h2 | h2 <;>
          simp [h2, hd.mul_self, hd.norm_eq_one, hd.re_eq_zero]
    · exact ⟨d 0, ⟨hd.mul_self 0, hd.norm_eq_one 0, hd.re_eq_zero 0⟩, fun h2 => absurd h2 hx, hA⟩
  choose s hs hsr hsA using h1
  -- the turns about these axes
  let τ (x : M) : ℝ := Real.smoothTransition (3 * χ x - 1) / 2
  have hτ : IsSmoothFunction I τ := ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    contDiff_id).sub contDiff_const)).div_const 2).contMDiff.comp hχ
  have hw (x : M) : ‖Join.rotor (τ x) (s x)‖ = 1 := Join.norm_rotor (hs x).2 _
  choose t ht using fun x => exists_forall_eq_mul_mul_inv (hw x)
  have ht0 {x : M} (hx : χ x < 1 / 3) : t x = 1 := by
    have h1 : τ x = 0 := by
      simp [τ, Real.smoothTransition.zero_of_nonpos (show 3 * χ x - 1 ≤ 0 by linarith)]
    refine LinearIsometryEquiv.ext fun q => ?_
    rw [ht, h1, Join.rotor]
    simp
  have ht1 {x : M} (hx : 2 / 3 < χ x) : t x = A x := by
    have h1 : τ x = 1 / 2 := by
      simp [τ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * χ x - 1 by linarith)]
    refine LinearIsometryEquiv.ext fun q => ?_
    rw [ht, h1, Join.rotor, mul_one_div, hsA]
    simp
  have htF : t ∈ F.automorphisms := mem_automorphisms_iff.2 fun x => by
    rcases le_or_gt (χ x) 0 with hx0 | hx0
    · refine (mem_automorphisms_iff.1 (one_mem F.automorphisms) x).congr_of_eventuallyEq ?_
      filter_upwards [hχ.continuous.continuousAt.eventually_lt_const
        (show χ x < 1 / 3 by linarith)] with y using ht0
    rcases le_or_gt 1 (χ x) with hx1 | hx1
    · refine (mem_automorphisms_iff.1 h.mem_left x).congr_of_eventuallyEq ?_
      filter_upwards [hχ.continuous.continuousAt.eventually_const_lt
        (show 2 / 3 < χ x by linarith)] with y using ht1
    refine isAutomorphismAt_conj hO (fun y hy => ⟨Join.isSmoothAt_rotor (hτ.isSmoothFunctionAt y)
      ((hr y hy).congr_of_eventuallyEq ?_), norm_ne_zero_iff.1 (by simp [hw]), ht y⟩) ⟨hx0, hx1⟩
        (disjoint_left.1 hχs ⟨hx0, hx1⟩)
    filter_upwards [hO.mem_nhds hy] with z using hsr z
  have h1 (x : M) := mul_self_turn_mul (hb.map_mul x) (congrFun h.mul_self_right x)
    (congrFun h.mul_comm x) (hs x).1 (hsA x) (apply_eq_neg (hb.map_mul x)
      (congrFun h.mul_self_right x) (congrFun h.mul_comm x) (h.ne_right x) (h.ne x) (hs x).1
        (hs x).2.1 (hsA x)) (ht x)
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ _
  have h2 (x : M) : s x ≠ -s x := fun h2 => by simpa [self_eq_neg.1 h2] using (hs x).1
  exact ⟨t, htF, fun x hx => ht0 (by linarith), fun x hx => ht1 (by linarith),
    { mem_left := h.mem_left
      mem_right := mul_mem htF h.mem_right
      mul_self_left := h.mul_self_left
      mul_self_right := funext fun x => (h1 x).1
      mul_comm := funext fun x => (h1 x).2.1
      ne_left := h.ne_left
      ne_right := fun x h3 => h2 x ((DFunLike.congr_fun h3 _).symm.trans (h1 x).2.2)
      ne := fun x h3 => h2 x (((hsA x (s x)).trans (by simp)).symm.trans
        ((DFunLike.congr_fun h3 _).trans (h1 x).2.2)) }⟩

end QuaternionBundle

end FurtherProofs.Orbifold
