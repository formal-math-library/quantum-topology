/-
The Euler class of the virtual normal bundle of the fixed maps with boundary near one graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerSign
import Canon.Lemmas.GromovWitten.FixedMaps.OpenIntegral

/-!
# The virtual normal bundle of the fixed maps with boundary

A fixed map with boundary consists of a closed part and discs.  In the localisation formula the
Euler class of its virtual normal bundle is that of the closed part, with the smoothings of the
nodes at the discs and without the tangent spaces of the target there, divided by a number for every
disc.  We show that it is given by bundles whose fibres are the parts of `H⁰(Σ) + Def Σ` and
`H¹(Σ) + Aut Σ` that the circle moves, as real representations of the circle.

The sections over `Σ` are those over the closed part whose values at the discs lie in a line, with a
complex number for some of the speeds with which the circle can turn.  The obstructions are similar.
By an exact sequence the change of the closed part has the weights of the quotients of the tangent
spaces of the target by these lines.

## Main definitions

* `GromovWitten.FixedMaps.discDeformationLines`, `GromovWitten.FixedMaps.discObstructionLines`: the
  bundles of the deformations and the obstructions of the discs.
* `GromovWitten.FixedMaps.orientationSign`: the orientation of the space of the maps.

## Main results

* `GromovWitten.FixedMaps.neg_one_pow_mul_discClass`: the factor of a disc, by the weights of its
  deformations and obstructions.
* `GromovWitten.FixedMaps.smul_normalClass_eq`: the Euler class of the virtual normal bundle.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
  (μ : Fin h → ℕ)

/-- The planes on which the circle acts with the weights `k / μ_j`, for the numbers `k` in a set for
every disc. -/
def discLines (s : Fin h → Finset ℕ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun j => .pi fun k : s j => .line (.inl (Γ.leg j)) ((k : ℕ) / (μ j : ℂ))

variable {Γ m μ}

theorem weight_discLines_pos {s : Fin h → Finset ℕ} (hs : ∀ j, 0 ∉ s j) (hμ : ∀ j, 0 < μ j)
    (i : (discLines Γ m μ s).index) :
    0 < ((discLines Γ m μ s).weight i).re ∧ ((discLines Γ m μ s).weight i).im = 0 := by
  obtain ⟨j, k, _⟩ := i
  have h1 : (discLines Γ m μ s).weight ⟨j, k, ()⟩ = ((k.1 / μ j : ℝ) : ℂ) := by
    push_cast
    rfl
  have h2 : 0 < k.1 := Nat.pos_of_ne_zero fun h => hs j (h ▸ k.2)
  refine h1 ▸ ⟨?_, Complex.ofReal_im _⟩
  exact div_pos (Nat.cast_pos.2 h2) (Nat.cast_pos.2 (hμ j))

theorem positiveEulerClass_discLines {s : Fin h → Finset ℕ} (hs : ∀ j, 0 ∉ s j)
    (hμ : ∀ j, 0 < μ j) : (discLines Γ m μ s).positiveEulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ (∏ j, ∏ k ∈ s j, (k / μ j : ℂ)) := by
  have h1 : (discLines Γ m μ s).negativeRank = 0 :=
    sum_eq_zero fun i _ => if_neg (weight_discLines_pos hs hμ i).1.not_gt
  rw [TorusBundle.positiveEulerClass, h1, pow_zero, one_smul]
  simp only [discLines, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, map_prod]
  exact prod_congr rfl fun j _ => prod_coe_sort (s j) fun k => algebraMap ℂ _ (k / μ j : ℂ)

/-- The Euler class of a representation of the circle in which the weights between two numbers occur
once. -/
theorem movingEuler_eq_prod {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ Circle V) {a b : ℕ} (hab : a < b) (w : ℂ) (h : ∀ k : ℕ, 0 < k →
      Module.finrank ℝ (weightPart ρ k) = if a < k ∧ k < b then 2 else 0) :
    movingEuler ρ w = ∏ k ∈ Ioo a b, (k * w) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h1 : Ioo a (a + c + 1) = Ico (a + 1) (a + c + 1) := by
    ext k
    simp
  rw [FurtherNotions.TorusKnotBrane.movingEuler_eq ρ (Nat.le_add_right a c) w fun k hk =>
    (h k hk).trans (if_congr (and_congr_right' Nat.lt_succ_iff) rfl rfl),
    ← FurtherNotions.TorusKnotBrane.prod_Ico_succ_mul w (Nat.le_add_right a c), h1,
    ← prod_Ico_add' (fun k : ℕ => (k : ℂ) * w) a (a + c) 1]
  exact prod_congr rfl fun k _ => by push_cast; rfl

/-- **The absolute value of the factor of a disc**, by the weights of its deformations and
obstructions. -/
theorem neg_one_pow_mul_discClass (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    (-1) ^ ((P + Q) * μ - 1) * discClass P Q μ 1 =
      (∏ k ∈ Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ), (k / μ : ℂ)) /
        ((∏ k ∈ Ioo 0 (min (P * μ) (Q * μ)), (k / μ : ℂ)) * min P Q) := by
  have h1 : 0 < min (P * μ) (Q * μ) := lt_min (Nat.mul_pos hP hμ) (Nat.mul_pos hQ hμ)
  have h2 : max (P * μ) (Q * μ) < (P + Q) * μ := by
    rw [add_mul]
    exact max_lt (Nat.lt_add_of_pos_right (Nat.mul_pos hQ hμ))
      (Nat.lt_add_of_pos_left (Nat.mul_pos hP hμ))
  have h3 : Ioo 0 (min (P * μ) (Q * μ) + 1) = insert (min (P * μ) (Q * μ))
      (Ioo 0 (min (P * μ) (Q * μ))) := by
    ext k
    simp only [mem_Ioo, mem_insert]
    omega
  have h4 : ((min (P * μ) (Q * μ) : ℕ) : ℂ) * (1 / μ) = (min P Q : ℕ) := by
    rw [Nat.mul_min_mul_right, Nat.cast_mul, mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hμ.ne'), mul_one]
  rw [discClass, mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    movingEuler_eq_prod _ h2 _ fun k _ =>
      FurtherNotions.TorusKnotBrane.finrank_weightPart_discH1 hP hQ hμ 1 k,
    movingEuler_eq_prod _ (Nat.succ_pos (min (P * μ) (Q * μ))) _ fun k hk =>
      (FurtherNotions.TorusKnotBrane.finrank_weightPart_discH0 hP hQ hμ 1 hk).trans
        (if_congr (by simp [hk]) rfl rfl), h3, prod_insert (by simp), h4,
    mul_comm ((min P Q : ℕ) : ℂ)]
  simp only [mul_one_div]

/-- A quotient of invertible elements, from a product. -/
theorem mul_inverse_eq_smul {R : Type*} [CommRing R] [Algebra ℂ R] {x y x' y' : R} {c : ℂ}
    (hy : IsUnit y) (hy' : IsUnit y') (h : x * y' = c • (x' * y)) :
    x * Ring.inverse y = c • (x' * Ring.inverse y') := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨y', rfl⟩ := hy'
  rw [Ring.inverse_unit, Ring.inverse_unit, Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc,
    mul_right_comm, ← smul_mul_assoc, ← h, Units.mul_inv_cancel_right]

variable (Γ m μ) in
/-- The bundle of the discs' part in the deformations of the maps. -/
def discDeformationLines (P Q : ℕ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  discLines Γ m μ fun j => Ioo 0 (min (P * μ j) (Q * μ j))

variable (Γ m μ) in
/-- The bundle of the obstructions of the discs. -/
def discObstructionLines (P Q : ℕ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  discLines Γ m μ fun j => Ioo (max (P * μ j) (Q * μ j)) ((P + Q) * μ j)

theorem weight_discDeformationLines_ne_zero (hμ : ∀ j, 0 < μ j)
    (i : (discDeformationLines Γ m μ P Q).index) :
    (discDeformationLines Γ m μ P Q).weight i ≠ 0 := fun h =>
  (weight_discLines_pos (s := fun j => Ioo 0 (min (P * μ j) (Q * μ j))) (by simp) hμ i).1.ne'
    (congrArg Complex.re h)

theorem weight_discObstructionLines_ne_zero (hμ : ∀ j, 0 < μ j)
    (i : (discObstructionLines Γ m μ P Q).index) :
    (discObstructionLines Γ m μ P Q).weight i ≠ 0 := fun h =>
  (weight_discLines_pos (s := fun j => Ioo (max (P * μ j) (Q * μ j)) ((P + Q) * μ j)) (by simp)
    hμ i).1.ne' (congrArg Complex.re h)

variable (Γ m μ)

/-- The positive part of the virtual tangent space of the closed part, with the smoothings of the
nodes at the discs. -/
def closedPositive (P Q : ℕ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  (conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).sum
    ((defBundle Γ m (-(P + Q))).sum (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q))))

/-- The negative part of the virtual tangent space of the closed part, with the tangent spaces of
the target at the nodes with discs. -/
def closedNegative (P Q : ℕ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).sum
    ((autBundle Γ m (-(P + Q))).sum (nodeTangent Γ m (braneWeights P Q 1)))

/-- The **orientation** of the space of the fixed maps with boundary near those with the graph `Γ`,
against the one in which the circle turns every plane in the positive sense.  The closed part has
the orientation of its complex structure, and the discs have the sign in `discClass`. -/
def orientationSign (P Q : ℕ) : ℂ :=
  (-1) ^ ((closedPositive Γ m μ P Q).negativeRank + (closedNegative Γ m P Q).negativeRank) *
    ∏ j, (-1) ^ ((P + Q) * μ j - 1)

variable {Γ m μ}

theorem im_frameWeight {t w : ℂ} (ht : t.im = 0) (hw : w.im = 0) (l : ℤ) (s : Bool) :
    (frameWeight t w l s).im = 0 := by
  cases s <;> simp [frameWeight, ht, hw]

theorem im_weight_conifoldSections {t : ℂ} {α : Fin 3 → ℂ} (ht : t.im = 0) (hα : ∀ i, (α i).im = 0)
    (i : (conifoldSections Γ m t α).index) : ((conifoldSections Γ m t α).weight i).im = 0 := by
  obtain ⟨l, _ | _, i⟩ := i
  · exact im_frameWeight ht (hα l) _ _
  · obtain ⟨k, r, _⟩ := i
    change (α l - (r.1 : ℤ) * (t / (Γ.degree k : ℕ))).im = 0
    simp [hα l, ht, Complex.div_natCast_im]

theorem im_weight_conifoldObstructions {t : ℂ} {α : Fin 3 → ℂ} (ht : t.im = 0)
    (hα : ∀ i, (α i).im = 0) (i : (conifoldObstructions Γ m t α).index) :
    ((conifoldObstructions Γ m t α).weight i).im = 0 := by
  have h (l : Fin 3) (i : (obstructionBundle Γ m t (α l) (-1)).index) :
      ((obstructionBundle Γ m t (α l) (-1)).weight i).im = 0 := by
    obtain ⟨_ | _, i⟩ := i
    · exact im_frameWeight ht (hα l) _ _
    · obtain ⟨_ | _, i⟩ := i
      · exact im_frameWeight ht (hα l) _ _
      · obtain ⟨k, r, _⟩ := i
        change (α l + (r.1 : ℤ) * (t / (Γ.degree k : ℕ))).im = 0
        simp [hα l, ht, Complex.div_natCast_im]
  obtain ⟨_ | _, i⟩ := i
  · exact im_frameWeight ht ht _ _
  · obtain ⟨_ | _, i⟩ := i
    exacts [h 1 i, h 2 i]

/-- The tangent spaces of the target at the nodes with discs, in the positive orientation. -/
theorem positiveEulerClass_moving_nodeTangent (hP : 0 < P) (hQ : 0 < Q) :
    (nodeTangent Γ m (braneWeights P Q 1)).moving.positiveEulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ (∏ _j : Fin h, (P + Q) * (P * Q)) := by
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have h1 : (nodeTangent Γ m (braneWeights P Q 1)).negativeRank = h := by
    simp only [nodeTangent, TorusBundle.negativeRank_pi, TorusBundle.negativeRank_line,
      Fin.sum_univ_three]
    simp [braneWeights, hP'.not_gt, hQ'.not_gt, add_neg (neg_lt_zero.2 hQ') (neg_lt_zero.2 hP')]
  have h2 (_ : Fin h) (l : Fin 3) : braneWeights P Q 1 l ≠ 0 := fun h => by
    have h3 := congrArg Complex.re h
    fin_cases l <;> simp [braneWeights] at h3 <;> linarith
  rw [TorusBundle.positiveEulerClass, TorusBundle.negativeRank_moving, h1,
    eulerClass_moving_nodeTangent Γ m h2, ← map_prod, Algebra.smul_def, ← map_mul, ← Fin.prod_const,
    ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun _ _ => ?_)
  simp [braneWeights, Fin.prod_univ_three]
  ring

variable {S W : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hP : 0 < P) (hQ : 0 < Q)
  (hμ : ∀ j, 0 < μ j)
  (hSW : (conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
      (two_lt_numPoints Γ m) * W.moving.eulerClass (two_lt_numPoints Γ m) =
    (∏ _j : Fin h, (-(P + Q) * max P Q : ℂ)) • (S.moving.eulerClass (two_lt_numPoints Γ m) *
      (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
        (two_lt_numPoints Γ m)))
include hP hQ hμ hSW

/-- **The exact sequence of the closed part**, with the discs, in the positive orientation. -/
theorem positiveEulerClass_closed_mul
    (hS : ∀ i, (S.moving.weight i).im = 0) (hW : ∀ i, (W.moving.weight i).im = 0) :
    (conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).moving.positiveEulerClass
        (two_lt_numPoints Γ m) * (W.moving.positiveEulerClass (two_lt_numPoints Γ m) *
          (discObstructionLines Γ m μ P Q).positiveEulerClass (two_lt_numPoints Γ m)) =
      (∏ j, (-1) ^ ((P + Q) * μ j - 1) * discClass P Q (μ j) 1) •
        (S.moving.positiveEulerClass (two_lt_numPoints Γ m) *
          (discDeformationLines Γ m μ P Q).positiveEulerClass (two_lt_numPoints Γ m) *
          ((conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).moving.positiveEulerClass
              (two_lt_numPoints Γ m) *
            (nodeTangent Γ m (braneWeights P Q 1)).moving.positiveEulerClass
              (two_lt_numPoints Γ m))) := by
  have hg := two_lt_numPoints Γ m
  have ht : (-(P + Q) : ℂ).im = 0 := by simp
  have hα (i : Fin 3) : (braneWeights P Q 1 i).im = 0 := by fin_cases i <;> simp [braneWeights]
  have h1 := TorusBundle.positiveEulerClass_eq_abs_smul hg
    (B := ((conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).moving.sum W.moving))
    (B' := S.moving.sum (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).moving)
    (c := ∏ _j : Fin h, (-(P + Q) * (max P Q : ℕ) : ℝ)) (by
      rintro ⟨_ | _, i⟩
      exacts [im_weight_conifoldSections ht hα _, hW i]) (by
      rintro ⟨_ | _, i⟩ <;> exact i.2) (by
      rintro ⟨_ | _, i⟩
      exacts [hS i, im_weight_conifoldObstructions ht hα _]) (by
      rintro ⟨_ | _, i⟩ <;> exact i.2) (by
      rw [TorusBundle.eulerClass_sum, TorusBundle.eulerClass_sum, hSW]
      simp only [Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add,
        Complex.ofReal_natCast])
  have h2 : (|∏ _j : Fin h, (-(P + Q) * (max P Q : ℕ) : ℝ)| : ℝ) =
      (∏ _j : Fin h, ((P + Q) * (max P Q : ℕ) : ℂ)) := by
    rw [abs_prod, Complex.ofReal_prod]
    refine prod_congr rfl fun _ _ => ?_
    rw [abs_mul, abs_neg, Nat.abs_cast, ← Nat.cast_add, Nat.abs_cast, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_add]
  have hnum : (∏ _j : Fin h, ((P + Q) * (max P Q : ℕ) : ℂ)) *
      (∏ j, ∏ k ∈ Ioo (max (P * μ j) (Q * μ j)) ((P + Q) * μ j), (k / μ j : ℂ)) =
        (∏ j, (-1) ^ ((P + Q) * μ j - 1) * discClass P Q (μ j) 1) *
          (∏ j, ∏ k ∈ Ioo 0 (min (P * μ j) (Q * μ j)), (k / μ j : ℂ)) *
            ∏ _j : Fin h, ((P + Q) * (P * Q) : ℂ) := by
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have h4 : ((min P Q : ℕ) : ℂ) * (max P Q : ℕ) = P * Q := by exact_mod_cast min_mul_max P Q
    have h5 : ((min P Q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (lt_min hP hQ).ne'
    have h6 : ∏ k ∈ Ioo 0 (min (P * μ j) (Q * μ j)), (k / μ j : ℂ) ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk => div_ne_zero (Nat.cast_ne_zero.2 (mem_Ioo.1 hk).1.ne')
        (Nat.cast_ne_zero.2 (hμ j).ne')
    rw [neg_one_pow_mul_discClass hP hQ (hμ j), ← h4]
    field_simp
  rw [TorusBundle.positiveEulerClass_sum, TorusBundle.positiveEulerClass_sum, h2,
    Algebra.smul_def] at h1
  rw [discObstructionLines, discDeformationLines, positiveEulerClass_discLines (by simp) hμ,
    positiveEulerClass_discLines (by simp) hμ, positiveEulerClass_moving_nodeTangent hP hQ,
    Algebra.smul_def]
  replace hnum := congrArg (algebraMap ℂ
    (evenRing (∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ m v)))) hnum
  simp only [map_mul] at hnum
  rw [← mul_assoc, h1, mul_right_comm, hnum]
  ring

/-- **The Euler class of the virtual normal bundle** of the fixed maps with boundary near those with
the graph `Γ`. -/
theorem smul_normalClass_eq [Nonempty (AssembledMap Γ m)]
    {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E E' F F' : NaturalRealRepresentation Γ m}
    (h₁ : (S.moving.sum (discDeformationLines Γ m μ P Q)).HasRealFibres E.moving)
    (h₂ : ((defBundle Γ m (-(P + Q))).sum
      (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q)))).moving.HasRealFibres F.moving)
    (h₃ : (W.sum (discObstructionLines Γ m μ P Q)).HasRealFibres E')
    (h₄ : (autBundle Γ m (-(P + Q))).moving.HasRealFibres F'.moving)
    (hB : B.HasRealFibres (E.prod F).moving) (hB' : B'.HasRealFibres (E'.prod F').moving) :
    (∏ j, discClass P Q (μ j) 1)⁻¹ •
        normalClass Γ m (fun j => 1 / μ j) (-(P + Q)) (braneWeights P Q 1) =
      orientationSign Γ m μ P Q • (B.positiveEulerClass (two_lt_numPoints Γ m) *
        Ring.inverse (B'.positiveEulerClass (two_lt_numPoints Γ m))) := by
  have hg := two_lt_numPoints Γ m
  have h5 : B.positiveEulerClass hg = S.moving.positiveEulerClass hg *
      (discDeformationLines Γ m μ P Q).positiveEulerClass hg *
        ((defBundle Γ m (-(P + Q))).sum
          (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q)))).moving.positiveEulerClass hg := by
    rw [hB.positiveEulerClass_eq (h₁.moving_prod h₂) ?_ hg, TorusBundle.positiveEulerClass_sum,
      TorusBundle.positiveEulerClass_sum]
    rintro ⟨_ | _, i⟩
    · obtain ⟨_ | _, i⟩ := i
      exacts [i.2, weight_discDeformationLines_ne_zero hμ i]
    · exact i.2
  have h6 : B'.positiveEulerClass hg =
      (W.sum (discObstructionLines Γ m μ P Q)).moving.positiveEulerClass hg *
        (autBundle Γ m (-(P + Q))).moving.positiveEulerClass hg := by
    rw [hB'.positiveEulerClass_eq (h₃.moving.moving_prod h₄) ?_ hg,
      TorusBundle.positiveEulerClass_sum]
    rintro ⟨_ | _, i⟩ <;> exact i.2
  have h7 := positiveEulerClass_closed_mul hP hQ hμ hSW (fun i => h₁.1 ⟨false, i⟩)
    fun i => h₃.1 ⟨false, i.1⟩
  have key : (closedPositive Γ m μ P Q).moving.positiveEulerClass hg *
      Ring.inverse ((closedNegative Γ m P Q).moving.positiveEulerClass hg) =
        (∏ j, (-1) ^ ((P + Q) * μ j - 1) * discClass P Q (μ j) 1) • (B.positiveEulerClass hg *
          Ring.inverse (B'.positiveEulerClass hg)) := by
    refine mul_inverse_eq_smul (TorusBundle.isUnit_positiveEulerClass_moving _ _) ?_ ?_
    · rw [h6]
      exact (TorusBundle.isUnit_positiveEulerClass_moving _ _).mul
        (TorusBundle.isUnit_positiveEulerClass_moving _ _)
    · rw [h5, h6, closedPositive, closedNegative]
      simp only [TorusBundle.positiveEulerClass_moving_sum,
        TorusBundle.positiveEulerClass_moving_of_ne_zero hg
          (weight_discObstructionLines_ne_zero (Γ := Γ) (m := m) hμ)]
      rw [Algebra.smul_def] at h7 ⊢
      rw [mul_mul_mul_comm, h7]
      ring
  rw [TorusBundle.positiveEulerClass_mul_inverse, TorusBundle.negativeRank_moving,
    TorusBundle.negativeRank_moving] at key
  have h11 : normalClass Γ m (fun j => 1 / μ j) (-(P + Q)) (braneWeights P Q 1) =
      (-1 : ℂ) ^ ((closedPositive Γ m μ P Q).negativeRank + (closedNegative Γ m P Q).negativeRank) •
        (∏ j, (-1) ^ ((P + Q) * μ j - 1) * discClass P Q (μ j) 1) • (B.positiveEulerClass hg *
          Ring.inverse (B'.positiveEulerClass hg)) := by
    rw [← key, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rfl
  rw [h11, smul_smul, smul_smul, orientationSign]
  congr 1
  have h12 : ∏ j, discClass P Q (μ j) 1 ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => discClass_ne_zero P Q (hμ j) one_ne_zero
  rw [prod_mul_distrib]
  field_simp

end GromovWitten.FixedMaps
