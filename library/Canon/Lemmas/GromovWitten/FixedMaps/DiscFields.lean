/-
The infinitesimal automorphisms and deformations of a disc as the domain of a map.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscContribution

/-!
# Infinitesimal automorphisms and deformations of the disc

The infinitesimal automorphisms and the deformations of the disc `Δ = {|t| ≤ 1}` are the cohomology
groups `H⁰` and `H¹` of the sheaf of the holomorphic vector fields that are tangent to the boundary,
and vanish at the centre if it is a marked point or a node.  They are computed with the cover of `Δ`
by its interior and the punctured disc, as the deformations of the maps of `Δ` are
(`GromovWitten.TorusKnotBrane.discH0`), and the circle acts on them by turning `Δ`.

## Main definitions

* `GromovWitten.FixedMaps.domainH0`: the infinitesimal automorphisms.
* `GromovWitten.FixedMaps.domainH1`: the infinitesimal deformations.

## Main results

* `GromovWitten.FixedMaps.mem_domainH0_iff`: the infinitesimal automorphisms are quadratic.
* `GromovWitten.FixedMaps.finrank_weightPart_domainH0`: the weights of the circle.  The rotations
  are fixed, and the vector fields that move the centre have the weight `1`.
* `GromovWitten.FixedMaps.subsingleton_domainH1`: the disc is rigid.
-/

noncomputable section

namespace GromovWitten.FixedMaps

open Complex ComplexConjugate Metric FurtherNotions.TorusKnotBrane TorusKnotBrane

/-- The holomorphic vector fields `v(t) ∂/∂t` over the punctured disc, as functions on `ℂ` that
vanish elsewhere. -/
def puncturedFields : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | DifferentiableOn ℂ v puncturedDisc ∧ ∀ t ∉ puncturedDisc, v t = 0}
  add_mem' hv hw := ⟨hv.1.add hw.1, fun t h => by rw [Pi.add_apply, hv.2 t h, hw.2 t h, add_zero]⟩
  zero_mem' := ⟨differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' a v hv := ⟨hv.1.const_smul a, fun t h => by rw [Pi.smul_apply, hv.2 t h, smul_zero]⟩

/-- The circle acts on the vector fields by turning the disc. -/
def fieldRotation : Representation ℝ Circle puncturedFields where
  toFun c :=
    { toFun := fun v => ⟨fun t => (c : ℂ) * v.1 ((c⁻¹ : Circle) * t),
        (v.2.1.comp (differentiable_id.const_mul _).differentiableOn fun _ =>
          (mul_mem_puncturedDisc c⁻¹).2).const_mul _, fun t ht => mul_eq_zero_of_right _
            (v.2.2 _ (mt (mul_mem_puncturedDisc c⁻¹).1 ht))⟩
      map_add' := fun v w => Subtype.ext (funext fun t => mul_add _ _ _)
      map_smul' := fun a v => Subtype.ext (funext fun t => mul_smul_comm a _ _) }
  map_one' := by
    ext v t
    simp
  map_mul' a b := by
    ext v t
    simp [mul_assoc]

variable (special : Prop)

/-- The vector fields that extend to the interior of the disc.  They vanish at the centre if it is a
special point. -/
def interiorFields : Subrepresentation fieldRotation where
  toSubmodule :=
    { carrier := {v | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ Set.EqOn v.1 F puncturedDisc ∧
        (special → F 0 = 0)}
      add_mem' := fun ⟨F, hF, hv, h⟩ ⟨G, hG, hw, h'⟩ => ⟨F + G, hF.add hG, fun t ht =>
        congrArg₂ (· + ·) (hv ht) (hw ht), fun hs => by rw [Pi.add_apply, h hs, h' hs, add_zero]⟩
      zero_mem' := ⟨0, differentiableOn_const 0, Set.eqOn_refl _ _, fun _ => rfl⟩
      smul_mem' := fun a _ ⟨F, hF, hv, h⟩ => ⟨a • F, hF.const_smul a, fun t ht =>
        congrArg (a • ·) (hv ht), fun hs => by rw [Pi.smul_apply, h hs, smul_zero]⟩ }
  apply_mem_toSubmodule c v := fun ⟨F, hF, hv, h⟩ =>
    ⟨fun t => (c : ℂ) * F ((c⁻¹ : Circle) * t),
      (hF.comp (differentiable_id.const_mul _).differentiableOn fun t => by
        simp [Circle.norm_coe]).const_mul _,
      fun t ht => congrArg ((c : ℂ) * ·) (hv ((mul_mem_puncturedDisc c⁻¹).2 ht)),
      fun hs => mul_eq_zero_of_right _ (by rw [mul_zero, h hs])⟩

/-- The vector fields that extend to the boundary of the disc and are tangent to it. -/
def boundaryFields : Subrepresentation fieldRotation where
  toSubmodule :=
    { carrier := {v | ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1 \ {0}) ∧
        Set.EqOn v.1 F puncturedDisc ∧ ∀ z : Circle, ∃ r : ℝ, F z = z * (r * I)}
      add_mem' := fun ⟨F, hF, hv, h⟩ ⟨G, hG, hw, h'⟩ => ⟨F + G, hF.add hG, fun t ht =>
        congrArg₂ (· + ·) (hv ht) (hw ht), fun z => by
          obtain ⟨r, hr⟩ := h z
          obtain ⟨s, hs⟩ := h' z
          exact ⟨r + s, by rw [Pi.add_apply, hr, hs, ofReal_add, add_mul, mul_add]⟩⟩
      zero_mem' := ⟨0, continuousOn_const, Set.eqOn_refl _ _, fun _ => ⟨0, by simp⟩⟩
      smul_mem' := fun a _ ⟨F, hF, hv, h⟩ => ⟨a • F, hF.const_smul a, fun t ht =>
        congrArg (a • ·) (hv ht), fun z => by
          obtain ⟨r, hr⟩ := h z
          exact ⟨a * r, by rw [Pi.smul_apply, hr, real_smul, ofReal_mul, mul_assoc,
            mul_left_comm]⟩⟩ }
  apply_mem_toSubmodule c v := fun ⟨F, hF, hv, h⟩ =>
    ⟨fun t => (c : ℂ) * F ((c⁻¹ : Circle) * t),
      continuousOn_const.mul (hF.comp (continuous_id.const_mul _).continuousOn fun t => by
        simp +contextual [Circle.norm_coe]),
      fun t ht => congrArg ((c : ℂ) * ·) (hv ((mul_mem_puncturedDisc c⁻¹).2 ht)), fun z => by
        obtain ⟨r, hr⟩ := h (c⁻¹ * z)
        refine ⟨r, ?_⟩
        beta_reduce
        rw [← Circle.coe_mul, hr, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel_left]⟩

/-- The **infinitesimal automorphisms** of the disc: the holomorphic vector fields that are tangent
to the boundary, and vanish at the centre if it is a special point. -/
def domainH0 : Rep ℝ Circle :=
  .of (X := (interiorFields special ⊓ boundaryFields).toSubmodule)
    (interiorFields special ⊓ boundaryFields).toRepresentation

/-- The **infinitesimal deformations** of the disc: the first cohomology group of the sheaf of the
holomorphic vector fields that are tangent to the boundary, and vanish at the centre if it is a
special point. -/
def domainH1 : Rep ℝ Circle :=
  .of (fieldRotation.quotient (interiorFields special ⊔ boundaryFields).toSubmodule
    (interiorFields special ⊔ boundaryFields).apply_mem_toSubmodule)

/-- The vector field over the punctured disc given by a holomorphic function. -/
def fieldOf (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F puncturedDisc) : puncturedFields :=
  ⟨puncturedDisc.indicator F, hF.congr fun _ h => Set.indicator_of_mem h F,
    fun _ h => Set.indicator_of_notMem h F⟩

/-- **The disc is rigid**: it has no infinitesimal deformations. -/
instance subsingleton_domainH1 : Subsingleton (domainH1 special) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)
  obtain ⟨A, b, hA, hb, h⟩ := exists_laurent_split v.2.1
  have hmem {t : ℂ} (ht : ‖t‖ < 4) : ball (0 : ℂ) 4 ∈ nhds t :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)
  -- the reflection of the principal part
  set R : ℂ → ℂ := fun t => A 0 - conj (A 0) * t ^ 2 - t ^ 3 * conj (b (conj t)) with hR
  have hR' : DifferentiableOn ℂ R (ball 0 4) := by
    refine ((differentiableOn_const _).sub ((differentiableOn_id.pow 2).const_mul _)).sub
      ((differentiableOn_id.pow 3).mul fun t ht => ?_)
    have h1 := (hb.differentiableAt (x := conj t) (hmem (by simpa using ht))).conj_conj
    rw [Complex.conj_conj] at h1
    exact h1.differentiableWithinAt
  have h1 : puncturedDisc ⊆ ball 0 1 := Set.sdiff_subset
  have h2 : ball (0 : ℂ) 1 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have h3 : DifferentiableOn ℂ (fun t => A t - R t) (ball 0 1) := hA.sub (hR'.mono h2)
  set w := fieldOf _ (h3.mono h1)
  have hwA {t : ℂ} (ht : t ∈ puncturedDisc) : w.1 t = A t - R t :=
    Set.indicator_of_mem ht fun t => A t - R t
  have hw : w ∈ (interiorFields special).toSubmodule := ⟨_, h3, fun _ => hwA, fun _ => by simp [hR]⟩
  set F : ℂ → ℂ := fun t => if ‖t‖ < 1 / 2 then (v - w).1 t else t⁻¹ * b t⁻¹ + R t with hF
  have hF' {t : ℂ} (ht : t ∈ puncturedDisc) : (v - w).1 t = F t := by
    simp only [hF]
    split_ifs with h4
    · rfl
    · have h5 : (v - w).1 t = v.1 t - w.1 t := rfl
      rw [h5, hwA ht, h t ht (lt_of_lt_of_le (by norm_num) (not_lt.1 h4))]
      ring
  have hvw : v - w ∈ boundaryFields.toSubmodule := by
    refine ⟨F, fun t ht => ?_, fun _ => hF', fun z => ?_⟩
    · obtain ⟨ht, ht0 : t ≠ 0⟩ := ht
      rcases lt_or_ge ‖t‖ 1 with h4 | h4
      · have h5 := isOpen_puncturedDisc.mem_nhds (mem_puncturedDisc.2 ⟨h4, ht0⟩)
        exact (((v - w).2.1.differentiableAt h5).continuousAt.congr
          (Filter.mem_of_superset h5 fun _ => hF')).continuousWithinAt
      · have h5 : ‖t⁻¹‖ < 4 := by
          rw [norm_inv]
          exact (inv_le_one_of_one_le₀ h4).trans_lt (by norm_num)
        have h6 : ContinuousAt (fun t => t⁻¹ * b t⁻¹ + R t) t :=
          ((continuousAt_inv₀ ht0).mul (ContinuousAt.comp (f := fun t => t⁻¹)
            (hb.differentiableAt (hmem h5)).continuousAt (continuousAt_inv₀ ht0))).add
              (hR'.differentiableAt (hmem ((mem_closedBall_zero_iff.1 ht).trans_lt
                (by norm_num)))).continuousAt
        refine (h6.congr ?_).continuousWithinAt
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt
          (lt_of_lt_of_le (by norm_num) h4 : 1 / 2 < ‖t‖)] with u hu
        exact (if_neg hu.not_gt).symm
    · have h4 : conj (z : ℂ) = (z : ℂ)⁻¹ := by rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
      have h5 : F z = _ := if_neg (by rw [Circle.norm_coe]; norm_num)
      set x : ℂ := (z : ℂ)⁻¹ * ((z : ℂ)⁻¹ * b (z : ℂ)⁻¹ + A 0)
      refine ⟨2 * x.im, ?_⟩
      have h6 : x - conj x = (2 * x.im : ℝ) * I := sub_conj x
      rw [← h6, h5]
      simp only [x, hR, map_mul, map_add, map_inv₀, h4, inv_inv]
      field_simp
      ring
  exact (sub_add_cancel v w).symm ▸ Submodule.add_mem _ (Submodule.mem_sup_right hvw)
    (Submodule.mem_sup_left hw)

/-! ### The infinitesimal automorphisms -/

/-- A number as the first component of a vector. -/
def firstComponent : ℂ →L[ℂ] (Fin 3 → ℂ) :=
  .single ℂ (fun _ => ℂ) 0

/-- A vector field as the first component of a section over the punctured disc. -/
def fieldSection : puncturedFields →ₗ[ℝ] puncturedSections where
  toFun v := ⟨firstComponent ∘ v.1, firstComponent.differentiable.comp_differentiableOn v.2.1,
    fun t ht => (congrArg firstComponent (v.2.2 t ht)).trans (map_zero _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add firstComponent _ _)
  map_smul' a _ := Subtype.ext (funext fun _ => map_smul firstComponent (a : ℂ) _)

/-- The coefficient of `t ^ (k + 1)` in a vector field. -/
def fieldMode (k : ℤ) : puncturedFields →ₗ[ℝ] ℂ :=
  sectionMode 1 1 1 0 k ∘ₗ fieldSection

variable {special}

theorem fieldMode_fieldRotation (c : Circle) (v : puncturedFields) (k : ℤ) :
    fieldMode k (fieldRotation c v) = (c : ℂ) ^ (-k) * fieldMode k v := by
  refine Eq.trans (congrArg (sectionMode 1 1 1 0 k) (Subtype.ext (funext₂ fun t i => ?_)))
    (sectionMode_sectionRotation 1 1 1 c (fieldSection v) 0 k)
  refine Eq.trans ?_ (rotation_pow_apply 1 1 1 c _ i).symm
  fin_cases i
  · simp [discWeight, fieldSection, firstComponent, fieldRotation]
  · simp [discWeight, fieldSection, firstComponent, fieldRotation]
  · simp [discWeight, fieldSection, firstComponent, fieldRotation]

theorem fieldSection_mem {v : puncturedFields} (hv : v ∈ (interiorFields special).toSubmodule) :
    fieldSection v ∈ (interiorSections 1 1 1).toSubmodule := by
  obtain ⟨F, hF, h, -⟩ := hv
  exact ⟨firstComponent ∘ F, firstComponent.differentiable.comp_differentiableOn hF,
    fun t ht => congrArg firstComponent (h ht)⟩

theorem fieldMode_neg {v : puncturedFields} (hv : v ∈ boundaryFields.toSubmodule) (k : ℤ) :
    fieldMode k v + conj (fieldMode (-k) v) = 0 := by
  obtain ⟨F, hF, h, hF'⟩ := hv
  have h1 := sum_sectionMode_eq_zero (P := 1) (Q := 1) (μ := 1) (s := fieldSection v)
    (F := firstComponent ∘ F) (firstComponent.continuous.comp_continuousOn hF)
    (fun t ht => congrArg firstComponent (h ht)) (c := ![1, 0, 0]) (d := ![1, 0, 0]) (fun z => ?_) k
  · simpa [Fin.sum_univ_three, fieldMode] using h1
  · obtain ⟨r, hr⟩ := hF' z
    simp [Fin.sum_univ_three, firstComponent, hr, discWeight]

/-- The vector field `a + r i t - ā t²`. -/
def quadraticField (a : ℂ) (r : ℝ) : puncturedFields :=
  fieldOf (fun t => a + r * I * t - conj a * t ^ 2) (by fun_prop)

theorem quadraticField_apply (a : ℂ) (r : ℝ) {t : ℂ} (ht : t ∈ puncturedDisc) :
    (quadraticField a r).1 t = a + r * I * t - conj a * t ^ 2 :=
  Set.indicator_of_mem ht fun t => a + r * I * t - conj a * t ^ 2

theorem fieldMode_quadraticField (a : ℂ) (r : ℝ) :
    fieldMode (-1) (quadraticField a r) = a ∧ fieldMode 0 (quadraticField a r) = r * I := by
  have h1 : fieldSection (quadraticField a r) = modeSection 1 1 1
      ![fun k => if k = -1 then a else if k = 0 then r * I else -conj a, 0, 0] := by
    refine Subtype.ext (funext₂ fun t i => ?_)
    by_cases ht : t ∈ puncturedDisc
    · refine (congrFun (congrArg firstComponent (quadraticField_apply a r ht)) i).trans
        (Eq.trans ?_ (modeSection_apply _ ht i).symm)
      have h2 : Finset.Ioo (-(((1 : ℕ) + (1 : ℕ)) * (1 : ℕ) : ℤ)) (((1 : ℕ) + (1 : ℕ)) * (1 : ℕ)) =
        {-1, 0, 1} := rfl
      rw [h2]
      fin_cases i
      · simp [firstComponent, discWeight]
        ring
      · simp [firstComponent]
      · simp [firstComponent]
    · rw [(fieldSection _).2.2 t ht, (modeSection _ _ _ _).2.2 t ht]
  constructor
  · refine (congrArg (sectionMode 1 1 1 0 (-1)) h1).trans
      ((sectionMode_modeSection 1 1 1 _ 0 (by simp)).trans ?_)
    simp
  · refine (congrArg (sectionMode 1 1 1 0 0) h1).trans
      ((sectionMode_modeSection 1 1 1 _ 0 (by simp)).trans ?_)
    simp

theorem quadraticField_mem {a : ℂ} (r : ℝ) (ha : special → a = 0) :
    quadraticField a r ∈ (interiorFields special ⊓ boundaryFields).toSubmodule := by
  refine ⟨⟨_, by fun_prop, fun _ => quadraticField_apply a r, fun hs => by simp [ha hs]⟩,
    ⟨_, by fun_prop, fun _ => quadraticField_apply a r, fun z => ⟨r - 2 * (conj a * z).im, ?_⟩⟩⟩
  have h1 : (z : ℂ) * conj (z : ℂ) = 1 := by rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]; simp
  have h2 := sub_conj (conj a * z)
  rw [map_mul, Complex.conj_conj] at h2
  push_cast at h2 ⊢
  linear_combination -z * h2 - a * h1

/-- A vector field is determined by the coefficients of `1` and `t`. -/
theorem eq_zero_of_fieldMode {v : puncturedFields}
    (hv : v ∈ (interiorFields special ⊓ boundaryFields).toSubmodule) (h0 : fieldMode 0 v = 0)
    (h1 : fieldMode (-1) v = 0) : v = 0 := by
  have hi := fieldSection_mem hv.1
  have h2 (k : ℤ) (hk : k ≤ 0) : fieldMode k v = 0 := by
    obtain rfl | rfl | hk : k = 0 ∨ k = -1 ∨ k < -1 := by omega
    exacts [h0, h1, sectionMode_eq_zero hi (by simp [discWeight]; omega)]
  have h3 (k : ℤ) : fieldMode k v = 0 := by
    obtain hk | hk := le_total k 0
    · exact h2 k hk
    · have h4 := fieldMode_neg hv.2 k
      rwa [h2 (-k) (by omega), map_zero, add_zero] at h4
  have h4 : fieldSection v = 0 := eq_zero_of_sectionMode hi fun i k => by
    obtain rfl | hi := eq_or_ne i 0
    · exact h3 k
    · have h5 : sectionMode 1 1 1 i k (fieldSection v) = Real.circleAverage
        (fun t => t ^ (-(k + discWeight 1 1 1 i)) * firstComponent (v.1 t) i) 0 (1 / 2) := rfl
      have h6 (z : ℂ) : firstComponent z i = 0 := by simp [firstComponent, hi]
      simp_rw [h5, h6, mul_zero]
      exact Real.circleAverage_const 0 0 (1 / 2)
  exact Subtype.ext (funext fun t => congrFun (congrFun (congrArg Subtype.val h4) t) 0)

/-- **The infinitesimal automorphisms of the disc** are the vector fields `a + r i t - ā t²`. -/
theorem mem_domainH0_iff {v : puncturedFields} :
    v ∈ (interiorFields special ⊓ boundaryFields).toSubmodule ↔
      ∃ (a : ℂ) (r : ℝ), (special → a = 0) ∧ v = quadraticField a r := by
  refine ⟨fun hv => ?_, fun ⟨a, r, ha, h⟩ => h ▸ quadraticField_mem r ha⟩
  have ha (hs : special) : fieldMode (-1) v = 0 := by
    obtain ⟨F, hF, h, h0⟩ := hv.1
    have h1 : closedBall (0 : ℂ) |1 / 2| ⊆ ball 0 1 :=
      closedBall_subset_ball (by rw [abs_of_pos] <;> norm_num)
    have h2 : Real.circleAverage (fun t => t ^ (-(-1 + discWeight 1 1 1 0)) *
        firstComponent (v.1 t) 0) 0 (1 / 2) = Real.circleAverage F 0 (1 / 2) :=
      Real.circleAverage_congr_sphere fun t ht => by
        rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at ht
        have h3 : t ∈ puncturedDisc :=
          mem_puncturedDisc.2 ⟨ht ▸ by norm_num, norm_pos_iff.1 (ht ▸ by norm_num)⟩
        simp [discWeight, firstComponent, h h3]
    exact h2.trans ((hF.diffContOnCl_ball h1).circleAverage.trans (h0 hs))
  refine ⟨fieldMode (-1) v, (fieldMode 0 v).im, ha, sub_eq_zero.1 (eq_zero_of_fieldMode
    (special := special) (Submodule.sub_mem _ hv (quadraticField_mem _ ha)) ?_ ?_)⟩
  · rw [map_sub, (fieldMode_quadraticField _ _).2]
    have h1 := fieldMode_neg hv.2 0
    rw [neg_zero, add_conj, ofReal_eq_zero] at h1
    exact Complex.ext (by simpa using h1) (by simp)
  · rw [map_sub, (fieldMode_quadraticField _ _).1, sub_self]

/-- The coefficients of `t` and `1` in an infinitesimal automorphism. -/
def domainModes (special : Prop) : domainH0 special →ₗ[ℝ] (Fin 2 → ℂ) :=
  LinearMap.pi fun j => (fieldMode (-j.1)).domRestrict
    (interiorFields special ⊓ boundaryFields).toSubmodule

theorem domainModes_injective : Function.Injective (domainModes special) :=
  (injective_iff_map_eq_zero _).2 fun v hv =>
    Subtype.ext (eq_zero_of_fieldMode v.2 (congrFun hv 0) (congrFun hv 1))

/-- The circle acts on the coefficients by characters. -/
theorem domainModes_apply (c : Circle) (v : domainH0 special) (j : Fin 2) :
    domainModes special ((domainH0 special).ρ c v) j = (c : ℂ) ^ j.1 * domainModes special v j :=
  (fieldMode_fieldRotation c v.1 (-j.1)).trans (by rw [neg_neg, zpow_natCast]; rfl)

theorem domainModes_quadraticField {a : ℂ} {r : ℝ}
    (h : quadraticField a r ∈ (interiorFields special ⊓ boundaryFields).toSubmodule) :
    domainModes special ⟨_, h⟩ = ![r * I, a] := by
  obtain ⟨h1, h2⟩ := fieldMode_quadraticField a r
  exact funext (Fin.forall_fin_two.2 ⟨h2, h1⟩)

/-- **The weights of the circle on the infinitesimal automorphisms of the disc**: the rotations are
fixed, and the vector fields that move the centre have the weight `1`. -/
theorem finrank_weightPart_domainH0 (special : Prop) [Decidable special] (k : ℕ) :
    Module.finrank ℝ (weightPart (domainH0 special).ρ k) =
      if k = 0 then 1 else if k = 1 ∧ ¬special then 2 else 0 := by
  have h1 (v : domainH0 special) : v ∈ weightPart (domainH0 special).ρ k ↔
      ∀ j : Fin 2, j.1 ≠ k → domainModes special v j = 0 :=
    mem_weightPart_iff (n := fun j : Fin 2 => j.1) domainModes_injective domainModes_apply
  have h2 (j : Fin 2) (hj : j.1 = k) (W : Submodule ℝ ℂ) (hW : ∀ b, b ∈ W ↔ ∃ v : domainH0 special,
      (∀ i ≠ j, domainModes special v i = 0) ∧ domainModes special v j = b) :
      Module.finrank ℝ (weightPart (domainH0 special).ρ k) = Module.finrank ℝ W := by
    subst hj
    let f : weightPart (domainH0 special).ρ j →ₗ[ℝ] ℂ :=
      (LinearMap.proj j ∘ₗ domainModes special).domRestrict _
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext
      (domainModes_injective (funext fun i => by
        rw [Submodule.coe_zero, map_zero, Pi.zero_apply]
        obtain rfl | hi := eq_or_ne i j
        exacts [hv, (h1 _).1 v.2 i (Fin.val_ne_of_ne hi)]))
    have hr : LinearMap.range f = W := Submodule.ext fun b => Iff.trans
      ⟨fun ⟨v, hv⟩ => ⟨v.1, fun i hi => (h1 _).1 v.2 i (Fin.val_ne_of_ne hi), hv⟩,
        fun ⟨v, hv, hb⟩ => ⟨⟨v, (h1 _).2 fun i hi => hv i fun h => hi (congrArg _ h)⟩, hb⟩⟩
      (hW b).symm
    rw [← hr, LinearMap.finrank_range_of_inj hf]
  obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 1 < k := by omega
  · rw [h2 0 rfl (ℝ ∙ I) fun b => ?_, finrank_span_singleton I_ne_zero, if_pos rfl]
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨⟨quadraticField 0 r, quadraticField_mem r fun _ => rfl⟩, fun i hi =>
        (congrFun (domainModes_quadraticField _) i).trans (by
          fin_cases i
          exacts [(hi rfl).elim, rfl]), congrFun (domainModes_quadraticField _) 0⟩
    · rintro ⟨⟨v, hv⟩, -, rfl⟩
      obtain ⟨a, r, ha, rfl⟩ := mem_domainH0_iff.1 hv
      exact ⟨r, (congrFun (domainModes_quadraticField hv) 0).symm⟩
  · have h3 (b : ℂ) : (special → b = 0) ↔ ∃ v : domainH0 special,
        (∀ i ≠ 1, domainModes special v i = 0) ∧ domainModes special v 1 = b := by
      constructor
      · exact fun hb => ⟨⟨quadraticField b 0, quadraticField_mem 0 hb⟩, fun i hi =>
          (congrFun (domainModes_quadraticField _) i).trans (by
            fin_cases i
            exacts [by simp, (hi rfl).elim]), congrFun (domainModes_quadraticField _) 1⟩
      · rintro ⟨⟨v, hv⟩, -, rfl⟩
        obtain ⟨a, r, ha, rfl⟩ := mem_domainH0_iff.1 hv
        exact fun hs => (congrFun (domainModes_quadraticField hv) 1).trans (ha hs)
    rw [if_neg one_ne_zero]
    by_cases hs : special
    · rw [h2 1 rfl ⊥ fun b => Iff.trans (by simp [hs]) (h3 b), finrank_bot, if_neg (by simp [hs])]
    · rw [h2 1 rfl ⊤ fun b => Iff.trans (by simp [hs]) (h3 b), finrank_top, finrank_real_complex,
        if_pos ⟨rfl, hs⟩]
  · have h3 : weightPart (domainH0 special).ρ k = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
      domainModes_injective (funext fun i => by
        rw [map_zero, Pi.zero_apply]
        exact (h1 v).1 hv i (by omega))
    rw [h3, finrank_bot, if_neg (by omega), if_neg (by omega)]

/-- The Euler class of the part of the infinitesimal automorphisms that the circle moves. -/
theorem movingEuler_domainH0 {K : Type*} [Field K] [CharZero K] (special : Prop)
    [Decidable special] (w : K) :
    movingEuler (domainH0 special).ρ w = if special then 1 else w := by
  rw [movingEuler_eq _ (Nat.zero_le (if special then 0 else 1)) w fun k hk => ?_]
  · split_ifs <;> simp
  · rw [finrank_weightPart_domainH0, if_neg hk.ne']
    refine if_congr ?_ rfl rfl
    by_cases hs : special <;> simp [hs] <;> omega

/-- The Euler class of the infinitesimal deformations is `1`, as there are none. -/
theorem movingEuler_domainH1 {K : Type*} [Field K] [CharZero K] (special : Prop) (w : K) :
    movingEuler (domainH1 special).ρ w = 1 := by
  rw [movingEuler_eq _ le_rfl w fun k _ => ?_, tsub_self, pow_zero, one_mul, div_self]
  · exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 0)
  · rw [if_neg (by omega), Module.finrank_zero_of_subsingleton]

end GromovWitten.FixedMaps
