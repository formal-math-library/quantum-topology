/-
The punctual Hilbert scheme of three points of a node.
-/
import Canon.Lemmas.Grassmannian.CoframeSection
import Canon.Lemmas.Grassmannian.ProjectiveLine
import Canon.Lemmas.PlaneCurve.TangentDirections

/-!
# Three points on a node

The scheme `C^{[3]}` of the node `x y = 0` consists of the ideals `(x², y², u x + v y²)` and
`(x², y², u y + v x²)`, read modulo `(x y)` and the cube of the maximal ideal: two projective
lines that meet at `(x², y²)`, each the image of a regular map of the projective line.

## Main results

* `FurtherTheory.NodeThree.surjective_linePoint`.
* `FurtherTheory.NodeThree.exists_two_lines`.
-/

open Module Set Topology
open PlaneCurve (X Direction Truncation nestedHilbertImage finite_truncation)

namespace FurtherTheory.NodeThree

attribute [local instance] Grassmannian.classicalTopology

/-- The monomials `1, x, y, x², y²`. -/
noncomputable def idx : Fin 5 → (Fin 2 →₀ ℕ) :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 2, Finsupp.single 1 2]

/-- The truncation of the node at the exponent three. -/
abbrev V : Type := Truncation (X 0 * X 1) (3 + 0)

/-- The five coefficients of a series. -/
noncomputable def coeffs : PlaneCurve.convergentSeries →ₗ[ℂ] (Fin 5 → ℂ) :=
  LinearMap.pi fun i => MvPowerSeries.coeff (idx i) ∘ₗ PlaneCurve.convergentSeries.val.toLinearMap

theorem coeffs_apply (g : PlaneCurve.convergentSeries) (i : Fin 5) :
    coeffs g i = MvPowerSeries.coeff (idx i) g.1 := rfl

/-- The coefficients vanish on the kernel of the truncation. -/
theorem coeffs_eq_zero {g : PlaneCurve.convergentSeries}
    (hg : g ∈ Ideal.span {X 0 * X 1} ⊔ Ideal.span {X 0, X 1} ^ (3 + 0)) : coeffs g = 0 := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  funext i
  rw [map_add, Pi.add_apply, Pi.zero_apply, coeffs_apply, coeffs_apply]
  have h₁ : MvPowerSeries.coeff (idx i) (q * (X 0 * X 1)).1 = 0 := by
    show MvPowerSeries.coeff (idx i) (q.1 * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) = 0
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_mul_monomial, if_neg]
    fin_cases i <;> simp [idx, Finsupp.le_def, Fin.forall_fin_two]
  have h₂ : MvPowerSeries.coeff (idx i) b.1 = 0 := by
    refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_
      (PlaneCurve.le_order_of_mem_origin_pow hb))
    fin_cases i <;> simp [idx] <;> norm_num
  rw [h₁, h₂, add_zero]

/-- The five coefficients of a class in the truncation. -/
noncomputable def coord : V →ₗ[ℂ] (Fin 5 → ℂ) :=
  (((Ideal.span {X 0 * X 1} ⊔ Ideal.span {X 0, X 1} ^ (3 + 0)).restrictScalars ℂ).liftQ coeffs
      fun _ h => coeffs_eq_zero h) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).symm.toLinearMap

theorem coord_mk (g : PlaneCurve.convergentSeries) :
    coord (Ideal.Quotient.mk _ g) = coeffs g := rfl

/-- A class with the given coefficients. -/
noncomputable def ofCoord (c : Fin 5 → ℂ) : PlaneCurve.convergentSeries :=
  c 0 • 1 + c 1 • X 0 + c 2 • X 1 + c 3 • (X 0 * X 0) + c 4 • (X 1 * X 1)

theorem coeffs_ofCoord (c : Fin 5 → ℂ) : coeffs (ofCoord c) = c := by
  classical
  funext i
  rw [coeffs_apply]
  fin_cases i
  · simp [ofCoord, idx, X, MvPowerSeries.constantCoeff_X]
  all_goals
    simp [ofCoord, idx, X, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one, Finsupp.ext_iff, Fin.forall_fin_two]

theorem coord_injective : Function.Injective coord := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [coord_mk] at hw
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  have h0 : g ∈ Ideal.span {X 0, X 1} := (PlaneCurve.mem_origin_iff g).2 (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]; exact congrFun hw 0)
  obtain ⟨u, v, r, hr, rfl⟩ := PlaneCurve.exists_linear_add g h0
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 (PlaneCurve.origin_pow_le 2
    (show r ∈ (PlaneCurve.origin ^ 2).restrictScalars ℂ from
      (Submodule.restrictScalars_mem ℂ _ r).2 (pow_two PlaneCurve.origin ▸ hr)))
  have hs' : ∃ a b c : ℂ, s = a • (X 0 * X 0) + b • (X 0 * X 1) + c • (X 1 * X 1) := by
    rw [pow_two] at hs
    refine Submodule.mul_induction_on hs (fun y hy z hz => ?_) fun y z hy hz => ?_
    · obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hy
      obtain ⟨p', q', rfl⟩ := Submodule.mem_span_pair.1 hz
      refine ⟨p * p', p * q' + q * p', q * q', ?_⟩
      simp only [Algebra.smul_def, map_add, map_mul]
      ring
    · obtain ⟨a, b, c, rfl⟩ := hy
      obtain ⟨a', b', c', rfl⟩ := hz
      exact ⟨a + a', b + b', c + c', by module⟩
  obtain ⟨a, b, c, rfl⟩ := hs'
  have ht' : coeffs t = 0 := coeffs_eq_zero (Ideal.mem_sup_right ht)
  have hb : coeffs (b • (X 0 * X 1)) = 0 := by
    rw [map_smul, coeffs_eq_zero (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), smul_zero]
  have hlin : coeffs (ofCoord ![0, u, v, a, c]) = 0 := by
    have e : u • X 0 + v • X 1 + r = ofCoord ![0, u, v, a, c] + b • (X 0 * X 1) + t := by
      rw [← hst]
      simp [ofCoord]
      abel
    rwa [e, map_add, map_add, hb, ht', add_zero, add_zero] at hw
  rw [coeffs_ofCoord] at hlin
  have hu : u = 0 := congrFun hlin 1
  have hv : v = 0 := congrFun hlin 2
  have ha : a = 0 := congrFun hlin 3
  have hc : c = 0 := congrFun hlin 4
  rw [← hst, hu, hv, ha, hc]
  simp only [zero_smul, zero_add, add_zero]
  exact add_mem (Submodule.smul_of_tower_mem _ b (Ideal.mem_sup_left
    (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_right ht)

theorem coord_surjective : Function.Surjective coord :=
  fun c => ⟨Ideal.Quotient.mk _ (ofCoord c), by rw [coord_mk, coeffs_ofCoord]⟩

/-- Multiplication by `x` and by `y` in coordinates. -/
theorem coord_truncationX_mul (w : V) :
    coord (PlaneCurve.truncationX _ _ 0 * w) = ![0, coord w 0, 0, coord w 1, 0] ∧
      coord (PlaneCurve.truncationX _ _ 1 * w) = ![0, 0, coord w 0, 0, coord w 2] := by
  classical
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [PlaneCurve.truncationX, PlaneCurve.truncationX, ← map_mul, ← map_mul, coord_mk, coord_mk,
    coord_mk]
  constructor <;> funext i
  · show MvPowerSeries.coeff (idx i) (MvPowerSeries.X 0 * g.1) = _
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    fin_cases i <;>
      simp [idx, coeffs_apply, Finsupp.le_def, Fin.forall_fin_two, ← Finsupp.single_tsub]
  · show MvPowerSeries.coeff (idx i) (MvPowerSeries.X 1 * g.1) = _
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    fin_cases i <;>
      simp [idx, coeffs_apply, Finsupp.le_def, Fin.forall_fin_two, ← Finsupp.single_tsub]

/-- The coordinate of a line: `x` for the first, `y` for the second. -/
def own : Bool → Fin 5 := fun b => if b then 2 else 1

/-- The coordinate that vanishes on a line: `y` for the first, `x` for the second. -/
def other : Bool → Fin 5 := fun b => if b then 1 else 2

/-- The square that varies with the line's own coordinate: `y²` for the first, `x²` for the
second. -/
def opp : Bool → Fin 5 := fun b => if b then 3 else 4

/-- The conditions of the point with parameters `d` on the line `b`. -/
noncomputable def forms (b : Bool) (d : ℂ × ℂ) : Fin 3 → Dual ℂ V :=
  ![LinearMap.proj 0 ∘ₗ coord, LinearMap.proj (other b) ∘ₗ coord,
    (d.1 • LinearMap.proj (own b) + d.2 • LinearMap.proj (opp b)) ∘ₗ coord]

theorem mem_ker_forms {b : Bool} {d : ℂ × ℂ} {w : V} :
    w ∈ (⨅ i, LinearMap.ker (forms b d i)) ↔ coord w 0 = 0 ∧ coord w (other b) = 0 ∧
      d.1 * coord w (own b) + d.2 * coord w (opp b) = 0 := by
  simp [Submodule.mem_iInf, Fin.forall_fin_succ, forms]

theorem forms_surjective (b : Bool) (d : Direction) :
    Function.Surjective (LinearMap.pi (forms b d.1)) := by
  intro c
  have hd : d.1.1 ≠ 0 ∨ d.1.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact d.2 (Prod.ext h.1 h.2)
  obtain ⟨u, v, huv⟩ : ∃ u v : ℂ, d.1.1 * u + d.1.2 * v = c 2 := by
    rcases hd with h | h
    · exact ⟨c 2 / d.1.1, 0, by field_simp; ring⟩
    · exact ⟨0, c 2 / d.1.2, by field_simp; ring⟩
  obtain ⟨w, hw⟩ := coord_surjective
    (Function.update (Function.update (Function.update (Pi.single 0 (c 0)) (other b) (c 1))
      (own b) u) (opp b) v)
  refine ⟨w, funext fun i => ?_⟩
  cases b <;> fin_cases i <;> simp [forms, hw, other, own, opp, huv]

theorem exists_point (b : Bool) (d : Direction) :
    ∃ P : Grassmannian ℂ V 3, P.IsCoframe (forms b d.1) := by
  obtain ⟨P, hP⟩ := Grassmannian.exists_toSubmodule_eq (l := 3)
    (LinearMap.ker (LinearMap.pi (forms b d.1))) (by
      rw [((LinearMap.pi (forms b d.1)).quotKerEquivOfSurjective (forms_surjective b d)).rank_eq]
      simp)
  exact ⟨P, by rw [Grassmannian.IsCoframe, hP, LinearMap.ker_pi]⟩

/-- The point with parameters `d` on the line `b`. -/
noncomputable def point (b : Bool) (d : Direction) : Grassmannian ℂ V 3 :=
  (exists_point b d).choose

theorem point_isCoframe (b : Bool) (d : Direction) :
    (point b d).IsCoframe (forms b d.1) :=
  (exists_point b d).choose_spec

theorem mem_point {b : Bool} {d : Direction} {w : V} :
    w ∈ (point b d).toSubmodule ↔ coord w 0 = 0 ∧ coord w (other b) = 0 ∧
      d.1.1 * coord w (own b) + d.1.2 * coord w (opp b) = 0 := by
  rw [← mem_ker_forms, point_isCoframe b d]

theorem point_mem (b : Bool) (d : Direction) :
    (point b d, point b d) ∈ nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0) := by
  refine (PlaneCurve.mem_nestedHilbertImage_iff (f := X 0 * X 1) (l := 3) (m := 0) le_rfl _).2
    ⟨le_rfl, fun i w hw => ?_⟩
  obtain ⟨h0, ho, h⟩ := mem_point.1 hw
  refine mem_point.2 ?_
  fin_cases i
  · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, (coord_truncationX_mul w).1]
    cases b <;> simp_all [other, own, opp]
  · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, (coord_truncationX_mul w).2]
    cases b <;> simp_all [other, own, opp]

/-- The point with parameters `d` on the line `b`, in the scheme. -/
noncomputable def linePoint (b : Bool) (d : Direction) :
    nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0) :=
  ⟨_, point_mem b d⟩

theorem linePoint_eq_iff_point {b b' : Bool} {d e : Direction} :
    linePoint b d = linePoint b' e ↔ point b d = point b' e :=
  ⟨fun h => congrArg (fun W : nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0) => W.1.1) h,
    fun h => Subtype.ext (Prod.ext h h)⟩

theorem linePoint_eq_iff {b : Bool} {d e : Direction} :
    linePoint b d = linePoint b e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := by
  rw [linePoint_eq_iff_point]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := coord_surjective
      (Function.update (Function.update 0 (own b) d.1.2) (opp b) (-d.1.1))
    have hm : w ∈ (point b d).toSubmodule := mem_point.2 (by
      cases b <;> simp [hw, other, own, opp] <;> ring)
    rw [h, mem_point] at hm
    cases b <;> simp [hw, other, own, opp] at hm <;> linear_combination -hm
  · intro h
    refine Grassmannian.ext (SetLike.ext fun w => ?_)
    rw [mem_point, mem_point]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    obtain ⟨⟨a, c⟩, hd⟩ := d
    obtain ⟨⟨a', c'⟩, he⟩ := e
    simp only at h ⊢
    rw [Ne, Prod.ext_iff, not_and_or] at hd he
    constructor <;> intro h'
    · rcases hd with hd | hd <;> apply (mul_eq_zero.1 _).resolve_left hd
      · linear_combination a' * h' + coord w (opp b) * h
      · linear_combination c' * h' - coord w (own b) * h
    · rcases he with he | he <;> apply (mul_eq_zero.1 _).resolve_left he
      · linear_combination a * h' - coord w (opp b) * h
      · linear_combination c * h' + coord w (own b) * h

/-- The two lines meet only at the parameters `(1, 0)`. -/
theorem linePoint_eq_linePoint_not {d e : Direction} :
    linePoint false d = linePoint true e ↔ d.1.2 = 0 ∧ e.1.2 = 0 := by
  rw [linePoint_eq_iff_point]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := coord_surjective ![0, d.1.2, 0, 0, -d.1.1]
    obtain ⟨w', hw'⟩ := coord_surjective ![0, 0, e.1.2, -e.1.1, 0]
    have hm : w ∈ (point false d).toSubmodule := mem_point.2 (by
      simp [hw, other, own, opp]; ring)
    have hm' : w' ∈ (point true e).toSubmodule := mem_point.2 (by
      simp [hw', other, own, opp]; ring)
    rw [h, mem_point] at hm
    rw [← h, mem_point] at hm'
    simp [hw, other, own, opp] at hm
    simp [hw', other, own, opp] at hm'
    exact ⟨hm, hm'⟩
  · rintro ⟨hd, he⟩
    refine Grassmannian.ext (SetLike.ext fun w => ?_)
    rw [mem_point, mem_point]
    have h1 : d.1.1 ≠ 0 := fun h => d.2 (Prod.ext h hd)
    have h2 : e.1.1 ≠ 0 := fun h => e.2 (Prod.ext h he)
    simp [hd, he, h1, h2, other, own]
    tauto

/-- Every ideal of colength three lies on one of the two lines. -/
theorem surjective_linePoint (Z : nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) :
    ∃ b d, linePoint b d = Z := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  obtain ⟨⟨W, W'⟩, hZ⟩ := Z
  obtain ⟨hle, hmul⟩ :=
    (PlaneCurve.mem_nestedHilbertImage_iff (f := X 0 * X 1) (l := 3) (m := 0) le_rfl _).1 hZ
  have hV : finrank ℂ V = 5 := by
    rw [(LinearEquiv.ofBijective coord ⟨coord_injective, coord_surjective⟩).finrank_eq,
      finrank_fin_fun]
  have hd : ∀ U : Grassmannian ℂ V 3, finrank ℂ U.toSubmodule = 2 := fun U => by
    have := U.toSubmodule.finrank_quotient_add_finrank
    rw [Grassmannian.finrank_quotient, hV] at this
    omega
  have hWW : W' = W := Grassmannian.ext
    (Submodule.eq_of_le_of_finrank_eq hle ((hd W').trans (hd W).symm))
  have hx : ∀ w ∈ W.toSubmodule, PlaneCurve.truncationX _ _ 0 * w ∈ W.toSubmodule := fun w hw =>
    hWW ▸ hmul 0 w hw
  have hy : ∀ w ∈ W.toSubmodule, PlaneCurve.truncationX _ _ 1 * w ∈ W.toSubmodule := fun w hw =>
    hWW ▸ hmul 1 w hw
  let E := LinearEquiv.ofBijective coord ⟨coord_injective, coord_surjective⟩
  let U : Submodule ℂ (Fin 5 → ℂ) := W.toSubmodule.map coord
  have hU2 : finrank ℂ U = 2 :=
    (LinearEquiv.finrank_eq (E.submoduleMap W.toSubmodule)).symm.trans (hd W)
  have hUx : ∀ c ∈ U, ![0, c 0, 0, c 1, 0] ∈ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hx w hw, (coord_truncationX_mul w).1⟩
  have hUy : ∀ c ∈ U, ![0, 0, c 0, 0, c 2] ∈ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hy w hw, (coord_truncationX_mul w).2⟩
  have hthree : ∀ a b c, a ∈ U → b ∈ U → c ∈ U → ¬ LinearIndependent ℂ ![a, b, c] :=
    fun a b c ha hb hc h => by
      have h' : LinearIndependent ℂ fun i : Fin 3 => (⟨![a, b, c] i,
          by fin_cases i <;> assumption⟩ : U) :=
        LinearIndependent.of_comp U.subtype h
      have := h'.fintype_card_le_finrank
      rw [hU2, Fintype.card_fin] at this
      omega
  have h0 : ∀ c ∈ U, c 0 = 0 := fun c hc => by
    by_contra hne
    refine hthree c _ _ hc (hUx c hc) (hUy c hc) (Fintype.linearIndependent_iff.2 fun g hg => ?_)
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    have e2 := congrFun hg 2
    simp [Fin.sum_univ_three, hne] at e0 e1 e2
    intro i
    fin_cases i <;> simp_all
  have h12 : (∀ c ∈ U, c 2 = 0) ∨ ∀ c ∈ U, c 1 = 0 := by
    by_contra h
    push Not at h
    obtain ⟨⟨a, ha, ha2⟩, c, hc, hc1⟩ := h
    have hx' := hUx c hc
    have hy' := hUy a ha
    refine hthree c _ _ hc hx' hy' (Fintype.linearIndependent_iff.2 fun g hg => ?_)
    have e1 := congrFun hg 1
    have e3 := congrFun hg 3
    have e4 := congrFun hg 4
    simp [Fin.sum_univ_three, h0 c hc, h0 a ha, hc1] at e1 e3 e4
    intro i
    fin_cases i <;> simp_all
  obtain ⟨b, hb⟩ : ∃ b, ∀ c ∈ U, c (other b) = 0 :=
    h12.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  let L : U →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi ![LinearMap.proj (own b) ∘ₗ U.subtype, LinearMap.proj (opp b) ∘ₗ U.subtype]
  obtain ⟨d, hd0, hdU⟩ : ∃ d : ℂ × ℂ, d ≠ 0 ∧
      ∀ c ∈ U, d.1 * c (own b) + d.2 * c (opp b) = 0 := by
    by_cases hall : ∀ c ∈ U, c (own b) = 0
    · exact ⟨(1, 0), by simp, fun c hc => by simp [hall c hc]⟩
    push Not at hall
    obtain ⟨c, hc, hown⟩ := hall
    refine ⟨(c (opp b), -c (own b)), fun h => hown (neg_eq_zero.1 (congrArg Prod.snd h)),
      fun a ha => ?_⟩
    by_contra hne
    have hz := hb c hc
    have hz' := hb a ha
    obtain ⟨e, he, hesq, hee⟩ : ∃ e ∈ U, e (own b) = 0 ∧ (e = if b then ![0, 0, 0, 0, c 2]
        else ![0, 0, 0, c 1, 0]) := by
      cases b
      · refine ⟨_, ?_, ?_, rfl⟩
        · simpa [h0 c hc] using hUx c hc
        · simp [own]
      · refine ⟨_, ?_, ?_, rfl⟩
        · simpa [h0 c hc] using hUy c hc
        · simp [own]
    refine hthree c e a hc he ha (Fintype.linearIndependent_iff.2 fun g hg => ?_)
    have e1 := congrFun hg (own b)
    have e4 := congrFun hg (opp b)
    have e3 := congrFun hg (if b then 4 else 3)
    cases b <;> simp [Fin.sum_univ_three, hee, own, opp] at hown hne e1 e3 e4 <;>
    · have g2 : g 2 = 0 := (mul_eq_zero.1 (by
        first
        | linear_combination c 4 * e1 - c 1 * e4
        | linear_combination c 3 * e1 - c 2 * e4)).resolve_right hne
      have g0 : g 0 = 0 := by simpa [g2, hown] using e1
      have g1 : g 1 = 0 := by simpa [g2, g0, hown] using e3
      intro i
      fin_cases i <;> assumption
  refine ⟨b, ⟨d, hd0⟩, Subtype.ext ?_⟩
  have hWP : W = point b ⟨d, hd0⟩ := Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
    (fun w hw => mem_point.2 ⟨h0 _ ⟨w, hw, rfl⟩, hb _ ⟨w, hw, rfl⟩, hdU _ ⟨w, hw, rfl⟩⟩)
    ((hd W).trans (hd _).symm))
  exact Prod.ext hWP.symm (hWP.symm.trans hWW.symm)

/-- The points move continuously with the parameters. -/
theorem continuous_linePoint (b : Bool) : Continuous (linePoint b) := by
  let _ : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
  have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
  have : ContinuousSMul ℂ (Dual ℂ V) := IsModuleTopology.toContinuousSMul ℂ _
  have : ContinuousAdd (Dual ℂ V) := IsModuleTopology.toContinuousAdd ℂ _
  have hli : ∀ d : Direction, LinearIndependent ℂ (forms b d.1) := fun d =>
    (point_isCoframe b d).linearIndependent
  have hc : Continuous fun d : Direction => (⟨forms b d.1, hli d⟩ :
      {ψ : Fin 3 → Dual ℂ V // LinearIndependent ℂ ψ}) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · refine ((continuous_subtype_val.fst.smul continuous_const).add
        (continuous_subtype_val.snd.smul continuous_const)).congr
          (f := fun d : Direction => d.1.1 • ((LinearMap.proj (own b)).comp coord) +
            d.1.2 • ((LinearMap.proj (opp b)).comp coord)) fun d => LinearMap.ext fun a => ?_
      simp [forms]
  have hp : Continuous (point b) := by
    refine continuous_induced_rng.2 ?_
    let _ : TopologicalSpace (Submodule ℂ V) :=
      .coinduced (fun ψ : {ψ : Fin 3 → Dual ℂ V // LinearIndependent ℂ ψ} =>
        ⨅ i, LinearMap.ker (ψ.1 i)) inferInstance
    exact (continuous_coinduced_rng.comp hc).congr fun d => point_isCoframe b d
  exact (hp.prodMk hp).subtype_mk _

/-- The projective line, as the pairs in `G(1, ℂ²) × G(0, ℂ²)`. -/
abbrev Line : Type :=
  ↥(univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))

open OnePoint Filter in
/-- The line `b` is a copy of the one-point compactification of the plane, its meeting point
having the coordinate zero. -/
theorem exists_coordinate (b : Bool) :
    ∃ e : ↥(range (linePoint b)) ≃ₜ OnePoint ℂ,
      e ⟨linePoint b ⟨(1, 0), by simp⟩, mem_range_self _⟩ = ((0 : ℂ) : OnePoint ℂ) := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  have : T2Space (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) := by
    obtain ⟨n, _, -, ⟨e⟩⟩ := (PlaneCurve.isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1)
      (l := 3) (m := 0) le_rfl).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
    exact e.isEmbedding.t2Space
  let P : Direction → range (linePoint b) := fun d => ⟨linePoint b d, mem_range_self d⟩
  have hP : Continuous P := (continuous_linePoint b).subtype_mk _
  have heq : ∀ d e, P d = P e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := fun d e =>
    Subtype.ext_iff.trans linePoint_eq_iff
  let ψ : OnePoint ℂ → range (linePoint b) := fun p =>
    p.elim (P ⟨(0, 1), by simp⟩) fun t => P ⟨(1, t), by simp⟩
  have hψc : Continuous ψ := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    refine ⟨?_, hP.comp
      (Continuous.subtype_mk (f := fun t : ℂ => ((1, t) : ℂ × ℂ)) (by fun_prop) fun t => by simp)⟩
    have hlim : Tendsto (fun t : ℂ => (⟨(t⁻¹, 1), by simp⟩ : Direction))
        (cocompact ℂ) (𝓝 ⟨(0, 1), by simp⟩) := by
      rw [tendsto_subtype_rng, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.prodMk_nhds tendsto_const_nhds
    refine ((hP.tendsto _).comp hlim).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
    refine (heq _ _).2 ?_
    have : t ≠ 0 := ht
    field_simp
  have hψ : Function.Bijective ψ := by
    refine ⟨fun p q h => ?_, fun W => ?_⟩
    · induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
        simp [ψ, heq] at h ⊢
      exact h.symm
    · obtain ⟨_, ⟨⟨u, v⟩, hd⟩, rfl⟩ := W
      by_cases hu : u = 0
      · refine ⟨∞, ?_⟩
        subst hu
        exact (heq ⟨(0, 1), by simp⟩ ⟨(0, v), hd⟩).2 (by simp)
      · exact ⟨((v / u : ℂ) : OnePoint ℂ),
          (heq ⟨(1, v / u), by simp⟩ ⟨(u, v), hd⟩).2 (by field_simp)⟩
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ) hψc).symm, ?_⟩
  rw [Homeomorph.symm_apply_eq]
  rfl

open Grassmannian (IsCoframe pluckerCoord pairCoord) in
/-- Each line is the image of a regular map of the projective line, a homeomorphism onto it. -/
theorem exists_regular (b : Bool) :
    ∃ e : Line ≃ₜ ↥(range (linePoint b)),
      Grassmannian.IsRegularPairMap (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 ×
          Grassmannian ℂ (Fin 2 → ℂ) 0)) (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0))
        fun W => (e W).1 := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  choose co hco using fun W : Line => Grassmannian.exists_isCoframe W.1.1
  let dir (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) : ℂ × ℂ := (φ 0 (Pi.single 0 1), φ 0 (Pi.single 1 1))
  have hdir : ∀ (U : Grassmannian ℂ (Fin 2 → ℂ) 1) (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)),
      IsCoframe U φ → dir φ ≠ 0 := fun U φ h h0 => by
    obtain ⟨v, hv⟩ := h.pi_surjective fun _ => 1
    have : φ 0 = 0 := (Pi.basisFun ℂ (Fin 2)).ext fun i => by
      fin_cases i
      · simpa [Pi.basisFun_apply] using congrArg Prod.fst h0
      · simpa [Pi.basisFun_apply] using congrArg Prod.snd h0
    simpa [this] using congrFun hv 0
  have hexp : ∀ (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ),
      φ 0 v = v 0 * (dir φ).1 + v 1 * (dir φ).2 := fun φ v => by
    conv_lhs => rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by
      ext k; fin_cases k <;> simp]
    simp [dir]
  let g : Line → range (linePoint b) := fun W =>
    ⟨linePoint b ⟨dir (co W), hdir _ _ (hco W)⟩, mem_range_self _⟩
  have hg : ∀ (W : Line) (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (h : IsCoframe W.1.1 φ),
      (g W).1 = linePoint b ⟨dir φ, hdir _ _ h⟩ := fun W φ h => by
    refine linePoint_eq_iff.2 ?_
    obtain ⟨k, hk⟩ := (hco W).pluckerCoord_proportional h
    have h0 := hk fun _ => Pi.single 0 1
    have h1 := hk fun _ => Pi.single 1 1
    simp [pluckerCoord] at h0 h1
    simp only [dir, h0, h1]
    ring
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun W₀ => ?_
    obtain ⟨N, σ, hN, hW₀, hσ, hσN⟩ := Grassmannian.exists_section_coframe W₀.1.1
    let O : Set Line := (fun W : Line => W.1.1) ⁻¹' N
    have hO : IsOpen O := hN.preimage (continuous_fst.comp continuous_subtype_val)
    refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hW₀)
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have hd : Continuous fun W : O => ((σ W.1.1.1 0 0, σ W.1.1.1 0 1) : ℂ × ℂ) := by fun_prop
    have hσd : ∀ W : O, (σ W.1.1.1 0 0, σ W.1.1.1 0 1) =
        dir (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) (σ W.1.1.1)) := fun W => by
      simp [dir, Grassmannian.rowForms, Basis.constr_apply_fintype, Pi.single_apply]
    refine ((continuous_linePoint b).comp (hd.subtype_mk fun W => ?_)).congr fun W => ?_
    · rw [hσd]; exact hdir _ _ (hσN _ W.2)
    · refine Eq.trans ?_ (hg W.1 _ (hσN _ W.2)).symm
      simp only [Function.comp_apply, hσd]
  have hfull : ∀ U U' : Grassmannian ℂ (Fin 2 → ℂ) 0, U = U' := fun U U' => by
    obtain ⟨ψ, hψ⟩ := Grassmannian.exists_isCoframe U
    obtain ⟨ψ', hψ'⟩ := Grassmannian.exists_isCoframe U'
    exact Grassmannian.ext (SetLike.ext fun v =>
      iff_of_true (hψ.mem_iff.2 fun i => i.elim0) (hψ'.mem_iff.2 fun i => i.elim0))
  have hinj : Function.Injective g := fun W W' h => by
    have hd := linePoint_eq_iff.1 (Subtype.ext_iff.1 h)
    refine Subtype.ext (Prod.ext (Grassmannian.ext (SetLike.ext fun v => ?_)) (hfull _ _))
    rw [(hco W).mem_iff, (hco W').mem_iff, Fin.forall_fin_one, Fin.forall_fin_one, hexp, hexp]
    have hne := hdir _ _ (hco W)
    have hne' := hdir _ _ (hco W')
    rw [Ne, Prod.ext_iff, not_and_or] at hne hne'
    set a := dir (co W)
    set a' := dir (co W')
    constructor <;> intro h'
    · rcases hne with hne | hne <;> apply (mul_eq_zero.1 _).resolve_left hne
      · linear_combination a'.1 * h' + v 1 * hd
      · linear_combination a'.2 * h' - v 0 * hd
    · rcases hne' with hne' | hne' <;> apply (mul_eq_zero.1 _).resolve_left hne'
      · linear_combination a.1 * h' - v 1 * hd
      · linear_combination a.2 * h' + v 0 * hd
  have hsurj : Function.Surjective g := by
    rintro ⟨_, d, rfl⟩
    let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ => ![d.1.1, d.1.2]
    have hdA : dir (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) A) = d.1 := by
      simp [dir, A, Grassmannian.rowForms, Basis.constr_apply_fintype, Pi.single_apply]
    have hli : LinearIndependent ℂ (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) A) :=
      linearIndependent_unique_iff.2 fun h => d.2 (by
        rw [← hdA]
        simp only [Fin.default_eq_zero] at h
        simp [dir, h])
    obtain ⟨U, hU⟩ := Grassmannian.exists_isCoframe_rowForms hli
    obtain ⟨U', -⟩ := Grassmannian.exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2))
      (A := (Matrix.of fun i : Fin 0 => i.elim0 : Matrix (Fin 0) (Fin 2) ℂ))
      linearIndependent_empty_type
    refine ⟨⟨(U, U'), trivial⟩, Subtype.ext ((hg _ _ hU).trans ?_)⟩
    simp only [hdA]
  have : CompactSpace Line := (Grassmannian.isZariskiClosedPair_univ 2 1 0).compactSpace
  have : T2Space (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) := by
    obtain ⟨n, _, -, ⟨e⟩⟩ := (PlaneCurve.isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1)
      (l := 3) (m := 0) le_rfl).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
    exact e.isEmbedding.t2Space
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hgc, ?_⟩
  show Grassmannian.IsRegularPairMap _ _ fun W => (g W).1
  let c (j : Fin 2) : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ) := .inl fun _ => Pi.single j 1
  let F (w : Fin 3 → V) : MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
    MvPolynomial.C (pluckerCoord (forms b (1, 0)) w) * MvPolynomial.X (c 0) +
      MvPolynomial.C (pluckerCoord (forms b (0, 1)) w) * MvPolynomial.X (c 1)
  have hF : ∀ (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ)) w,
      MvPolynomial.eval (pairCoord φ ψ) (F w) = pluckerCoord (forms b (dir φ)) w := by
    intro φ ψ w
    simp [F, c, pairCoord, pluckerCoord, forms, dir, Matrix.det_fin_three]
    ring
  intro W
  refine ⟨F, F, fun φ ψ hφ _ => ?_, fun y φ ψ φ' ψ' hφ _ hφ' hψ' => ?_⟩
  · simp only [hF]
    exact ⟨(point_isCoframe b ⟨dir φ, hdir _ _ hφ⟩).exists_pluckerCoord_ne_zero,
      (point_isCoframe b ⟨dir φ, hdir _ _ hφ⟩).exists_pluckerCoord_ne_zero⟩
  · simp only [hg y φ hφ] at hφ' hψ'
    obtain ⟨k, hk⟩ := IsCoframe.pluckerCoord_proportional
      (point_isCoframe b ⟨dir φ, hdir _ _ hφ⟩) hφ'
    obtain ⟨k', hk'⟩ := IsCoframe.pluckerCoord_proportional
      (point_isCoframe b ⟨dir φ, hdir _ _ hφ⟩) hψ'
    simp only [hF]
    exact ⟨fun v v' => by rw [hk v, hk v']; ring, fun v v' => by rw [hk' v, hk' v']; ring⟩

/-- **`C^{[3]}` of the node is two projective lines meeting in one point.** -/
theorem exists_two_lines :
    ∃ (S T : Set (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0))) (p : _)
      (eS : S ≃ₜ OnePoint ℂ) (eT : T ≃ₜ OnePoint ℂ),
      IsClosed S ∧ IsClosed T ∧ S ∪ T = univ ∧ S ∩ T = {p} ∧
      (∀ h : p ∈ S, eS ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ)) ∧
      (∀ h : p ∈ T, eT ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ)) ∧
      (∃ e : Line ≃ₜ S, Grassmannian.IsRegularPairMap (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 ×
          Grassmannian ℂ (Fin 2 → ℂ) 0)) _ fun W => (e W).1) ∧
      ∃ e : Line ≃ₜ T, Grassmannian.IsRegularPairMap (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 ×
          Grassmannian ℂ (Fin 2 → ℂ) 0)) _ fun W => (e W).1 := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  have : T2Space (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) := by
    obtain ⟨n, _, -, ⟨e⟩⟩ := (PlaneCurve.isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1)
      (l := 3) (m := 0) le_rfl).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
    exact e.isEmbedding.t2Space
  have hmeet : linePoint false ⟨(1, 0), by simp⟩ = linePoint true ⟨(1, 0), by simp⟩ :=
    linePoint_eq_linePoint_not.2 ⟨rfl, rfl⟩
  obtain ⟨eS, hS⟩ := exists_coordinate false
  obtain ⟨eT, hT⟩ := exists_coordinate true
  have hcl : ∀ b, IsClosed (range (linePoint b)) := fun b => by
    obtain ⟨e, -⟩ := exists_coordinate b
    exact (isCompact_iff_compactSpace.2 e.symm.compactSpace).isClosed
  refine ⟨range (linePoint false), range (linePoint true), linePoint false ⟨(1, 0), by simp⟩,
    eS, eT, hcl false, hcl true, eq_univ_of_forall fun Z => ?_, ?_, fun _ => hS, fun h => ?_,
    exists_regular false, exists_regular true⟩
  · obtain ⟨b, d, rfl⟩ := surjective_linePoint Z
    cases b
    exacts [Or.inl (mem_range_self d), Or.inr (mem_range_self d)]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self _, hmeet ▸ mem_range_self _⟩)
    rintro Z ⟨⟨d, rfl⟩, e, he⟩
    exact linePoint_eq_iff.2 (by simp [(linePoint_eq_linePoint_not.1 he.symm).1])
  · exact (congrArg eT (Subtype.ext hmeet)).trans hT

end FurtherTheory.NodeThree
