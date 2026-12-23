import Canon.Lemmas.FurtherProofs.HTriangulationLimit.PinchedUnbounded
import Canon.Lemmas.FurtherProofs.PrintedClaims.AndersenKashaev

/-!
# No limit on a pinched triangulation

On a pinched triangulation let some angles, which may be zero, give the weight `0` to one edge and
`2π` to the others.  If this edge belongs to a third tetrahedron, the partition values, multiplied
by the quantum dilogarithm of the weight of the edge, are unbounded as the weights tend to these
values.

## Main definitions

* `FurtherProofs.HTriangulationLimit.angleWeight`: the weights of arbitrary angles.

## Main results

* `FurtherProofs.HTriangulationLimit.IsPinched.frequently_lt_norm`
-/

noncomputable section

open Filter QuantisationTheory.FiveTwo QuantumTeichmuller FurtherProofs.AndersenKashaev TuraevViro
open scoped Real Topology

namespace FurtherProofs.HTriangulationLimit

variable {X : OrderedTriangulation}

open Classical in
/-- The weights of angles that need not be positive. -/
def angleWeight (a : X.Tet → Fin 3 → ℝ) (e : X.Edge) : ℝ :=
  ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = e then a x.1 x.2.parameterIndex else 0

/-- The weights depend continuously on the angles. -/
theorem continuous_angleWeight : Continuous (angleWeight (X := X)) := by
  classical
  refine continuous_pi fun e => continuous_finsetSum _ fun x _ => ?_
  split_ifs <;> fun_prop

/-- Between `0` and `2π` the factor of a weight is continuous and does not vanish. -/
theorem continuousAt_knotFactor {b : ℝ} (hb : 0 < b) {v : ℝ} (hv : v ∈ Set.Ioo 0 (2 * π)) :
    ContinuousAt (knotFactor b) v ∧ knotFactor b v ≠ 0 := by
  have hp := isParameter_ofReal hb
  have hh := hp.halfWidth_pos
  have hπ := Real.pi_pos
  have hQ : ((b : ℂ) + (b : ℂ)⁻¹).re = 2 * halfWidth (b : ℂ) := by
    simpa using congrArg Complex.re hp.add_inv_eq
  have e : knotFactor b = fun v : ℝ =>
      Complex.faddeevPhiC b ((((v - π) / π * halfWidth (b : ℂ) : ℝ) : ℂ) * Complex.I) :=
    funext fun v => congrArg (Complex.faddeevPhiC b) <| by
      rw [planckConstant, hQ, ← inv_pow, Real.sqrt_sq (by positivity)]
      have h1 : (halfWidth (b : ℂ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
      have h2 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
      push_cast
      field_simp
      linear_combination ((π : ℂ) - v) * Complex.I_sq
  have him : |((((v - π) / π * halfWidth (b : ℂ) : ℝ) : ℂ) * Complex.I).im| <
      halfWidth (b : ℂ) := by
    rw [Complex.mul_I_im, Complex.ofReal_re, abs_mul, abs_of_pos hh]
    refine mul_lt_of_lt_one_left hh ?_
    rw [abs_div, abs_of_pos hπ, div_lt_one hπ, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  rw [e]
  exact ⟨ContinuousAt.comp (g := Complex.faddeevPhiC b)
    (hp.differentiableAt_faddeevPhiC him).continuousAt (by fun_prop), hp.faddeevPhiC_ne_zero him⟩

variable {c c' : X.Tet} {w : X.Face → ℝ} {e : X.Edge}

/-- The triangulation with the opposite orientation is pinched at the same tetrahedra. -/
theorem IsPinched.reverse (h : IsPinched X c c' w) : IsPinched X.reverse c c' w where
  isClosed := h.isClosed
  surjective := h.surjective
  ne := h.ne
  sign_eq := congrArg Neg.neg h.sign_eq
  ne_zero := h.ne_zero
  faceForms_eq := h.faceForms_eq
  difference_eq := h.difference_eq
  exists_smul := h.exists_smul
  pinch := h.pinch
  exists_point r s := by
    obtain ⟨x, hx, hr, hs⟩ := h.exists_point (-r) s
    refine ⟨x, hx, ?_, hs⟩
    have : momentum X.reverse w x = -momentum X w x := by
      show (∑ t : X.Tet, ((((-X.sign t : ℤˣ) : ℤ) : ℝ) * w (X.face t 0)) • difference X t) x =
        -(∑ t : X.Tet, (((X.sign t : ℤ) : ℝ) * w (X.face t 0)) • difference X t) x
      simp
    rw [this, hr, neg_neg]

open Classical in
/-- **No limit on a pinched triangulation.**  Let some angles that may be zero, with first angles
`0` at the pinched tetrahedra, give the weight `0` to the edge `e` and `2π` to the others, and let a
third tetrahedron have `e` as an edge.  Then the product of the partition value and the factor of
the weight of `e` is unbounded as the weights tend to these values. -/
theorem IsPinched.frequently_lt_norm (h : IsPinched X c c' w)
    (ha : ∃ a : X.Tet → Fin 3 → ℝ, (∀ t j, 0 ≤ a t j) ∧ (∀ t, ∑ j, a t j = π) ∧ a c 0 = 0 ∧
      a c' 0 = 0 ∧ angleWeight a = Function.update (fun _ : X.Edge => 2 * π) e 0)
    {t₀ : X.Tet} {s₀ : TetEdge} (he : X.edge t₀ s₀ = e) (h₀ : t₀ ≠ c) (h₀' : t₀ ≠ c')
    {b : ℝ} (hb : 0 < b) {Z : X.Shape → ℂ}
    (hZ : ∀ᶠ α in knotLimit X e, α.HasPartitionValue b (Z α)) (C : ℝ) :
    ∃ᶠ α in knotLimit X e, C < ‖knotFactor b (α.weight e) * Z α‖ := by
  obtain ⟨a, ha, hsum, hc, hc', hτ⟩ := ha
  have hπ := Real.pi_pos
  refine frequently_iff.2 fun {S} hS => ?_
  obtain ⟨V', hV', hVS⟩ := mem_comap.1 (inter_mem hS hZ)
  obtain ⟨V, hVV', hVo, hτV⟩ := mem_nhds_iff.1 hV'
  -- the given angles, moved into the interior except at the two pinched tetrahedra
  let g : X.Tet → Fin 3 → ℝ := fun t =>
    if t = c ∨ t = c' then ![0, π / 2, π / 2] else fun _ => π / 3
  let β : ℝ → X.Tet → Fin 3 → ℝ := fun δ => (1 - δ) • a + δ • g
  have hβ : Continuous fun δ => angleWeight (β δ) := continuous_angleWeight.comp (by fun_prop)
  have hβ0 : angleWeight (β 0) = Function.update (fun _ : X.Edge => 2 * π) e 0 := by
    simpa [β] using hτ
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), angleWeight (β δ) ∈ V ∧ angleWeight (β δ) e < 2 * π ∧ δ < 1 := by
    refine nhdsWithin_le_nhds ?_
    refine (hβ.continuousAt.eventually_mem (by rw [hβ0]; exact hVo.mem_nhds hτV)).and
      (((continuous_apply e).comp hβ).continuousAt.eventually_lt_const ?_ |>.and
        (eventually_lt_nhds one_pos))
    simpa [hβ0] using hπ
  obtain ⟨δ, ⟨hδV, hδe, hδ1⟩, hδ0⟩ := (h1.and self_mem_nhdsWithin).exists
  replace hδ0 : 0 < δ := hδ0
  have hg : ∀ t j, 0 ≤ g t j ∧ (t ≠ c ∧ t ≠ c' ∨ j ≠ 0 → 0 < g t j) := fun t j => by
    by_cases ht : t = c ∨ t = c'
    · simp only [g, if_pos ht]
      refine ⟨?_, fun hj => ?_⟩
      · fin_cases j <;> simp <;> positivity
      · have hj0 : j ≠ 0 := hj.resolve_left (by tauto)
        fin_cases j
        · exact absurd rfl hj0
        · simp [hπ]
        · simp [hπ]
    · simp only [g, if_neg ht]
      exact ⟨by positivity, fun _ => by positivity⟩
  have hβpos : ∀ t j, 0 ≤ β δ t j ∧ (t ≠ c ∧ t ≠ c' ∨ j ≠ 0 → 0 < β δ t j) := fun t j => by
    have h2 := mul_nonneg (sub_nonneg.2 hδ1.le) (ha t j)
    simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg h2 (mul_nonneg hδ0.le (hg t j).1),
      fun hj => add_pos_of_nonneg_of_pos h2 (mul_pos hδ0 ((hg t j).2 hj))⟩
  have hβsum : ∀ t, ∑ j, β δ t j = π := fun t => by
    have h2 : ∑ j, g t j = π := by
      by_cases ht : t = c ∨ t = c'
      · simp [g, if_pos ht, Fin.sum_univ_three]
      · simp only [g, if_neg ht, Fin.sum_univ_three]
        ring
    simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, h2]
    ring
  have hv : angleWeight (β δ) e ∈ Set.Ioo 0 (2 * π) := by
    refine ⟨Finset.sum_pos' (fun x _ => ?_) ⟨(t₀, s₀), Finset.mem_univ _, ?_⟩, hδe⟩
    · split_ifs
      exacts [(hβpos _ _).1, le_rfl]
    · rw [if_pos he]
      exact (hβpos _ _).2 (Or.inl ⟨h₀, h₀'⟩)
  obtain ⟨hcont, hne⟩ := continuousAt_knotFactor hb hv
  set f := knotFactor b
  have hη : 0 < ‖f (angleWeight (β δ) e)‖ / 2 := half_pos (norm_pos_iff.2 hne)
  have hN : {a' | angleWeight a' ∈ V ∧ ‖f (angleWeight (β δ) e)‖ / 2 < ‖f (angleWeight a' e)‖} ∈
      𝓝 (β δ) :=
    (continuous_angleWeight.continuousAt.eventually_mem (hVo.mem_nhds hδV)).and
      ((ContinuousAt.comp (f := fun a' => angleWeight a' e) (x := β δ) hcont.norm
        ((continuous_apply e).comp continuous_angleWeight).continuousAt).eventually_const_lt
          (half_lt_self (norm_pos_iff.2 hne)))
  obtain ⟨α, ⟨hαV, hαf⟩, hα⟩ := h.exists_lt_norm hb hβsum (by simp [β, g, hc])
    (by simp [β, g, hc']) (fun t j => (hβpos t j).2) hN (|C| / (‖f (angleWeight (β δ) e)‖ / 2))
  obtain ⟨hαS, hαZ⟩ := hVS (show α ∈ OrderedTriangulation.Shape.weight ⁻¹' V' from hVV' hαV)
  refine ⟨α, hαS, ?_⟩
  have h3 := (div_lt_iff₀ hη).1 (hα _ hαZ)
  rw [norm_mul]
  calc C ≤ |C| := le_abs_self C
    _ < ‖Z α‖ * (‖f (angleWeight (β δ) e)‖ / 2) := h3
    _ ≤ ‖f (α.weight e)‖ * ‖Z α‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hαf) (norm_nonneg _)

end FurtherProofs.HTriangulationLimit

end
