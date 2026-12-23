/-
The triangle of tori with one mark covers the moduli space three times.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.FormValue
import Canon.Lemmas.GromovWitten.EllipticPsi.ModulusFibre
import Canon.Lemmas.GromovWitten.EllipticPsi.TriangleCycle
import Canon.Lemmas.GromovWitten.EllipticPsi.TriangleValue
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.TestCycles

/-!
# The degree of the triangle of tori

The triangle of quadratic forms covers the space of tori with one mark three times.

## Main results

* `GromovWitten.exists_generic_modulus`: moduli near the cusp avoiding a class.
* `GromovWitten.pos_of_apply_eq`, `GromovWitten.formModulus_eq_of_cone`: the fibre of such a class.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Filter Topology
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace GromovWitten

/-- A generic modulus near the cusp whose class is not a given one. -/
theorem exists_generic_modulus (x : StableNodalCurve.Moduli 1 1) :
    ∃ τ : ℂ, IsGenericModulus τ ∧ 2 < τ.im ∧ 1 / 2 < τ.re ∧ τ.re < 1 ∧ torusClass τ ![0] ≠ x := by
  set U : Set ℂ := {τ | 2 < τ.im ∧ 1 / 2 < τ.re ∧ τ.re < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  obtain ⟨τ, hg, hτ⟩ := dense_isGenericModulus.exists_mem_open hU
    ⟨⟨3 / 4, 3⟩, by norm_num [U]⟩
  by_cases h : torusClass τ ![0] = x
  swap
  · exact ⟨τ, hg, hτ.1, hτ.2.1, hτ.2.2, h⟩
  have h0 : 0 < τ.im := two_pos.trans hτ.1
  have hev : ∀ᶠ τ' in 𝓝 τ, τ' ∈ U ∧ (torusClass τ ![0] = torusClass τ' ![0] → τ' = τ) :=
    (hU.eventually_mem hτ).and
      ((Continuous.tendsto (by fun_prop : Continuous fun τ' : ℂ => (τ, τ')) τ).eventually
        (eventually_eq_of_torusClass_one h0 hg))
  obtain ⟨V, hVU, hV, hτV⟩ := eventually_nhds_iff.1 hev
  obtain ⟨τ', ⟨hg', hne⟩, hτ'⟩ := (dense_isGenericModulus.inter_of_isOpen_right
    (dense_compl_singleton τ) isOpen_compl_singleton).exists_mem_open hV ⟨τ, hτV⟩
  obtain ⟨hU', h'⟩ := hVU τ' hτ'
  exact ⟨τ', hg', hU'.1, hU'.2.1, hU'.2.2, fun hx => hne (h' (h.trans hx.symm))⟩

/-- The rotation of the triangle does not change the torus. -/
theorem torusClass_formModulus_rotate {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 3))
    (h : 0 < formDet t) :
    torusClass (formModulus (rotate t)) ![0] = torusClass (formModulus t) ![0] := by
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have h1 : ∀ i, |(1 : Fin 3 → ℝ) i| ≤ 1 := by simp
  have h2 : ∀ i, |rotate (1 : Fin 3 → ℝ) i| ≤ 1 := fun i => by fin_cases i <;> simp [rotate]
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have := congrArg forgetFst (formFamily_rotate (B := B) ht h h1 h0)
  exact (isGood₂_formFamily (rotate_mem ht) (by rwa [formDet_rotate]) h2
    h0).forgetFst_collision.symm.trans
      (this.trans (isGood₂_formFamily ht h h1 h0).forgetFst_collision)

variable {f : C(stdSimplex ℝ (Fin 3), StableNodalCurve.Moduli 1 1)} {τ₁ : ℂ}

/-- The map of the triangle is invariant under rotation. -/
theorem apply_map_finRotate
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (t : stdSimplex ℝ (Fin 3)) : f (stdSimplex.map (finRotate 3) t) = f t := by
  have := t2Space 1 1
  refine congrFun (Continuous.ext_on dense_forall_pos
    (f.continuous.comp (stdSimplex.continuous_map (S := ℝ) (finRotate 3))) f.continuous
    fun u hu => ?_) t
  have hd := formDet_pos_of_pos hu
  rw [Function.comp_apply, hf u hd, hf _ (by rwa [coe_map_finRotate, formDet_rotate]),
    coe_map_finRotate]
  exact torusClass_formModulus_rotate (t := u) u.2 hd

/-- The points with a given torus whose last coordinate is the largest. -/
theorem formModulus_eq_of_le
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) {t : stdSimplex ℝ (Fin 3)}
    (h0 : t 0 ≤ t 2) (h1 : t 1 ≤ t 2) (ht : f t = torusClass τ₁ ![0]) :
    0 < formDet t ∧ formModulus t = τ₁ := by
  have hd : 0 < formDet t := by
    by_contra hd
    refine hx (ht.symm.trans (congrArg f (stdSimplex.ext (funext fun i => ?_))))
    have k0 := stdSimplex.zero_le t 0
    have k1 := stdSimplex.zero_le t 1
    have hsum := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at hsum
    unfold formDet at hd
    have z0 : t 0 = 0 := by
      nlinarith [mul_nonneg k0 k1, mul_nonneg k1 (k1.trans h1), mul_nonneg (k0.trans h0) k0]
    have z1 : t 1 = 0 := by
      nlinarith [mul_nonneg k0 k1, mul_nonneg k1 (k1.trans h1), mul_nonneg (k0.trans h0) k0]
    fin_cases i
    · simpa using z0
    · simpa using z1
    · simpa [z0, z1] using hsum
  exact ⟨hd, formModulus_eq_of_torusClass_eq (stdSimplex.zero_le t) hd h0 h1 him.le (by linarith)
    hre' ((hf t hd).symm.trans ht)⟩

/-- The points with a given torus: up to a rotation the modulus is the given one. -/
theorem exists_rotate_eq
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) {t : stdSimplex ℝ (Fin 3)}
    (ht : f t = torusClass τ₁ ![0]) :
    ∃ v ∈ ({⇑t, rotate t, rotate (rotate t)} : Set (Fin 3 → ℝ)),
      v 0 ≤ v 2 ∧ v 1 ≤ v 2 ∧ 0 < formDet v ∧ formModulus v = τ₁ := by
  have hrot := apply_map_finRotate hf
  have key : ∀ u : stdSimplex ℝ (Fin 3), f u = f t → u 0 ≤ u 2 → u 1 ≤ u 2 →
      u 0 ≤ u 2 ∧ u 1 ≤ u 2 ∧ 0 < formDet u ∧ formModulus u = τ₁ := fun u hu h0 h1 =>
    ⟨h0, h1, formModulus_eq_of_le hf him hre hre' hx h0 h1 (hu.trans ht)⟩
  rcases le_total (t 0) (t 2) with h02 | h02 <;> rcases le_total (t 1) (t 2) with h12 | h12
  · exact ⟨_, Or.inl rfl, key t rfl h02 h12⟩
  · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
    rw [← coe_map_finRotate]
    refine key _ (hrot t) ?_ ?_ <;> rw [coe_map_finRotate]
    exacts [h12, h02.trans h12]
  · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
    rw [← coe_map_finRotate, ← coe_map_finRotate]
    refine key _ ((hrot _).trans (hrot t)) ?_ ?_ <;> rw [coe_map_finRotate, coe_map_finRotate]
    exacts [h12.trans h02, h02]
  · rcases le_total (t 0) (t 1) with h01 | h01
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [← coe_map_finRotate]
      refine key _ (hrot t) ?_ ?_ <;> rw [coe_map_finRotate]
      exacts [h12, h01]
    · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
      rw [← coe_map_finRotate, ← coe_map_finRotate]
      refine key _ ((hrot _).trans (hrot t)) ?_ ?_ <;> rw [coe_map_finRotate, coe_map_finRotate]
      exacts [h01, h02]

/-- A vector with the modulus `τ₁` has positive coordinates. -/
theorem pos_of_formModulus_eq {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) (hd : 0 < formDet v)
    (h1 : v 1 ≤ v 2) (h : formModulus v = τ₁) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1) :
    ∀ i, 0 < v i := by
  have hpos := add_pos_of_formDet_pos hv hd
  have hr := congrArg Complex.re h
  rw [formModulus_re] at hr
  have k1 : 0 < v 1 := by
    rcases (hv 1).eq_or_lt with h0 | h0
    · rw [← h0, zero_div] at hr
      linarith
    · exact h0
  have k0 : 0 < v 0 := by
    have : v 1 / (v 0 + v 1) < 1 := hr ▸ hre'
    rw [div_lt_one hpos] at this
    linarith
  exact Fin.forall_fin_succ.2 ⟨k0, Fin.forall_fin_succ.2 ⟨k1, fun i => by
    rw [Subsingleton.elim i 0]; exact k1.trans_le h1⟩⟩

/-- The points with a given torus are inside the triangle. -/
theorem pos_of_apply_eq
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) {t : stdSimplex ℝ (Fin 3)}
    (ht : f t = torusClass τ₁ ![0]) : ∀ i, 0 < t i := by
  obtain ⟨v, hv, h0, h1, hd, h⟩ := exists_rotate_eq hf him hre hre' hx ht
  have hrot := rotate_mem t.2
  rcases hv with rfl | rfl | rfl
  · exact pos_of_formModulus_eq (stdSimplex.zero_le t) hd h1 h hre hre'
  · have := pos_of_formModulus_eq hrot.1 hd h1 h hre hre'
    exact Fin.forall_fin_succ.2 ⟨this 1, Fin.forall_fin_succ.2 ⟨this 2, fun i => by
      rw [Subsingleton.elim i 0]; exact this 0⟩⟩
  · have := pos_of_formModulus_eq (rotate_mem hrot).1 hd h1 h hre hre'
    exact Fin.forall_fin_succ.2 ⟨this 2, Fin.forall_fin_succ.2 ⟨this 0, fun i => by
      rw [Subsingleton.elim i 0]; exact this 1⟩⟩

/-- The points of the cone over the first side with a given torus. -/
theorem formModulus_eq_of_cone
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) {t : stdSimplex ℝ (Fin 3)}
    (h01 : t 0 ≤ t 1) (h02 : t 0 ≤ t 2) (ht : f t = torusClass τ₁ ![0]) :
    0 < formDet t ∧ formModulus t = τ₁ := by
  obtain ⟨v, hv, h0, h1, hd, h⟩ := exists_rotate_eq hf him hre hre' hx ht
  have hpos := pos_of_apply_eq hf him hre hre' hx ht
  have hr := congrArg Complex.re h
  rw [formModulus_re] at hr
  rcases hv with rfl | rfl | rfl
  · exact ⟨hd, h⟩
  · have h2 : t 0 / (t 2 + t 0) = τ₁.re := hr
    have h3 : 0 < t 2 + t 0 := add_pos (hpos 2) (hpos 0)
    have : 1 / 2 < t 0 / (t 2 + t 0) := h2 ▸ hre
    rw [lt_div_iff₀ h3] at this
    linarith
  · have h2 : t 2 / (t 1 + t 2) = τ₁.re := hr
    have h3 : 0 < t 1 + t 2 := add_pos (hpos 1) (hpos 2)
    have : 1 / 2 < t 2 / (t 1 + t 2) := h2 ▸ hre
    rw [lt_div_iff₀ h3] at this
    have k0 : t 1 ≤ t 0 := h0
    have k1 : t 2 ≤ t 0 := h1
    linarith

end GromovWitten
