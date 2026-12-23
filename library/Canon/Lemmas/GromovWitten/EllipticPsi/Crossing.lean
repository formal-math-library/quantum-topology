/-
The crossing of the section by the tori over the triangle.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.TriangleExtension
import Canon.Lemmas.GromovWitten.EllipticPsi.TriangleValue
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Discs

/-!
# The crossing of the section

With equal signs the point of the torus over the triangle of quadratic forms vanishes at the centre
alone, where it crosses the section once, with the negative orientation; with unequal signs it
never vanishes.

## Main results

* `GromovWitten.extension_notMem_range`: with unequal signs the section is not met.
* `GromovWitten.value_eq_neg_of_isDisc`: the value with equal signs is minus that on a small disc.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {B : StableNodalCurve 0 3} {η : Fin 3 → ℝ}
  {Θ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2)}
  {T : singularCochain (StableNodalCurve.Moduli 1 2) ℂ 2}

/-- Points of the section have equal terms. -/
theorem eq_of_formFamily_mem_range {t : stdSimplex ℝ (Fin 3)} (h : 0 < formDet t)
    (hη : ∀ i, |η i| = 1) (hm : formFamily B η 1 t ∈ range (sectionFst B)) :
    η 0 * t 0 = η 1 * t 1 ∧ η 1 * t 1 = η 2 * t 2 := by
  have hη' : ∀ i, |η i| ≤ 1 := fun i => (hη i).le
  have h0 : ((1 : ℝ) : ℂ) * formPoint η t = 0 :=
    (isGood₂_formFamily t.2 h hη' (by simp)).mem_range_iff.1 hm
  obtain ⟨h1, h2⟩ := formPoint_eq_zero_of_isPeriod (t := t) t.2 h hη' (s := 1) (by simp)
    (h0 ▸ isPeriod_zero _)
  constructor <;> linarith

/-- **Unequal signs**: the section is not met. -/
theorem extension_notMem_range (hη : ∀ i, |η i| = 1) (hne : η 0 * η 2 < 0)
    (hΘ : ∀ p ∈ offCusps, Θ p = formFamily B η p.2 p.1)
    (hΘ' : ∀ p ∉ offCusps, p.2 = 1 → Θ p ∉ range (sectionFst B)) (t : stdSimplex ℝ (Fin 3)) :
    Θ (t, 1) ∉ range (sectionFst B) := by
  by_cases hp : (t, 1) ∈ offCusps
  · rw [hΘ _ hp]
    intro hm
    obtain ⟨h1, h2⟩ := eq_of_formFamily_mem_range hp hη hm
    have h0 : η 0 * t 0 = 0 := by
      nlinarith [mul_nonneg (stdSimplex.zero_le t 0) (stdSimplex.zero_le t 2),
        sq_nonneg (η 0 * t 0)]
    have hz : ∀ i, η i * t i = 0 → t i = 0 := fun i h =>
      (mul_eq_zero.1 h).resolve_left fun h => by simpa [h] using hη i
    have hsum := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three, hz 0 h0, hz 1 (h1 ▸ h0), hz 2 (h2 ▸ h1 ▸ h0)] at hsum
    norm_num at hsum
  · exact hΘ' _ hp rfl

/-- **Equal signs**: the section is met at the centre alone. -/
theorem eq_barycenter_of_extension_mem_range
    (hΘ : ∀ p ∈ offCusps, Θ p = formFamily B 1 p.2 p.1)
    (hΘ' : ∀ p ∉ offCusps, p.2 = 1 → Θ p ∉ range (sectionFst B)) {t : stdSimplex ℝ (Fin 3)}
    (ht : Θ (t, 1) ∈ range (sectionFst B)) : t = stdSimplex.barycenter := by
  have hp : (t, 1) ∈ offCusps := by_contra fun hp => hΘ' _ hp rfl ht
  rw [hΘ _ hp] at ht
  obtain ⟨h1, h2⟩ := eq_of_formFamily_mem_range hp (by simp) ht
  have hsum := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hsum
  simp only [Pi.one_apply, one_mul] at h1 h2
  have h : ∀ i, t i = 3⁻¹ := Fin.forall_fin_succ.2 ⟨by linarith,
    Fin.forall_fin_succ.2 ⟨(by linarith : t 1 = 3⁻¹), fun i => by
      rw [Subsingleton.elim i 0]; exact (by linarith : t 2 = 3⁻¹)⟩⟩
  exact stdSimplex.ext (funext fun i => (h i).trans (by
    change (3 : ℝ)⁻¹ = ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹
    simp))

/-- **The crossing at the centre**: the value with equal signs is minus that on a small positive
disc. -/
theorem value_eq_neg_of_isDisc (hT : IsRelCocycleOn (range (sectionFst B)) univ T)
    (hΘ : ∀ p ∈ offCusps, Θ p = formFamily B 1 p.2 p.1)
    (hΘ' : ∀ p ∉ offCusps, p.2 = 1 → Θ p ∉ range (sectionFst B)) {τ : ℂ} (hτ : 0 < τ.im) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    {σ : (TopCat.toSSet.obj (TopCat.of (StableNodalCurve.Moduli 1 2))) _⦋2⦌}
    (hσ : IsDisc (fun z => collision₂ B ![(r : ℂ) * z, τ]) ![(τ - 1) / 2, -τ / 2, 1 / 2] σ) :
    T (SingularSimplex.ofMap (slice Θ 1)) = -T σ := by
  set c : stdSimplex ℝ (Fin 3) := stdSimplex.barycenter
  have hc3 : ∀ i, c i = 3⁻¹ := fun i => by
    change ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹ = 3⁻¹
    simp
  have hc : ∀ i, 0 < c i := fun i => by
    rw [hc3]
    positivity
  let q : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) :=
    ⟨fun t => contract c (t, ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩
  have hq : ∀ t i, q t i = 1 / 2 * t i + 1 / 2 * c i := fun t i => by
    change (1 - 1 / 2) * t i + 1 / 2 * c i = _
    ring
  have hpos : ∀ t, 0 < formDet (q t) := fun t => formDet_pos_of_pos fun i => by
    rw [hq]
    linarith [hc i, stdSimplex.zero_le t i]
  have hmod : Continuous fun t => formModulus (q t) := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_formModulus (q t).2.1 (hpos t)).comp_of_eq
      (f := fun t => ((q t : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ))
      (Continuous.continuousAt (by fun_prop)) rfl
  -- the disc with the modulus moving to `τ`
  let ρ : unitInterval → ℝ := fun s => (1 - s) / 4 + s * r / 2
  have hρ : ∀ s, 0 < ρ s ∧ ρ s < 1 := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    constructor
    · rcases h0.eq_or_lt with h | h
      · simp only [ρ, ← h]; norm_num
      · have := mul_pos h hr
        simp only [ρ]; linarith
    · have := mul_le_mul_of_nonneg_left hr1.le h0
      simp only [ρ]; linarith
  let m : stdSimplex ℝ (Fin 3) × unitInterval → ℂ := fun p =>
    (1 - (p.2 : ℝ) : ℂ) * formModulus (q p.1) + (p.2 : ℝ) * τ
  let v : stdSimplex ℝ (Fin 3) × unitInterval → Fin 2 → ℂ := fun p =>
    ![((ρ p.2 * (p.1 2 - p.1 1) : ℝ) : ℂ) + ((ρ p.2 * (p.1 1 - p.1 0) : ℝ) : ℂ) * m p, m p]
  have hm : ∀ p, 0 < (m p).im := fun p => by
    have h := (convex_halfSpace_im_gt 0)
      (formModulus_im_pos (t := q p.1) (stdSimplex.zero_le _) (hpos p.1)) hτ
      (sub_nonneg.2 p.2.2.2) p.2.2.1 (sub_add_cancel _ _)
    simpa [m, Complex.real_smul] using h
  have hper : ∀ p, IsPeriod (m p) (v p 0) → p.1 2 = p.1 1 ∧ p.1 1 = p.1 0 := fun p hp => by
    have hb : ∀ i j, |ρ p.2 * (p.1 i - p.1 j)| < 1 := fun i j => by
      rw [abs_mul, abs_of_pos (hρ p.2).1]
      refine (mul_le_of_le_one_right (hρ p.2).1.le (abs_sub_le_iff.2 ⟨?_, ?_⟩)).trans_lt (hρ p.2).2
      · linarith [stdSimplex.zero_le p.1 j, stdSimplex.le_one p.1 i]
      · linarith [stdSimplex.zero_le p.1 i, stdSimplex.le_one p.1 j]
    obtain ⟨h1, h2⟩ := eq_zero_of_isPeriod (hm p) (hb 2 1) (hb 1 0) hp
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hρ p.2).1.ne'),
      sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hρ p.2).1.ne')⟩
  have hgood : ∀ p, IsGood₂ B (v p) := fun p => isGood₂_of_isPeriod (hm p) fun hp => by
    obtain ⟨h1, h2⟩ := hper p hp
    simp [h1, h2]
  have hx : ∀ i, Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hmc : Continuous m := by
    have := hmod.comp (continuous_fst (X := stdSimplex ℝ (Fin 3)) (Y := unitInterval))
    fun_prop
  have hv : Continuous v := by
    have := hx 0
    have := hx 1
    have := hx 2
    fun_prop
  let H : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2) :=
    ⟨fun p => collision₂ B (v p), continuous_iff_continuousAt.2 fun p =>
      (hgood p).1.comp_of_eq hv.continuousAt rfl⟩
  have hside : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → ∀ s, H (t, s) ∉ range (sectionFst B) :=
    fun t ⟨i, hi⟩ s hmem => by
      obtain ⟨h1, h2⟩ := hper (t, s) (by
        rw [(hgood (t, s)).mem_range_iff.1 hmem]
        exact isPeriod_zero _)
      have hsum := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_three] at hsum
      have h1' : t 2 = t 1 := h1
      have h2' : t 1 = t 0 := h2
      fin_cases i
      · have h : t 0 = 0 := hi
        linarith
      · have h : t 1 = 0 := hi
        linarith
      · have h : t 2 = 0 := hi
        linarith
  let σ₁ := SingularSimplex.ofMap (H.comp ⟨fun t => (t, 1), by fun_prop⟩)
  have hσ₁ : ∀ t, SingularSimplex.toMap σ₁ t = H (t, 1) := fun t => by
    rw [SingularSimplex.toMap_ofMap]
    rfl
  have hσ₀ : ∀ t, SingularSimplex.toMap (SingularSimplex.ofMap
      (Θ.comp ⟨fun t => (q t, 1), by fun_prop⟩)) t = H (t, 0) := fun t => by
    rw [SingularSimplex.toMap_ofMap]
    refine (hΘ (q t, 1) (hpos t)).trans (congrArg (collision₂ B) (funext fun i => ?_))
    fin_cases i
    · simp [v, m, ρ, formPoint, hq, hc3]
      ring
    · simp [v, m]
  have hswap : SingularSimplex.reindex ![1, 0, 2] σ₁ = σ := by
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap, hσ]
    refine (hσ₁ (stdSimplex.map ![1, 0, 2] t)).trans (congrArg (collision₂ B) (funext fun i => ?_))
    have h0 : stdSimplex.map (![1, 0, 2] : Fin 3 → Fin 3) t 0 = t 1 := by
      rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_three]
      simp
    have h1 : stdSimplex.map (![1, 0, 2] : Fin 3 → Fin 3) t 1 = t 0 := by
      rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_three]
      simp
    have h2 : stdSimplex.map (![1, 0, 2] : Fin 3 → Fin 3) t 2 = t 2 := by
      rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_three]
      simp
    fin_cases i
    · simp [v, m, ρ, SingularSimplex.affine_apply, Fin.sum_univ_three, h0, h1, h2]
      ring
    · simp [v, m]
  rw [← hswap, value_swap hT σ₁ fun t ht => hσ₁ t ▸ hside t ht 1, neg_neg,
    ← value_eq_of_homotopy hT H hside hσ₀ hσ₁]
  refine value_contract hT _ hc (fun t ht => eq_barycenter_of_extension_mem_range hΘ hΘ' ht)
    (r := ⟨1 / 2, by norm_num, by norm_num⟩) (show (1 / 2 : ℝ) < 1 by norm_num) fun t => ?_
  rw [SingularSimplex.toMap_ofMap]
  rfl

end GromovWitten
