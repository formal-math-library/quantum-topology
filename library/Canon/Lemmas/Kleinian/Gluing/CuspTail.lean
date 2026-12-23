/-
The deep cusp tails of a quadratic differential of finite mass.
-/
import Canon.Lemmas.Kleinian.Gluing.Short.ParabolicLevel
import Canon.Lemmas.Kleinian.Gluing.TypicalPoints
import Canon.Lemmas.Kleinian.QuadraticDifferential.CuspTail

/-!
# Deep cusp tails carry little mass

In coordinates in which the least translation of a cusp is by one, the half-plane above height one
is precisely invariant, by the inequality of Shimizu.  An invariant differential is periodic
there, so little of its mass in a strip lies high up.  Hence the points that a parabolic element
moves very little carry little of the mass, uniformly in the group and in the differential.

## Main results

* `Kleinian.Gluing.eq_translation_of_isCuspChart`: precise invariance.
* `Kleinian.Gluing.exists_isCuspChart`: cusp coordinates at a point of small displacement.
* `Kleinian.Gluing.exists_cuspTail`: the deep tails carry little mass.
-/

open Metric Set MeasureTheory Matrix UpperHalfPlane Topology
open Kleinian.QuadraticDifferential Kleinian.PoincareSeries
open scoped Pointwise ENNReal NNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

variable {G : Type*} [Group G] [MulAction G ℍ]

/-- The points that some element of displacement with infimum zero moves less than `δ`. -/
def deepCusps (G : Type*) [Group G] [MulAction G ℍ] (δ : ℝ) : Set ℍ :=
  {τ | ∃ g : G, g ≠ 1 ∧ (∀ c > 0, ∃ σ : ℍ, dist σ (g • σ) < c) ∧ dist τ (g • τ) < δ}

/-- The matrices that act as elements of the group. -/
def actingMatrices (G : Type*) [Group G] [MulAction G ℍ] : Subgroup SL(2, ℝ) where
  carrier := {A | ∃ g : G, ∀ τ : ℍ, g • τ = A • τ}
  one_mem' := ⟨1, fun τ => by rw [one_smul, one_smul]⟩
  mul_mem' := fun {A B} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, fun τ => by rw [mul_smul, mul_smul, hh, hg]⟩
  inv_mem' := fun {A} ⟨g, hg⟩ => ⟨g⁻¹, fun τ => by
    rw [inv_smul_eq_iff, hg, smul_inv_smul]⟩

/-- Coordinates of a cusp: some element is the translation by one, and every translation in
these coordinates is by an integer. -/
def IsCuspChart (G : Type*) [Group G] [MulAction G ℍ] (M : SL(2, ℝ)) : Prop :=
  M * slTranslation 1 * M⁻¹ ∈ actingMatrices G ∧
    ∀ b : ℝ, M * slTranslation b * M⁻¹ ∈ actingMatrices G → ∃ n : ℤ, b = n

/-- The entries of a translation. -/
theorem slTranslation_apply (b : ℝ) : slTranslation b 0 0 = 1 ∧ slTranslation b 0 1 = b ∧
    slTranslation b 1 0 = 0 ∧ slTranslation b 1 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Translations compose by adding. -/
theorem slTranslation_mul (a b : ℝ) : slTranslation a * slTranslation b = slTranslation (a + b) := by
  obtain ⟨a00, a01, a10, a11⟩ := slTranslation_apply a
  obtain ⟨b00, b01, b10, b11⟩ := slTranslation_apply b
  obtain ⟨c00, c01, c10, c11⟩ := slTranslation_apply (a + b)
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10,
      a11, b00, b01, b10, b11, c00, c01, c10, c11, add_comm]

/-- A matrix fixing every point of the plane is `±1`. -/
theorem eq_one_or_neg_one_of_forall_smul_eq {P : SL(2, ℝ)} (h : ∀ w : ℍ, P • w = w) :
    P = 1 ∨ P = -1 := by
  have h1 := (smul_eq_self_iff_fixQuadratic P UpperHalfPlane.I).1 (h _)
  have h2 := (smul_eq_self_iff_fixQuadratic P ⟨⟨1, 1⟩, one_pos⟩).1 (h _)
  simp [fixQuadratic, Complex.ext_iff] at h1 h2
  obtain ⟨h1r, h1i⟩ := h1
  obtain ⟨h2r, h2i⟩ := h2
  have hc : P 1 0 = 0 := by linarith
  have hbP : P 0 1 = 0 := by linarith
  have had : P 0 0 = P 1 1 := by linarith
  have hdet := P.det_coe
  rw [det_fin_two, hc, ← had, mul_zero, sub_zero] at hdet
  rcases mul_self_eq_one_iff.1 hdet with e | e
  · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [hc, hbP, ← had, e]
  · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [hc, hbP, ← had, e]

/-- The translation by zero is the identity. -/
theorem slTranslation_zero : slTranslation 0 = 1 :=
  Subtype.ext (by simp [slTranslation, ← Matrix.one_fin_two])

/-- The translations in given coordinates that act as elements form a group. -/
def translationGroup (G : Type*) [Group G] [MulAction G ℍ] (M : SL(2, ℝ)) : AddSubgroup ℝ where
  carrier := {b | M * slTranslation b * M⁻¹ ∈ actingMatrices G}
  zero_mem' := by
    show M * slTranslation 0 * M⁻¹ ∈ actingMatrices G
    rw [slTranslation_zero, mul_one, mul_inv_cancel]
    exact one_mem _
  add_mem' := fun {a b} ha hb => by
    have h := mul_mem (show M * slTranslation a * M⁻¹ ∈ actingMatrices G from ha) hb
    show M * slTranslation (a + b) * M⁻¹ ∈ actingMatrices G
    rw [← slTranslation_mul]
    convert h using 1
    group
  neg_mem' := fun {a} ha => by
    have h := inv_mem (show M * slTranslation a * M⁻¹ ∈ actingMatrices G from ha)
    show M * slTranslation (-a) * M⁻¹ ∈ actingMatrices G
    rw [eq_inv_of_mul_eq_one_left (show slTranslation (-a) * slTranslation a = 1 by
      rw [slTranslation_mul, neg_add_cancel, slTranslation_zero])]
    convert h using 1
    group

/-- The matrices acting as elements of a group with finitely many small displacements are
discrete. -/
theorem discreteTopology_actingMatrices
    (hfin : ∀ (τ : ℍ) (r : ℝ), {g : G | dist τ (g • τ) ≤ r}.Finite) :
    DiscreteTopology (actingMatrices G) := by
  classical
  refine discreteTopology_of_isOpen_singleton_one ?_
  have hV : IsOpen {A : actingMatrices G | dist I ((A : SL(2, ℝ)) • I) < 1} :=
    isOpen_lt (continuous_const.dist (continuous_subtype_val.smul continuous_const))
      continuous_const
  have hS : ({A : actingMatrices G | dist I ((A : SL(2, ℝ)) • I) < 1}).Finite := by
    have htwo : ∀ g : G,
        {A : actingMatrices G | ∀ τ : ℍ, g • τ = (A : SL(2, ℝ)) • τ}.Finite := by
      intro g
      by_cases hg : ∃ A : SL(2, ℝ), ∀ τ : ℍ, g • τ = A • τ
      · obtain ⟨A₀, hA₀⟩ := hg
        refine ((Set.toFinite ({A₀, -A₀} : Set SL(2, ℝ))).preimage
          Subtype.val_injective.injOn).subset fun A hA => ?_
        rcases eq_one_or_neg_one_of_forall_smul_eq (P := A₀⁻¹ * (A : SL(2, ℝ))) fun w => by
          rw [mul_smul, ← hA w, hA₀, inv_smul_smul] with e | e
        · exact Or.inl (inv_mul_eq_one.1 e).symm
        · refine Or.inr ?_
          show (A : SL(2, ℝ)) = -A₀
          rw [inv_mul_eq_iff_eq_mul.1 e]
          exact mul_neg_one A₀
      · exact Set.Finite.subset Set.finite_empty fun A hA => hg ⟨_, hA⟩
    refine Set.Finite.subset ((hfin I 1).biUnion fun g _ => htwo g) fun A hA => ?_
    obtain ⟨g, hg⟩ := A.2
    refine mem_biUnion (x := g) ?_ hg
    show dist I (g • I) ≤ 1
    rw [hg]
    exact le_of_lt hA
  · have h1 : IsOpen ({A : actingMatrices G | dist I ((A : SL(2, ℝ)) • I) < 1} \
        ({A : actingMatrices G | dist I ((A : SL(2, ℝ)) • I) < 1} \ {1})) :=
      hV.sdiff (hS.subset sdiff_subset).isClosed
    convert h1 using 1
    ext A
    simp only [mem_singleton_iff, mem_sdiff, mem_ofPred_eq, not_and, not_not]
    exact ⟨fun h => ⟨by rw [h]; simp, fun _ => h⟩, fun h => h.2 h.1⟩

/-- Lower left entry and trace data of a conjugate of the unit translation. -/
theorem conj_slTranslation_entries (N : SL(2, ℝ)) :
    (N⁻¹ * slTranslation 1 * N) 1 0 = -N 1 0 ^ 2 ∧
      (N 1 0 = 0 → N⁻¹ * slTranslation 1 * N = slTranslation (N 1 1 ^ 2)) := by
  have hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have h := N.det_coe; rwa [det_fin_two] at h
  obtain ⟨t00, t01, t10, t11⟩ := slTranslation_apply 1
  constructor
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, t00, t01, t10, t11]
    ring
  · intro hc
    obtain ⟨u00, u01, u10, u11⟩ := slTranslation_apply (N 1 1 ^ 2)
    rw [hc, mul_zero, sub_zero] at hd
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hc, t00, t01, t10,
        t11, u00, u01, u10, u11] <;>
      first | ring1 | linear_combination hd

variable (hfin : ∀ (τ : ℍ) (r : ℝ), {g : G | dist τ (g • τ) ≤ r}.Finite)
  (hG : ∀ h : G, ∃ A : SL(2, ℝ), ∀ τ : ℍ, h • τ = A • τ)
include hfin hG

/-- **Precise invariance**: an element carrying a point above height one in the coordinates of one
cusp to one in those of another is a translation from the one to the other. -/
theorem eq_translation_of_isCuspChart {M M' : SL(2, ℝ)} (hM : IsCuspChart G M)
    (hM' : IsCuspChart G M') {g : G} {w w' : ℍ} (hw : 1 < w.im) (hw' : 1 < w'.im)
    (h : g • M • w = M' • w') : ∃ b : ℝ, ∀ x : ℍ, g • M • x = M' • slTranslation b • x := by
  obtain ⟨A, hA⟩ := hG g
  have hAm : A ∈ actingMatrices G := ⟨g, hA⟩
  set N := M'⁻¹ * A * M with hN
  have hNw : N • w = w' := by rw [hN, mul_smul, mul_smul, ← hA, h, inv_smul_smul]
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have h := N.det_coe; rwa [det_fin_two] at h
  set Δ : Subgroup SL(2, ℝ) := (actingMatrices G).comap (MulAut.conj M).toMonoidHom with hΔ
  have hmem : ∀ x, x ∈ Δ ↔ M * x * M⁻¹ ∈ actingMatrices G := fun x => by
    rw [hΔ, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have := discreteTopology_actingMatrices hfin
  have hΔd : DiscreteTopology Δ :=
    DiscreteTopology.preimage_of_continuous_injective (f := fun x => M * x * M⁻¹)
      (actingMatrices G : Set SL(2, ℝ)) (by fun_prop) fun a b h => by simpa using h
  have hX : N⁻¹ * slTranslation 1 * N ∈ Δ := by
    rw [hmem, show M * (N⁻¹ * slTranslation 1 * N) * M⁻¹ =
      A⁻¹ * (M' * slTranslation 1 * M'⁻¹) * A by rw [hN]; group]
    exact mul_mem (mul_mem (inv_mem hAm) hM'.1) hAm
  obtain ⟨he10, hetri⟩ := conj_slTranslation_entries N
  have hc : N 1 0 = 0 := by
    by_contra hc
    have h1 := one_le_abs_mul_apply_one_zero ((hmem _).2 hM.1) hX (by simp [slTranslation])
      (by simp [slTranslation]; norm_num) (by simp [slTranslation])
      (by rw [he10]; simp [hc])
    rw [he10, show slTranslation 1 0 1 = 1 by simp [slTranslation], one_mul, abs_neg, abs_pow,
      sq_abs] at h1
    have him : w'.im * Complex.normSq ((N 1 0 : ℂ) * w + N 1 1) = w.im := by
      have hD : Complex.normSq ((N 1 0 : ℂ) * w + N 1 1) ≠ 0 :=
        Complex.normSq_pos.2 (by simpa [denom] using denom_ne_zero (N : GL (Fin 2) ℝ) w) |>.ne'
      rw [← hNw, show (N • w).im = ((N : GL (Fin 2) ℝ) • w).im from rfl, im_smul_eq_div_normSq]
      simp [denom]
      field_simp
    have hge : w.im ^ 2 ≤ Complex.normSq ((N 1 0 : ℂ) * w + N 1 1) := by
      rw [Complex.normSq_apply]
      simp
      nlinarith [mul_self_nonneg (N 1 0 * w.re + N 1 1),
        mul_le_mul_of_nonneg_right h1 (sq_nonneg w.im)]
    nlinarith
  obtain ⟨n, hn⟩ := hM.2 (N 1 1 ^ 2) ((hmem _).1 (hetri hc ▸ hX))
  have hX' : M' * slTranslation (N 0 0 ^ 2) * M'⁻¹ ∈ actingMatrices G := by
    obtain ⟨-, h'⟩ := conj_slTranslation_entries N⁻¹
    have e := h' (by simp [adjugate_fin_two, hc])
    rw [show (N⁻¹ : SL(2, ℝ)) 1 1 = N 0 0 by simp [adjugate_fin_two], inv_inv] at e
    rw [← e, show M' * (N * slTranslation 1 * N⁻¹) * M'⁻¹ =
      A * (M * slTranslation 1 * M⁻¹) * A⁻¹ by rw [hN]; group]
    exact mul_mem (mul_mem hAm hM.1) (inv_mem hAm)
  obtain ⟨m, hm⟩ := hM'.2 _ hX'
  rw [hc, mul_zero, sub_zero] at hdet
  have hnm : ((n * m : ℤ) : ℝ) = 1 := by
    push_cast
    rw [← hn, ← hm]
    linear_combination (N 0 0 * N 1 1 + 1) * hdet
  have hn0 : (0 : ℤ) ≤ m := by exact_mod_cast hm ▸ sq_nonneg (N 0 0)
  have hm1 : (m : ℝ) = 1 := by
    have h1 : n * m = 1 := by exact_mod_cast hnm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]; simp
    · omega
  rw [hm1] at hm
  have had : N 0 0 = N 1 1 := by
    calc N 0 0 = N 0 0 * (N 0 0 * N 1 1) := by rw [hdet, mul_one]
      _ = N 0 0 ^ 2 * N 1 1 := by ring
      _ = N 1 1 := by rw [hm, one_mul]
  refine ⟨N 0 1 / N 0 0, fun x => ?_⟩
  rw [hA, show A • M • x = M' • N • x by rw [hN, mul_smul, mul_smul, smul_inv_smul]]
  congr 1
  refine UpperHalfPlane.ext ?_
  rw [coe_specialLinearGroup_apply, coe_slTranslation_smul]
  have h0 : (N 0 0 : ℂ) ≠ 0 := by
    intro h0; simp [show N 0 0 = 0 by exact_mod_cast h0] at hm
  simp [hc, ← had]
  field_simp

variable (hfree : ∀ g : G, g ≠ 1 → ∀ τ : ℍ, g • τ ≠ τ)
include hfree

/-- A point above height one is moved little only by translations. -/
theorem exists_isCuspChart {g : G} (hg : g ≠ 1) (hinf : ∀ c > 0, ∃ σ : ℍ, dist σ (g • σ) < c)
    {δ : ℝ} {τ : ℍ} (hτ : dist τ (g • τ) < δ) :
    ∃ M : SL(2, ℝ), IsCuspChart G M ∧ ∃ w : ℍ,
      1 / (2 * Real.sinh (δ / 2)) < w.im ∧ M • w = τ := by
  classical
  obtain ⟨A, hA⟩ := hG g
  have ht := trace_sq_eq_four hA (hfree g hg) hinf
  obtain ⟨M, hM⟩ := exists_conj_apply_one_zero_eq_zero ht
  set N := M⁻¹ * A * M with hN
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [det_fin_two] at h
  have hNt : (N 0 0 + N 1 1) ^ 2 = 4 := by
    have e : N 0 0 + N 1 1 = A 0 0 + A 1 1 := by
      simp only [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      linear_combination (A 0 0 + A 1 1) * hd
    rw [e]; exact ht
  obtain ⟨had, ha⟩ := apply_eq_of_trace_sq hM hNt
  set b₀ := N 0 1 / N 0 0 with hb₀
  have ha0 : N 0 0 ≠ 0 := fun h => by simp [h] at ha
  have hNb : ∀ x : ℍ, N • x = slTranslation b₀ • x := fun x => UpperHalfPlane.ext (by
    rw [coe_specialLinearGroup_apply, coe_slTranslation_smul]
    have h0 : (N 0 0 : ℂ) ≠ 0 := by exact_mod_cast ha0
    simp [hM, ← had, hb₀]
    field_simp)
  have hmem₀ : b₀ ∈ translationGroup G M := ⟨g, fun x => by
    rw [mul_smul, mul_smul, ← hNb, hN, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul, hA]⟩
  have hb : b₀ ≠ 0 := fun h => hfree g hg (M • I) (by
    rw [hA, show A • M • I = M • N • I by rw [hN, mul_smul, mul_smul, smul_inv_smul], hNb, h,
      slTranslation_zero, one_smul])
  have hdisp : ∀ (b : ℝ) (x : ℍ),
      Real.sinh (dist (M • x) ((M * slTranslation b * M⁻¹) • M • x) / 2) = |b| / (2 * x.im) := by
    intro b x
    rw [mul_smul, mul_smul, inv_smul_smul, dist_smul,
      sinh_half_dist_smul_of_eq_zero (by simp [slTranslation]) (by simp [slTranslation])]
    simp [slTranslation]
  -- the least translation
  have hLfin : {b | b ∈ translationGroup G M ∧ |b| ≤ |b₀|}.Finite := by
    set r := dist (M • I) ((M * slTranslation b₀ * M⁻¹) • M • I)
    let re' : G → ℝ := fun h => (M⁻¹ • h • M • I : ℍ).re
    have him : (re' '' {h : G | dist (M • I) (h • M • I) ≤ r}).Finite := (hfin (M • I) r).image _
    refine him.subset ?_
    rintro b ⟨⟨h, hh⟩, hle⟩
    refine ⟨h, ?_, ?_⟩
    · show dist (M • I) (h • M • I) ≤ r
      rw [hh]
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sinh_le_sinh, ← div_eq_mul_one_div, ← div_eq_mul_one_div, hdisp, hdisp]
      gcongr
    · show ((M⁻¹ • h • M • I : ℍ)).re = b
      rw [hh, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, ← UpperHalfPlane.coe_re,
        coe_slTranslation_smul]
      simp
  set L := {b : ℝ | b ∈ translationGroup G M ∧ 0 < |b| ∧ |b| ≤ |b₀|}
  have hLfin' : L.Finite := hLfin.subset fun b hb => ⟨hb.1, hb.2.2⟩
  obtain ⟨β, ⟨hβL, hβ0, hβb⟩, hmin⟩ :=
    hLfin'.exists_minimalFor (fun b => |b|) L ⟨b₀, hmem₀, abs_pos.2 hb, le_rfl⟩
  set β' := |β| with hβ'
  have hβ'L : β' ∈ translationGroup G M := by
    rcases abs_choice β with e | e <;> rw [hβ', e]
    · exact hβL
    · exact neg_mem hβL
  set D := slDilation (√β') (Real.sqrt_ne_zero'.2 hβ0)
  have hD : ∀ b : ℝ, D * slTranslation b = slTranslation (β' * b) * D := by
    intro b
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have hs := Real.mul_self_sqrt hβ0.le
    have hs0 : √β' ≠ 0 := Real.sqrt_ne_zero'.2 hβ0
    have d00 : D 0 0 = √β' := rfl
    have d01 : D 0 1 = 0 := rfl
    have d10 : D 1 0 = 0 := rfl
    have d11 : D 1 1 = (√β')⁻¹ := rfl
    obtain ⟨t00, t01, t10, t11⟩ := slTranslation_apply b
    obtain ⟨u00, u01, u10, u11⟩ := slTranslation_apply (β' * b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, d00, d01, d10, d11, t00, t01, t10, t11, u00, u01, u10, u11] <;>
      field_simp <;>
      first | ring1 | linear_combination b * hs
  have hconj : ∀ b : ℝ, M * D * slTranslation b * (M * D)⁻¹ =
      M * slTranslation (β' * b) * M⁻¹ := fun b => by
    rw [mul_assoc M D, hD]; group
  refine ⟨M * D, ⟨?_, fun b hb' => ?_⟩, (M * D)⁻¹ • τ, ?_, smul_inv_smul _ τ⟩
  · rw [hconj, mul_one]; exact hβ'L
  · rw [hconj] at hb'
    refine ⟨⌊b⌋, ?_⟩
    have hrem : β' * b - (⌊b⌋ : ℤ) • β' ∈ translationGroup G M :=
      sub_mem hb' ((translationGroup G M).zsmul_mem hβ'L _)
    rw [zsmul_eq_mul] at hrem
    by_contra hne
    have h0 : 0 < β' * b - (⌊b⌋ : ℝ) * β' := by
      nlinarith [lt_of_le_of_ne (Int.floor_le b) fun e => hne e.symm]
    have h1 : β' * b - (⌊b⌋ : ℝ) * β' < β' := by nlinarith [Int.lt_floor_add_one b]
    have h2 := hmin ⟨hrem, by rw [abs_of_pos h0]; exact h0,
      by rw [abs_of_pos h0]; exact (h1.trans_le hβb).le⟩ (by
        show |_| ≤ |β|
        rw [abs_of_pos h0]; exact h1.le)
    simp only [abs_of_pos h0] at h2
    linarith
  · set x := M⁻¹ • τ with hx
    have hδ : Real.sinh (dist τ (g • τ) / 2) < Real.sinh (δ / 2) :=
      Real.sinh_lt_sinh.2 (by linarith)
    rw [hA, show τ = M • x from (smul_inv_smul M τ).symm,
      show A • M • x = M • N • x by simp only [hN, mul_smul, smul_inv_smul], hNb,
      show M • slTranslation b₀ • x = (M * slTranslation b₀ * M⁻¹) • M • x by
        rw [mul_smul, mul_smul, inv_smul_smul], hdisp] at hδ
    have hs : 0 < Real.sinh (δ / 2) := lt_of_le_of_lt
      (div_nonneg (abs_nonneg b₀) (mul_nonneg zero_le_two x.im_pos.le)) hδ
    rw [_root_.mul_inv_rev, mul_smul, ← hx]
    have him : (D⁻¹ • x).im = x.im / β' := by
      have e := congrArg Complex.im (coe_slDilation_smul (√β') (Real.sqrt_ne_zero'.2 hβ0)
        (D⁻¹ • x))
      rw [show slDilation (√β') _ = D from rfl, smul_inv_smul, Real.sq_sqrt hβ0.le,
        Complex.im_ofReal_mul] at e
      rw [eq_div_iff hβ0.ne']
      simp only [UpperHalfPlane.coe_im] at e
      linarith
    rw [him, div_lt_div_iff₀ (mul_pos two_pos hs) hβ0]
    rw [div_lt_iff₀ (mul_pos two_pos x.im_pos)] at hδ
    linarith

/-- The points that elements carry from above height `Y` in the coordinates `M`. -/
def cuspSet (G : Type*) [Group G] [MulAction G ℍ] (M : SL(2, ℝ)) (Y : ℝ) : Set ℍ :=
  {τ | ∃ (g : G) (w : ℍ), Y < w.im ∧ g • M • w = τ}

omit hfree in
/-- One inclusion between the sets of two cusp charts in one orbit. -/
theorem cuspSet_subset {M M' : SL(2, ℝ)} (hM : IsCuspChart G M) (hM' : IsCuspChart G M')
    {g : G} {w w' : ℍ} (hw : 1 < w.im) (hw' : 1 < w'.im) (h : g • M • w = M' • w') (Y : ℝ) :
    cuspSet G M Y ⊆ cuspSet G M' Y := by
  obtain ⟨b, hb⟩ := eq_translation_of_isCuspChart hfin hG hM hM' hw hw' h
  rintro τ ⟨k, x, hx, rfl⟩
  refine ⟨k * g⁻¹, slTranslation b • x, ?_, ?_⟩
  · rw [← UpperHalfPlane.coe_im, coe_slTranslation_smul]
    simpa using hx
  · rw [← hb, mul_smul, inv_smul_smul]

omit hfree in
/-- Two cusp charts with sets meeting above height one have the same sets at each height. -/
theorem cuspSet_eq_of_mem {M M' : SL(2, ℝ)} (hM : IsCuspChart G M) (hM' : IsCuspChart G M')
    {τ : ℍ} (h : τ ∈ cuspSet G M 1) (h' : τ ∈ cuspSet G M' 1) (Y : ℝ) :
    cuspSet G M Y = cuspSet G M' Y := by
  obtain ⟨g, w, hw, rfl⟩ := h
  obtain ⟨g', w', hw', e⟩ := h'
  refine Subset.antisymm (cuspSet_subset hfin hG hM hM' hw hw' (g := g'⁻¹ * g) ?_ Y)
    (cuspSet_subset hfin hG hM' hM hw' hw (g := g⁻¹ * g') ?_ Y)
  · rw [mul_smul, ← e, inv_smul_smul]
  · rw [mul_smul, e, inv_smul_smul]

/-- A differential read in the coordinates `M`. -/
def cuspForm (ψ : ℂ → ℂ) (M : SL(2, ℝ)) (z : ℂ) : ℂ :=
  ψ (((M 0 0 : ℂ) * z + M 0 1) / ((M 1 0 : ℂ) * z + M 1 1)) /
    ((M 1 0 : ℂ) * z + M 1 1) ^ 4

omit hfin hG hfree in
omit [Group G] [MulAction G ℍ] in
/-- The value of the differential in coordinates at a point of the plane. -/
theorem cuspForm_coe (ψ : ℂ → ℂ) (M : SL(2, ℝ)) (w : ℍ) :
    cuspForm ψ M w = ψ (M • w : ℍ) / ((M 1 0 : ℂ) * w + M 1 1) ^ 4 := by
  rw [cuspForm, coe_specialLinearGroup_apply]
  simp

omit hfin hG hfree in
omit [Group G] [MulAction G ℍ] in
/-- The invariant density in coordinates. -/
theorem sq_im_mul_enorm_smul (ψ : ℂ → ℂ) (M : SL(2, ℝ)) (w : ℍ) :
    ENNReal.ofReal ((M • w).im ^ 2) * ‖ψ (M • w : ℍ)‖ₑ =
      ENNReal.ofReal (w.im ^ 2) * ‖cuspForm ψ M w‖ₑ := by
  have hd : (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
    simpa [denom] using denom_ne_zero (M : GL (Fin 2) ℝ) w
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), cuspForm_coe, norm_div, norm_pow,
    show (M • w).im = ((M : GL (Fin 2) ℝ) • w).im from rfl, im_smul_eq_div_normSq]
  congr 1
  have hn : ‖(M 1 0 : ℂ) * w + M 1 1‖ ≠ 0 := norm_ne_zero_iff.2 hd
  simp [denom, Complex.normSq_eq_norm_sq]
  field_simp

variable {ψ : ℂ → ℂ} (hψ : ∀ (g : G) (τ : ℍ) (A : SL(2, ℝ)), (∀ σ : ℍ, g • σ = A • σ) →
  ψ (g • τ : ℍ) = ((A 1 0 : ℂ) * τ + A 1 1) ^ 4 * ψ τ)
include hψ

omit hfin hfree in
/-- The invariant density is invariant. -/
theorem sq_im_mul_enorm_invariant (g : G) (τ : ℍ) :
    ENNReal.ofReal ((g • τ).im ^ 2) * ‖ψ (g • τ : ℍ)‖ₑ =
      ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ := by
  obtain ⟨A, hA⟩ := hG g
  have hd : (A 1 0 : ℂ) * τ + A 1 1 ≠ 0 := by
    simpa [denom] using denom_ne_zero (A : GL (Fin 2) ℝ) τ
  rw [hA, sq_im_mul_enorm_smul, cuspForm_coe, ← hA, hψ g τ A hA, mul_div_cancel_left₀]
  exact pow_ne_zero _ hd

omit hfin hG hfree in
/-- In cusp coordinates the differential is periodic. -/
theorem periodic_cuspForm {M : SL(2, ℝ)} (hM : IsCuspChart G M) (z : ℂ) (hz : 0 < z.im) :
    cuspForm ψ M (z + 1) = cuspForm ψ M z := by
  obtain ⟨p, hp⟩ := hM.1
  set w : ℍ := ⟨z, hz⟩
  set A := M * slTranslation 1 * M⁻¹ with hA
  set w' := slTranslation 1 • w
  have hw' : (w' : ℂ) = z + 1 := by rw [coe_slTranslation_smul]; simp [w]
  have e : M • w' = p • M • w := by
    rw [hp, hA, mul_smul, mul_smul, inv_smul_smul]
  obtain ⟨t00, t01, t10, t11⟩ := slTranslation_apply 1
  have hd : (M 1 0 : ℂ) * z + M 1 1 ≠ 0 := by
    simpa [denom, w] using denom_ne_zero (M : GL (Fin 2) ℝ) w
  have hAd : ((A 1 0 : ℂ) * (M • w : ℍ) + A 1 1) * ((M 1 0 : ℂ) * z + M 1 1) =
      (M 1 0 : ℂ) * (z + 1) + M 1 1 := by
    have hdet : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.det_coe; rw [det_fin_two] at h; exact_mod_cast h
    have hMw : ((M • w : ℍ) : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1 := by
      rw [coe_specialLinearGroup_apply]
      simp [w]
      exact div_mul_cancel₀ _ hd
    have h10 : A 1 0 = -M 1 0 ^ 2 := by
      simp only [hA, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, t00, t01, t10, t11]
      ring
    have h11 : A 1 1 = 1 + M 0 0 * M 1 0 := by
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hdet
      simp only [hA, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, t00, t01, t10, t11]
      linear_combination hdet'
    rw [h10, h11]
    push_cast
    linear_combination -(M 1 0 : ℂ) ^ 2 * hMw + (M 1 0 : ℂ) * hdet
  rw [← hw', cuspForm_coe, e, hψ p _ A hp, show z = (w : ℂ) from rfl, cuspForm_coe, hw',
    ← hAd, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 4 fun h0 => ?_)]
  have := congrArg Complex.im hAd
  rw [h0, zero_mul] at hAd
  have h1 : (M 1 0 : ℂ) * (z + 1) + M 1 1 ≠ 0 := by
    have := denom_ne_zero (M : GL (Fin 2) ℝ) w'
    simpa [denom, hw'] using this
  exact h1 hAd.symm

variable [Countable G] [IsIsometricSMul G ℍ] [SMulInvariantMeasure G ℍ (volume : Measure ℍ)]
  {F : Set ℍ} (hF : IsFundamentalDomain G F (volume : Measure ℍ)) (hψm : Measurable ψ)
include hF hψm

/-- The mass over a fundamental domain of a cusp is that of a strip. -/
theorem setLIntegral_cuspSet {M : SL(2, ℝ)} (hM : IsCuspChart G M) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ τ in F ∩ cuspSet G M Y, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ =
      ∫⁻ z in cuspStrip Y, ‖cuspForm ψ M z‖ₑ := by
  set P : Set ℍ := UpperHalfPlane.coe ⁻¹' cuspStrip Y
  have hP : MeasurableSet P := measurable_coe (measurableSet_cuspStrip Y)
  set S : Set ℍ := M • P
  have hS : MeasurableSet S := hP.const_smul M
  have hcover : cuspSet G M Y = ⋃ g : G, g • S := by
    ext τ
    simp only [mem_iUnion, mem_smul_set]
    constructor
    · rintro ⟨g, w, hw, rfl⟩
      have hmem : ((⌊w.re⌋ : ℤ) : ℝ) ∈ translationGroup G M := by
        have h := (translationGroup G M).zsmul_mem (show (1 : ℝ) ∈ translationGroup G M from hM.1)
          ⌊w.re⌋
        rwa [zsmul_eq_mul, mul_one] at h
      obtain ⟨q, hq⟩ := hmem
      set x := slTranslation (-(⌊w.re⌋ : ℝ)) • w with hx
      refine ⟨g * q, M • x, ⟨x, ?_, rfl⟩, ?_⟩
      · show (x : ℂ) ∈ cuspStrip Y
        rw [hx, coe_slTranslation_smul]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp; linarith [Int.floor_le w.re]
        · simp; linarith [Int.lt_floor_add_one w.re]
        · simpa using hw
      · rw [mul_smul, hq, mul_smul, mul_smul, inv_smul_smul, hx, ← mul_smul (slTranslation _),
          slTranslation_mul, add_neg_cancel, slTranslation_zero, one_smul]
    · rintro ⟨g, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨g, w, hw.2, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun g : G => g • S) := by
    intro a c hac
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨_, ⟨w', hw', rfl⟩, e⟩
    refine hac ?_
    have e' : (c⁻¹ * a) • M • w = M • w' := by
      rw [mul_smul, inv_smul_eq_iff]; exact e.symm
    obtain ⟨b, hb⟩ := eq_translation_of_isCuspChart hfin hG hM hM
      (hY.trans_lt hw.2) (hY.trans_lt hw'.2) e'
    obtain ⟨n, hn⟩ := hM.2 b ⟨c⁻¹ * a, fun σ => by
      rw [mul_smul (M * slTranslation b), mul_smul M, ← hb, smul_inv_smul]⟩
    have hre : (w' : ℂ) = (w : ℂ) + b := by
      rw [hb] at e'
      rw [← smul_left_cancel M e', coe_slTranslation_smul]
    have h0 : b = 0 := by
      have h := congrArg Complex.re hre
      simp at h
      obtain ⟨h1, h2⟩ := hw.1
      obtain ⟨h3, h4⟩ := hw'.1
      simp at h1 h2 h3 h4
      have h5 : (n : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < n := by linarith
      have : n = 0 := by
        have : n < 1 := by exact_mod_cast h5
        have : -1 < n := by exact_mod_cast h6
        omega
      rw [hn, this, Int.cast_zero]
    by_contra hne
    exact hfree (c⁻¹ * a) (fun h => hne (inv_mul_eq_one.1 h).symm) (M • w)
      (by rw [hb, h0, slTranslation_zero, one_smul])
  set f : ℍ → ℝ≥0∞ := fun τ => ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ
  rw [hcover, inter_iUnion, lintegral_iUnion₀
    (fun g => hF.nullMeasurableSet.inter (hS.const_smul g).nullMeasurableSet)
    (Pairwise.mono hdisj fun i j hij => (hij.mono inter_subset_right inter_subset_right).aedisjoint)]
  have h1 : ∫⁻ τ in S, f τ = ∑' g : G, ∫⁻ τ in g • S ∩ F, f τ := by
    rw [hF.setLIntegral_eq_tsum']
    refine tsum_congr fun g => lintegral_congr fun τ => ?_
    exact sq_im_mul_enorm_invariant hG hψ g⁻¹ τ
  calc ∑' g : G, ∫⁻ τ in F ∩ g • S, f τ = ∫⁻ τ in S, f τ := by
        rw [h1]; exact tsum_congr fun g => by rw [inter_comm]
    _ = ∫⁻ w in P, f (M • w) := by
        rw [← (measurePreserving_smul (M : GL (Fin 2) ℝ) (volume : Measure ℍ)
          ).setLIntegral_comp_preimage_emb (measurableEmbedding_const_smul _) f S]
        rw [show ((fun x : ℍ => (M : GL (Fin 2) ℝ) • x) ⁻¹' S) = P from
          (MulAction.injective M).preimage_image P]
        rfl
    _ = ∫⁻ w in P, ENNReal.ofReal (w.im ^ 2) * ‖cuspForm ψ M w‖ₑ :=
        lintegral_congr fun w => sq_im_mul_enorm_smul ψ M w
    _ = ∫⁻ z in cuspStrip Y, ‖cuspForm ψ M z‖ₑ := by
        have hm : Measurable fun z => ‖cuspForm ψ M z‖ₑ := by
          unfold cuspForm
          fun_prop
        rw [setLIntegral_sq_mul hP hm]
        congr 2
        refine image_preimage_eq_of_subset fun z hz => ?_
        exact ⟨⟨z, lt_of_lt_of_le (by linarith : (0:ℝ) < Y) hz.2.le⟩, rfl⟩

/-- Over one cusp the tail carries a small part of the mass. -/
theorem setLIntegral_cuspSet_le (hψd : DifferentiableOn ℂ ψ {z | 0 < z.im}) {κ T : ℝ}
    (hT : 1 < T) (hκ : 0 ≤ κ)
    (htail : ∀ φ : ℂ → ℂ, Function.Periodic φ 1 →
      DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi 1) →
      IntegrableOn (fun z => ‖φ z‖) (cuspStrip 1) →
      mass φ (cuspStrip T) ≤ κ * mass φ (cuspStrip 1))
    (hfinite : ∫⁻ τ in F, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≠ ⊤)
    {M : SL(2, ℝ)} (hM : IsCuspChart G M) :
    ∫⁻ τ in F ∩ cuspSet G M T, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤
      ENNReal.ofReal κ * ∫⁻ τ in F ∩ cuspSet G M 1, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ := by
  rw [setLIntegral_cuspSet hfin hG hfree hψ hF hψm hM hT.le,
    setLIntegral_cuspSet hfin hG hfree hψ hF hψm hM le_rfl]
  set φ : ℂ → ℂ := {z : ℂ | 0 < z.im}.indicator (cuspForm ψ M)
  have heq : ∀ Y, 1 ≤ Y → ∀ z ∈ cuspStrip Y, φ z = cuspForm ψ M z := fun Y hY z hz =>
    indicator_of_mem (s := {z : ℂ | 0 < z.im})
      (show 0 < z.im by have : Y < z.im := hz.2; linarith) _
  have hper : Function.Periodic φ 1 := fun z => by
    by_cases hz : 0 < z.im
    · simp only [φ]
      rw [indicator_of_mem (show z + 1 ∈ {z : ℂ | 0 < z.im} by simpa using hz),
        indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from hz)]
      exact periodic_cuspForm hψ hM z hz
    · simp only [φ]
      rw [indicator_of_notMem (show z + 1 ∉ {z : ℂ | 0 < z.im} by simpa using hz),
        indicator_of_notMem (show z ∉ {z : ℂ | 0 < z.im} from hz)]
  have hd : DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi 1) := by
    refine DifferentiableOn.congr ?_ fun z hz => indicator_of_mem (s := {z : ℂ | 0 < z.im})
      (show 0 < z.im by have : (1 : ℝ) < z.im := hz; linarith) _
    intro z hz
    have hz0 : 0 < z.im := lt_trans one_pos hz
    have hden : (M 1 0 : ℂ) * z + M 1 1 ≠ 0 := by
      simpa [denom] using denom_ne_zero (M : GL (Fin 2) ℝ) ⟨z, hz0⟩
    have him : 0 < (((M 0 0 : ℂ) * z + M 0 1) / ((M 1 0 : ℂ) * z + M 1 1)).im := by
      have h := (M • (⟨z, hz0⟩ : ℍ)).im_pos
      rwa [← UpperHalfPlane.coe_im, coe_specialLinearGroup_apply] at h
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((hψd.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)).comp z ?_).div
      (by fun_prop) (pow_ne_zero _ hden)
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hden
  have hconv : ∀ Y, 1 ≤ Y → ∫⁻ z in cuspStrip Y, ‖cuspForm ψ M z‖ₑ =
      ∫⁻ z in cuspStrip Y, ‖φ z‖ₑ := fun Y hY =>
    setLIntegral_congr_fun (measurableSet_cuspStrip Y) fun z hz => by rw [heq Y hY z hz]
  have hle : ∫⁻ z in cuspStrip 1, ‖φ z‖ₑ ≠ ⊤ := by
    rw [← hconv 1 le_rfl, ← setLIntegral_cuspSet hfin hG hfree hψ hF hψm hM le_rfl]
    exact ne_top_of_le_ne_top hfinite (lintegral_mono_set inter_subset_left)
  have hint : IntegrableOn φ (cuspStrip 1) := by
    refine ⟨(hd.continuousOn.mono inter_subset_right).aestronglyMeasurable
      (measurableSet_cuspStrip 1), hle.lt_top⟩
  have hintT : IntegrableOn φ (cuspStrip T) := hint.mono_set
    (inter_subset_inter_right _ (preimage_mono (Ioi_subset_Ioi hT.le)))
  rw [hconv T hT.le, hconv 1 le_rfl, ← ofReal_integral_norm_eq_lintegral_enorm hintT,
    ← ofReal_integral_norm_eq_lintegral_enorm hint, ← ENNReal.ofReal_mul hκ]
  exact ENNReal.ofReal_le_ofReal (htail φ hper hd hint.norm)

omit hfin hG hfree hψ hF hψm in
omit [Countable G] [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] in
/-- The deep cusps form an open invariant set. -/
theorem isOpen_deepCusps (δ : ℝ) :
    IsOpen (deepCusps G δ) ∧ ∀ (g : G) (τ : ℍ), g • τ ∈ deepCusps G δ ↔ τ ∈ deepCusps G δ := by
  have hone : ∀ (g : G) (τ : ℍ), τ ∈ deepCusps G δ → g • τ ∈ deepCusps G δ := by
    rintro g τ ⟨h, h1, hinf, hd⟩
    have hmove : ∀ x : ℍ, dist (g • x) ((g * h * g⁻¹) • g • x) = dist x (h • x) := fun x => by
      rw [mul_smul, mul_smul, inv_smul_smul, dist_smul]
    refine ⟨g * h * g⁻¹, fun e => h1 (by simpa using e), fun c hc => ?_, by rw [hmove]; exact hd⟩
    obtain ⟨σ, hσ⟩ := hinf c hc
    exact ⟨g • σ, by rwa [hmove]⟩
  refine ⟨?_, fun g τ => ⟨fun h => by simpa using hone g⁻¹ _ h, hone g τ⟩⟩
  rw [show deepCusps G δ = ⋃ g ∈ {g : G | g ≠ 1 ∧ ∀ c > 0, ∃ σ : ℍ, dist σ (g • σ) < c},
    {τ : ℍ | dist τ (g • τ) < δ} by ext τ; simp [deepCusps, and_assoc]]
  exact isOpen_biUnion fun g _ =>
    isOpen_lt (continuous_id.dist (continuous_const_smul g)) continuous_const

omit hfree hψ hF hψm in
omit [Countable G] [IsIsometricSMul G ℍ] [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] in
/-- Charts in which one element is the unit translation have the same sets. -/
theorem cuspSet_eq_of_same {M M' : SL(2, ℝ)} (hM : IsCuspChart G M) (hM' : IsCuspChart G M')
    {p : G} (hp : ∀ σ : ℍ, p • σ = (M * slTranslation 1 * M⁻¹) • σ)
    (hp' : ∀ σ : ℍ, p • σ = (M' * slTranslation 1 * M'⁻¹) • σ) (Y : ℝ) :
    cuspSet G M Y = cuspSet G M' Y := by
  set N := M'⁻¹ * M with hN
  obtain ⟨t00, t01, t10, t11⟩ := slTranslation_apply 1
  obtain ⟨hc, he⟩ := eq_zero_and_eq_of_commute (B := N) t10 (t00.trans t11.symm)
    (by rw [t01]; exact one_ne_zero) (by rw [t00]; exact one_ne_zero) fun w => by
      have e := (hp' (M • w)).symm.trans (hp (M • w))
      simp only [mul_smul, inv_smul_smul] at e
      simp only [hN, mul_smul]
      rw [← e, inv_smul_smul]
  have hdet := N.det_coe
  rw [det_fin_two, hc, ← he, mul_zero, sub_zero] at hdet
  let w : ℍ := ⟨⟨0, 2⟩, two_pos⟩
  have him : (N • w).im = 2 := by
    rw [show (N • w).im = ((N : GL (Fin 2) ℝ) • w).im from rfl, im_smul_eq_div_normSq]
    simp [denom, hc, ← he, Complex.normSq_ofReal, hdet, w]
  refine cuspSet_eq_of_mem hfin hG hM hM' (τ := M • w)
    ⟨1, w, by simp [w, UpperHalfPlane.im], by rw [one_smul]⟩
    ⟨1, N • w, by rw [him]; norm_num, by rw [one_smul, hN, mul_smul, smul_inv_smul]⟩ Y

omit hψm in
/-- **Deep cusp tails carry little mass.** -/
theorem setLIntegral_deepCusps_le (hψm : Measurable ψ)
    (hψd : DifferentiableOn ℂ ψ {z | 0 < z.im}) {κ T δ : ℝ}
    (hT : 1 < T) (hκ : 0 ≤ κ) (hδ : T ≤ 1 / (2 * Real.sinh (δ / 2)))
    (htail : ∀ φ : ℂ → ℂ, Function.Periodic φ 1 →
      DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi 1) →
      IntegrableOn (fun z => ‖φ z‖) (cuspStrip 1) →
      mass φ (cuspStrip T) ≤ κ * mass φ (cuspStrip 1))
    (hone : ∫⁻ τ in F, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤ 1) :
    ∫⁻ τ in F ∩ deepCusps G δ, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤ ENNReal.ofReal κ := by
  classical
  let P := {p : G // ∃ M : SL(2, ℝ), IsCuspChart G M ∧
    ∀ σ : ℍ, p • σ = (M * slTranslation 1 * M⁻¹) • σ}
  let C : P → SL(2, ℝ) := fun p => p.2.choose
  have hC : ∀ p : P, IsCuspChart G (C p) ∧
      ∀ σ : ℍ, p.1 • σ = (C p * slTranslation 1 * (C p)⁻¹) • σ := fun p => p.2.choose_spec
  let c : P → Set ℍ := fun p => cuspSet G (C p) 1
  have : Countable (range c) := (countable_range c).to_subtype
  let r : range c → P := rangeSplitting c
  have hr : ∀ v, c (r v) = v.1 := apply_rangeSplitting c
  have hopen : ∀ (M : SL(2, ℝ)) (Y : ℝ), IsOpen (cuspSet G M Y) := fun M Y => by
    rw [show cuspSet G M Y = ⋃ g : G, (fun x => g • M • x) '' {w : ℍ | Y < w.im} by
      ext τ; simp [cuspSet]]
    exact isOpen_iUnion fun g => ((Homeomorph.smul M).trans
      ⟨MulAction.toPerm g, continuous_const_smul g, continuous_const_smul g⁻¹⟩).isOpenMap _
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
  have hsub : deepCusps G δ ⊆ ⋃ v, cuspSet G (C (r v)) T := by
    rintro τ ⟨g, hg, hinf, hd⟩
    obtain ⟨M, hM, w, hw, rfl⟩ := exists_isCuspChart hfin hG hfree hg hinf hd
    obtain ⟨p, hp⟩ := hM.1
    let q : P := ⟨p, M, hM, hp⟩
    refine mem_iUnion.2 ⟨⟨c q, mem_range_self q⟩, ?_⟩
    have h1 := cuspSet_eq_of_same hfin hG hM (hC q).1 hp (hC q).2
    have hw1 : M • w ∈ cuspSet G M 1 := ⟨1, w, hT.trans (hδ.trans_lt hw), one_smul _ _⟩
    rw [← cuspSet_eq_of_mem hfin hG hM (hC (r ⟨c q, mem_range_self q⟩)).1 hw1
      (by rw [show cuspSet G (C (r ⟨c q, mem_range_self q⟩)) 1 = c q from hr _]
          show M • w ∈ cuspSet G (C q) 1
          rw [← h1]; exact hw1) T]
    exact ⟨1, w, hδ.trans_lt hw, one_smul _ _⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun v => cuspSet G (C (r v)) 1) := by
    intro u v huv
    rw [Function.onFun, Set.disjoint_left]
    intro τ hu hv
    refine huv (Subtype.ext ?_)
    rw [← hr u, ← hr v]
    exact cuspSet_eq_of_mem hfin hG (hC _).1 (hC _).1 hu hv 1
  calc ∫⁻ τ in F ∩ deepCusps G δ, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ
      ≤ ∫⁻ τ in ⋃ v, F ∩ cuspSet G (C (r v)) T, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ :=
        lintegral_mono_set (by rw [← inter_iUnion]; exact inter_subset_inter_right _ hsub)
    _ ≤ ∑' v, ∫⁻ τ in F ∩ cuspSet G (C (r v)) T, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' v, ENNReal.ofReal κ *
          ∫⁻ τ in F ∩ cuspSet G (C (r v)) 1, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ :=
        ENNReal.tsum_le_tsum fun v => setLIntegral_cuspSet_le hfin hG hfree hψ hF hψm hψd hT hκ
          htail (ne_top_of_le_ne_top ENNReal.one_ne_top hone) (hC (r v)).1
    _ = ENNReal.ofReal κ *
          ∫⁻ τ in ⋃ v, F ∩ cuspSet G (C (r v)) 1, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion₀
          (fun v => hF.nullMeasurableSet.inter (hopen _ _).measurableSet.nullMeasurableSet)
          (hdisj.mono fun i j hij =>
            (hij.mono inter_subset_right inter_subset_right).aedisjoint)]
    _ ≤ ENNReal.ofReal κ * 1 := by
        gcongr
        exact (lintegral_mono_set (iUnion_subset fun v => inter_subset_left)).trans hone
    _ = ENNReal.ofReal κ := mul_one _

omit hfin hG hfree hψ hF hψm in
/-- **The deep cusp tails**: one threshold for all groups and differentials. -/
theorem exists_cuspTail {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₀ > 0, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] [IsIsometricSMul G ℍ]
      [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] (F : Set ℍ) (ψ : ℂ → ℂ),
      (∀ (τ : ℍ) (r : ℝ), {g : G | dist τ (g • τ) ≤ r}.Finite) →
      (∀ h : G, ∃ A : SL(2, ℝ), ∀ τ : ℍ, h • τ = A • τ) →
      (∀ g : G, g ≠ 1 → ∀ τ : ℍ, g • τ ≠ τ) →
      IsFundamentalDomain G F (volume : Measure ℍ) →
      DifferentiableOn ℂ ψ {z | 0 < z.im} → Measurable ψ →
      (∀ (g : G) (τ : ℍ) (A : SL(2, ℝ)), (∀ σ : ℍ, g • σ = A • σ) →
        ψ (g • τ : ℍ) = ((A 1 0 : ℂ) * τ + A 1 1) ^ 4 * ψ τ) →
      ∫⁻ τ in F, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤ 1 →
      IsOpen (deepCusps G δ₀) ∧
        (∀ (g : G) (τ : ℍ), g • τ ∈ deepCusps G δ₀ ↔ τ ∈ deepCusps G δ₀) ∧
        ∫⁻ τ in F ∩ deepCusps G δ₀, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤ ENNReal.ofReal κ := by
  obtain ⟨T, hT, htail⟩ := exists_height_mass_le 1 hκ
  have hT0 : 0 < T := one_pos.trans hT
  refine ⟨2 * Real.arsinh (1 / (2 * T)), mul_pos two_pos (Real.arsinh_pos_iff.2 (by positivity)),
    fun G _ _ _ _ _ F ψ hfin hG hfree hF hψd hψm hψ hone => ?_⟩
  obtain ⟨hop, hinv⟩ := isOpen_deepCusps (G := G) (2 * Real.arsinh (1 / (2 * T)))
  refine ⟨hop, hinv, setLIntegral_deepCusps_le hfin hG hfree hψ hF hψm hψd hT hκ.le ?_ htail hone⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  field_simp
  exact le_rfl

end Kleinian.Gluing

end
