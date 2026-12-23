/-
Parabolic fixed points at which the cusp has full rank.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Canon.Lemmas.Kleinian.Gluing.Combination
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Cusps of full rank

Two translations in independent directions make their common fixed point a bounded parabolic
point on the whole sphere.  They are present as soon as the stabiliser in a discrete group of the
fixed point of a parabolic element `τ` holds an element that carries a set invariant under `τ` to
a proper subset: this excludes that a power of the element acts as a power of `τ`.  In a
combination along a tree such an element is found as soon as every cusp on the frontier of the set
of an edge goes on to an edge continuing it: the sets shrink along the chain of these edges, and
there are only finitely many of them up to the group.

## Main results

* `Kleinian.isBoundedParabolicPoint_univ_of_translations`: two translations suffice.
* `Kleinian.isBoundedParabolicPoint_univ_of_shrinks`: an element shrinking an invariant set.
* `Kleinian.isBoundedParabolicPoint_univ_of_chain`: shrinking sets of finitely many kinds.
* `Kleinian.isBoundedParabolicPoint_univ_of_isTreePairing`: cusps that go on along a tree.
-/

open Filter Topology Matrix Complex KleinMaskitCombination
open scoped MatrixGroups Pointwise

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A translation acts by adding. -/
theorem moebiusAtInfinity_translationMatrix (w z : ℂ) :
    moebiusAtInfinity (translationMatrix w) (z : OnePoint ℂ) = ((z + w : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity_coe_of_upper (show translationMatrix w 1 0 = 0 from rfl)]
  simp [translationMatrix]

/-- An upper triangular matrix with square diagonal entries one has a translation as its
square. -/
theorem mul_self_eq_translationMatrix {h : SL(2, ℂ)} (h0 : h 1 0 = 0) (h1 : h 0 0 ^ 2 = 1) :
    h * h = translationMatrix (2 * (h 0 0 * h 0 1)) := by
  have hd1 := diag_mul_eq_one_of_lower_left_eq_zero h h0
  have e11 : h 1 1 = h 0 0 := by linear_combination h 0 0 * hd1 - h 1 1 * h1
  have e : ∀ w, translationMatrix w 0 0 = 1 ∧ translationMatrix w 0 1 = w ∧
      translationMatrix w 1 0 = 0 ∧ translationMatrix w 1 1 = 1 :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e, h0, e11] <;>
    first | linear_combination h1 | ring

/-- The integer powers of a translation. -/
theorem translationMatrix_intCast_mul (n : ℤ) (w : ℂ) :
    translationMatrix w ^ n = translationMatrix (n * w) := by
  induction n with
  | zero => simp [translationMatrix_zero_eq]
  | succ i ih =>
    rw [_root_.zpow_add_one, ih, ← translationMatrix_add_eq_mul]
    congr 1
    push_cast
    ring
  | pred i ih =>
    rw [_root_.zpow_sub_one, ih, inv_eq_of_mul_eq_one_right (b := translationMatrix (-w))
      (by rw [← translationMatrix_add_eq_mul, add_neg_cancel, translationMatrix_zero_eq]),
      ← translationMatrix_add_eq_mul]
    congr 1
    push_cast
    ring

/-- **Two independent translations give a cusp of full rank.** -/
theorem isBoundedParabolicPoint_univ_of_translations {Γ : Subgroup SL(2, ℂ)} {g : SL(2, ℂ)}
    {v w : ℂ} (hv : g * translationMatrix v * g⁻¹ ∈ Γ) (hw : g * translationMatrix w * g⁻¹ ∈ Γ)
    (hind : (w / v).im ≠ 0) :
    IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity g OnePoint.infty) := by
  have hv0 : v ≠ 0 := fun e => hind (by simp [e])
  have hfix : ∀ u, moebiusAtInfinity (translationMatrix u) OnePoint.infty = OnePoint.infty :=
    fun u => (moebiusAtInfinity_infty_iff _).2 rfl
  refine ⟨⟨_, hv, ?_, ?_⟩, moebiusAtInfinity g '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
    Metric.closedBall 0 (‖v‖ + ‖w‖)), ?_, ?_, fun y _ hy => ?_⟩
  · have := (isParabolic_conj_iff' g⁻¹ (translationMatrix v)).2
      ((Matrix.isParabolic_iff_of_upperTriangular (show translationMatrix v 1 0 = 0 from rfl)).2
        ⟨rfl, hv0⟩)
    rwa [inv_inv] at this
  · rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hfix]
  · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).image
      (OnePoint.continuous_gl_smul _)
  · rintro ⟨_, ⟨z, -, rfl⟩, e⟩
    exact OnePoint.coe_ne_infty z (MulAction.injective (SpecialLinearGroup.toGL g) e)
  obtain ⟨u, rfl⟩ : ∃ u, moebiusAtInfinity g u = y := ⟨_, moebiusAtInfinity_apply_inv g y⟩
  induction u using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z =>
    set b : ℝ := (z / v).im / (w / v).im with hb
    set a : ℝ := (z / v).re - b * (w / v).re with ha
    have hz : z = a * v + b * w := by
      have e : z / v = a + b * (w / v) := by
        apply Complex.ext <;> simp [ha, hb, hind]
      calc z = z / v * v := (div_mul_cancel₀ z hv0).symm
        _ = (a + b * (w / v)) * v := by rw [e]
        _ = a * v + b * w := by field_simp
    refine ⟨(g * translationMatrix v * g⁻¹) ^ (-⌊a⌋) * (g * translationMatrix w * g⁻¹) ^ (-⌊b⌋),
      mul_mem (zpow_mem hv _) (zpow_mem hw _), ?_, ?_⟩
    · rw [conj_zpow, conj_zpow, translationMatrix_intCast_mul, translationMatrix_intCast_mul]
      simp only [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hfix]
    · rw [conj_zpow, conj_zpow, translationMatrix_intCast_mul, translationMatrix_intCast_mul]
      simp only [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
        moebiusAtInfinity_translationMatrix]
      refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      have e : z + ((-⌊b⌋ : ℤ) : ℂ) * w + ((-⌊a⌋ : ℤ) : ℂ) * v =
          ((Int.fract a : ℝ) : ℂ) * v + ((Int.fract b : ℝ) : ℂ) * w := by
        rw [hz, Int.fract, Int.fract]
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

/-- The parabolic element acts as a translation in coordinates with its fixed point at `∞`. -/
theorem moebiusAtInfinity_parabolic {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) (z : ℂ) :
    moebiusAtInfinity τ (moebiusAtInfinity g (z : OnePoint ℂ)) =
      moebiusAtInfinity g
        ((z + (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨h0, h1, -⟩ := parabolic_coordinates hpar hfix
  have h := moebiusAtInfinity_coe_of_upper h0 z
  rw [h1, one_mul] at h
  rw [← h, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv]

/-- An element that fixes the fixed point of a parabolic one and turns its translation away from
the line gives a cusp of full rank. -/
theorem isBoundedParabolicPoint_univ_of_im_ne_zero {Γ : Subgroup SL(2, ℂ)} {g τ δ : SL(2, ℂ)}
    (hτ : τ ∈ Γ) (hδ : δ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (hδfix : moebiusAtInfinity δ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) (him : ((g⁻¹ * δ * g) 0 0 ^ 2).im ≠ 0) :
    IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity g OnePoint.infty) := by
  obtain ⟨h0, h1, h2⟩ := parabolic_coordinates hpar hfix
  set s := g⁻¹ * δ * g with hs
  set v := 2 * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) with hvdef
  have hτv : g * translationMatrix v * g⁻¹ ∈ Γ := by
    rw [hvdef, ← mul_self_eq_translationMatrix h0 h1]
    convert mul_mem hτ hτ using 1
    simp [mul_assoc]
  have hs0 : s 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, hs, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hδfix,
      moebiusAtInfinity_inv_apply]
  refine isBoundedParabolicPoint_univ_of_translations hτv (w := s 0 0 ^ 2 * v) ?_
    (by rwa [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero h2)])
  obtain ⟨e00, e01, e10, e11⟩ := conj_translationMatrix_apply s v
  rw [hs0] at e00 e10 e11
  have e : s * translationMatrix v * s⁻¹ = translationMatrix (s 0 0 ^ 2 * v) := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact e00.trans (by simp [translationMatrix])
    · exact e01.trans (by simp [translationMatrix])
    · exact e10.trans (by simp [translationMatrix])
    · exact e11.trans (by simp [translationMatrix])
  rw [← e, hs]
  convert mul_mem (mul_mem hδ hτv) (inv_mem hδ) using 1
  simp [mul_assoc]

/-- An element that translates in a second direction gives a cusp of full rank. -/
theorem isBoundedParabolicPoint_univ_of_im_div_ne_zero {Γ : Subgroup SL(2, ℂ)} {g τ δ : SL(2, ℂ)}
    (hτ : τ ∈ Γ) (hδ : δ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (h0 : (g⁻¹ * δ * g) 1 0 = 0) (h1 : (g⁻¹ * δ * g) 0 0 ^ 2 = 1)
    (hind : ((g⁻¹ * δ * g) 0 0 * (g⁻¹ * δ * g) 0 1 /
      ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1)).im ≠ 0) :
    IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity g OnePoint.infty) := by
  obtain ⟨k0, k1, -⟩ := parabolic_coordinates hpar hfix
  refine isBoundedParabolicPoint_univ_of_translations
    (v := 2 * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1))
    (w := 2 * ((g⁻¹ * δ * g) 0 0 * (g⁻¹ * δ * g) 0 1)) ?_ ?_
    (by rwa [mul_div_mul_left _ _ two_ne_zero])
  · rw [← mul_self_eq_translationMatrix k0 k1]
    convert mul_mem hτ hτ using 1
    simp [mul_assoc]
  · rw [← mul_self_eq_translationMatrix h0 h1]
    convert mul_mem hδ hδ using 1
    simp [mul_assoc]

/-- **An element shrinking an invariant set gives a cusp of full rank.**  In a discrete group let
a parabolic element `τ` and an element `σ` fix one point, and let `τ` carry a set to itself and
`σ` carry it to a proper subset.  Then the point is bounded parabolic on the whole sphere. -/
theorem isBoundedParabolicPoint_univ_of_shrinks {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {x : OnePoint ℂ} {τ σ : SL(2, ℂ)} (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x)
    (hσ : σ ∈ Γ) (hσfix : moebiusAtInfinity σ x = x) {D : Set (OnePoint ℂ)}
    (hτD : moebiusAtInfinity τ '' D = D) (hσD : moebiusAtInfinity σ '' D ⊂ D) :
    IsBoundedParabolicPoint Γ Set.univ x := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g OnePoint.infty = x at hg
  subst hg
  obtain ⟨h0, h1, h2⟩ := parabolic_coordinates hpar hfix
  set s := g⁻¹ * σ * g with hs
  have hs0 : s 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, hs, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hσfix,
      moebiusAtInfinity_inv_apply]
  have hnorm := norm_apply_zero_zero_eq_one hτ hσ hpar hfix hσfix
  rw [← hs] at hnorm
  set v := 2 * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) with hvdef
  have hv0 : v ≠ 0 := mul_ne_zero two_ne_zero h2
  have hττ : g * translationMatrix v * g⁻¹ = τ * τ := by
    rw [hvdef, ← mul_self_eq_translationMatrix h0 h1]
    simp [mul_assoc]
  have hτv : g * translationMatrix v * g⁻¹ ∈ Γ := hττ ▸ mul_mem hτ hτ
  by_cases him : (s 0 0 ^ 2).im = 0
  swap
  · exact isBoundedParabolicPoint_univ_of_im_ne_zero hτ hσ hpar hfix hσfix him
  have hsub : moebiusAtInfinity σ '' D ⊆ D := hσD.subset
  have hne : ∀ n : ℕ, moebiusAtInfinity (σ ^ (n + 1)) '' D ≠ D := by
    intro n e
    have hle : ∀ k : ℕ, moebiusAtInfinity (σ ^ k) '' D ⊆ D := fun k => by
      induction k with
      | zero => simp [moebiusAtInfinity_one]
      | succ k ih =>
        rintro _ ⟨y, hy, rfl⟩
        rw [pow_succ, moebiusAtInfinity_mul]
        exact ih ⟨_, hsub ⟨y, hy, rfl⟩, rfl⟩
    refine hσD.2 ?_
    conv_lhs => rw [← e]
    rintro _ ⟨y, hy, rfl⟩
    rw [pow_succ', moebiusAtInfinity_mul]
    exact ⟨_, hle n ⟨y, hy, rfl⟩, rfl⟩
  have hinj := MulAction.injective (α := GL (Fin 2) ℂ) (β := OnePoint ℂ)
  obtain ha | ha : (s 0 0 ^ 2).re = 1 ∨ (s 0 0 ^ 2).re = -1 := by
    have h : ‖s 0 0 ^ 2‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, him, mul_zero, add_zero] at h
    exact mul_self_eq_one_iff.1 h
  · have hs1 : s 0 0 ^ 2 = 1 := Complex.ext (by simpa using ha) (by simpa using him)
    set β := 2 * (s 0 0 * s 0 1) with hβdef
    have hσσ : g * translationMatrix β * g⁻¹ = σ * σ := by
      rw [hβdef, ← mul_self_eq_translationMatrix hs0 hs1, hs]
      simp [mul_assoc]
    by_cases hind : (β / v).im = 0
    swap
    · exact isBoundedParabolicPoint_univ_of_translations hτv (hσσ ▸ mul_mem hσ hσ) hind
    exfalso
    set r : ℝ := (β / v).re with hr
    have hβ : β = r * v := by
      rw [← div_eq_iff hv0]
      exact Complex.ext (by simp [hr]) (by simpa using hind)
    choose j k hk0 _ hk using fun N : ℕ => Real.exists_int_int_abs_mul_sub_le r N.succ_pos
    set Γ' := Γ.map (MulAut.conj g⁻¹).toMonoidHom
    have : DiscreteTopology Γ' := Hyperbolic.Jorgensen.discreteTopology_map_conj Γ g⁻¹
    have hT : ∀ N, translationMatrix ((((k N : ℝ) * r - (j N : ℝ) : ℝ) : ℂ) * v) ∈ Γ' := fun N => by
      refine ⟨(σ * σ) ^ k N * (τ * τ) ^ (-(j N)),
        mul_mem (zpow_mem (mul_mem hσ hσ) _) (zpow_mem (mul_mem hτ hτ) _), ?_⟩
      rw [← hσσ, ← hττ, conj_zpow, conj_zpow, translationMatrix_intCast_mul,
        translationMatrix_intCast_mul]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_assoc,
        inv_mul_cancel_left, inv_mul_cancel, mul_one, ← translationMatrix_add_eq_mul]
      rw [hβ]
      congr 1
      push_cast
      ring
    have hlim : Tendsto (fun N => translationMatrix ((((k N : ℝ) * r - (j N : ℝ) : ℝ) : ℂ) * v))
        atTop (𝓝 1) := by
      have h : Tendsto (fun N => (k N : ℝ) * r - (j N : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun N => (hk N).trans ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        push_cast
        gcongr
        linarith
      have h' := ((Complex.continuous_ofReal.tendsto 0).comp h).mul_const v
      refine Hyperbolic.Jorgensen.tendsto_of_entries ?_ ?_ ?_ ?_ <;>
        simp [translationMatrix]
      simpa using h'
    obtain ⟨N, hN⟩ := (Hyperbolic.eventually_eq_of_tendsto_of_mem_discrete hT hlim).exists
    have hkj : (k N : ℝ) * r = (j N : ℝ) := by
      have h : (((k N : ℝ) * r - (j N : ℝ) : ℝ) : ℂ) * v = 0 := by
        simpa [translationMatrix] using congrArg (fun A : SL(2, ℂ) => A 0 1) hN
      have := (mul_eq_zero.1 h).resolve_right hv0
      exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 this)
    -- a power of `σ` is a power of `τ`
    have heq : (σ * σ) ^ k N = (τ * τ) ^ j N := by
      rw [← hσσ, ← hττ, conj_zpow, conj_zpow, translationMatrix_intCast_mul,
        translationMatrix_intCast_mul, hβ, ← mul_assoc,
        show ((k N : ℤ) : ℂ) * (r : ℂ) = ((j N : ℤ) : ℂ) from mod_cast hkj]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k N = (m + 1 : ℕ) := ⟨(2 * k N - 1).toNat, by have := hk0 N; omega⟩
    refine hne m ?_
    have hmem : (SpecialLinearGroup.toGL τ * SpecialLinearGroup.toGL τ) ^ j N ∈
        MulAction.stabilizer (GL (Fin 2) ℂ) D := zpow_mem (mul_mem hτD hτD) _
    rw [← map_mul, ← map_zpow, ← heq, ← sq, ← zpow_natCast σ 2, ← _root_.zpow_mul,
      show ((2 : ℕ) : ℤ) * k N = ((m + 1 : ℕ) : ℤ) from hm, zpow_natCast] at hmem
    exact hmem
  · exfalso
    have hs1 : s 0 0 ^ 2 = -1 := Complex.ext (by simpa using ha) (by simpa using him)
    have hid : ∀ u, moebiusAtInfinity s (moebiusAtInfinity s u) = u := fun u => by
      induction u using OnePoint.rec with
      | infty => rw [(moebiusAtInfinity_infty_iff _).2 hs0, (moebiusAtInfinity_infty_iff _).2 hs0]
      | coe z =>
        rw [moebiusAtInfinity_coe_of_upper hs0, moebiusAtInfinity_coe_of_upper hs0,
          OnePoint.coe_eq_coe, hs1]
        ring
    have hσid : ∀ y, moebiusAtInfinity (σ ^ 2) y = y := fun y => by
      obtain ⟨u, rfl⟩ : ∃ u, moebiusAtInfinity g u = y := ⟨_, moebiusAtInfinity_apply_inv g y⟩
      have := congrArg (moebiusAtInfinity g) (hid u)
      simpa [hs, sq, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv] using this
    exact hne 1 (by simp [hσid])

/-- The images of a set under a product. -/
theorem moebiusAtInfinity_mul_image (g h : SL(2, ℂ)) (A : Set (OnePoint ℂ)) :
    moebiusAtInfinity (g * h) '' A = moebiusAtInfinity g '' (moebiusAtInfinity h '' A) := by
  rw [Set.image_image]
  exact Set.image_congr fun a _ => moebiusAtInfinity_mul g h a

/-- **A shrinking chain at a cusp gives full rank.**  In a discrete group let sets be given, each
invariant under a parabolic element fixing `x`, and let each have a proper subset among them
unless `x` is bounded parabolic on the whole sphere.  If up to the group there are only finitely
many of these sets with the point `x` marked, then `x` is bounded parabolic on the whole sphere. -/
theorem isBoundedParabolicPoint_univ_of_chain {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {x : OnePoint ℂ} {S : Set (Set (OnePoint ℂ))}
    (hτ : ∀ D ∈ S, ∃ τ ∈ Γ, (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity τ x = x ∧ moebiusAtInfinity τ '' D = D)
    (hnext : ∀ D ∈ S, IsBoundedParabolicPoint Γ Set.univ x ∨ ∃ D' ∈ S, D' ⊂ D)
    {C : Set (Set (OnePoint ℂ) × OnePoint ℂ)} (hC : C.Finite)
    (hcover : ∀ D ∈ S, ∃ c ∈ C, ∃ γ ∈ Γ,
      moebiusAtInfinity γ '' c.1 = D ∧ moebiusAtInfinity γ c.2 = x)
    {D : Set (OnePoint ℂ)} (hD : D ∈ S) : IsBoundedParabolicPoint Γ Set.univ x := by
  by_contra h
  choose f hfS hf using fun D hD => (hnext D hD).resolve_left h
  let A : ℕ → S := fun n => (fun a : S => (⟨f a.1 a.2, hfS a.1 a.2⟩ : S))^[n] ⟨D, hD⟩
  have hstep : StrictAnti fun n => (A n).1 := strictAnti_nat_of_succ_lt fun n => by
    show (A (n + 1)).1 ⊂ (A n).1
    simp only [A, Function.iterate_succ_apply']
    exact hf _ _
  choose c hc γ hγ hγD hγx using fun n => hcover (A n).1 (A n).2
  obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := c) (fun n _ => hc n) hC
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨τ, hτΓ, hpar, hfix, hτD⟩ := hτ (A i).1 (A i).2
  refine h (isBoundedParabolicPoint_univ_of_shrinks hτΓ hpar hfix
    (mul_mem (hγ j) (inv_mem (hγ i))) ?_ hτD ?_)
  · conv_lhs => rw [← hγx i, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, he, hγx j]
  · rw [moebiusAtInfinity_mul_image, show moebiusAtInfinity (γ i)⁻¹ '' (A i).1 = (c i).1 by
      rw [← hγD i, Set.image_image]
      simp [moebiusAtInfinity_inv_apply], he, hγD j]
    exact hstep hlt

/-- **Cusps that go on along a tree have full rank.**  In a combination along a tree let finitely
many edges `E` with invariant sets represent, up to the discrete group `Γ`, edges with marked
cusps, finitely many on each.  If every marked cusp on an edge is bounded parabolic on the whole
sphere or is a marked cusp on an edge continuing it, all are bounded parabolic on the whole
sphere. -/
theorem isBoundedParabolicPoint_univ_of_isTreePairing {V W G : Type*} [Group W] [MulAction W V]
    [Group G] [MulAction G (OnePoint ℂ)] {T : SimpleGraph V} {ρ : W →* G}
    {D : V → V → Set (OnePoint ℂ)} (hP : IsTreePairing T ρ D) {Γ : Subgroup SL(2, ℂ)}
    [DiscreteTopology Γ] {E : Set (V × V)} (hE : E.Finite) (hadj : ∀ e ∈ E, T.Adj e.1 e.2)
    {H : V × V → Subgroup SL(2, ℂ)} (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, moebiusAtInfinity h '' D e.1 e.2 = D e.1 e.2)
    {X : V × V → Set (OnePoint ℂ)} (hX : ∀ e ∈ E, (X e).Finite)
    (hpar : ∀ e ∈ E, ∀ x ∈ X e, ∃ τ ∈ H e, (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity τ x = x)
    (hnext : ∀ u v, T.Adj u v → ∀ e ∈ E, ∀ x ∈ X e, ∀ γ ∈ Γ,
      moebiusAtInfinity γ '' D e.1 e.2 = D u v →
      IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity γ x) ∨
        ∃ w, T.Adj v w ∧ u ≠ w ∧ ∃ e' ∈ E, ∃ x' ∈ X e', ∃ γ' ∈ Γ,
          moebiusAtInfinity γ' '' D e'.1 e'.2 = D v w ∧
            moebiusAtInfinity γ' x' = moebiusAtInfinity γ x) :
    ∀ e ∈ E, ∀ x ∈ X e, IsBoundedParabolicPoint Γ Set.univ x := by
  intro e₀ he₀ x₀ hx₀
  refine isBoundedParabolicPoint_univ_of_chain (C := ⋃ e ∈ E, {D e.1 e.2} ×ˢ X e)
    (S := {A | ∃ u v, T.Adj u v ∧ A = D u v ∧ ∃ e ∈ E, ∃ x ∈ X e, ∃ γ ∈ Γ,
      moebiusAtInfinity γ '' D e.1 e.2 = A ∧ moebiusAtInfinity γ x = x₀}) ?_ ?_
    (hE.biUnion fun e he => (Set.finite_singleton _).prod (hX e he)) ?_
    (D := D e₀.1 e₀.2) ⟨_, _, hadj e₀ he₀, rfl, e₀, he₀, x₀, hx₀, 1, one_mem Γ, by
      simp [moebiusAtInfinity_one], moebiusAtInfinity_one x₀⟩
  · rintro A ⟨u, v, -, -, e, he, x, hx, γ, hγ, hA, hγx⟩
    obtain ⟨τ, hτ, hp, hfix⟩ := hpar e he x hx
    refine ⟨γ * τ * γ⁻¹, mul_mem (mul_mem hγ (hle e he hτ)) (inv_mem hγ), ?_, ?_, ?_⟩
    · have := (isParabolic_conj_iff' γ⁻¹ τ).2 hp
      rwa [inv_inv] at this
    · rw [← hγx, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hfix]
    · rw [← hA, ← moebiusAtInfinity_mul_image, inv_mul_cancel_right, moebiusAtInfinity_mul_image,
        hinv e he τ hτ]
  · rintro A ⟨u, v, huv, rfl, e, he, x, hx, γ, hγ, hA, rfl⟩
    refine (hnext u v huv e he x hx γ hγ hA).imp_right ?_
    rintro ⟨w, hvw, hne, e', he', x', hx', γ', hγ', hA', hx'x⟩
    exact ⟨D v w, ⟨v, w, hvw, rfl, e', he', x', hx', γ', hγ', hA', hx'x⟩,
      hP.subset huv hvw hne, fun h => hP.not_subset_closure huv hvw hne (h.trans subset_closure)⟩
  · rintro A ⟨u, v, -, -, e, he, x, hx, γ, hγ, hA, hγx⟩
    exact ⟨(D e.1 e.2, x), Set.mem_biUnion he ⟨rfl, hx⟩, γ, hγ, hA, hγx⟩

end Kleinian
