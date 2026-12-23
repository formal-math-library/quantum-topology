/-
Bounded parabolic points and geometric finiteness in the sense of Beardon and Maskit.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.GeometricallyFinite.Radial

/-!
# Bounded parabolic points

A point of a set `Λ` of the sphere is bounded parabolic for a group `Γ` when a parabolic element
fixes it and the stabiliser of the point moves every other point of `Λ` into one compact set
avoiding it.  Since the parabolic elements are those with exactly one fixed point, homeomorphisms
that conjugate one group into another carry bounded parabolic points to bounded parabolic points.

In coordinates with the point at `∞`, a parabolic element of a discrete group is a translation
and the stabiliser consists of maps that preserve heights.

## Main results

* `Kleinian.IsBoundedParabolicPoint`, `Kleinian.IsGeometricallyFiniteOn`: every point of `Λ` is
  radial or belongs to one of finitely many orbits of bounded parabolic points.
* `Kleinian.isParabolic_and_fixed_iff`: parabolic elements on the sphere.
* `Kleinian.IsBoundedParabolicPoint.map`: transport.
* `Kleinian.norm_apply_zero_zero_eq_one`: the stabiliser preserves heights.
-/

open Filter Topology Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- `x` is a bounded parabolic point of `Γ` in `Λ`. -/
def IsBoundedParabolicPoint (Γ : Subgroup SL(2, ℂ)) (Λ : Set (OnePoint ℂ)) (x : OnePoint ℂ) :
    Prop :=
  (∃ τ ∈ Γ, (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity τ x = x) ∧
    ∃ K, IsCompact K ∧ x ∉ K ∧
      ∀ y ∈ Λ, y ≠ x → ∃ δ ∈ Γ, moebiusAtInfinity δ x = x ∧ moebiusAtInfinity δ y ∈ K

/-- `Γ` is geometrically finite on `Λ` with cusps at `X`: finitely many bounded parabolic points
represent, up to the group, all points of `Λ` that are not radial. -/
structure IsGeometricallyFiniteOn (Γ : Subgroup SL(2, ℂ)) (Λ : Set (OnePoint ℂ))
    (X : Set (OnePoint ℂ)) : Prop where
  /-- There are finitely many cusps. -/
  finite : X.Finite
  /-- They are bounded parabolic. -/
  isBoundedParabolicPoint : ∀ x ∈ X, IsBoundedParabolicPoint Γ Λ x
  /-- Every other point is radial. -/
  radial_or_cusp : ∀ y ∈ Λ, IsRadialPoint Γ y ∨ ∃ x ∈ X, ∃ h ∈ Γ, moebiusAtInfinity h x = y

/-- An element and its inverse are inverse at infinity. -/
theorem moebiusAtInfinity_apply_inv (g : SL(2, ℂ)) (x : OnePoint ℂ) :
    moebiusAtInfinity g (moebiusAtInfinity g⁻¹ x) = x := by
  simp only [moebiusAtInfinity, map_inv, smul_inv_smul]

/-- A matrix fixes `∞` exactly when it is upper triangular. -/
theorem moebiusAtInfinity_infty_iff (g : SL(2, ℂ)) :
    moebiusAtInfinity g OnePoint.infty = OnePoint.infty ↔ g 1 0 = 0 := by
  rw [moebiusAtInfinity, toGL_smul_infty]
  by_cases h : g 1 0 = 0 <;> simp [h, OnePoint.coe_ne_infty]

/-- An upper triangular matrix acts on the plane by an affine map. -/
theorem moebiusAtInfinity_coe_of_upper {g : SL(2, ℂ)} (hc : g 1 0 = 0) (z : ℂ) :
    moebiusAtInfinity g (z : OnePoint ℂ) = ((g 0 0 ^ 2 * z + g 0 0 * g 0 1 : ℂ) : OnePoint ℂ) := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hd : g 1 1 ≠ 0 := fun e => by simp [e] at h
  rw [moebiusAtInfinity, toGL_smul_coe, hc, zero_mul, zero_add, if_neg hd, OnePoint.coe_eq_coe,
    div_eq_iff hd]
  linear_combination (-(g 0 0 * z + g 0 1)) * h

/-- Conjugation does not affect parabolicity. -/
theorem isParabolic_conj_iff' (g τ : SL(2, ℂ)) :
    (↑(g⁻¹ * τ * g) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ↔
      (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  have h : ((g⁻¹ * τ * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((SpecialLinearGroup.toGL g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * τ.val *
        ((SpecialLinearGroup.toGL g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.coe_units_inv, ← map_inv]
    rfl
  rw [h]
  exact Matrix.isParabolic_conj'_iff _

/-- An upper triangular matrix is parabolic exactly when it moves some point and fixes `∞`
alone. -/
theorem isParabolic_iff_fixed_infty {h : SL(2, ℂ)} (hc : h 1 0 = 0) :
    (h : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ↔
      (∃ y, moebiusAtInfinity h y ≠ y) ∧
        ∀ z : ℂ, moebiusAtInfinity h (z : OnePoint ℂ) ≠ (z : OnePoint ℂ) := by
  have hd := diag_mul_eq_one_of_lower_left_eq_zero h hc
  rw [Matrix.isParabolic_iff_of_upperTriangular hc]
  constructor
  · rintro ⟨he, hb⟩
    rw [← he] at hd
    have hmove : ∀ z : ℂ, moebiusAtInfinity h (z : OnePoint ℂ) ≠ (z : OnePoint ℂ) := fun z e => by
      rw [moebiusAtInfinity_coe_of_upper hc, OnePoint.coe_eq_coe, sq, hd, one_mul,
        add_eq_left, mul_eq_zero] at e
      exact hb (e.resolve_left (left_ne_zero_of_mul_eq_one hd))
    exact ⟨⟨_, hmove 0⟩, hmove⟩
  · rintro ⟨⟨y, hy⟩, hmove⟩
    by_cases he : h 0 0 = h 1 1
    · refine ⟨he, fun hb => hy ?_⟩
      rw [← he] at hd
      induction y using OnePoint.rec with
      | infty => exact (moebiusAtInfinity_infty_iff h).2 hc
      | coe z =>
        rw [moebiusAtInfinity_coe_of_upper hc, hb, sq, hd, one_mul, mul_zero, add_zero]
    · exfalso
      refine hmove (h 0 1 / (h 1 1 - h 0 0)) ?_
      have hne : h 1 1 - h 0 0 ≠ 0 := sub_ne_zero.2 (Ne.symm he)
      rw [moebiusAtInfinity_coe_of_upper hc, OnePoint.coe_eq_coe]
      field_simp
      linear_combination h 0 1 * hd

/-- **Parabolic elements on the sphere**: an element is parabolic and fixes `x` exactly when it
moves some point and fixes `x` alone. -/
theorem isParabolic_and_fixed_iff (τ : SL(2, ℂ)) (x : OnePoint ℂ) :
    (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity τ x = x ↔
      (∃ y, moebiusAtInfinity τ y ≠ y) ∧ ∀ y, moebiusAtInfinity τ y = y ↔ y = x := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g OnePoint.infty = x at hg
  subst hg
  have hinj : Function.Injective (moebiusAtInfinity g) :=
    MulAction.injective (SpecialLinearGroup.toGL g)
  have hact : ∀ w, moebiusAtInfinity τ (moebiusAtInfinity g w) = moebiusAtInfinity g w ↔
      moebiusAtInfinity (g⁻¹ * τ * g) w = w := fun w => by
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← hinj.eq_iff (b := w),
      moebiusAtInfinity_apply_inv]
  constructor
  · rintro ⟨hpar, hfix⟩
    obtain ⟨⟨w, hw⟩, hmove⟩ := (isParabolic_iff_fixed_infty
      ((moebiusAtInfinity_infty_iff _).1 ((hact _).1 hfix))).1
      ((isParabolic_conj_iff' g τ).2 hpar)
    refine ⟨⟨_, fun e => hw ((hact w).1 e)⟩, fun y => ⟨fun e => ?_, fun e => e ▸ hfix⟩⟩
    obtain ⟨w, rfl⟩ : ∃ w, moebiusAtInfinity g w = y := ⟨_, moebiusAtInfinity_apply_inv g y⟩
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd ((hact _).1 e) (hmove z)
  · rintro ⟨⟨y, hy⟩, hfix⟩
    refine ⟨(isParabolic_conj_iff' g τ).1 ((isParabolic_iff_fixed_infty
      ((moebiusAtInfinity_infty_iff _).1 ((hact _).1 ((hfix _).2 rfl)))).2 ⟨?_, fun z e => ?_⟩),
      (hfix _).2 rfl⟩
    · obtain ⟨w, rfl⟩ : ∃ w, moebiusAtInfinity g w = y := ⟨_, moebiusAtInfinity_apply_inv g y⟩
      exact ⟨w, fun e => hy ((hact w).2 e)⟩
    · exact OnePoint.coe_ne_infty z (hinj ((hfix _).1 ((hact _).2 e)))

/-- A homeomorphism of the sphere which conjugates the action of `Γ` into that of `Γ'` carries
bounded parabolic points to bounded parabolic points. -/
theorem IsBoundedParabolicPoint.map {Γ Γ' : Subgroup SL(2, ℂ)} (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    {Λ : Set (OnePoint ℂ)} {x : OnePoint ℂ} (h : IsBoundedParabolicPoint Γ Λ x) :
    IsBoundedParabolicPoint Γ' (ψ '' Λ) (ψ x) := by
  obtain ⟨⟨τ, hτ, hpar⟩, K, hK, hxK, hcov⟩ := h
  obtain ⟨τ', hτ', hconj⟩ := hψ τ hτ
  obtain ⟨⟨y₀, hy₀⟩, hfix⟩ := (isParabolic_and_fixed_iff τ x).1 hpar
  refine ⟨⟨τ', hτ', (isParabolic_and_fixed_iff τ' _).2 ⟨⟨ψ y₀, ?_⟩, fun y => ?_⟩⟩,
    ψ '' K, hK.image ψ.continuous, fun hx => hxK ?_, ?_⟩
  · rw [hconj]
    exact ψ.injective.ne hy₀
  · obtain ⟨y, rfl⟩ := ψ.surjective y
    rw [hconj, ψ.injective.eq_iff, ψ.injective.eq_iff]
    exact hfix y
  · obtain ⟨k, hk, e⟩ := hx
    rwa [← ψ.injective e]
  · rintro _ ⟨y, hy, rfl⟩ hne
    obtain ⟨δ, hδ, hfx, hmem⟩ := hcov y hy fun e => hne (congrArg ψ e)
    obtain ⟨δ', hδ', hc⟩ := hψ δ hδ
    exact ⟨δ', hδ', by rw [hc, hfx], _, hmem, (hc y).symm⟩

/-- A larger group has the same bounded parabolic points. -/
theorem IsBoundedParabolicPoint.mono {Γ Γ' : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}
    {x : OnePoint ℂ} (h : IsBoundedParabolicPoint Γ Λ x) (hle : Γ ≤ Γ') :
    IsBoundedParabolicPoint Γ' Λ x := by
  obtain ⟨⟨τ, hτ, hpar⟩, K, hK, hxK, hcov⟩ := h
  exact ⟨⟨τ, hle hτ, hpar⟩, K, hK, hxK, fun y hy hne => (hcov y hy hne).imp fun δ hδ =>
    ⟨hle hδ.1, hδ.2⟩⟩

/-- Only the cusps on an invariant set matter. -/
theorem IsGeometricallyFiniteOn.inter {Γ : Subgroup SL(2, ℂ)} {Λ X : Set (OnePoint ℂ)}
    (h : IsGeometricallyFiniteOn Γ Λ X)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) :
    IsGeometricallyFiniteOn Γ Λ (X ∩ Λ) :=
  ⟨h.finite.inter_of_left _, fun x hx => h.isBoundedParabolicPoint x hx.1, fun y hy =>
    (h.radial_or_cusp y hy).imp_right fun ⟨x, hx, g, hg, e⟩ => ⟨x, ⟨hx, by
      rw [← moebiusAtInfinity_inv_apply g x, e]
      exact hinv _ (inv_mem hg) y hy⟩, g, hg, e⟩⟩

/-- The group carries points that are bounded parabolic on the whole sphere to such points. -/
theorem IsBoundedParabolicPoint.translate {Γ : Subgroup SL(2, ℂ)} {x : OnePoint ℂ}
    (h : IsBoundedParabolicPoint Γ Set.univ x) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) :
    IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity γ x) := by
  let ψ := Deformation.moebiusHomeomorph γ
  have := h.map ψ fun δ hδ => ⟨γ * δ * γ⁻¹, mul_mem (mul_mem hγ hδ) (inv_mem hγ), fun y => by
    show moebiusAtInfinity (γ * δ * γ⁻¹) (moebiusAtInfinity γ y) =
      moebiusAtInfinity γ (moebiusAtInfinity δ y)
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]⟩
  rwa [Set.image_univ, ψ.surjective.range_eq] at this

/-- Transport of geometric finiteness by a conjugating homeomorphism. -/
theorem IsGeometricallyFiniteOn.map {Γ Γ' : Subgroup SL(2, ℂ)} (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    {Λ X : Set (OnePoint ℂ)} (h : IsGeometricallyFiniteOn Γ Λ X) :
    IsGeometricallyFiniteOn Γ' (ψ '' Λ) (ψ '' X) := by
  refine ⟨h.finite.image ψ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h.isBoundedParabolicPoint x hx).map ψ hψ
  · rintro _ ⟨y, hy, rfl⟩
    rcases h.radial_or_cusp y hy with hr | ⟨x, hx, g, hg, rfl⟩
    · exact Or.inl (hr.map ψ hψ)
    · obtain ⟨g', hg', hc⟩ := hψ g hg
      exact Or.inr ⟨ψ x, ⟨x, hx, rfl⟩, g', hg', hc x⟩

/-- In coordinates with the fixed point at `∞`, a parabolic element is a translation. -/
theorem parabolic_coordinates {g τ : SL(2, ℂ)} (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) :
    (g⁻¹ * τ * g) 1 0 = 0 ∧ (g⁻¹ * τ * g) 0 0 ^ 2 = 1 ∧
      (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1 ≠ 0 := by
  have h0 : (g⁻¹ * τ * g) 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hfix,
      moebiusAtInfinity_inv_apply]
  obtain ⟨hd, hb⟩ := (Matrix.isParabolic_iff_of_upperTriangular h0).1
    ((isParabolic_conj_iff' g τ).2 hpar)
  have hd1 := diag_mul_eq_one_of_lower_left_eq_zero (g⁻¹ * τ * g) h0
  rw [← hd] at hd1
  exact ⟨h0, by rw [sq, hd1], mul_ne_zero (fun e => by simp [e] at hd1) hb⟩

/-- **The stabiliser of a parabolic fixed point preserves heights**: in a discrete group, if an
element fixes `∞` and another one is a translation, the first has diagonal entries of modulus
one. -/
theorem norm_apply_zero_zero_eq_one {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] {g τ δ : SL(2, ℂ)}
    (hτ : τ ∈ Γ) (hδ : δ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (hδfix : moebiusAtInfinity δ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) :
    ‖(g⁻¹ * δ * g) 0 0‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := parabolic_coordinates hpar hfix
  set Γ' := Γ.map (MulAut.conj g⁻¹).toMonoidHom with hΓ'
  have : DiscreteTopology Γ' := Hyperbolic.Jorgensen.discreteTopology_map_conj Γ g⁻¹
  have hmem : ∀ γ ∈ Γ, g⁻¹ * γ * g ∈ Γ' := fun γ hγ => ⟨γ, hγ, by simp⟩
  set h := g⁻¹ * τ * g
  set d := g⁻¹ * δ * g with hd_def
  have hd0 : d 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, hd_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hδfix,
      moebiusAtInfinity_inv_apply]
  set v := h 0 0 * h 0 1 with hv
  -- `h` is plus or minus a translation
  have hT : h * h = translationMatrix (2 * v) := by
    have hd1 := diag_mul_eq_one_of_lower_left_eq_zero h h0
    have e11 : h 1 1 = h 0 0 := by linear_combination h 0 0 * hd1 - h 1 1 * h1
    have e : ∀ w, translationMatrix w 0 0 = 1 ∧ translationMatrix w 0 1 = w ∧
        translationMatrix w 1 0 = 0 ∧ translationMatrix w 1 1 = 1 :=
      fun _ => ⟨rfl, rfl, rfl, rfl⟩
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e, h0, e11, hv] <;>
      first | linear_combination h1 | ring
  have hTmem : ∀ γ ∈ Γ', (h * h) ∈ Γ' → γ * (h * h) * γ⁻¹ ∈ Γ' :=
    fun γ hγ hh => mul_mem (mul_mem hγ hh) (inv_mem hγ)
  have hkey : ∀ a ∈ Γ', a 1 0 = 0 → ¬ ‖a 0 0‖ < 1 := by
    intro a ha ha0 hlt
    have hseq : ∀ n : ℕ, translationMatrix ((a 0 0 ^ 2) ^ n * (2 * v)) ∈ Γ' := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_mul, ← hT]; exact mul_mem (hmem τ hτ) (hmem τ hτ)
      | succ n ih =>
        have := mul_mem (mul_mem ha ih) (inv_mem ha)
        obtain ⟨e00, e01, e10, e11⟩ := conj_translationMatrix_apply a ((a 0 0 ^ 2) ^ n * (2 * v))
        rw [ha0] at e00 e10 e11
        convert this using 1
        refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
        fin_cases i <;> fin_cases j
        · exact e00.symm ▸ (by simp [translationMatrix])
        · exact e01.symm ▸ (by simp [translationMatrix]; ring)
        · exact e10.symm ▸ (by simp [translationMatrix])
        · exact e11.symm ▸ (by simp [translationMatrix])
    have hlim : Tendsto (fun n : ℕ => translationMatrix ((a 0 0 ^ 2) ^ n * (2 * v))) atTop
        (𝓝 1) := by
      have hw : Tendsto (fun n : ℕ => (a 0 0 ^ 2) ^ n * (2 * v)) atTop (𝓝 0) := by
        have h2' : ‖a 0 0 ^ 2‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2').mul_const (2 * v)
      refine Hyperbolic.Jorgensen.tendsto_of_entries ?_ ?_ ?_ ?_ <;>
        simp [translationMatrix, hw]
    obtain ⟨n, hn⟩ :=
      (Hyperbolic.eventually_eq_of_tendsto_of_mem_discrete hseq hlim).exists
    have : (a 0 0 ^ 2) ^ n * (2 * v) = 0 := by
      simpa [translationMatrix] using congrArg (fun A : SL(2, ℂ) => A 0 1) hn
    have ha00 : a 0 0 ≠ 0 := fun e => by
      have := diag_mul_eq_one_of_lower_left_eq_zero a ha0
      simp [e] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha00)) (mul_ne_zero two_ne_zero h2) this
  have hdm := hmem δ hδ
  have hdd := diag_mul_eq_one_of_lower_left_eq_zero d hd0
  refine le_antisymm ?_ (not_lt.1 (hkey d hdm hd0))
  by_contra! hgt
  refine hkey d⁻¹ (inv_mem hdm) ?_ ?_
  · rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp [hd0]
  · rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one]
    have := congrArg norm hdd
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (d 1 1)]

end Kleinian
