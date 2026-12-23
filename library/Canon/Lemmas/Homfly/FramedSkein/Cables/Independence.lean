/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EllipticHall.BracketBases
import Canon.Lemmas.EllipticHall.Difference.Meridian
import Canon.Lemmas.Homfly.FramedSkein.Cables.Newton
import Canon.Lemmas.Homfly.FramedSkein.Cables.OffAxis
import Canon.Lemmas.Homfly.FramedSkein.SlopeFamily
import Canon.Lemmas.Homfly.SpaceValue.Functional

/-!
# Independence in the skein algebra of the torus

The torus acts on the skein of the solid torus.  On the empty link the meridians act by scalars,
the slopes next to the longitude by the framing, and the slopes next to the axis by Newton's
identities; the value in space separates.  So the ordered products of the elements `P_x` are
independent, and so are the products of the power sums and their flips.

## Main definitions

* `Homfly.Cables.signedPowerSum v s m`: `P_m`, and for `m < 0` the flip of `P_(-m)`.

## Main results

* `Homfly.TorusAlgebra.linearIndependent_prod_slopeFamily`.
* `Homfly.FramedAnnulus.linearIndependent_prod_signedPowerSum`.
-/

open Skein Matrix Homfly.FramedAnnulus Homfly.TorusAlgebra
open EllipticHall (SatisfiesBracket qDiff qDiff_neg qDiff_ne_zero)
open EllipticHall.Difference (Coeff vacuumEigen)
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The power sum of a signed degree: `P_m`, and for `m < 0` the flip of `P_(-m)`. -/
def signedPowerSum (m : ℤ) : AnnulusAlgebra v s :=
  if 0 < m then powerSum v s m.natAbs else flip _ _ _ (powerSum v s m.natAbs)

variable {v s} {P : ℤ × ℤ → TorusAlgebra v s}
  (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x))
  (hgen : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)

include hP hgen in
/-- The element of a multiple of a column is the decoration by the signed power sum. -/
theorem apply_mul_col (γ : SpecialLinearGroup (Fin 2) ℤ) {m : ℤ} (hm : m ≠ 0) :
    P (m * γ 0 0, m * γ 1 0) = decorate _ _ _ γ (signedPowerSum v s m) := by
  have hgenj : ∀ j : ℕ, 0 < j → (s : K) ^ (2 * j) ≠ 1 := fun j hj h =>
    hgen (2 * j : ℕ) (by omega) (Units.ext (by rw [zpow_natCast]; simpa using h))
  refine (eq_slopeFamily hP ?_).symm
  rcases lt_or_gt_of_ne hm with h | h
  · refine ⟨fun j hj _ => hgenj j hj, -γ, m.natAbs, Int.natAbs_pos.2 hm, ?_, ?_⟩
    · simp [Int.ofNat_natAbs_of_nonpos h.le]
    · rw [signedPowerSum, if_neg (not_lt.2 h.le), decorate_neg]
  · refine ⟨fun j hj _ => hgenj j hj, γ, m.natAbs, Int.natAbs_pos.2 hm, ?_, ?_⟩
    · simp [Int.natAbs_of_nonneg h.le]
    · rw [signedPowerSum, if_pos h]

variable {ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s)}
  (hρ : ρ.toLinearMap = FramedSkein.collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell)

include hρ in
/-- On the empty link a decoration gives its shell. -/
theorem apply_decorate_one (γ : SpecialLinearGroup (Fin 2) ℤ) (y : AnnulusAlgebra v s) :
    ρ (decorate _ _ _ γ y) 1 = shellMap _ _ _ (decorate _ _ _ γ y) := by
  rw [← collarAction_shell_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun hρ _) 1

include hP hgen hρ in
/-- The horizontal elements act by stacking the power sums. -/
theorem apply_horizontal {m : ℤ} (hm : m ≠ 0) (c : AnnulusAlgebra v s) :
    ρ (P (m, 0)) c = signedPowerSum v s m * c := by
  rw [show ((m, 0) : ℤ × ℤ) = (m * (1 : SpecialLinearGroup (Fin 2) ℤ) 0 0,
    m * (1 : SpecialLinearGroup (Fin 2) ℤ) 1 0) by simp, apply_mul_col hP hgen 1 hm,
    ← collarAction_decorate_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun hρ _) c

include hP hgen hρ in
/-- Products of horizontal elements stack. -/
theorem apply_prod_horizontal (l : List ℤ) (hl : ∀ m ∈ l, m ≠ 0) :
    ρ (l.map fun m => P (m, 0)).prod 1 = (l.map (signedPowerSum v s)).prod := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    rw [ih fun x hx => hl x (by simp [hx]), apply_horizontal hP hgen hρ (hl m (by simp))]

include hP hgen hρ in
/-- The primitive elements on the empty link: the shell of a decorated core, flipped for the
negative column. -/
theorem apply_column (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ρ (P (γ 0 0, γ 1 0)) 1 = shellMap _ _ _ (decorate _ _ _ γ (powerSum v s 1)) ∧
      ρ (P (-γ 0 0, -γ 1 0)) 1 =
        flip _ _ _ (shellMap _ _ _ (decorate _ _ _ γ (powerSum v s 1))) := by
  constructor
  · have h := apply_mul_col hP hgen γ (one_ne_zero : (1 : ℤ) ≠ 0)
    simp only [one_mul] at h
    rw [h, apply_decorate_one hρ]
    rfl
  · have h := apply_mul_col hP hgen γ (by norm_num : (-1 : ℤ) ≠ 0)
    simp only [neg_one_mul] at h
    rw [h, apply_decorate_one hρ, ← map_shell_decorate_neg, decorate_neg]
    rfl

include hP hgen hρ in
/-- The meridians act on the empty link by the value of the circle. -/
theorem apply_circle {e : ℤ} (he : e = 1 ∨ e = -1) :
    ρ (P (0, e)) 1 = vacuumEigen s v e • (1 : AnnulusAlgebra v s) := by
  obtain ⟨h1, h2⟩ := apply_column hP hgen hρ meridianMatrix
  rw [powerSum_one, shellMap_decorate_meridian] at h1 h2
  rw [map_smul, map_flipAcross_one] at h2
  rcases he with rfl | rfl
  · simpa [meridianMatrix, vacuumEigen, qDiff] using h1
  · have e' : vacuumEigen s v (-1) = ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) := by
      rw [vacuumEigen, qDiff_neg s, qDiff_neg v, neg_div_neg_eq]
      simp [qDiff]
    rw [e']
    simpa [meridianMatrix] using h2

include hP hgen hρ in
/-- The slopes next to the longitude turn the framing. -/
theorem apply_twist {u : ℤ} (hu : u = 1 ∨ u = -1) (k : ℤ) :
    ρ (P (u, k)) 1 = ((v ^ (u * k) : Kˣ) : K) • ρ (P (u, 0)) 1 := by
  rw [apply_horizontal hP hgen hρ (by omega : u ≠ 0), mul_one]
  rcases hu with rfl | rfl
  · have h := (apply_column hP hgen hρ (twistMatrix k)).1
    rw [powerSum_one, shellMap_decorate_twist] at h
    simpa [twistMatrix, signedPowerSum, powerSum_one] using h
  · have h := (apply_column hP hgen hρ (twistMatrix (-k))).2
    rw [powerSum_one, shellMap_decorate_twist, map_smul] at h
    simpa [twistMatrix, signedPowerSum, powerSum_one] using h

include hgen in
/-- Newton's identities for both signs of the crossings. -/
theorem newton_signed {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {m : ℕ} (hm : 0 < m) :
    ((m : K) * qDiff s ε) • curve v s m (if ε = 1 then 0 else m - 1) =
      qDiff s (ε * m) • powerSum v s m - ∑ k ∈ Finset.Ico 1 m, (qDiff s ε * qDiff s (ε * k)) •
        (powerSum v s k * curve v s (m - k) (if ε = 1 then 0 else m - k - 1)) := by
  have hq : ∀ n : ℤ, n ≠ 0 → qDiff s n ≠ 0 := fun n hn => qDiff_ne_zero s hgen hn
  rcases hε with rfl | rfl
  · simpa using newton_first v s hq hm
  · simp [qDiff_neg, newton_last v s hq hm, sub_eq_add_neg, add_comm]

include hP hgen hρ in
/-- The elements one step off the axis on the empty link. -/
theorem apply_offAxis {u e : ℤ} (hu : u = 1 ∨ u = -1) (he : e = 1 ∨ e = -1) {m : ℕ}
    (hm : 0 < m) : ρ (P (u * m, e)) 1 = ((v ^ (u * e) : Kˣ) : K) •
      (if u = 1 then LinearMap.id else flip _ _ _)
        (curve v s m (if u * e = 1 then 0 else m - 1)) := by
  obtain ⟨ε, hεe⟩ : ∃ ε : ℤˣ, (ε : ℤ) = u * e := by
    rcases hu with rfl | rfl <;> rcases he with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩]
  rw [← hεe]
  have key : shellMap _ _ _ (decorate _ _ _ (offAxisMatrix m ε) (powerSum v s 1)) =
      ((v ^ (ε : ℤ) : Kˣ) : K) • curve v s m (if (ε : ℤ) = 1 then 0 else m - 1) := by
    rw [powerSum_one]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using shellMap_decorate_offAxis_one (v⁻¹) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) hm
    · simpa using shellMap_decorate_offAxis_neg_one (v⁻¹) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) hm
  obtain ⟨h1, h2⟩ := apply_column hP hgen hρ (offAxisMatrix m ε)
  rw [key] at h1 h2
  rcases hu with rfl | rfl
  · simpa [offAxisMatrix, show (ε : ℤ) = e by omega] using h1
  · rw [map_smul] at h2
    simpa [offAxisMatrix, show (ε : ℤ) = -e by omega] using h2

include hP hgen hρ in
/-- Newton's identities on the empty link. -/
theorem apply_newton (u e : ℤ) (hu : u = 1 ∨ u = -1) (he : e = 1 ∨ e = -1) (m : ℕ) (hm : 0 < m) :
    ((m : K) * (qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K))) • ρ (P (u * m, e)) 1 =
      qDiff s (u * e * m) • ρ (P (u * m, 0)) 1 -
        ∑ k ∈ Finset.Ico 1 m,
          (qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K) * qDiff s (u * e * k)) •
            ρ (P (u * k, 0)) (ρ (P (u * (m - k : ℕ), e)) 1) := by
  have hε : u * e = 1 ∨ u * e = -1 := by
    rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> simp
  have hcan : ∀ c : K, ((v ^ (-(u * e)) : Kˣ) : K) * (c * ((v ^ (u * e) : Kˣ) : K)) = c :=
    fun c => by rw [mul_left_comm, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, mul_one]
  set f := (if u = 1 then LinearMap.id else flip (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))) with hf
  have hy : ∀ k : ℕ, 0 < k → signedPowerSum v s (u * k) = f (powerSum v s k) := fun k hk => by
    rcases hu with rfl | rfl <;> simp [hf, signedPowerSum, hk]
  have hmul : ∀ x y : AnnulusAlgebra v s, f (x * y) = f x * f y := fun x y => by
    rcases hu with rfl | rfl <;> simp [hf, map_flipAcross_mul]
  have h := congrArg f (newton_signed (v := v) hgen hε hm)
  simp only [map_smul, map_sub, map_sum] at h
  rw [apply_horizontal hP hgen hρ (m := u * m) (by rcases hu with rfl | rfl <;> omega), mul_one,
    hy m hm, apply_offAxis hP hgen hρ hu he hm, ← hf, smul_smul]
  refine Eq.trans ?_ (h.trans (congrArg _ (Finset.sum_congr rfl fun k hk => ?_)))
  · rw [show ∀ a b c d : K, a * (b * c) * d = a * (c * (b * d)) from fun a b c d => by ring, hcan]
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    rw [apply_horizontal hP hgen hρ (m := u * k) (by rcases hu with rfl | rfl <;> omega), hy k hk1,
      apply_offAxis hP hgen hρ hu he (by omega), ← hf, mul_smul_comm, smul_smul, hmul,
      show ∀ a b c d : K, a * b * c * d = c * (b * (a * d)) from fun a b c d => by ring, hcan,
      mul_comm]

include hP hgen hρ in
/-- The vertical elements act on the empty link by scalars. -/
theorem apply_vertical (hbr : ∀ x y, SatisfiesBracket s P x y) {n : ℤ} (hn : n ≠ 0) :
    ρ (P (0, n)) 1 = vacuumEigen s v n • (1 : AnnulusAlgebra v s) :=
  EllipticHall.Difference.vertical_vacuum s v P ρ 1 hgen hbr
    (fun _ he => apply_circle hP hgen hρ he) (fun _ hu => apply_twist hP hgen hρ hu) hn

include hP hgen hρ in
/-- A linear form takes products of horizontal elements on the empty link to products of the
eigenvalues. -/
theorem exists_value (hbr : ∀ x y, SatisfiesBracket s P x y) :
    ∃ ev : AnnulusAlgebra v s →ₗ[K] K, ∀ l : List ℤ, (∀ m ∈ l, m ≠ 0) →
      ev (ρ (l.map fun m => P (m, 0)).prod 1) = (l.map (vacuumEigen s v)).prod := by
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := by
    simpa [qDiff] using qDiff_ne_zero s hgen (one_ne_zero : (1 : ℤ) ≠ 0)
  have hδ : ((s : K) - ↑s⁻¹) * (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) = ↑v⁻¹ - v :=
    mul_div_cancel₀ _ hz
  refine ⟨(spaceValue v (Ne.isUnit hz) hδ).comp ((FramedSkein.map _ _ _ contMDiff_unknotTube
    injective_unknotTube preserves_unknotTube).comp ((shellMap _ _ _).comp
      (decorate _ _ _ meridianMatrix))), fun l hl => ?_⟩
  have e : decorate _ _ _ meridianMatrix (l.map (signedPowerSum v s)).prod =
      (l.map fun m => P (0, m)).prod := by
    rw [← decorateAlgHom_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun m hm => ?_)
    have h := apply_mul_col hP hgen meridianMatrix (hl m hm)
    simp only [Function.comp_apply, decorateAlgHom_apply, ← h]
    simp [meridianMatrix]
  have h1 : shellMap _ _ _ (decorate _ _ _ meridianMatrix (l.map (signedPowerSum v s)).prod) =
      (l.map (vacuumEigen s v)).prod • (1 : AnnulusAlgebra v s) := by
    rw [← apply_decorate_one hρ, e]
    exact EllipticHall.Difference.prod_vertical_vacuum s v P ρ 1 hgen hbr
      (fun _ he => apply_circle hP hgen hρ he) (fun _ hu => apply_twist hP hgen hρ hu) l hl
  have h2 : spaceValue v (Ne.isUnit hz) hδ (FramedSkein.map _ _ _ contMDiff_unknotTube
      injective_unknotTube preserves_unknotTube (1 : AnnulusAlgebra v s)) = 1 :=
    (congrArg _ (FramedSkein.map_mk _ _ _ contMDiff_unknotTube injective_unknotTube
      preserves_unknotTube Fin.elim0 (IsBandFamily.of_fin_zero _))).trans
      (spaceValue_empty v _ hδ _ _)
  rw [apply_prod_horizontal hP hgen hρ l hl]
  simp only [LinearMap.comp_apply]
  rw [h1, map_smul, map_smul, h2, smul_eq_mul, mul_one]

end Homfly.Cables

section

open Homfly.Cables

variable {K : Type*} [Field K] [Algebra Coeff K] [IsFractionRing Coeff K] {s v : Kˣ}
  (hs : (s : K) = algebraMap Coeff K (MvPolynomial.X 0))
  (hv : (v : K) = algebraMap Coeff K (MvPolynomial.X 1))

include hs in
/-- The variable `s` has infinite order. -/
theorem Homfly.TorusAlgebra.zpow_ne_one_of_isFractionRing {n : ℤ} (hn : n ≠ 0) :
    (s ^ n : Kˣ) ≠ 1 := by
  intro h
  have hpow : s ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with e | e <;> rw [e] at h
    · simpa using h
    · simpa using h
  have h1 : (algebraMap Coeff K) (MvPolynomial.X 0 ^ n.natAbs) = algebraMap Coeff K 1 := by
    rw [map_pow, map_one, ← hs, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have h2 := congrArg MvPolynomial.totalDegree (IsFractionRing.injective Coeff K h1)
  rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_one] at h2
  exact hn (Int.natAbs_eq_zero.1 h2)

variable {P : ℤ × ℤ → Homfly.TorusAlgebra v s}
  (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x)) (hbr : ∀ x y, SatisfiesBracket s P x y)

include hs hv hP hbr in
/-- **Ordered products of the elements `P_x` are independent.** -/
theorem Homfly.TorusAlgebra.linearIndependent_prod_slopeFamily (r : ℤ × ℤ → ℤ × ℤ → Prop)
    [Std.Antisymm r] :
    LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map P).prod := by
  have hgen := fun n (hn : n ≠ 0) => zpow_ne_one_of_isFractionRing hs hn
  obtain ⟨ρ, hρ⟩ := Homfly.FramedSkein.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell
  obtain ⟨ev, hev⟩ := exists_value hP hgen hρ hbr
  exact LinearIndependent.of_comp ρ.toLinearMap
    (EllipticHall.Difference.linearIndependent_prod_of_vacuum s v hs hv P ρ 1 hbr
      (fun _ => apply_vertical hP hgen hρ hbr) (apply_newton hP hgen hρ) ev hev r)

include hs hv hP hbr in
/-- **Products of the power sums and their flips are independent in the skein of the annulus.** -/
theorem Homfly.FramedAnnulus.linearIndependent_prod_signedPowerSum :
    LinearIndependent K fun l : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      (l.1.map (signedPowerSum v s)).prod := by
  have hgen := fun n (hn : n ≠ 0) => zpow_ne_one_of_isFractionRing hs hn
  obtain ⟨ρ, hρ⟩ := Homfly.FramedSkein.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell
  obtain ⟨ev, hev⟩ := exists_value hP hgen hρ hbr
  have h := EllipticHall.Difference.linearIndependent_vacuum s v hs hv P ρ 1 hbr
    (fun _ => apply_vertical hP hgen hρ hbr) (apply_newton hP hgen hρ) ev hev
  have e : (fun l : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      ρ (l.1.map fun m => P (m, 0)).prod 1) = fun l => (l.1.map (signedPowerSum v s)).prod :=
    funext fun l => apply_prod_horizontal hP hgen hρ l.1 fun m hm h => l.2.2 (h ▸ hm)
  rwa [e] at h

end
