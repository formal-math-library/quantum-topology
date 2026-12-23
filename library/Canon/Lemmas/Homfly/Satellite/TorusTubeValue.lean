/-
Satellites of torus knots by closed braids, with ascending torus braids.
-/
import Canon.Homfly.TorusKnotTube
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Satellite.AnnulusTubeUnique
import Canon.Lemmas.Homfly.Satellite.TorusTube

/-!
# Satellites of torus knots and torus braids

Along every tube around the torus knot `T(m, n)` in the thickened annulus the closure of a braid
`β` on `l` strands goes to `(x v⁻¹) ^ (n l)` times the closure of the torus braid on `m l` strands
with `l n` twists times `β` on the first `l` strands.

## Main results

* `Homfly.Annulus.isTorusKnotTube_torusTube`: the tube `Homfly.torusTube m n` is one.
* `Homfly.Annulus.IsTorusKnotTube.pushMap_braidClosure`: the satellite along any tube.
-/

noncomputable section

namespace Braid

open BraidGroup

variable {l N : ℕ}

/-- The block at the first strands is the map that adds straight strands. -/
theorem shiftHom_zero_eq_castBraid (h : 0 + l ≤ N) (h' : l ≤ N) (β : BraidGroup l) :
    shiftHom 0 h β = Homfly.SkeinAlgebra.castBraid h' β := by
  refine DFunLike.congr_fun (BraidGroup.hom_ext fun i => ?_) β
  rw [Homfly.SkeinAlgebra.castBraid, BraidGroup.lift_σ, BraidGroup.shiftHom_σ]
  exact congrArg BraidGroup.σ (Fin.ext (Nat.zero_add i.val))

/-- The Garside element carries a block at the first strands to the reversed block at the last
ones. -/
theorem garside_mul_shiftHom (h : 0 + l ≤ N) (h' : N - l + l ≤ N) (β : BraidGroup l) :
    garside N * shiftHom (N - l) h' (garside l * β * (garside l)⁻¹) =
      shiftHom 0 h β * garside N := by
  induction β using BraidGroup.induction_σ with
  | one => simp
  | gen i =>
    rw [garside_mul_σ, mul_inv_cancel_right, shiftHom_σ, shiftHom_σ, garside_mul_σ]
    refine congrArg (σ · * garside N) (Fin.ext ?_)
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  | mul a b ha hb =>
    rw [show garside l * (a * b) * (garside l)⁻¹ =
      garside l * a * (garside l)⁻¹ * (garside l * b * (garside l)⁻¹) by group,
      map_mul _ (garside l * a * (garside l)⁻¹), map_mul _ a, ← mul_assoc, ha, mul_assoc, hb,
      mul_assoc]
  | inv a ha =>
    rw [show garside l * a⁻¹ * (garside l)⁻¹ = (garside l * a * (garside l)⁻¹)⁻¹ by group,
      map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ha, inv_mul_cancel_left]

/-- A torus braid moves a block of strands along. -/
theorem torusBraid_mul_shiftHom (j : ℕ) (h : 0 + l ≤ N) (h' : j + l ≤ N) (β : BraidGroup l) :
    torusBraid N j * shiftHom 0 h β = shiftHom j h' β * torusBraid N j := by
  refine SemiconjBy.eq ?_
  induction β using BraidGroup.induction_σ with
  | one => simp
  | gen i =>
    have hi := i.isLt
    rw [shiftHom_σ, shiftHom_σ]
    have key : ∀ k : ℕ, k ≤ j → SemiconjBy (torusBraid N k) (BraidGroup.σNat N i)
        (BraidGroup.σNat N (k + i)) := by
      intro k hk
      induction k with
      | zero => simp [SemiconjBy.one_left]
      | succ k ih =>
        rw [Nat.cast_succ, add_comm (k : ℤ) 1, torusBraid_add, torusBraid_eq_ascProd_zpow N 1,
          zpow_one, show k + 1 + (i : ℕ) = k + i + 1 by omega]
        exact SemiconjBy.mul_left
          ((artinFamily_σNat N).mul_ascProd (by omega) le_rfl).symm (ih (by omega))
    convert key j le_rfl using 1
    · exact ((BraidGroup.σNat_val (⟨0 + i, by omega⟩ : Fin (N - 1))).symm.trans
        (by simp only [Nat.zero_add]))
    · exact (BraidGroup.σNat_val (⟨j + i, by omega⟩ : Fin (N - 1))).symm
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_right hb
  | inv a ha => rw [map_inv, map_inv]; exact ha.inv_right

end Braid

namespace Homfly.Annulus

open Set Function AnnulusLoop
open Braid (torusBraid garside dualGarside BraidGroup)
open Braid.ClosedBraid (cyl)

variable {R : Type*} [CommRing R] {m : ℕ} {n : ℤ}

/-- The closure of a power of the descending product with a block equals the closure of the torus
braid with the reversed block. -/
theorem braidClosure_dualGarside_zpow_mul (x v : Rˣ) (z : R) {l N : ℕ} (hl : l ≤ N) (q : ℤ)
    (β : BraidGroup l) :
    braidClosure x v z (dualGarside N ^ q * BraidGroup.shiftHom 0 (by omega) β) =
      braidClosure x v z (torusBraid N q *
        BraidGroup.shiftHom 0 (by omega) (garside l * β * (garside l)⁻¹)) := by
  have h1 : dualGarside N ^ q = garside N * torusBraid N q * (garside N)⁻¹ := by
    rw [Braid.garside_mul_torusBraid, mul_inv_cancel_right]
  have h2 : BraidGroup.shiftHom 0 (by omega) β = garside N *
      BraidGroup.shiftHom (N - l) (by omega) (garside l * β * (garside l)⁻¹) * (garside N)⁻¹ := by
    rw [Braid.garside_mul_shiftHom (by omega) (by omega), mul_inv_cancel_right]
  have h3 : BraidGroup.shiftHom (N - l) (by omega) (garside l * β * (garside l)⁻¹) =
      torusBraid N (N - l : ℕ) * BraidGroup.shiftHom 0 (by omega)
        (garside l * β * (garside l)⁻¹) * (torusBraid N (N - l : ℕ))⁻¹ := by
    rw [Braid.torusBraid_mul_shiftHom (N - l) (by omega) (by omega), mul_inv_cancel_right]
  set c := torusBraid N (N - l : ℕ)
  have hc : torusBraid N q * c = c * torusBraid N q := by
    simp only [c, ← Braid.torusBraid_add, add_comm]
  rw [h1, h2, h3]
  rw [show garside N * torusBraid N q * (garside N)⁻¹ * (garside N * (c *
      BraidGroup.shiftHom 0 (by omega) (garside l * β * (garside l)⁻¹) * c⁻¹) * (garside N)⁻¹) =
      garside N * c * (torusBraid N q * (BraidGroup.shiftHom 0 (by omega)
        (garside l * β * (garside l)⁻¹) * (c⁻¹ * (garside N)⁻¹))) by
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (torusBraid N q) c, hc, mul_assoc], braidClosure_mul_comm]
  exact congrArg _ (by group)

/-- The tube `Homfly.torusTube m n` is a tube around the torus knot. -/
theorem isTorusKnotTube_torusTube (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) :
    IsTorusKnotTube m n (torusTube m n) := by
  refine ⟨isEmbeddingFamily_torusTube hm hmn, fun t => ⟨?_, 1 / m, 0, by positivity, ?_⟩⟩
  · rw [torusTube_cyl (by norm_num), torusPoint, torusTubeAngle]
    norm_num
    simp only [one_div_mul_eq_div]
  · have hγ : HasDerivAt (fun s => cyl (3 / 2, s) t) vertical 0 := by
      refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
    have hG := ((contDiffAt_torusTube (m := m) (n := n)
      (p := cyl (3 / 2, 0) t) (by rw [axisDist_cyl (by norm_num)]; norm_num)).differentiableAt
      (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun s => torusTubeAngle m n s t) (1 / m : ℝ) 0 := by
      simpa [torusTubeAngle] using
        ((Real.hasDerivAt_arctan 0).div_const (m : ℝ)).const_add ((n : ℝ) * t)
    have h1 : HasDerivAt (fun s => torusTube m n (cyl (3 / 2, s) t))
        ((1 / 4 * (1 / m : ℝ)) • turnField (n * t + Real.pi / 2) (m * t)) 0 := by
      have h := hasDerivAt_circle (c := 3 / 2) (σ := 1 / 4) (θ := m * t) hd
      rw [show torusTubeAngle m n 0 t = n * t by simp [torusTubeAngle]] at h
      refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [torusTube_cyl (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    have h2 : HasDerivAt (torusPoint (m * t))
        ((1 / 4 * 1 : ℝ) • turnField (n * t + Real.pi / 2) (m * t)) (n * t) := by
      refine (hasDerivAt_circle (A := id) (c := 3 / 2) (σ := 1 / 4) (θ := m * t)
        (hasDerivAt_id _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [torusPoint, id, one_div_mul_eq_div]
    have h3 : HasDerivAt (torusTube m n ∘ fun s => cyl (3 / 2, s) t)
        (fderiv ℝ (torusTube m n) (cyl (3 / 2, 0) t) vertical) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => cyl (3 / 2, s) t) (0 : ℝ) hG hγ
    rw [h3.unique h1, h2.deriv, zero_smul, add_zero, smul_smul]
    congr 1
    ring

/-- **Satellites of a torus knot by closed braids, along any tube.** -/
theorem IsTorusKnotTube.pushMap_braidClosure {E : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)} (h : IsTorusKnotTube m n E) (hm : 0 < m)
    (hmn : IsCoprime (m : ℤ) n) (hE : IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => E)
    (x v : Rˣ) (z : R) {l : ℕ} (β : BraidGroup l) :
    ClosedSkein.pushMap hE x v z (fun _ => braidClosure x v z β) =
      (((x * v⁻¹) ^ (n * l) : Rˣ) : R) • braidClosure x v z
        (torusBraid (m * l) (l * n) *
          SkeinAlgebra.castBraid (Nat.le_mul_of_pos_left l hm) β) := by
  rw [h.pushMap_eq (isTorusKnotTube_torusTube hm hmn) hE (isEmbeddingFamily_torusTube hm hmn)]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have := BraidGroup.subsingleton_of_le_one (n := 0) zero_le_one
    have := BraidGroup.subsingleton_of_le_one (n := m * 0) (Nat.zero_le _)
    rw [Subsingleton.elim β 1, map_one, Nat.cast_zero, mul_zero, zero_mul, zpow_zero,
      Braid.torusBraid_zero_right, Units.val_one, one_smul, mul_one, mul_zero, braidClosure_zero,
      ClosedSkein.pushMap_mk _ x v z fun _ => ClosedLink.empty region]
    refine congrArg (fun q => ClosedSkein.proj region x v z (Finsupp.single q 1))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    refine ((isEmbeddingFamily_torusTube hm hmn).points_pushUnion fun _ =>
      (ClosedLink.empty region).2).trans ?_
    simp [ClosedLink.empty, FramedCurves.points]
  · obtain ⟨N, hN⟩ : ∃ N, m * l = N + 1 :=
      Nat.exists_eq_add_one.2 (Nat.mul_pos hm hl)
    have key : ∀ K (hK : K = N + 1) (hlK : l ≤ K) (γ : BraidGroup l),
        ClosedSkein.pushMap (isEmbeddingFamily_torusTube hm hmn) x v z
          (fun _ => braidClosure x v z γ) =
        (((x * v⁻¹) ^ (n * l) : Rˣ) : R) • braidClosure x v z
          (dualGarside K ^ (n * l) * BraidGroup.shiftHom 0 (by omega) γ) := by
      rintro K rfl hlK γ
      exact pushMap_torusTube hm hmn x v z hN γ
    rw [show braidClosure x v z β = braidClosure x v z ((garside l)⁻¹ * β * garside l) by
        rw [mul_assoc, braidClosure_mul_comm, mul_inv_cancel_right],
      key (m * l) hN (Nat.le_mul_of_pos_left l hm),
      braidClosure_dualGarside_zpow_mul x v z (Nat.le_mul_of_pos_left l hm),
      show garside l * ((garside l)⁻¹ * β * garside l) * (garside l)⁻¹ = β by group,
      Braid.shiftHom_zero_eq_castBraid _ (Nat.le_mul_of_pos_left l hm), mul_comm n]

end Homfly.Annulus
