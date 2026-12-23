/-
The peripheral elements of the group of the trefoil.
-/
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TorusKnotMeridian

/-!
# The group of the trefoil and its slopes

The group of the trefoil is `⟨x, y | x ^ 2 = y ^ 3⟩`.  The parallel of the untwisted tube is the
central element `x ^ 2`, and the meridian is `x ^ i * y ^ j` with `i` odd and `j` prime to `3`.  The
images in the integral matrices of determinant one show that no power of a slope that runs along
the meridian is central.

## Main results

* `FurtherTheorems.GraphKnot.exists_mulEquiv_two_three`
* `FurtherTheorems.GraphKnot.commute_of_eq_sq`: the parallel is central.
* `FurtherTheorems.GraphKnot.eq_zero_of_forall_commute`: the other slopes have no central power.
* `FurtherTheorems.GraphKnot.exists_monoidHom_zmod_three`: a quotient of order three.
-/

open Set Metric FundamentalGroup Knot.TorusKnotTube Knot.TrefoilMeridian

noncomputable section

namespace FurtherTheorems.GraphKnot

/-- The group of the trefoil, with the classes of the parallel and the meridian of its untwisted
tube. -/
theorem exists_mulEquiv_two_three (h : Int.gcd 2 3 = 1) :
    ∃ Θ : FundamentalGroup (Knot.torusKnot 2 3 h).complement ((tube 2 3 h 0).basePoint 0) ≃*
        PresentedGroup {FreeGroup.zpowRelator 2 3},
      Θ ((tube 2 3 h 0).parallelClass 0) = PresentedGroup.of 0 ^ 2 ∧
        ∃ i j : ℤ, Odd i ∧ ¬ (3 : ℤ) ∣ j ∧ Θ ((tube 2 3 h 0).meridianClass 0) =
          PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j := by
  let e : (Knot.torusKnot 2 3 h).complement ≃ₜ ↥(range (Knot.torusKnot 2 3 h 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_knot _)
  obtain ⟨Θ, h1, h2⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h
    (((tube 2 3 h 0).torusLoop 0 0 1).map e.continuous)
    (((tube 2 3 h 0).torusLoop 0 1 0).map e.continuous)
    (fun s => by
      show (((tube 2 3 h 0) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2 <;> simp)
    (fun s => by
      show (((tube 2 3 h 0) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2 <;> simp)
  exact ⟨(MulEquiv.ofBijective (FundamentalGroup.map
    (e : C((Knot.torusKnot 2 3 h).complement, ↥(range (Knot.torusKnot 2 3 h 0))ᶜ)) _)
      (map_homeomorph_bijective e _)).trans Θ, h1, h2⟩

/-- A unipotent matrix that commutes with a quarter turn is the identity. -/
private theorem eq_zero_of_commute_matX {n : ℤ}
    (h : Commute (upper (Multiplicative.ofAdd n)) matX ∨
      Commute (lower (Multiplicative.ofAdd n)) matX) : n = 0 := by
  rcases h with h | h
  · have h1 : (!![1, n; 0, 1] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
        (!![0, -1; 1, 0] * !![1, n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
      congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0) h.eq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
  · have h1 : (!![1, 0; n, 1] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
        (!![0, -1; 1, 0] * !![1, 0; n, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
      congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 1 1) h.eq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1

variable {G : Type*} [Group G] (Θ : G ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) {l m : G}

include Θ

/-- In the group of the trefoil no power of a slope that runs along the meridian is central. -/
theorem eq_zero_of_forall_commute (hl : Θ l = PresentedGroup.of 0 ^ 2) {i j : ℤ} (hi : Odd i)
    (hj : ¬ (3 : ℤ) ∣ j) (hm : Θ m = PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j)
    {p q k : ℤ} (hp : p ≠ 0) (hk : ∀ g, Commute ((m ^ p * l ^ q) ^ k) g) : k = 0 := by
  have h1 := (hk (Θ.symm (PresentedGroup.of 0))).map (toSL.comp Θ.toMonoidHom)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, map_mul,
    map_zpow, map_pow, hl, hm, toSL_of_zero, toSL_of_one] at h1
  set A := matX ^ i * matY ^ j with hA
  have hX : matX ^ 2 = -1 := by decide +kernel
  have hX' : ∀ g, Commute ((matX ^ 2) ^ q) g := fun g => by
    rw [hX]
    exact (Commute.neg_one_left g).zpow_left q
  have h2 : ((A ^ p * (matX ^ 2) ^ q) ^ k) ^ (2 : ℤ) = (A ^ 2) ^ (p * k) := by
    rw [← zpow_mul, (hX' _).symm.mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_natCast A, ← zpow_mul,
      show q * (k * 2) = ((2 : ℕ) : ℤ) * (q * k) by push_cast; ring, zpow_mul _ ((2 : ℕ) : ℤ),
      zpow_natCast _ 2, matX_sq_sq, one_zpow, mul_one]
    congr 1
    push_cast
    ring
  have h3 := h1.zpow_left 2
  rw [h2] at h3
  have h4 : ∀ f : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ,
      f (Multiplicative.ofAdd 2) ^ (p * k) = f (Multiplicative.ofAdd (p * k * 2)) := fun f => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul]
  have h5 : p * k * 2 = 0 := by
    refine eq_zero_of_commute_matX ?_
    rw [← h4, ← h4]
    rcases sq_matX_zpow_mul_matY_zpow hi hj with h | h
    · exact Or.inl (h ▸ h3)
    · exact Or.inr (h ▸ h3)
  simpa [hp] using h5

/-- The parallel of the untwisted tube of the trefoil is central. -/
theorem commute_of_eq_sq (hl : Θ l = PresentedGroup.of 0 ^ 2) (g : G) : Commute l g := by
  have h : (MulAut.conj (PresentedGroup.of (rels := {FreeGroup.zpowRelator 2 3})
      0 ^ 2)).toMonoidHom = MonoidHom.id _ := by
    refine PresentedGroup.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact ((Commute.refl _).pow_left 2).mul_inv_cancel
    · have h1 := PresentedGroup.of_zero_zpow_eq_of_one_zpow 2 3
      rw [zpow_ofNat, zpow_ofNat] at h1
      rw [h1]
      exact ((Commute.refl _).pow_left 3).mul_inv_cancel
  refine Θ.injective ?_
  rw [map_mul, map_mul, hl]
  exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h (Θ g))

/-- The parallel of the untwisted tube of the trefoil is not trivial. -/
theorem ne_one_of_eq_sq (hl : Θ l = PresentedGroup.of 0 ^ 2) : l ≠ 1 := by
  rintro rfl
  have h := congrArg toSL hl
  rw [map_one, map_one, map_pow, toSL_of_zero] at h
  exact absurd h (by decide +kernel)

/-- In the group of the trefoil there are two squares that do not commute. -/
theorem exists_not_commute_mul_self : ∃ a b : G, ¬ Commute (a * a) (b * b) := by
  refine ⟨Θ.symm (PresentedGroup.of 1),
    Θ.symm (PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹), fun h => ?_⟩
  have h1 := (h.map (toSL.comp Θ.toMonoidHom)).eq
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, map_mul,
    map_inv, toSL_of_zero, toSL_of_one] at h1
  exact absurd h1 (by decide +kernel)

/-- The group of the trefoil maps onto a cyclic group of order three, with the parallel of the
untwisted tube in the kernel. -/
theorem exists_monoidHom_zmod_three (hl : Θ l = PresentedGroup.of 0 ^ 2) :
    ∃ f : G →* Multiplicative (ZMod 3), f l = 1 ∧ ∃ g, f g ≠ 1 := by
  let F : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Multiplicative (ZMod 3) :=
    PresentedGroup.toGroup (f := ![1, Multiplicative.ofAdd 1]) (by
      rintro _ rfl
      rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      decide)
  refine ⟨F.comp Θ.toMonoidHom, ?_, Θ.symm (PresentedGroup.of 1), ?_⟩
  · show F (Θ l) = 1
    rw [hl, map_pow]
    simp [F]
  · show F (Θ (Θ.symm _)) ≠ 1
    rw [Θ.apply_symm_apply]
    simp [F]

end FurtherTheorems.GraphKnot

end
