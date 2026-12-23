/-
The class of the sign cocycle of the group with two elements is not zero.
-/
import Canon.Lemmas.GroupCohomology.CircleThree
import Canon.Lemmas.GroupCohomology.SignCocycle
import Canon.Lemmas.GroupCohomology.TrivialCup

/-!
# The sign class

A circle-valued 3-cocycle of class zero is the coboundary of a function of two variables. The sign
cocycle of the group with two elements is not, so its class is not zero.

## Main results

* `groupCohomology.exists_of_π_circleThree_eq_zero`: cocycles of class zero are coboundaries.
* `groupCohomology.π_signCocycle_ne_zero`: the class of the sign cocycle is not zero.
-/

open CategoryTheory

namespace groupCohomology

/-- The zero cocycle has class zero. -/
theorem π_cocyclesMk_zero {k H : Type} [CommRing k] [Group H] {M : Rep.{0} k H} {m : ℕ}
    (h : inhomogeneousCochains.d M m 0 = 0) : π M m (cocyclesMk 0 h) = 0 := by
  have h0 : cocyclesMk (0 : (Fin m → H) → M) h = 0 :=
    (ModuleCat.mono_iff_injective (iCocycles M m)).1 inferInstance (by rw [iCocycles_mk, map_zero])
  rw [h0, map_zero]

/-- A circle-valued cocycle of class zero is a coboundary. -/
theorem exists_of_π_circleThree_eq_zero {G : Type} [Group G] {c : G → G → G → Circle}
    (hc : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) = 0)
    (h : π (Rep.trivial ℤ G (Additive Circle)) 3
      (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) = 0) :
    ∃ a : G → G → Circle, ∀ g h k, c g h k * (a (g * h) k * a g h) = a h k * a g (h * k) := by
  rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ] at h
  obtain ⟨b, hb⟩ := h
  have h1 := ConcreteCategory.congr_hom
    ((inhomogeneousCochains (Rep.trivial ℤ G (Additive Circle))).toCycles_i 2 3) b
  rw [inhomogeneousCochains.d_def] at h1
  have h2 := h1.symm.trans ((congrArg (iCocycles (Rep.trivial ℤ G (Additive Circle)) 3) hb).trans
    (iCocycles_mk _ _))
  refine ⟨fun g h => (b ![g, h]).toMul, fun g h k => ?_⟩
  have h3 := congrFun h2 ![g, h, k]
  change b (fun i => ![g, h, k] i.succ) + ∑ j : Fin 3, (-1 : ℤ) ^ ((j : ℕ) + 1) •
    b (Fin.contractNth j (· * ·) ![g, h, k]) = Additive.ofMul (c g h k) at h3
  rw [Fin.sum_univ_three, show (fun i => ![g, h, k] i.succ) = ![h, k] by
      funext i; fin_cases i <;> rfl,
    show Fin.contractNth 0 (· * ·) ![g, h, k] = ![g * h, k] by funext i; fin_cases i <;> rfl,
    show Fin.contractNth 1 (· * ·) ![g, h, k] = ![g, h * k] by funext i; fin_cases i <;> rfl,
    show Fin.contractNth 2 (· * ·) ![g, h, k] = ![g, h] by funext i; fin_cases i <;> rfl] at h3
  norm_num at h3
  refine Additive.ofMul.injective (?_ : Additive.ofMul (c g h k) + (b ![g * h, k] + b ![g, h]) =
    b ![h, k] + b ![g, h * k])
  rw [← h3]
  abel

/-- **The class of the sign cocycle is not zero.** -/
theorem π_signCocycle_ne_zero
    (hc : inhomogeneousCochains.d (Rep.trivial ℤ (Multiplicative (ZMod 2)) (Additive Circle)) 3
      (fun x => Additive.ofMul (signCocycle (x 0) (x 1) (x 2))) = 0) :
    π (Rep.trivial ℤ (Multiplicative (ZMod 2)) (Additive Circle)) 3 (cocyclesMk _ hc) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_of_π_circleThree_eq_zero hc h
  set g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h1 := ha g g g
  have h2 := ha g 1 g
  have hg : g * g = 1 := by decide
  rw [signCocycle_gen, hg] at h1
  rw [signCocycle_one_mid, one_mul, mul_one, one_mul] at h2
  have h3 : (-1 : Circle) = 1 := mul_eq_right.1 (h1.trans h2)
  exact absurd (congrArg (Subtype.val : Circle → ℂ) h3) (by norm_num)

end groupCohomology
