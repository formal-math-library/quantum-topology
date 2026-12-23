/-
The meridian of the trefoil in the presentation of the group of the knot.
-/
import Canon.Lemmas.Knot.TorusKnotTubeSides

/-!
# The meridian of the trefoil as a word in the generators

The group of the trefoil `T(2, 3)` is `⟨x, y | x ^ 2 = y ^ 3⟩`, the powers of `x` and of `y` being
the classes of the loops of the two pieces of `Canon.Lemmas.Knot.TorusKnotGroupModel`, which lie
on the two sides of the Clifford torus (`Canon.Lemmas.Knot.TrefoilLongitude`).  The meridian of a
tube of the knot crosses the Clifford torus twice: its first half lies in the second piece and
its second half in the first piece.  Closing the two halves by a path of the intersection of the
pieces writes the class of the meridian as `x ^ i * y ^ j`; the winding homomorphism, which is
`1` on the meridian, makes `i` odd and `j` prime to `3`.

## Main results

* `FundamentalGroup.exists_mul_eq_of_halves`: a loop whose first half lies in `B` and whose second
  half lies in `A` is the product of the class of a loop in `A` and the class of a loop in `B`,
  when `A ∩ B` is path-connected.
* `Knot.TorusKnotTube.isPathConnected_setOf_mem_inter`: the part of the complement of a torus
  knot that lies in both pieces is path-connected.
* `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_pieces_meridian_two_three`: an isomorphism
  of the group of the trefoil with `⟨x, y | x ^ 2 = y ^ 3⟩` that reads the loops of the two pieces
  by their numbers of turns and sends the meridian to `x ^ i * y ^ j` with `i` odd and `j` prime
  to `3`.
* `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_meridian_two_three`: such an isomorphism
  sends the parallel of the untwisted tube to `x ^ 2`.
-/

open scoped Manifold ContDiff
open Metric Real Set unitInterval

/-- Inserting a path and its reverse between two paths does not change the homotopy class of
their concatenation. -/
theorem Path.Homotopic.trans_trans_symm_trans {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p : Path a b) (q : Path b c) (r : Path b d) :
    ((p.trans q).trans (q.symm.trans r)).Homotopic (p.trans r) := by
  have h1 : ((p.trans q).trans (q.symm.trans r)).Homotopic (p.trans (q.trans (q.symm.trans r))) :=
    ⟨Path.Homotopy.transAssoc p q (q.symm.trans r)⟩
  have h2 : (q.trans (q.symm.trans r)).Homotopic ((q.trans q.symm).trans r) :=
    ⟨(Path.Homotopy.transAssoc q q.symm r).symm⟩
  have h3 : ((q.trans q.symm).trans r).Homotopic ((Path.refl b).trans r) :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflTransSymm q).symm⟩ (Path.Homotopic.refl r)
  have h4 : ((Path.refl b).trans r).Homotopic r := ⟨Path.Homotopy.reflTrans r⟩
  exact h1.trans (Path.Homotopic.hcomp (Path.Homotopic.refl p) ((h2.trans h3).trans h4))

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}

/-- A loop based at a point of `A ∩ B`, whose first half lies in `B` and whose second half lies
in `A`, is the product of the class of a loop in `A` and the class of a loop in `B`, when `A ∩ B`
is path-connected: the two halves are closed up by a path of `A ∩ B` from the midpoint of the
loop to its base point. -/
theorem exists_mul_eq_of_halves (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (γ : Path x x) (h₁ : ∀ t : I, (t : ℝ) ≤ 1 / 2 → γ t ∈ B)
    (h₂ : ∀ t : I, 1 / 2 ≤ (t : ℝ) → γ t ∈ A) :
    ∃ cA cB : Path x x, (∀ t, cA t ∈ A) ∧ (∀ t, cB t ∈ B) ∧
      fromPath (Path.Homotopic.Quotient.mk γ) =
        fromPath (Path.Homotopic.Quotient.mk cA) * fromPath (Path.Homotopic.Quotient.mk cB) := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hqB : γ ⟨1 / 2, hm⟩ ∈ B := h₁ _ le_rfl
  have hqA : γ ⟨1 / 2, hm⟩ ∈ A := h₂ _ le_rfl
  -- a path of the intersection from the midpoint to the base point
  have hj : JoinedIn (A ∩ B) (γ ⟨1 / 2, hm⟩) x := hAB.joinedIn _ ⟨hqA, hqB⟩ _ ⟨hxA, hxB⟩
  have hl : ∀ t : I, ((t : ℝ) / 2) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hr : ∀ t : I, ((1 + (t : ℝ)) / 2) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  -- the two halves of the loop
  let α₁ : Path x (γ ⟨1 / 2, hm⟩) :=
    { toFun := fun t => γ ⟨(t : ℝ) / 2, hl t⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by
        have h0 : (⟨((0 : I) : ℝ) / 2, hl 0⟩ : I) = 0 := Subtype.ext (by simp)
        rw [h0, γ.source]
      target' := by
        have h0 : (⟨((1 : I) : ℝ) / 2, hl 1⟩ : I) = ⟨1 / 2, hm⟩ := Subtype.ext (by simp)
        rw [h0] }
  let α₂ : Path (γ ⟨1 / 2, hm⟩) x :=
    { toFun := fun t => γ ⟨(1 + (t : ℝ)) / 2, hr t⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by
        have h0 : (⟨(1 + ((0 : I) : ℝ)) / 2, hr 0⟩ : I) = ⟨1 / 2, hm⟩ := Subtype.ext (by simp)
        rw [h0]
      target' := by
        have h0 : (⟨(1 + ((1 : I) : ℝ)) / 2, hr 1⟩ : I) = 1 := Subtype.ext (by simp)
        rw [h0, γ.target] }
  have hα₁ : ∀ t, α₁ t ∈ B := fun t => h₁ _ (by
    show (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.2.2])
  have hα₂ : ∀ t, α₂ t ∈ A := fun t => h₂ _ (by
    show 1 / 2 ≤ (1 + (t : ℝ)) / 2
    linarith [t.2.1])
  refine ⟨hj.somePath.symm.trans α₂, α₁.trans hj.somePath, fun t => ?_, fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    · exact (hj.somePath_mem _).1
    · exact hα₂ _
  · rw [Path.trans_apply]
    split_ifs
    · exact hα₁ _
    · exact (hj.somePath_mem _).2
  -- the loop is the concatenation of its halves
  have hγ : γ = α₁.trans α₂ := by
    ext t
    rw [Path.trans_apply]
    split_ifs with ht
    · show γ t = γ ⟨(2 * (t : ℝ)) / 2, _⟩
      congr 1
      apply Subtype.ext
      show (t : ℝ) = 2 * (t : ℝ) / 2
      ring
    · show γ t = γ ⟨(1 + (2 * (t : ℝ) - 1)) / 2, _⟩
      congr 1
      apply Subtype.ext
      show (t : ℝ) = (1 + (2 * (t : ℝ) - 1)) / 2
      ring
  have hmul : fromPath (Path.Homotopic.Quotient.mk (hj.somePath.symm.trans α₂)) *
      fromPath (Path.Homotopic.Quotient.mk (α₁.trans hj.somePath)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((α₁.trans hj.somePath).trans (hj.somePath.symm.trans α₂))) := rfl
  have hγ' : fromPath (Path.Homotopic.Quotient.mk γ) =
      fromPath (Path.Homotopic.Quotient.mk (α₁.trans α₂)) :=
    congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) hγ
  exact hγ'.trans ((congrArg fromPath (Quotient.sound
    (Path.Homotopic.trans_trans_symm_trans α₁ hj.somePath α₂))).symm.trans hmul.symm)

end FundamentalGroup

/-- A closed curve on the circle has a continuous angle, which increases by a whole number of
turns. -/
theorem Circle.exists_angle_of_loop (d : C(I, Circle)) (hd : d 1 = d 0) :
    ∃ (Γ : C(I, ℝ)) (j : ℤ), (∀ s, Circle.exp (Γ s) = d s) ∧ Γ 1 = Γ 0 + j * (2 * π) := by
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts d (Complex.arg (d 0))
    (Circle.exp_arg _).symm
  have h1 : Circle.exp (Γ 1) = Circle.exp (Γ 0) := by
    rw [show Circle.exp (Γ 1) = d 1 from congrFun hΓ 1, show Circle.exp (Γ 0) = d 0 from
      congrFun hΓ 0, hd]
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h1
  exact ⟨Γ, j, fun s => congrFun hΓ s, hj⟩

/-- In the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil, if a homomorphism to the integers takes
the value `1` on `x ^ i * y ^ j`, then `i` is odd and `j` is not divisible by `3`: the
homomorphism sends `x` to `±3` and `y` to `±2`. -/
theorem PresentedGroup.odd_and_not_dvd_of_zpowRelator_two_three
    (W : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Multiplicative ℤ) (i j : ℤ)
    (hW : W (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) = Multiplicative.ofAdd 1) :
    Odd i ∧ ¬ (3 : ℤ) ∣ j := by
  have hrel : W (PresentedGroup.of 0) ^ (2 : ℤ) = W (PresentedGroup.of 1) ^ (3 : ℤ) := by
    rw [← map_zpow, ← map_zpow, PresentedGroup.of_zero_zpow_eq_of_one_zpow]
  set a : ℤ := Multiplicative.toAdd (W (PresentedGroup.of 0)) with ha
  set b : ℤ := Multiplicative.toAdd (W (PresentedGroup.of 1)) with hb
  have hab : 2 * a = 3 * b := by
    have h := congrArg Multiplicative.toAdd hrel
    rw [toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hij : i * a + j * b = 1 := by
    have h := congrArg Multiplicative.toAdd hW
    rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul,
      toAdd_ofAdd] at h
    exact h
  obtain ⟨t, hat, hbt⟩ : ∃ t : ℤ, a = 3 * t ∧ b = 2 * t := ⟨a - b, by omega, by omega⟩
  have ht : t * (3 * i + 2 * j) = 1 := by rw [hat, hbt] at hij; linarith
  have hunit : 3 * i + 2 * j = 1 ∨ 3 * i + 2 * j = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨Int.odd_iff.2 (by omega), fun ⟨c, hc⟩ => by omega⟩

namespace Knot.TorusKnotTube

open TorusComplement

/-- The points of the complement of the torus knot `T(p, q)` whose complex coordinates lie in
both pieces form a path-connected set, for coprime `p` and `q`. -/
theorem isPathConnected_setOf_mem_inter (p q : ℤ) (h : Int.gcd p q = 1) :
    IsPathConnected
      ({y | complexCoordinates ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceU p q} ∩
        {y | complexCoordinates ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceV p q} : Set ↥(Set.range (torusKnot p q h 0))ᶜ) := by
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  have hF : IsPathConnected
      ((Subtype.val : ↥(pieceU p q ∪ pieceV p q) → ℂ × ℂ) ⁻¹' (pieceU p q ∩ pieceV p q)) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (inter_subset_left.trans subset_union_left)]
    exact isPathConnected_inter huw
  have h2 := hF.image (complementHomeomorph p q h).symm.continuous
  rw [Homeomorph.image_symm] at h2
  exact h2

/-- **The meridian of the trefoil, read in the two pieces.**  Let `x` be the base point `T (0, 1)`
of the tubes of the trefoil `T(2, 3)` in the 3-sphere and `μ` the meridian of the untwisted tube,
the loop `μ s = T (0, e^{2πis})` in the complement of the knot.  There is an isomorphism `Θ` of
the group of the knot at `x` with `⟨x, y | x ^ 2 = y ^ 3⟩` which reads the loops of the two pieces
by their numbers of turns, as in `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_two_three`,
and which sends the class of `μ` to `x ^ i * y ^ j` for an odd integer `i` and an integer `j` not
divisible by `3`. -/
theorem exists_mulEquiv_presentedGroup_pieces_meridian_two_three (h : Int.gcd 2 3 = 1)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ}
    (hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1)) (μ : Path x x)
    (hμ : ∀ s : I, (((μ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, Complex.exp (2 * π * s * Complex.I))) :
    ∃ Θ : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x ≃*
        PresentedGroup {FreeGroup.zpowRelator 2 3},
      (∀ (c : Path x x) (Γ : C(I, ℝ)) (j : ℤ),
        (∀ s, complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3) →
        (∀ s, dir (complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))).2 = (Circle.exp (Γ s) : ℂ)) →
        Γ 1 = Γ 0 + j * (2 * π) →
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
          PresentedGroup.of 0 ^ j) ∧
      (∀ (c : Path x x) (Γ : C(I, ℝ)) (j : ℤ),
        (∀ s, complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceV 2 3) →
        (∀ s, dir (complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))).1 = (Circle.exp (Γ s) : ℂ)) →
        Γ 1 = Γ 0 + j * (2 * π) →
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
          PresentedGroup.of 1 ^ j) ∧
      ∃ i j : ℤ, Odd i ∧ ¬ (3 : ℤ) ∣ j ∧
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
          PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j := by
  have hpq : (2 : ℤ) ≠ 0 ∨ (3 : ℤ) ≠ 0 := Or.inl two_ne_zero
  obtain ⟨Θ, hU, hV⟩ := exists_mulEquiv_presentedGroup_two_three h hx
  refine ⟨Θ, hU, hV, ?_⟩
  -- the meridian: its first half in the second piece, its second half in the first piece
  have hmem : ∀ t : I, (0 ≤ sin (2 * π * t) → complexCoordinates (((μ t :
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ∈ pieceV 2 3) ∧
      (sin (2 * π * t) ≤ 0 → complexCoordinates (((μ t :
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3) := by
    intro t
    have harg : (2 * π * (t : ℝ) * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have him : (bend 2 3 0 (0, Complex.exp (2 * π * (t : ℝ) * Complex.I))).im =
        eps 2 3 / √2 * sin (2 * π * t) := by
      rw [harg, im_bend_zero_exp]
    have hpos : 0 ≤ eps 2 3 / √2 := div_nonneg (eps_pos 2 3).le (Real.sqrt_nonneg 2)
    rw [hμ t]
    exact ⟨fun hs => complexCoordinates_tubeFun_mem_pieceV hpq 0 (Complex.exp_ne_zero _)
        (by rw [him]; exact mul_nonneg hpos hs),
      fun hs => complexCoordinates_tubeFun_mem_pieceU hpq 0 (Complex.exp_ne_zero _)
        (by rw [him]; exact mul_nonpos_of_nonneg_of_nonpos hpos hs)⟩
  have hxU : complexCoordinates ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3 := by
    rw [hx]
    refine complexCoordinates_tubeFun_mem_pieceU hpq 0 one_ne_zero ?_
    rw [bend_zero_one, Complex.ofReal_im]
  have hxV : complexCoordinates ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ pieceV 2 3 := by
    rw [hx]
    refine complexCoordinates_tubeFun_mem_pieceV hpq 0 one_ne_zero ?_
    rw [bend_zero_one, Complex.ofReal_im]
  obtain ⟨cA, cB, hcA, hcB, hmul⟩ := FundamentalGroup.exists_mul_eq_of_halves
    (isPathConnected_setOf_mem_inter 2 3 h) hxU hxV μ
    (fun t ht => (hmem t).1 (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos])))
    (fun t ht => (hmem t).2 (by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, t.2.2])
        (by nlinarith [Real.pi_pos])))
  -- the numbers of turns of the two loops
  obtain ⟨ΓA, i, hΓA, hi⟩ := Circle.exists_angle_of_loop
    ⟨fun s => dirSnd 2 3 ⟨_, hcA s⟩, (dirSnd 2 3).continuous.comp (Continuous.subtype_mk
      (continuous_complexCoordinates.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp cA.continuous))) _)⟩
    (by
      show dirSnd 2 3 ⟨_, hcA 1⟩ = dirSnd 2 3 ⟨_, hcA 0⟩
      congr 2
      rw [cA.source, cA.target])
  obtain ⟨ΓB, j, hΓB, hj⟩ := Circle.exists_angle_of_loop
    ⟨fun s => dirFst 2 3 ⟨_, hcB s⟩, (dirFst 2 3).continuous.comp (Continuous.subtype_mk
      (continuous_complexCoordinates.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp cB.continuous))) _)⟩
    (by
      show dirFst 2 3 ⟨_, hcB 1⟩ = dirFst 2 3 ⟨_, hcB 0⟩
      congr 2
      rw [cB.source, cB.target])
  have eA : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA)) =
      PresentedGroup.of 0 ^ i :=
    hU cA ΓA i hcA (fun s => (congrArg (fun z : Circle => (z : ℂ)) (hΓA s)).symm) hi
  have eB : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB)) =
      PresentedGroup.of 1 ^ j :=
    hV cB ΓB j hcB (fun s => (congrArg (fun z : Circle => (z : ℂ)) (hΓB s)).symm) hj
  have hΘμ : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
      PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j := by
    rw [hmul, map_mul, eA, eB]
  -- the winding number of the meridian
  have hW : ((windingHom 2 3 h x).comp Θ.symm.toMonoidHom)
      (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) = Multiplicative.ofAdd 1 := by
    rw [← hΘμ]
    show windingHom 2 3 h x (Θ.symm (Θ _)) = _
    rw [MulEquiv.symm_apply_apply]
    exact windingHom_meridian 2 3 h 0 μ hμ
  obtain ⟨hi', hj'⟩ := PresentedGroup.odd_and_not_dvd_of_zpowRelator_two_three _ i j hW
  exact ⟨i, j, hi', hj', hΘμ⟩

/-- **The meridian of the trefoil in the group of the knot.**  Let `γ` and `μ` be a parallel and a
meridian of the untwisted tube of the trefoil `T(2, 3)` in the 3-sphere, loops in the complement
of the knot with `γ s = T (2πs, 1)` and `μ s = T (0, e^{2πis})`.  There is an isomorphism of the
group of the knot with `⟨x, y | x ^ 2 = y ^ 3⟩` that sends the class of `γ` to `x ^ 2` and the
class of `μ` to `x ^ i * y ^ j` for an odd integer `i` and an integer `j` not divisible by `3`. -/
theorem exists_mulEquiv_presentedGroup_meridian_two_three (h : Int.gcd 2 3 = 1)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (γ μ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (2 * π * s, 1))
    (hμ : ∀ s : I, (((μ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, Complex.exp (2 * π * s * Complex.I))) :
    ∃ Θ : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x ≃*
        PresentedGroup {FreeGroup.zpowRelator 2 3},
      Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = PresentedGroup.of 0 ^ 2 ∧
        ∃ i j : ℤ, Odd i ∧ ¬ (3 : ℤ) ∣ j ∧
          Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
            PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j := by
  have hpq : (2 : ℤ) ≠ 0 ∨ (3 : ℤ) ≠ 0 := Or.inl two_ne_zero
  have hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1) := by
    have h0 := hγ 0
    rw [γ.source] at h0
    rw [h0]
    simp
  obtain ⟨Θ, hU, -, hM⟩ := exists_mulEquiv_presentedGroup_pieces_meridian_two_three h hx μ hμ
  refine ⟨Θ, ?_, hM⟩
  -- the parallel is a loop of the first piece along which the second coordinate turns twice
  have h2 := hU γ ⟨fun s => 2 * (2 * π * s) + 3 * (eps 2 3 / √2), by fun_prop⟩ 2
    (fun s => ?_) (fun s => ?_) ?_
  · rw [h2, zpow_ofNat]
  · rw [hγ s]
    refine complexCoordinates_tubeFun_mem_pieceU hpq 0 one_ne_zero ?_
    rw [bend_zero_one, Complex.ofReal_im]
  · rw [hγ s, complexCoordinates_tubeFun, dir_pt_snd (sin_angle_pos 2 3 0 _), bend_zero_one,
      Complex.ofReal_re]
    simp
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
    push_cast
    ring

end Knot.TorusKnotTube
