/-
The terms of degree one of the Magnus expansion, and loops along a periodic curve.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MilnorGreatCircle
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeTwist
import Mathlib.GroupTheory.Nilpotent

/-!
# The terms of degree one of the Magnus expansion

The coefficient of a single variable `X_i` in the Magnus expansion of a word is additive in the
word: it is the sum of the exponents of the letter `x_i`.  So a homomorphism to a commutative
group that is known on the letters reads these coefficients off, and it does not see the terms
of the lower central series after the first one.

## Main results

* `FreeGroup.wordCoeff_singleton_magnus`: the coefficient of `X_i` in the Magnus expansion of
  `w` is the `i`-th coordinate of the image of `w` in the free abelian group on the letters.
* `FreeGroup.lift_prod_zpow_single`: the word `∏ x_j ^ (a j)` has the image `a`.
* `FreeGroup.apply_eq_ofAdd_toAdd_apply`: a homomorphism to the integers that is known on
  elements whose images form the basis of the abelianised group is a coordinate.
* `Subgroup.map_eq_one_of_mem_lowerCentralSeries`: a homomorphism to a commutative group is
  trivial on the terms of the lower central series after the first one.
* `FundamentalGroup.pathValue_eq_of_periodic`: the loops that run once along a periodic curve,
  from any of its points, have the same value under a homomorphism to a commutative group.
* `Knot.Link.toAdd_apply_eq_sphereLinkingNumber`: in the abelianised group of the link of the
  first components, with the basis of the meridians, the `i`-th coordinate of the last component
  is its linking number with the `i`-th component.
-/

open scoped Manifold
open Metric unitInterval GradedCompletion FreeAlgebra FundamentalGroup

namespace FreeGroup

variable {X : Type*}

/-- The term of degree one of the Magnus expansion of a product is the sum of the terms of
degree one of the factors. -/
theorem component_one_magnus_mul (g h : FreeGroup X) :
    component (gradedPart ℤ X) 1
        (magnus ℤ X (g * h) : GradedCompletion (gradedPart ℤ X)) =
      component (gradedPart ℤ X) 1 (magnus ℤ X g : GradedCompletion (gradedPart ℤ X)) +
        component (gradedPart ℤ X) 1 (magnus ℤ X h : GradedCompletion (gradedPart ℤ X)) := by
  have h1 : ∀ y : GradedCompletion (gradedPart ℤ X),
      component (gradedPart ℤ X) 1 (y - 1) = component (gradedPart ℤ X) 1 y := by
    intro y
    have h0 : component (gradedPart ℤ X) 1 (1 : GradedCompletion (gradedPart ℤ X)) = 0 := by
      rw [component_apply]
      simp
    rw [map_sub, h0, sub_zero]
  have key := component_mul_of_sub_one_mem_degreeGE one_pos
    (magnus_sub_one_mem_degreeGE_one (R := ℤ) g) (magnus_sub_one_mem_degreeGE_one (R := ℤ) h)
  rw [h1, h1, h1] at key
  rw [_root_.map_mul, Units.val_mul]
  exact key

/-- The coefficient of a single variable in the Magnus expansion of a product is the sum of the
coefficients of the factors. -/
theorem wordCoeff_singleton_magnus_mul (i : X) (g h : FreeGroup X) :
    wordCoeff ℤ [i] (magnus ℤ X (g * h) : GradedCompletion (gradedPart ℤ X)) =
      wordCoeff ℤ [i] (magnus ℤ X g : GradedCompletion (gradedPart ℤ X)) +
        wordCoeff ℤ [i] (magnus ℤ X h : GradedCompletion (gradedPart ℤ X)) := by
  rw [wordCoeff, wordCoeff, wordCoeff, List.length_singleton, component_one_magnus_mul, map_add,
    Finsupp.add_apply]

/-- The coefficient of a single variable in the Magnus expansion of the unit word is `0`. -/
theorem wordCoeff_singleton_magnus_one (i : X) :
    wordCoeff ℤ [i] (magnus ℤ X 1 : GradedCompletion (gradedPart ℤ X)) = 0 := by
  have h := wordCoeff_singleton_magnus_mul i (1 : FreeGroup X) 1
  rw [mul_one] at h
  omega

/-- The coefficient of a single variable in the Magnus expansion of an inverse is minus the
coefficient of the word. -/
theorem wordCoeff_singleton_magnus_inv (i : X) (g : FreeGroup X) :
    wordCoeff ℤ [i] (magnus ℤ X g⁻¹ : GradedCompletion (gradedPart ℤ X)) =
      -wordCoeff ℤ [i] (magnus ℤ X g : GradedCompletion (gradedPart ℤ X)) := by
  have h := wordCoeff_singleton_magnus_mul i g g⁻¹
  rw [mul_inv_cancel, wordCoeff_singleton_magnus_one] at h
  omega

/-- The coefficient of the variable `X_i` in the Magnus expansion of a letter `x_j` is `1` when
`j = i` and `0` otherwise. -/
theorem wordCoeff_singleton_magnus_of [DecidableEq X] (i j : X) :
    wordCoeff ℤ [i] (magnus ℤ X (of j) : GradedCompletion (gradedPart ℤ X)) =
      if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji
    have h := wordCoeff_magnus_of_mul_cons (R := ℤ) j [] (1 : GradedCompletion (gradedPart ℤ X))
    rw [mul_one] at h
    rw [h, if_pos rfl]
    have h1 : wordCoeff ℤ [j] (1 : GradedCompletion (gradedPart ℤ X)) = 0 := by
      have := wordCoeff_singleton_magnus_one (X := X) j
      rwa [_root_.map_one, Units.val_one] at this
    have h2 : wordCoeff ℤ ([] : List X) (1 : GradedCompletion (gradedPart ℤ X)) = 1 := by
      have := wordCoeff_nil_magnus (R := ℤ) (1 : FreeGroup X)
      rwa [_root_.map_one, Units.val_one] at this
    rw [h1, h2, zero_add]
  · have h := wordCoeff_magnus_of_mul_of_ne (R := ℤ) j [i]
      (fun u hu => hji (List.cons.inj hu).1.symm) (1 : GradedCompletion (gradedPart ℤ X))
    rw [mul_one] at h
    rw [h, if_neg hji]
    have := wordCoeff_singleton_magnus_one (X := X) i
    rwa [_root_.map_one, Units.val_one] at this

/-- **The terms of degree one of the Magnus expansion.**  The coefficient of the variable `X_i`
in the Magnus expansion of a word `w` is the sum of the exponents of the letter `x_i` in `w`:
the `i`-th coordinate of the image of `w` under the homomorphism to the free abelian group on
the letters that sends `x_j` to the `j`-th basis vector. -/
theorem wordCoeff_singleton_magnus [DecidableEq X] (i : X) (w : FreeGroup X) :
    wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) =
      Multiplicative.toAdd
        (lift (fun j : X => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : X → ℤ)) w) i := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [wordCoeff_singleton_magnus_one, _root_.map_one, toAdd_one, Pi.zero_apply]
  | of j =>
    rw [wordCoeff_singleton_magnus_of, lift_apply_of, toAdd_ofAdd, Pi.single_apply]
    simp only [eq_comm]
  | inv_of j ih =>
    rw [wordCoeff_singleton_magnus_inv, ih, _root_.map_inv, toAdd_inv, Pi.neg_apply]
  | mul g h hg hh =>
    rw [wordCoeff_singleton_magnus_mul, hg, hh, _root_.map_mul, toAdd_mul, Pi.add_apply]

/-- A homomorphism to the free abelian group that sends the images of the letters to the basis
vectors sends the image of a word to its vector of exponent sums. -/
theorem map_lift_eq_lift_single {G : Type*} [Group G] [DecidableEq X] (mer : X → G)
    (ψ : G →* Multiplicative (X → ℤ))
    (hψ : ∀ j, ψ (mer j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ))) (w : FreeGroup X) :
    ψ (lift mer w) = lift (fun j : X => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : X → ℤ)) w := by
  have h : ψ.comp (lift mer) =
      lift (fun j : X => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : X → ℤ)) := by
    ext j
    simp [hψ]
  exact DFunLike.congr_fun h w

/-- The word `x_0 ^ (a 0) ⋯ x_{m-1} ^ (a (m - 1))` has the vector of exponent sums `a`. -/
theorem lift_prod_zpow_single {m : ℕ} (a : Fin m → ℤ) :
    lift (fun j : Fin m => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin m → ℤ))
        (List.ofFn fun j : Fin m => (of j : FreeGroup (Fin m)) ^ a j).prod =
      Multiplicative.ofAdd a := by
  rw [_root_.map_list_prod, List.map_ofFn]
  have h : ((lift fun j : Fin m => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin m → ℤ)) ∘
      fun j : Fin m => (of j : FreeGroup (Fin m)) ^ a j) =
      fun j : Fin m => Multiplicative.ofAdd (Pi.single j (a j) : Fin m → ℤ) := by
    funext j
    rw [Function.comp_apply, _root_.map_zpow, lift_apply_of, ← ofAdd_zsmul, ← Pi.single_smul,
      smul_eq_mul, mul_one]
  rw [h, List.prod_ofFn, ← ofAdd_sum]
  congr 1
  exact Finset.univ_sum_single a

/-- **Coordinates of the abelianised group.**  Let `ψ` be a homomorphism of a group to the free
abelian group of rank `m` whose kernel is the commutator subgroup, and let `mer j` be elements
that `ψ` sends to the basis vectors.  A homomorphism `χ` to the integers with `χ (mer i) = 1`
and `χ (mer j) = 0` for `j ≠ i` is the `i`-th coordinate of `ψ`. -/
theorem apply_eq_ofAdd_toAdd_apply {G : Type*} [Group G] {m : ℕ}
    (ψ : G →* Multiplicative (Fin m → ℤ)) (hker : ψ.ker = commutator G) (mer : Fin m → G)
    (hψ : ∀ j, ψ (mer j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ)))
    (χ : G →* Multiplicative ℤ) (i : Fin m)
    (hχ : ∀ j, χ (mer j) = Multiplicative.ofAdd ((Pi.single i (1 : ℤ) : Fin m → ℤ) j)) (g : G) :
    χ g = Multiplicative.ofAdd (Multiplicative.toAdd (ψ g) i) := by
  obtain ⟨w, hw⟩ : ∃ w : FreeGroup (Fin m), w = (List.ofFn fun j : Fin m =>
    (of j : FreeGroup (Fin m)) ^ Multiplicative.toAdd (ψ g) j).prod := ⟨_, rfl⟩
  have h1 : ψ (lift mer w) = ψ g := by
    rw [map_lift_eq_lift_single mer ψ hψ, hw, lift_prod_zpow_single, ofAdd_toAdd]
  have h2 : χ (lift mer w) = χ g := by
    have hmem : (lift mer w)⁻¹ * g ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, h1, inv_mul_cancel]
    rw [hker] at hmem
    have h3 := Abelianization.commutator_subset_ker χ hmem
    rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, inv_mul_eq_one] at h3
    exact h3
  rw [← h2]
  have h4 : χ.comp (lift mer) =
      lift (fun j : Fin m => Multiplicative.ofAdd ((Pi.single i (1 : ℤ) : Fin m → ℤ) j)) := by
    ext j
    simp [hχ]
  have h5 := DFunLike.congr_fun h4 w
  rw [MonoidHom.comp_apply] at h5
  rw [h5, hw, _root_.map_list_prod, List.map_ofFn, List.prod_ofFn]
  have h6 : ∀ j : Fin m, ((lift fun j : Fin m => Multiplicative.ofAdd ((Pi.single i (1 : ℤ) : Fin m → ℤ) j)) ∘
      fun j : Fin m => (of j : FreeGroup (Fin m)) ^ Multiplicative.toAdd (ψ g) j) j =
      Multiplicative.ofAdd (if j = i then Multiplicative.toAdd (ψ g) i else 0) := by
    intro j
    rw [Function.comp_apply, _root_.map_zpow, lift_apply_of, ← ofAdd_zsmul, Pi.single_apply]
    split_ifs with h
    · rw [h, smul_eq_mul, mul_one]
    · rw [smul_zero]
  simp only [h6]
  rw [← ofAdd_sum, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

end FreeGroup

/-- A homomorphism to a commutative group is trivial on the terms of the lower central series
after the first one. -/
theorem Subgroup.map_eq_one_of_mem_lowerCentralSeries {G A : Type*} [Group G] [CommGroup A]
    (ψ : G →* A) {r : ℕ} (hr : 1 ≤ r) {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries r) : ψ g = 1 := by
  have h1 : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ ψ.ker := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
  exact MonoidHom.mem_ker.1 (h1 ((⊤ : Subgroup G).lowerCentralSeries_antitone hr hg))

namespace FundamentalGroup

variable {S : Type*} [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}

/-- **Loops along a periodic curve.**  The loops that run once along a periodic curve, from any
two of its points, have the same value under a homomorphism from the fundamental group to a
commutative group. -/
theorem pathValue_eq_of_periodic (φ : FundamentalGroup S x₀ →* A) (η : ∀ y : S, Path x₀ y)
    {c : ℝ → S} (hc : Continuous c) {T : ℝ} (hT : Function.Periodic c T) {t t' : ℝ}
    (p : Path (c t) (c t)) (p' : Path (c t') (c t')) (hp : ∀ s : I, p s = c (t + T * s))
    (hp' : ∀ s : I, p' s = c (t' + T * s)) : pathValue φ η p = pathValue φ η p' := by
  let G : C(I × I, S) :=
    ⟨fun q => c ((1 - (q.2 : ℝ)) * t + q.2 * t' + T * q.1), hc.comp (by fun_prop)⟩
  refine pathValue_eq_of_loopHomotopy φ η G p p' (fun s => ?_) (fun s => ?_) (fun r => ?_)
  · simp [G, hp]
  · simp [G, hp']
  · simpa [G] using (hT _).symm

end FundamentalGroup

namespace Knot.Link

/-- **The coordinates of the last component are its linking numbers.**  Let `L` be a link of
the 3-sphere with `m + 1` components and `L'` the link of its first `m` components, and let `ψ`
be a homomorphism from the group of `L'` to the free abelian group of rank `m` whose kernel is
the commutator subgroup and which sends every meridian of the `j`-th component to the `j`-th
basis vector.  For a loop `l` that runs once along the last component of `L`, carried to the
base point along any path, the `i`-th coordinate of its image under `ψ` is the linking number of
the `i`-th component and the last one. -/
theorem toAdd_apply_eq_sphereLinkingNumber {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m)
    {x y : (L.sublink Fin.castSuccEmb).complement}
    (ψ : FundamentalGroup (L.sublink Fin.castSuccEmb).complement x →*
      Multiplicative (Fin m → ℤ))
    (hker : ψ.ker = commutator (FundamentalGroup (L.sublink Fin.castSuccEmb).complement x))
    (hψ : ∀ (j : Fin m) (g : FundamentalGroup (L.sublink Fin.castSuccEmb).complement x),
      (L.sublink Fin.castSuccEmb).IsMeridian j g → ψ g = Multiplicative.ofAdd (Pi.single j 1))
    (l : Path y y)
    (hl : ∀ s : I, ((l s : (L.sublink Fin.castSuccEmb).complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L (Fin.last m) (2 * Real.pi * s))
    (γ : Path y x) :
    Multiplicative.toAdd (ψ (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk l)))) i =
      L.sphereLinkingNumber i.castSucc (Fin.last m) := by
  have hpc := (L.sublink Fin.castSuccEmb).pathConnectedSpace_complement_sphere
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hpos := (Tube.preservesOrientation_sphere_iff T).1 hT i.castSucc (0, 0)
  -- the tube of the first components
  let T' : Tube (L.sublink Fin.castSuccEmb) := T.relabel Fin.castSuccEmb fun _ => false
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Tube.preservesOrientation_sphere_iff T').2 fun j p =>
      (Tube.preservesOrientation_sphere_iff T).1 hT j.castSucc p
  let inc : C((L.sublink Fin.castSuccEmb).complement, ↥(Set.range (L i.castSucc))ᶜ) :=
    (L.sublink Fin.castSuccEmb).complementInclusion i
  have hμ : ∀ s : I, (((T'.torusLoop i 1 0).map inc.continuous s :
      ↥(Set.range (L i.castSucc))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i.castSucc (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    show T i.castSucc (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere i.castSucc
    ((T'.torusLoop i 1 0).map inc.continuous) hμ
  -- the homomorphism of the group of the first components that counts the turns around the
  -- `i`-th one
  let q : Path x (T'.basePoint i) := PathConnectedSpace.somePath x (T'.basePoint i)
  let χ : FundamentalGroup (L.sublink Fin.castSuccEmb).complement x →* Multiplicative ℤ :=
    (φ.comp (FundamentalGroup.map inc (T'.basePoint i))).comp
      (fundamentalGroupMulEquivOfPath q).toMonoidHom
  let p : ∀ j, Path (T'.basePoint j) x := fun j => PathConnectedSpace.somePath (T'.basePoint j) x
  have hmer : ∀ j, (L.sublink Fin.castSuccEmb).IsMeridian j
      (fundamentalGroupMulEquivOfPath (p j) (T'.meridianClass j)) := fun j =>
    ⟨T', hT', p j, rfl⟩
  have hχ : ∀ j, χ (fundamentalGroupMulEquivOfPath (p j) (T'.meridianClass j)) =
      Multiplicative.ofAdd ((Pi.single i (1 : ℤ) : Fin m → ℤ) j) := by
    intro j
    show φ (FundamentalGroup.map inc (T'.basePoint i) (fundamentalGroupMulEquivOfPath q
      (fundamentalGroupMulEquivOfPath (p j) (T'.meridianClass j)))) = _
    rw [← fundamentalGroupMulEquivOfPath_trans]
    by_cases hji : j = i
    · subst hji
      have h1 := map_mulEquivOfPath_eq (φ.comp (FundamentalGroup.map inc (T'.basePoint j)))
        ((p j).trans q) (Path.refl _) (T'.meridianClass j)
      rw [fundamentalGroupMulEquivOfPath_refl] at h1
      rw [Pi.single_eq_same, ← hφ]
      exact h1
    · have h0 : FundamentalGroup.map inc (T'.basePoint j) (T'.meridianClass j) = 1 :=
        map_complementInclusion_meridianClass_of_ne T' hji
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, h0, map_one, map_one,
        Pi.single_eq_of_ne hji, ofAdd_zero]
  have hU := FreeGroup.apply_eq_ofAdd_toAdd_apply ψ hker
    (fun j => fundamentalGroupMulEquivOfPath (p j) (T'.meridianClass j))
    (fun j => hψ j _ (hmer j)) χ i hχ
    (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l)))
  have hlk := T.monoidHom_component_eq_sphereLinkingNumber
    (Fin.castSucc_lt_last i).ne hpos (l.map inc.continuous)
    ((T'.torusLoop i 1 0).map inc.continuous) ((γ.trans q).map inc.continuous)
    (fun s => hl s) hμ φ hφ
  have hχl : χ (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l))) =
      φ (fundamentalGroupMulEquivOfPath ((γ.trans q).map inc.continuous)
        (fromPath (Path.Homotopic.Quotient.mk (l.map inc.continuous)))) := by
    show φ (FundamentalGroup.map inc (T'.basePoint i) (fundamentalGroupMulEquivOfPath q
      (fundamentalGroupMulEquivOfPath γ _))) = _
    rw [← fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    rfl
  rw [hχl, hlk] at hU
  exact (Multiplicative.ofAdd.injective hU).symm

end Knot.Link
