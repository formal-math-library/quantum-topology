import Canon.KhovanovRozansky.Rasmussen

/-!
# The sign rule of the Koszul maps in Rasmussen's cube of resolutions

The position of an element `r` in a finite ordered set `I` can be counted from below, as
`koszulSign` does, or from above; the two counts add up to the number of elements of `I` other
than `r`. Contraction and exterior multiplication written with the second count are the
conjugates of `contract` and `wedge` by the operator that multiplies the coefficient at a set of
`k` elements by `(-1) ^ (k (k - 1) / 2)`. This operator commutes with `d_v` and preserves the
graded pieces of the cube, so the homology of `d₊`, its filtration and the induced differential
do not depend on the count, up to the isomorphism that it induces.

## Main definitions

* `KhovanovRozansky.Rasmussen.signTwist`: the operator on the cube over the polynomial ring.
* `KhovanovRozansky.Rasmussen.inducedOnHomology`: the map induced on `ker d / im d`.

## Main results

* `KhovanovRozansky.Rasmussen.neg_one_pow_card_filter_gt`: the sign counted from above.
* `KhovanovRozansky.Rasmussen.pi_sum_compl_cardSign_choose_two`,
  `KhovanovRozansky.Rasmussen.pi_sum_cardSign_choose_two`: the two Koszul maps written with
  such a sign, on the twist.
* `KhovanovRozansky.Rasmussen.exists_homologyEquiv`: conjugate pairs of maps have isomorphic
  homology, with the induced maps and the classes of a preserved submodule corresponding.
* `KhovanovRozansky.Rasmussen.homologyPlus_eq_of_signTwist`: a conjugate of `d₊` by the twist
  has the same kernel and image as `d₊`.
-/

namespace KhovanovRozansky
namespace Rasmussen

section Koszul

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

/-- The elements of `I` after `r` and the elements of `I` before `r` make up `I` without
`r`. -/
theorem card_filter_gt_add_card_filter_lt (r : ι) (I : Finset ι) :
    (I.filter (· > r)).card + (I.filter (· < r)).card = (I.erase r).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, gt_iff_lt]
    constructor
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨ne_of_gt h, hx⟩
      · exact ⟨ne_of_lt h, hx⟩
    · rintro ⟨hne, hx⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

/-- The sign of the number of elements of `I` after `r` is `koszulSign r I` times the sign of
the number of elements of `I` other than `r`. -/
theorem neg_one_pow_card_filter_gt (r : ι) (I : Finset ι) :
    ((-1 : A) ^ (I.filter (· > r)).card) = (-1) ^ (I.erase r).card * koszulSign r I := by
  unfold koszulSign
  rw [← card_filter_gt_add_card_filter_lt r I, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The operator on the exterior algebra that multiplies the coefficient at every set of `k`
elements by the sign `(-1) ^ f k`. -/
def cardSign (f : ℕ → ℕ) : (Finset ι → A) →ₗ[A] (Finset ι → A) :=
  LinearMap.pi fun I => ((-1 : A) ^ f I.card) • LinearMap.proj I

omit [LinearOrder ι] in
theorem cardSign_apply (f : ℕ → ℕ) (z : Finset ι → A) (I : Finset ι) :
    cardSign f z I = (-1) ^ f I.card * z I :=
  rfl

omit [LinearOrder ι] in
/-- A sign by degree is its own inverse. -/
theorem cardSign_cardSign (f : ℕ → ℕ) (z : Finset ι → A) : cardSign f (cardSign f z) = z := by
  funext I
  rw [cardSign_apply, cardSign_apply, ← mul_assoc, ← mul_pow]
  simp

/-- Contraction lowers the degree by one: it carries the sign by degree `f` to the sign by
degree `k ↦ f (k + 1)`. -/
theorem contract_cardSign [Fintype ι] (b : ι → A) (f : ℕ → ℕ) (z : Finset ι → A) :
    contract b (cardSign f z) = cardSign (fun k => f (k + 1)) (contract b z) := by
  funext I
  simp only [contract, cardSign_apply, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr)]
  ring

/-- Contraction written with a sign `σ` that is `koszulSign` times the sign of the number of
the other elements, as the sign counted from above is: on the twist by
`(-1) ^ (k (k - 1) / 2)` in degree `k` it is the twist of the contraction. -/
theorem pi_sum_compl_cardSign_choose_two [Fintype ι] (σ : ι → Finset ι → A)
    (hσ : ∀ r I, σ r I = (-1) ^ (I.erase r).card * koszulSign r I) (b : ι → A)
    (z : Finset ι → A) :
    (LinearMap.pi fun I => ∑ r ∈ Iᶜ, (σ r I * b r) • LinearMap.proj (insert r I) :
        (Finset ι → A) →ₗ[A] (Finset ι → A)) (cardSign (Nat.choose · 2) z) =
      cardSign (Nat.choose · 2) (contract b z) := by
  funext I
  simp only [contract, cardSign_apply, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ∉ I := Finset.mem_compl.1 hr
  rw [hσ, Finset.erase_eq_of_notMem hr', Finset.card_insert_of_notMem hr',
    Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
  have h2 : ((-1 : A) ^ I.card) * (-1) ^ I.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  linear_combination ((-1 : A) ^ I.card.choose 2 * koszulSign r I * b r * z (insert r I)) * h2

/-- Exterior multiplication written with such a sign `σ`: on the twist it is the twist of the
exterior multiplication. -/
theorem pi_sum_cardSign_choose_two (σ : ι → Finset ι → A)
    (hσ : ∀ r I, σ r I = (-1) ^ (I.erase r).card * koszulSign r I) (a : ι → A)
    (z : Finset ι → A) :
    (LinearMap.pi fun I => ∑ r ∈ I, (σ r I * a r) • LinearMap.proj (I.erase r) :
        (Finset ι → A) →ₗ[A] (Finset ι → A)) (cardSign (Nat.choose · 2) z) =
      cardSign (Nat.choose · 2) (wedge a z) := by
  funext I
  simp only [wedge, cardSign_apply, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨k, hk⟩ : ∃ k, I.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨r, hr⟩)
  rw [hσ, Finset.card_erase_of_mem hr, hk, Nat.add_sub_cancel, Nat.choose_succ_succ',
    Nat.choose_one_right, pow_add]
  ring

end Koszul

section Cube

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A]
  (x : Mark w → A)

/-- The sign by degree `f` in every resolution of the cube. -/
def cubeSign (f : ℕ → ℕ) : CubeSpace w A →ₗ[A] CubeSpace w A :=
  LinearMap.pi fun ε => cardSign f ∘ₗ LinearMap.proj ε

theorem cubeSign_apply (f : ℕ → ℕ) (z : CubeSpace w A) (ε : Fin w.length → Bool) :
    cubeSign w f z ε = cardSign f (z ε) :=
  rfl

/-- A sign by degree on the cube is its own inverse. -/
theorem cubeSign_cubeSign (f : ℕ → ℕ) (z : CubeSpace w A) :
    cubeSign w f (cubeSign w f z) = z := by
  funext ε
  rw [cubeSign_apply, cubeSign_apply, cardSign_cardSign]

/-- The differential `d₊` carries the sign by degree `f` to the sign by degree
`k ↦ f (k + 1)`. -/
theorem dPlus_cubeSign (f : ℕ → ℕ) (z : CubeSpace w A) :
    dPlus n w x (cubeSign w f z) = cubeSign w (fun k => f (k + 1)) (dPlus n w x z) := by
  funext ε
  simp only [dPlus, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    cubeSign_apply, contract_cardSign]

/-- The differential `d_v` does not move the sets: it commutes with every sign by degree. -/
theorem dVert_cubeSign (f : ℕ → ℕ) (z : CubeSpace w A) :
    dVert w x (cubeSign w f z) = cubeSign w f (dVert w x z) := by
  funext ε I
  simp only [dVert, coeff, cubeSign_apply, cardSign_apply, LinearMap.pi_apply,
    LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      cubeSign_apply, cardSign_apply, smul_eq_mul]
    ring
  · rw [if_neg h]
    simp

/-- The graded pieces of the cube are cut out by conditions on single coefficients: they are
preserved by every sign by degree. -/
theorem cubeSign_mem_cubePiece (f : ℕ → ℕ) (i j p : ℤ)
    {z : CubeSpace w (MvPolynomial (Mark w) ℚ)} (hz : z ∈ cubePiece n w i j p) :
    cubeSign w f z ∈ cubePiece n w i j p := by
  simp only [cubePiece, Submodule.mem_iInf, Submodule.mem_comap] at hz ⊢
  intro ε I
  have e : ((coeff w ε I).restrictScalars ℚ) (cubeSign w f z)
      = ((-1 : ℤ) ^ f I.card) • ((coeff w ε I).restrictScalars ℚ) z := by
    simp [coeff, cubeSign_apply, cardSign_apply]
  rw [e]
  exact Submodule.smul_of_tower_mem _ _ (hz ε I)

/-- The twist of the cube over the polynomial ring on the marks: the sign
`(-1) ^ (k (k - 1) / 2)` on the coefficients at the sets of `k` marks, as a linear automorphism
over `ℚ`. -/
noncomputable def signTwist : CubeSpace w (MvPolynomial (Mark w) ℚ) ≃ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  { (cubeSign w (Nat.choose · 2)).restrictScalars ℚ with
    invFun := cubeSign w (Nat.choose · 2)
    left_inv := cubeSign_cubeSign w (Nat.choose · 2)
    right_inv := cubeSign_cubeSign w (Nat.choose · 2) }

theorem signTwist_apply (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    signTwist w z = cubeSign w (Nat.choose · 2) z :=
  rfl

/-- The twist maps every graded piece of the cube onto itself. -/
theorem map_signTwist_cubePiece (i j p : ℤ) :
    (cubePiece n w i j p).map (signTwist w).toLinearMap = cubePiece n w i j p := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [LinearEquiv.coe_coe, signTwist_apply]
    exact cubeSign_mem_cubePiece n w (Nat.choose · 2) i j p hu
  · intro hz
    refine ⟨cubeSign w (Nat.choose · 2) z,
      cubeSign_mem_cubePiece n w (Nat.choose · 2) i j p hz, ?_⟩
    rw [LinearEquiv.coe_coe, signTwist_apply]
    exact cubeSign_cubeSign w (Nat.choose · 2) z

/-- A map `d'` on the cube that the twist conjugates to `d₊` has the kernel and the image of
`d₊`, so its homology is `homologyPlus`, as a type. -/
theorem homologyPlus_eq_of_signTwist
    {d' : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (h : ∀ z, d' (signTwist w z) = signTwist w (dPlusPoly n w z)) :
    ModuleCat.of ℚ (↥(LinearMap.ker d') ⧸
        (LinearMap.range d').submoduleOf (LinearMap.ker d')) = homologyPlus n w := by
  have hT : ∀ z, signTwist w (signTwist w z) = z :=
    fun z => cubeSign_cubeSign w (Nat.choose · 2) z
  have h1 : ∀ z, dPlusPoly n w (signTwist w z) =
      cubeSign w (fun k => (k + 1).choose 2) (dPlusPoly n w z) :=
    fun z => dPlus_cubeSign n w MvPolynomial.X (Nat.choose · 2) z
  have h2 : ∀ u, signTwist w (dPlusPoly n w u) =
      dPlusPoly n w (cubeSign w (fun k => (k - 1).choose 2) u) := fun u =>
    (dPlus_cubeSign n w MvPolynomial.X (fun k => (k - 1).choose 2) u).symm
  have hk : LinearMap.ker d' = LinearMap.ker (dPlusPoly n w) := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hT z, h, h1, hT]
    constructor
    · intro hz
      have := congrArg (fun y => cubeSign w (fun k => (k + 1).choose 2) (signTwist w y)) hz
      simpa [hT, cubeSign_cubeSign] using this
    · intro hz
      rw [hz, map_zero, map_zero]
  have hr : LinearMap.range d' = LinearMap.range (dPlusPoly n w) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨cubeSign w (fun k => (k - 1).choose 2) (signTwist w z), by
        rw [← h2, ← h, hT]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨signTwist w (cubeSign w (fun k => (k - 1).choose 2) u), by
        rw [h, ← h2, hT]⟩
  have key : ∀ k k' r r' : Submodule ℚ (CubeSpace w (MvPolynomial (Mark w) ℚ)), k = k' →
      r = r' → ModuleCat.of ℚ (↥k ⧸ r.submoduleOf k) = ModuleCat.of ℚ (↥k' ⧸ r'.submoduleOf k') := by
    rintro k _ r _ rfl rfl
    rfl
  exact key _ _ _ _ hk hr

end Cube

section Subquotient

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The endomorphism that `D` induces on the homology `ker d / im d` of `d` when `D` maps the
kernel and the image of `d` into themselves, and zero otherwise. -/
noncomputable def inducedOnHomology (d D : V →ₗ[K] V) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[K]
      (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  @dite _ ((∀ z ∈ LinearMap.ker d, D z ∈ LinearMap.ker d) ∧
      ∀ z ∈ LinearMap.range d, D z ∈ LinearMap.range d)
    (Classical.propDecidable _)
    (fun h => Submodule.mapQ _ _ (D.restrict h.1) (fun z hz => h.2 z hz))
    (fun _ => 0)

/-- Conjugation by an isomorphism carries the condition under which the induced map is formed
from one pair of maps to the other. -/
theorem stable_of_conj {d D d' D' : V →ₗ[K] V} (T : V ≃ₗ[K] V)
    (hd : ∀ z, d' (T z) = T (d z)) (hD : ∀ z, D' (T z) = T (D z))
    (h : (∀ z ∈ LinearMap.ker d, D z ∈ LinearMap.ker d) ∧
      ∀ z ∈ LinearMap.range d, D z ∈ LinearMap.range d) :
    (∀ z ∈ LinearMap.ker d', D' z ∈ LinearMap.ker d') ∧
      ∀ z ∈ LinearMap.range d', D' z ∈ LinearMap.range d' := by
  constructor
  · intro z hz
    have hz' : T.symm z ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker] at hz ⊢
      apply T.injective
      rw [← hd, T.apply_symm_apply, hz, map_zero]
    have := h.1 _ hz'
    rw [LinearMap.mem_ker] at this ⊢
    rw [← T.apply_symm_apply z, hD, hd, this, map_zero]
  · rintro z ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := h.2 (d (T.symm u)) ⟨_, rfl⟩
    refine ⟨T v, ?_⟩
    rw [hd, hv, ← hD, ← hd, T.apply_symm_apply]

/-- An isomorphism `T` that conjugates `d` to `d'` and `D` to `D'` induces an isomorphism from
the homology of `d` to the homology of `d'`. It intertwines the maps induced by `D` and `D'`
and carries the classes of the cycles in a submodule `F` that `T` preserves onto the classes
of the cycles of `d'` in `F`. -/
theorem exists_homologyEquiv (d D d' D' : V →ₗ[K] V) (T : V ≃ₗ[K] V)
    (hd : ∀ z, d' (T z) = T (d z)) (hD : ∀ z, D' (T z) = T (D z)) :
    ∃ e : (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[K]
        (↥(LinearMap.ker d') ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
      (∀ y, e (inducedOnHomology d D y) = inducedOnHomology d' D' (e y)) ∧
      ∀ F : Submodule K V, F.map (T : V →ₗ[K] V) = F →
        ((F.submoduleOf (LinearMap.ker d)).map
            (Submodule.mkQ ((LinearMap.range d).submoduleOf (LinearMap.ker d)))).map
              e.toLinearMap =
          (F.submoduleOf (LinearMap.ker d')).map
            (Submodule.mkQ ((LinearMap.range d').submoduleOf (LinearMap.ker d'))) := by
  have hd' : ∀ z, d (T.symm z) = T.symm (d' z) := fun z => by
    apply T.injective
    rw [← hd, T.apply_symm_apply, T.apply_symm_apply]
  have hD' : ∀ z, D (T.symm z) = T.symm (D' z) := fun z => by
    apply T.injective
    rw [← hD, T.apply_symm_apply, T.apply_symm_apply]
  have hk : (LinearMap.ker d).map (T : V →ₗ[K] V) = LinearMap.ker d' := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hd, hx, map_zero]
    · intro hy
      exact ⟨T.symm y, by rw [hd', hy, map_zero], T.apply_symm_apply y⟩
  let f : ↥(LinearMap.ker d) ≃ₗ[K] ↥(LinearMap.ker d') := T.ofSubmodules _ _ hk
  have hf : ∀ x, (f x : V) = T x := fun x => rfl
  have hp : ((LinearMap.range d).submoduleOf (LinearMap.ker d)).map (f : _ →ₗ[K] _) =
      (LinearMap.range d').submoduleOf (LinearMap.ker d') := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu⟩ := hx
      exact ⟨T u, by rw [hd, hu]; rfl⟩
    · intro hy
      obtain ⟨u, hu⟩ := hy
      refine ⟨f.symm y, ⟨T.symm u, ?_⟩, f.apply_symm_apply y⟩
      rw [hd', hu]
      rfl
  refine ⟨Submodule.Quotient.equiv _ _ f hp, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    unfold inducedOnHomology
    by_cases h : (∀ z ∈ LinearMap.ker d, D z ∈ LinearMap.ker d) ∧
        ∀ z ∈ LinearMap.range d, D z ∈ LinearMap.range d
    · have h' := stable_of_conj T hd hD h
      rw [dif_pos h, dif_pos h']
      simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.equiv_apply]
      refine congrArg _ (Subtype.ext ?_)
      simp [hf, hD]
    · have h' : ¬((∀ z ∈ LinearMap.ker d', D' z ∈ LinearMap.ker d') ∧
          ∀ z ∈ LinearMap.range d', D' z ∈ LinearMap.range d') :=
        fun h' => h (stable_of_conj T.symm hd' hD' h')
      rw [dif_neg h, dif_neg h']
      simp
  · intro F hF
    have hF' : ∀ z, T z ∈ F ↔ z ∈ F := by
      intro z
      constructor
      · intro hz
        rw [← hF] at hz
        obtain ⟨u, hu, huz⟩ := hz
        rwa [← T.injective huz]
      · intro hz
        rw [← hF]
        exact ⟨z, hz, rfl⟩
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, (hF' x).2 hx, by simp [Submodule.Quotient.equiv_apply]⟩
    · rintro ⟨x', hx', rfl⟩
      refine ⟨_, ⟨f.symm x', ?_, rfl⟩, by simp [Submodule.Quotient.equiv_apply]⟩
      have : T (f.symm x' : V) ∈ F := by
        rw [← hf, f.apply_symm_apply]
        exact hx'
      exact (hF' _).1 this

end Subquotient

end Rasmussen
end KhovanovRozansky
