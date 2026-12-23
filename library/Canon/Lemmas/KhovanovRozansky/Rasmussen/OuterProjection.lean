import Canon.Lemmas.KhovanovRozansky.Rasmussen.InnerRegular

/-!
# The projection of Rasmussen's cube onto the cube of quotients

In a resolution `ε` of the closed braid of a word `w` the marks of the levels other than `0`
end the pieces of the braid itself, and the second entries of their Koszul pairs generate the
ideal `innerIdeal n w ε` of the polynomial ring on the marks; the marks of level `0` end the
`m` closing arcs. Reading the coefficients of an element of the cube of resolutions at the sets
of marks of level `0`, modulo the ideal of each resolution, is a surjection `proj` onto the cube
of quotients: the exterior algebras on the closing arcs over the quotients. It commutes with
the three differentials `d₊`, `d₋`, `d_v`, and its kernel is acyclic for `d₊`, because the
generators of the ideals form regular sequences.

## Main definitions

* `KhovanovRozansky.Rasmussen.outerMark`, `KhovanovRozansky.Rasmussen.outer`: the marks of
  level `0`.
* `KhovanovRozansky.Rasmussen.innerIdeal`: the ideal of a resolution.
* `KhovanovRozansky.Rasmussen.QuotientCubeSpace`, `KhovanovRozansky.Rasmussen.proj`: the cube
  of quotients and the projection onto it.
* `KhovanovRozansky.Rasmussen.dPlusQ`, `KhovanovRozansky.Rasmussen.dMinusQ`,
  `KhovanovRozansky.Rasmussen.dVertQ`: the three differentials of the cube of quotients.

## Main results

* `KhovanovRozansky.Rasmussen.proj_dPlus`, `KhovanovRozansky.Rasmussen.proj_dMinus`,
  `KhovanovRozansky.Rasmussen.proj_dVert`: the projection commutes with the differentials.
* `KhovanovRozansky.Rasmussen.proj_surjective`, `KhovanovRozansky.Rasmussen.proj_eq_zero_iff`:
  the projection is onto, and its kernel.
* `KhovanovRozansky.Rasmussen.exists_dPlus_eq_of_proj_eq_zero`: the kernel of the projection is
  acyclic for `d₊`.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MvPolynomial

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The mark of level `0` at a position, as an embedding of the positions into the marks. -/
def outerMark : Fin m ↪ Mark w :=
  ⟨fun s => toLex (0, s), fun s t h => by simpa using h⟩

/-- The mark of level `0` at the position `s`. -/
theorem outerMark_apply (s : Fin m) : outerMark w s = toLex (0, s) :=
  rfl

/-- A set of positions as a set of marks of level `0`. -/
def outer (J : Finset (Fin m)) : Finset (Mark w) :=
  J.map (outerMark w)

/-- The marks of a set of marks of level `0`. -/
theorem mem_outer {J : Finset (Fin m)} {r : Mark w} :
    r ∈ outer w J ↔ (ofLex r).1 = 0 ∧ (ofLex r).2 ∈ J := by
  unfold outer
  rw [Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, hs⟩
  · rintro ⟨h0, hs⟩
    exact ⟨(ofLex r).2, hs, by rw [outerMark_apply, ← h0]; rfl⟩

/-- A set of marks of level `0` has as many elements as its set of positions. -/
theorem card_outer (J : Finset (Fin m)) : (outer w J).card = J.card :=
  Finset.card_map _

/-- Adding a mark of level `0` adds its position. -/
theorem insert_outer (s : Fin m) (J : Finset (Fin m)) :
    insert (outerMark w s) (outer w J) = outer w (insert s J) := by
  classical
  unfold outer
  rw [Finset.map_insert]

/-- Removing a mark of level `0` removes its position. -/
theorem erase_outer (s : Fin m) (J : Finset (Fin m)) :
    (outer w J).erase (outerMark w s) = outer w (J.erase s) := by
  classical
  unfold outer
  rw [Finset.map_erase]

/-- A set of marks is disjoint from the marks of the levels other than `0` exactly when it is a
set of marks of level `0`. -/
theorem disjoint_filter_ne_zero_iff {K : Finset (Mark w)} :
    Disjoint K (Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0) ↔
      ∃ J : Finset (Fin m), K = outer w J := by
  classical
  constructor
  · intro h
    refine ⟨K.image fun r => (ofLex r).2, ?_⟩
    ext r
    rw [mem_outer, Finset.mem_image]
    constructor
    · intro hr
      refine ⟨?_, r, hr, rfl⟩
      by_contra h0
      exact Finset.disjoint_left.1 h hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    · rintro ⟨h0, r', hr', h2⟩
      have : r = r' := by
        have h0' : (ofLex r').1 = 0 := by
          by_contra h0'
          exact Finset.disjoint_left.1 h hr' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0'⟩)
        apply ofLex.injective
        exact Prod.ext (h0.trans h0'.symm) h2.symm
      rw [this]
      exact hr'
  · rintro ⟨J, rfl⟩
    rw [Finset.disjoint_left]
    intro r hr hr'
    exact (Finset.mem_filter.1 hr').2 (mem_outer w |>.1 hr).1

/-- The Koszul sign of a mark of level `0` in a set of marks of level `0` is the sign of its
position. -/
theorem koszulSign_outer {A : Type*} [CommRing A] (s : Fin m) (J : Finset (Fin m)) :
    (koszulSign (outerMark w s) (outer w J) : A) = koszulSign s J := by
  classical
  unfold koszulSign
  congr 1
  have : (outer w J).filter (· < outerMark w s) = (J.filter (· < s)).map (outerMark w) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_map, outer]
    constructor
    · rintro ⟨⟨s', hs', rfl⟩, hlt⟩
      refine ⟨s', ⟨hs', ?_⟩, rfl⟩
      simpa [outerMark_apply, Prod.Lex.toLex_lt_toLex] using hlt
    · rintro ⟨s', ⟨hs', hlt⟩, rfl⟩
      refine ⟨⟨s', hs', rfl⟩, ?_⟩
      simpa [outerMark_apply, Prod.Lex.toLex_lt_toLex] using hlt
  rw [this, Finset.card_map]

/-- A mark of a level other than `0` is not in a set of marks of level `0`. -/
theorem notMem_outer_of_ne_zero {r : Mark w} (h : (ofLex r).1 ≠ 0) (J : Finset (Fin m)) :
    r ∉ outer w J :=
  fun hr => h ((mem_outer w).1 hr).1

/-- The marks outside a set of marks of level `0`: the marks of level `0` at the other
positions, and the marks of the other levels. -/
theorem compl_outer (J : Finset (Fin m)) :
    (outer w J)ᶜ = Jᶜ.map (outerMark w) ∪ Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0 := by
  classical
  ext r
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← outer, mem_outer, mem_outer]
  simp only [Finset.mem_compl]
  tauto

/-- The ideal of a resolution of the closed braid: the ideal of the polynomial ring on the marks
generated by the second entries of the Koszul pairs of the marks of the levels other than `0`.
The quotient by it is the ring of the resolution: the tensor product of the bimodules of the
letters. -/
noncomputable def innerIdeal (ε : Fin w.length → Bool) : Ideal (MvPolynomial (Mark w) ℚ) :=
  Ideal.span ((fun r => (rowPair n w X ε r).2) '' {r | (ofLex r).1 ≠ 0})

/-- The second entry of the Koszul pair of a mark of a level other than `0` lies in the ideal of
the resolution. -/
theorem rowPair_snd_mem_innerIdeal (ε : Fin w.length → Bool) {r : Mark w}
    (h : (ofLex r).1 ≠ 0) : (rowPair n w X ε r).2 ∈ innerIdeal n w ε :=
  Ideal.subset_span ⟨r, h, rfl⟩

/-- Modulo the ideal of the resolution, the coefficient of `d₊ z` at a set of marks of level `0`
is the contraction, with the second entries of the Koszul pairs of the closing arcs, of the
coefficients of `z` at the sets of marks of level `0`. -/
theorem dPlus_outer_sub_mem (ε : Fin w.length → Bool)
    (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) (J : Finset (Fin m)) :
    dPlus n w X z ε (outer w J) - ∑ s ∈ Jᶜ, koszulSign s J *
        (rowPair n w X ε (outerMark w s)).2 * z ε (outer w (insert s J)) ∈ innerIdeal n w ε := by
  classical
  have h1 : dPlus n w X z ε (outer w J) = ∑ r ∈ (outer w J)ᶜ,
      koszulSign r (outer w J) * (rowPair n w X ε r).2 * z ε (insert r (outer w J)) :=
    contract_coeff _ _ _
  have hdisj : Disjoint (Jᶜ.map (outerMark w))
      (Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    exact (Finset.mem_filter.1 hr').2 ((mem_outer w).1 hr).1
  rw [h1, compl_outer, Finset.sum_union hdisj, Finset.sum_map]
  have h2 : ∀ s ∈ Jᶜ, koszulSign (outerMark w s) (outer w J) *
      (rowPair n w X ε (outerMark w s)).2 * z ε (insert (outerMark w s) (outer w J)) =
      koszulSign s J * (rowPair n w X ε (outerMark w s)).2 * z ε (outer w (insert s J)) :=
    fun s _ => by rw [koszulSign_outer, insert_outer]
  rw [Finset.sum_congr rfl h2, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun r hr => ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (rowPair_snd_mem_innerIdeal n w ε (Finset.mem_filter.1 hr).2))

/-- The coefficient of `d₋ z` at a set of marks of level `0` is the exterior product, with the
first entries of the Koszul pairs of the closing arcs, of the coefficients of `z` at the sets of
marks of level `0`. -/
theorem dMinus_outer {A : Type*} [CommRing A] (x : Mark w → A) (ε : Fin w.length → Bool)
    (z : CubeSpace w A) (J : Finset (Fin m)) :
    dMinus n w x z ε (outer w J) = ∑ s ∈ J, koszulSign s J *
      (rowPair n w x ε (outerMark w s)).1 * z ε (outer w (J.erase s)) := by
  classical
  have h1 : dMinus n w x z ε (outer w J) = ∑ r ∈ outer w J,
      koszulSign r (outer w J) * (rowPair n w x ε r).1 * z ε ((outer w J).erase r) := by
    simp [dMinus, wedge]
  rw [h1, outer, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← outer, koszulSign_outer, erase_outer]

/-- The coefficient of `d_v z` at a set of marks of level `0`: the map of a crossing multiplies
by `chiFactor` when its letter is the inverse of a generator and leaves the coefficient as it is
when the letter is a generator. -/
theorem dVert_outer {A : Type*} [CommRing A] (x : Mark w → A) (ε : Fin w.length → Bool)
    (z : CubeSpace w A) (J : Finset (Fin m)) :
    dVert w x z ε (outer w J) = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1) ^ (J.card + (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) *
          (if (w.get j).2 then 1 else chiFactor w x j)) *
          z (Function.update ε j (w.get j).2) (outer w J)
      else 0 := by
  classical
  have h1 : dVert w x z ε (outer w J) = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1) ^ ((outer w J).card +
            (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) *
          (if decide (secondMark w j ∈ outer w J) = (w.get j).2 then chiFactor w x j else 1)) *
          z (Function.update ε j (w.get j).2) (outer w J)
      else 0 := by
    simp only [dVert, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [coeff]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : secondMark w j ∉ outer w J :=
    notMem_outer_of_ne_zero w (by simp [secondMark, below]) J
  rw [card_outer, decide_eq_false hs]
  cases (w.get j).2 <;> simp

/-- The map of the `j`-th crossing takes the ideal of its source resolution into the ideal of
its target resolution: the multiplication by `chiFactor` when the letter is the inverse of a
generator, the identity when it is a generator. -/
theorem edge_mul_mem_innerIdeal (ε : Fin w.length → Bool) (j : Fin w.length)
    {p : MvPolynomial (Mark w) ℚ}
    (hp : p ∈ innerIdeal n w (Function.update ε j (w.get j).2)) :
    (if (w.get j).2 then 1 else chiFactor w X j) * p ∈ innerIdeal n w ε := by
  classical
  unfold innerIdeal at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨j', s, rfl⟩ := exists_eq_below_of_ne_zero w hr
    have hmem := rowPair_snd_mem_innerIdeal n w ε hr
    beta_reduce
    by_cases hcase : j' = j ∧ s = rightPos (w.get j).1
    · obtain ⟨rfl, rfl⟩ := hcase
      rw [rowPair_below_snd] at hmem ⊢
      rw [if_neg (leftPos_ne_rightPos _).symm, if_pos rfl] at hmem ⊢
      rw [Function.update_self]
      have hchi : chiFactor w (X : Mark w → MvPolynomial (Mark w) ℚ) j' =
          X (above w j' (leftPos (w.get j').1)) - X (below w j' (rightPos (w.get j').1)) := rfl
      rw [hchi]
      cases hw : (w.get j').2 <;> cases he : ε j' <;> simp only [he, if_true, if_false,
        Bool.false_eq_true, one_mul] at hmem ⊢
      · exact Ideal.mul_mem_left _ _ hmem
      · exact hmem
      · exact Ideal.mul_mem_left _ _ hmem
      · exact hmem
    · have h1 : (rowPair n w X (Function.update ε j (w.get j).2) (below w j' s)).2 =
          (rowPair n w (X : Mark w → MvPolynomial (Mark w) ℚ) ε (below w j' s)).2 := by
        rw [rowPair_below_snd, rowPair_below_snd]
        by_cases hj : j' = j
        · subst hj
          have hs : s ≠ rightPos (w.get j').1 := fun h => hcase ⟨rfl, h⟩
          simp only [if_neg hs]
        · rw [Function.update_of_ne hj]
      rw [h1]
      exact Ideal.mul_mem_left _ _ hmem
  · rw [mul_zero]
    exact zero_mem _
  · intro p q _ _ hp hq
    rw [mul_add]
    exact add_mem hp hq
  · intro c p _ hp
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hp

/-- The positions of the marks of a set of marks of level `0`. -/
theorem image_snd_outer (J : Finset (Fin m)) :
    (outer w J).image (fun r : Mark w => (ofLex r).2) = J := by
  classical
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ((mem_outer w).1 hr).2
  · intro hs
    exact ⟨outerMark w s, (mem_outer w).2 ⟨rfl, hs⟩, rfl⟩

/-- The space of the cube of quotients of the closed braid of `w`: for every resolution `ε`, the
exterior algebra on the `m` closing arcs over the quotient of the polynomial ring on the marks
by the ideal of the resolution, written by its coefficients at the sets of positions. -/
abbrev QuotientCubeSpace : Type :=
  ∀ ε : Fin w.length → Bool, Finset (Fin m) → MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε

/-- The cube of quotients is an additive group: the instance is recorded so that it is found
in one step for the submodules of the cube and their quotients. -/
noncomputable instance QuotientCubeSpace.instAddCommGroup :
    AddCommGroup (QuotientCubeSpace n w) :=
  Pi.addCommGroup

/-- The projection of the cube of resolutions onto the cube of quotients: the classes of the
coefficients at the sets of marks of level `0`. -/
noncomputable def proj : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[MvPolynomial (Mark w) ℚ]
    QuotientCubeSpace n w :=
  LinearMap.pi fun ε => LinearMap.pi fun J =>
    (innerIdeal n w ε).mkQ ∘ₗ coeff w ε (outer w J)

/-- The coefficients of a projection. -/
theorem proj_apply (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) (ε : Fin w.length → Bool)
    (J : Finset (Fin m)) :
    proj n w z ε J = Ideal.Quotient.mk (innerIdeal n w ε) (z ε (outer w J)) :=
  rfl

/-- The projection onto the cube of quotients is surjective. -/
theorem proj_surjective : Function.Surjective (proj n w) := by
  classical
  intro y
  refine ⟨fun ε K => Quotient.out (y ε (K.image fun r : Mark w => (ofLex r).2)), ?_⟩
  funext ε J
  rw [proj_apply, image_snd_outer]
  exact Quotient.out_eq _

/-- The kernel of the projection onto the cube of quotients: in every resolution, the
coefficients at the sets of marks of level `0` lie in the ideal of the resolution. -/
theorem proj_eq_zero_iff {z : CubeSpace w (MvPolynomial (Mark w) ℚ)} :
    proj n w z = 0 ↔ ∀ ε : Fin w.length → Bool,
      z ε ∈ kerProj (Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0) (innerIdeal n w ε) := by
  constructor
  · intro h ε K hK
    obtain ⟨J, rfl⟩ := (disjoint_filter_ne_zero_iff w).1 hK
    have := congrFun (congrFun h ε) J
    rwa [proj_apply, Pi.zero_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
  · intro h
    funext ε J
    rw [proj_apply, Pi.zero_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h ε _ ((disjoint_filter_ne_zero_iff w).2 ⟨J, rfl⟩)

/-- The differential `d₊` of the cube of quotients: in every resolution, the contraction with
the classes of the second entries of the Koszul pairs of the closing arcs. -/
noncomputable def dPlusQ : QuotientCubeSpace n w →ₗ[MvPolynomial (Mark w) ℚ]
    QuotientCubeSpace n w :=
  LinearMap.pi fun ε => ((contract fun s : Fin m => Ideal.Quotient.mk (innerIdeal n w ε)
    (rowPair n w X ε (outerMark w s)).2).restrictScalars (MvPolynomial (Mark w) ℚ)) ∘ₗ
      LinearMap.proj ε

/-- The differential `d₋` of the cube of quotients: in every resolution, the exterior
multiplication by the classes of the first entries of the Koszul pairs of the closing arcs. -/
noncomputable def dMinusQ : QuotientCubeSpace n w →ₗ[MvPolynomial (Mark w) ℚ]
    QuotientCubeSpace n w :=
  LinearMap.pi fun ε => ((wedge fun s : Fin m => Ideal.Quotient.mk (innerIdeal n w ε)
    (rowPair n w X ε (outerMark w s)).1).restrictScalars (MvPolynomial (Mark w) ℚ)) ∘ₗ
      LinearMap.proj ε

/-- The class of a Koszul sign is the Koszul sign. -/
theorem mk_koszulSign {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A] (I : Ideal A)
    (r : ι) (J : Finset ι) :
    Ideal.Quotient.mk I (koszulSign r J : A) = koszulSign r J := by
  simp [koszulSign]

/-- The coefficients of `d₊` on the cube of quotients. -/
theorem dPlusQ_apply (y : QuotientCubeSpace n w) (ε : Fin w.length → Bool) (J : Finset (Fin m)) :
    dPlusQ n w y ε J = ∑ s ∈ Jᶜ, koszulSign s J *
      Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).2 *
        y ε (insert s J) :=
  contract_coeff _ _ _

/-- The coefficients of `d₋` on the cube of quotients. -/
theorem dMinusQ_apply (y : QuotientCubeSpace n w) (ε : Fin w.length → Bool)
    (J : Finset (Fin m)) :
    dMinusQ n w y ε J = ∑ s ∈ J, koszulSign s J *
      Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).1 *
        y ε (J.erase s) := by
  simp [dMinusQ, wedge]

/-- The projection onto the cube of quotients commutes with `d₊`. -/
theorem proj_dPlus (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    proj n w (dPlus n w X z) = dPlusQ n w (proj n w z) := by
  funext ε J
  rw [dPlusQ_apply, proj_apply]
  simp only [proj_apply, ← mk_koszulSign (innerIdeal n w ε), ← map_mul, ← map_sum]
  rw [Ideal.Quotient.eq]
  exact dPlus_outer_sub_mem n w ε z J

/-- The projection onto the cube of quotients commutes with `d₋`. -/
theorem proj_dMinus (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    proj n w (dMinus n w X z) = dMinusQ n w (proj n w z) := by
  funext ε J
  rw [dMinusQ_apply, proj_apply, dMinus_outer]
  simp only [proj_apply, ← mk_koszulSign (innerIdeal n w ε), ← map_mul, ← map_sum]

/-- The map of the `j`-th crossing between the quotients of the resolutions: from the quotient
of the resolution in which the crossing takes the value of its letter to the quotient of `ε`,
the multiplication by `chiFactor` when the letter is the inverse of a generator and the map
induced by the identity when it is a generator. -/
noncomputable def edgeMap (ε : Fin w.length → Bool) (j : Fin w.length) :
    (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w (Function.update ε j (w.get j).2))
      →ₗ[MvPolynomial (Mark w) ℚ] MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε :=
  Submodule.liftQ _ ((if (w.get j).2 then 1 else chiFactor w X j : MvPolynomial (Mark w) ℚ) •
    Submodule.mkQ (innerIdeal n w ε)) fun p hp => by
      rw [LinearMap.mem_ker, LinearMap.smul_apply, Submodule.mkQ_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact edge_mul_mem_innerIdeal n w ε j hp

/-- The map of a crossing between the quotients, on the class of a polynomial. -/
theorem edgeMap_mk (ε : Fin w.length → Bool) (j : Fin w.length) (p : MvPolynomial (Mark w) ℚ) :
    edgeMap n w ε j (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk (innerIdeal n w ε)
      ((if (w.get j).2 then 1 else chiFactor w X j) * p) :=
  rfl

/-- The differential `d_v` of the cube of quotients: the signed sum over the crossings of the
maps between the quotients of the two resolutions of a crossing. The sign is `(-1)^(c + e)`,
with `c` the number of elements of the set of positions and `e` the number of wide edges at
the crossings before `j`. -/
noncomputable def dVertQ : QuotientCubeSpace n w →ₗ[MvPolynomial (Mark w) ℚ]
    QuotientCubeSpace n w :=
  LinearMap.pi fun ε => LinearMap.pi fun J => ∑ j : Fin w.length,
    if ε j = !(w.get j).2 then
      ((-1 : MvPolynomial (Mark w) ℚ) ^ (J.card +
          (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card)) •
        (edgeMap n w ε j ∘ₗ LinearMap.proj J ∘ₗ
          LinearMap.proj (Function.update ε j (w.get j).2))
    else 0

/-- The coefficients of `d_v` on the cube of quotients. -/
theorem dVertQ_apply (y : QuotientCubeSpace n w) (ε : Fin w.length → Bool)
    (J : Finset (Fin m)) :
    dVertQ n w y ε J = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1 : MvPolynomial (Mark w) ℚ) ^ (J.card +
            (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card)) •
          edgeMap n w ε j (y (Function.update ε j (w.get j).2) J)
      else 0 := by
  simp only [dVertQ, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The projection onto the cube of quotients commutes with `d_v`. -/
theorem proj_dVert (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    proj n w (dVert w X z) = dVertQ n w (proj n w z) := by
  funext ε J
  rw [dVertQ_apply, proj_apply, dVert_outer, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h, if_pos h, proj_apply, edgeMap_mk, mul_assoc]
    exact Submodule.Quotient.mk_smul (innerIdeal n w ε)
      ((-1 : MvPolynomial (Mark w) ℚ) ^ (J.card +
        (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card)) _
  · rw [if_neg h, if_neg h, map_zero]

/-- In every resolution, `d₊` is the contraction with the second entries of the Koszul pairs. -/
theorem dPlus_eq_contract {A : Type*} [CommRing A] (x : Mark w → A)
    (z : CubeSpace w A) (ε : Fin w.length → Bool) :
    dPlus n w x z ε = contract (fun r => (rowPair n w x ε r).2) (z ε) :=
  rfl

/-- `d₊` squares to zero. -/
theorem dPlus_dPlus {A : Type*} [CommRing A] (x : Mark w → A) (z : CubeSpace w A) :
    dPlus n w x (dPlus n w x z) = 0 := by
  funext ε
  rw [dPlus_eq_contract, dPlus_eq_contract, contract_contract]
  rfl

/-- A cycle of `d₊` in the kernel of the projection onto the cube of quotients is the image
under `d₊` of an element of the kernel. -/
theorem exists_dPlus_eq_of_proj_eq_zero {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : proj n w z = 0) (hd : dPlus n w X z = 0) :
    ∃ u : CubeSpace w (MvPolynomial (Mark w) ℚ), proj n w u = 0 ∧ dPlus n w X u = z := by
  have h : ∀ ε : Fin w.length → Bool, ∃ u : Finset (Mark w) → MvPolynomial (Mark w) ℚ,
      u ∈ kerProj (Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0) (innerIdeal n w ε) ∧
        contract (fun r => (rowPair n w X ε r).2) u = z ε := fun ε =>
    exists_contract_eq_of_mem_kerProj_inner n w ε ((proj_eq_zero_iff n w).1 hz ε)
      (by rw [← dPlus_eq_contract, hd]; rfl)
  choose u hu hud using h
  exact ⟨u, (proj_eq_zero_iff n w).2 hu, funext fun ε => by rw [dPlus_eq_contract, hud]⟩

end Rasmussen
end KhovanovRozansky
