import Canon.Lemmas.KhovanovRozansky.SlTwoKhovanov
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Algebra.GradedEulerChar

/-!
# The Euler characteristic of the link homology of Khovanov and Rozansky for `n = 2`

The link homology of Khovanov and Rozansky for `n = 2` of an oriented link diagram `D`, in the
bidegree `(i, j)`, is the rational Khovanov homology of the mirror image in the bidegree
`(i, -j)`; the graded Euler characteristic of Khovanov homology is the unnormalized Jones
polynomial; and the unnormalized Jones polynomial of the mirror image is that of the diagram with
`q` replaced by `q⁻¹`.  Hence the graded Euler characteristic of the link homology for `n = 2` is
the unnormalized Jones polynomial of the diagram.

* `LinkPoly.invert_unnormalizedJones_mirror`: the unnormalized Jones polynomial of the mirror
  image.
* `Module.gradedEulerChar_eq_sum_T`: the graded Euler characteristic of a family of spaces that
  is of dimension one in the bidegrees `(0, j)`, for `j` in a finite set, and zero elsewhere.
* `KhovanovRozansky.gradedEulerChar_linkHomology_eq_unnormalizedJones`: the graded Euler
  characteristic of the link homology for `n = 2`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Substituting `-q` for the variable of a Laurent polynomial with its variable inverted, and
then inverting `q`, is the substitution of `-q` for the variable. -/
theorem invert_eval₂_invert (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) (p : ℤ[T;T⁻¹]) :
    invert (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (invert p)) =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u p := by
  have hmap :
      Units.map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) u = u⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    apply Units.ext
    rw [Units.val_mul, Units.coe_map, hu]
    change invert (-T 1) * -T 1 = 1
    rw [map_neg, invert_T, neg_mul_neg, ← T_add]
    rfl
  have hz : ∀ k : ℤ, invert ((u ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((u ^ (-k) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    intro k
    have := congrArg (fun v : ℤ[T;T⁻¹]ˣ => (v ^ k).val) hmap
    simp only [← map_zpow, Units.coe_map, inv_zpow'] at this
    exact this
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, map_mul, hz, neg_neg]
    congr 1
    simp

/-- The unnormalized Jones polynomial of the mirror image, for an orientation with the same
directions as an orientation `o` of the diagram, is the unnormalized Jones polynomial of the
diagram for `o` with `q` replaced by `q⁻¹`. -/
theorem invert_unnormalizedJones_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) : invert (unnormalizedJones D.mirror o') = unnormalizedJones D o := by
  by_cases h0 : 0 < D.numCrossings ∨ 0 < D.loops
  · have hu : (((-(isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = -T 1 := by
      rw [Units.val_neg, IsUnit.unit_spec]
    rw [unnormalizedJones_eq_mul_eval₂_jones D.mirror o' h0 _ hu,
      unnormalizedJones_eq_mul_eval₂_jones D o h0 _ hu, jones_mirror D o o' h, map_mul,
      invert_eval₂_invert _ hu, map_add, invert_T, invert_T, neg_neg, add_comm]
  · rw [not_or, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_not, not_not] at h0
    rw [unnormalizedJones_eq_one D.mirror o' h0.1 h0.2, unnormalizedJones_eq_one D o h0.1 h0.2,
      map_one]

end LinkPoly

namespace Module

open LaurentPolynomial

/-- The graded Euler characteristic of a family of modules `H i j` that has rank one in the
bidegrees `(0, j)` with `j` in a finite set `S`, and rank zero in all the others, is the sum of
the monomials `q ^ j` over `j` in `S`. -/
theorem gradedEulerChar_eq_sum_T {k : Type*} [Semiring k] (H : ℤ → ℤ → Type*)
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)] (S : Finset ℤ)
    (h : ∀ i j, Module.finrank k (H i j) = if i = 0 ∧ j ∈ S then 1 else 0) :
    Module.gradedEulerChar k H = ∑ j ∈ S, (T j : ℤ[T;T⁻¹]) := by
  unfold Module.gradedEulerChar
  rw [finsum_eq_sum_of_support_subset (s := S.map ⟨fun j => ((0 : ℤ), j), fun a b hab => by
    simpa using hab⟩)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    show AddMonoidAlgebra.single j ((((0 : ℤ).negOnePow : ℤˣ) : ℤ) *
      (Module.finrank k (H 0 j) : ℤ)) = T j
    rw [h 0 j, if_pos ⟨rfl, hj⟩]
    have h1 : (((0 : ℤ).negOnePow : ℤˣ) : ℤ) * ((1 : ℕ) : ℤ) = 1 := by simp
    rw [h1]
    rfl
  · intro p hp
    rw [Function.mem_support] at hp
    rw [Finset.coe_map, Set.mem_image]
    by_contra hne
    apply hp
    rw [h p.1 p.2, if_neg, Nat.cast_zero, mul_zero, AddMonoidAlgebra.single_zero]
    rintro ⟨h1, h2⟩
    exact hne ⟨p.2, h2, Prod.ext h1.symm rfl⟩

end Module

namespace KhovanovRozansky

open LaurentPolynomial

/-- **The Euler characteristic of the link homology for `n = 2`.**  For every oriented link
diagram `D` the graded Euler characteristic `∑ (-1) ^ i * q ^ j * dim H₂^{i,j}(D)` of the link
homology of Khovanov and Rozansky for `n = 2` is the unnormalized Jones polynomial of `D`. -/
theorem gradedEulerChar_linkHomology_eq_unnormalizedJones (D : Diagram.PD) (o : D.Orientation) :
    Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology 2 D o i j) =
      LinkPoly.unnormalizedJones D o := by
  set o' : D.mirror.Orientation := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ with ho'
  rw [← LinkPoly.invert_unnormalizedJones_mirror D o o' rfl,
    ← KhovanovB.finsum_negOnePow_finrank_homology_eq_unnormalizedJones ℚ D.mirror.isPlanar o']
  unfold Module.gradedEulerChar
  have h1 := AddEquiv.map_finsum (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toAddEquiv
    fun p : ℤ × ℤ => ((p.1.negOnePow : ℤ) *
      (Module.finrank ℚ (KhovanovB.homology ℚ D.mirror o' p.1 p.2) : ℤ)) • (T p.2 : ℤ[T;T⁻¹])
  refine Eq.trans ?_ h1.symm
  rw [← finsum_comp_equiv ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ))]
  refine finsum_congr fun p => ?_
  have he := nonempty_linkHomology_linearEquiv_homology_mirror D o D.isPlanar p.1 (-p.2)
  rw [neg_neg] at he
  obtain ⟨e⟩ := he
  show AddMonoidAlgebra.single (-p.2) ((p.1.negOnePow : ℤ) *
      (Module.finrank ℚ (linkHomology 2 D o p.1 (-p.2)) : ℤ)) =
    invert (((p.1.negOnePow : ℤ) *
      (Module.finrank ℚ (KhovanovB.homology ℚ D.mirror o' p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]))
  rw [e.finrank_eq, map_zsmul, invert_T, zsmul_eq_mul, ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]),
    ← single_eq_C_mul_T, Int.cast_id]

end KhovanovRozansky
