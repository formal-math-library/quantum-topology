/-
Linking numbers in the 3-sphere, the determinant of the linking matrix of a framed link and the
values of its linking form: components that bound a disc, isotopies, the algebra of a slide.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicLinking
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The determinant of the linking matrix and the values of the linking form

The linking matrix of a framed link in the 3-sphere has the framings on the diagonal and the
linking numbers off the diagonal.  Its determinant is, up to sign, the order of the first homology
group of the 3-manifold obtained by surgery on the link (zero if the group is infinite), and so
its absolute value cannot change under the moves of the Kirby calculus.  The same holds for the
values of the linking form of that manifold, read off the matrix `A` as the numbers `yᵀ A y`
modulo `1` for the rational vectors `y` with `A y` integral; they see more than the determinant,
for instance the sign of a framing.  This file proves the parts of this that do not involve band
sums.

## Main definitions and results

* `Knot.linkingIntegral_eq_zero_of_disc`: a closed curve of `ℝ³` that bounds a disc missing another
  closed curve has Gauss linking integral zero with it.
* `Knot.Link.linkingNumber_eq_zero_of_disc`, `Knot.Link.sphereLinkingNumber_eq_zero_of_disc`: in
  `ℝ³` and in the 3-sphere, a component of a link that bounds a disc missing another component has
  linking number zero with it.
* `Matrix.linkingFormValues`: the values of the linking form of an integer matrix; they do not
  change under a congruence by a matrix invertible over the integers
  (`Matrix.linkingFormValues_eq_of_congr`), under a relabelling
  (`Matrix.linkingFormValues_submatrix`) and when a block `±1` is added
  (`Matrix.linkingFormValues_fromBlocks`).
* `Knot.IntFramedLink.IsotopicB.exists_linkingMatrix_eq`: the linking matrices of isotopic framed
  links of the 3-sphere, whose components may be relabelled and reversed, differ by a permutation
  and by signs; so they have the same determinant
  (`Knot.IntFramedLink.IsotopicB.det_linkingMatrix_eq`) and the same values of the linking form
  (`Knot.IntFramedLink.IsotopicB.linkingFormValues_linkingMatrix_eq`).
* `Knot.Link.exists_submatrix_linkingMatrix_eq_fromBlocks`: adding to a framed link a component
  that has linking number zero with all the others adds a block to the linking matrix; this
  multiplies the determinant by the framing of the new component
  (`Knot.Link.det_linkingMatrix_eq_mul_of_forall_eq_zero`) and, for the framings `±1`, keeps the
  values of the linking form (`Knot.Link.linkingFormValues_linkingMatrix_of_forall_eq_zero`).
* `Matrix.eq_mul_mul_transpose_of_slide`: the change of a symmetric matrix under a slide (the row
  and the column `i` become `±` themselves `±` the row and the column `j`) is a congruence; it
  does not change the determinant (`Matrix.det_eq_of_slide`) nor, for integer matrices, the values
  of the linking form (`Matrix.linkingFormValues_eq_of_slide`).

Nothing here depends on the definitions of the Kirby moves, so that the results can be used to
test them.
-/

open scoped unitInterval Manifold ContDiff EuclideanSpace
open Metric

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommRing R]

/-- **A symmetric matrix after a slide is congruent to the matrix before it.**  Let `A` and `B`
be symmetric matrices, `i ≠ j` two indices and `s`, `t` two signs.  If `B` agrees with `A` off
the row and the column `i`, its row `i` is `s` times the row `i` of `A` plus `t` times the row
`j` of `A`, and `B i i = A i i + A j j + 2 s t A i j`, then `B = M A Mᵀ` for the matrix
`M = transvection i j t * diagonal d`, where `d` is `s` at `i` and `1` elsewhere: first the row
and the column `i` are multiplied by `s`, then `t` times the row and the column `j` are added to
them. -/
theorem eq_mul_mul_transpose_of_slide {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm)
    {i j : ι} (hij : i ≠ j) {s t : R} (hs : s * s = 1) (ht : t * t = 1)
    (h0 : ∀ k l, k ≠ i → l ≠ i → B k l = A k l)
    (h1 : ∀ k, k ≠ i → B i k = s * A i k + t * A j k)
    (h2 : B i i = A i i + A j j + 2 * (s * t * A i j)) :
    B = transvection i j t * diagonal (Function.update 1 i s) * A *
      (transvection i j t * diagonal (Function.update 1 i s))ᵀ := by
  set d : ι → R := Function.update 1 i s with hd
  have hdi : d i = s := by rw [hd, Function.update_self]
  have hdk : ∀ k, k ≠ i → d k = 1 := fun k hk => by rw [hd, Function.update_of_ne hk]; rfl
  have hA₁ : ∀ k l, (diagonal d * A * diagonal d) k l = d k * A k l * d l := fun k l => by
    rw [mul_diagonal, diagonal_mul]
  have hji : A j i = A i j := hA.apply i j
  have hT : (transvection i j t)ᵀ = transvection j i t := by
    rw [transvection, transvection, transpose_add, transpose_one, transpose_single]
  rw [transpose_mul, diagonal_transpose, hT, ← Matrix.mul_assoc,
    Matrix.mul_assoc (transvection i j t), Matrix.mul_assoc (transvection i j t)]
  ext k l
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply]
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst hk hl
    simp only [Matrix.mul_apply, Matrix.single_apply, hA₁]
    simp [hdi, hdk j (Ne.symm hij)]
    linear_combination h2 - A l l * hs - A j j * ht - t * s * hji
  · subst hk
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hl, hA₁, hdi, hdk l hl,
      hdk j (Ne.symm hij), h1 l hl]
  · subst hl
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hk, hA₁, hdi, hdk k hk,
      hdk j (Ne.symm hij)]
    rw [← hB.apply k l, h1 k hk, hA.apply k l, hA.apply k j]
    ring
  · simp [Matrix.mul_apply, Ne.symm hk, Ne.symm hl, hA₁, hdk k hk, hdk l hl, h0 k l hk hl]

/-- **The determinant of a symmetric matrix after a slide.**  Under the hypotheses of
`Matrix.eq_mul_mul_transpose_of_slide` the matrices `B` and `A` have the same determinant: `B` is
`M A Mᵀ` for a matrix `M` of determinant `s`. -/
theorem det_eq_of_slide {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm) {i j : ι}
    (hij : i ≠ j) {s t : R} (hs : s * s = 1) (ht : t * t = 1)
    (h0 : ∀ k l, k ≠ i → l ≠ i → B k l = A k l)
    (h1 : ∀ k, k ≠ i → B i k = s * A i k + t * A j k)
    (h2 : B i i = A i i + A j j + 2 * (s * t * A i j)) : B.det = A.det := by
  have hprod : ∏ k, Function.update (1 : ι → R) i s k = s := by
    rw [Finset.prod_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk]; rfl)
      (fun h => absurd (Finset.mem_univ i) h), Function.update_self]
  rw [eq_mul_mul_transpose_of_slide hA hB hij hs ht h0 h1 h2, det_mul, det_mul, det_transpose,
    det_mul, det_transvection_of_ne _ _ hij, det_diagonal, hprod]
  linear_combination A.det * hs

/-! ### The values of the linking form of an integer matrix -/

/-- The values of the quadratic form of a square integer matrix `A` on its dual lattice, up to
integers: the set of the rational numbers `r` for which there are a rational vector `y` with
integral image `A y` and an integer `k` such that `yᵀ A y = r + k`.  For the linking matrix of a
framed link with nonzero determinant these are, up to the sign convention for the linking form,
the values `λ(x, x)` of the linking form of the manifold obtained by surgery, as rational numbers
modulo `1`. -/
def linkingFormValues (A : Matrix ι ι ℤ) : Set ℚ :=
  {r | ∃ y : ι → ℚ, (∀ i, ∃ k : ℤ, (A.map (Int.cast : ℤ → ℚ) *ᵥ y) i = k) ∧
    ∃ k : ℤ, y ⬝ᵥ (A.map (Int.cast : ℤ → ℚ) *ᵥ y) = r + k}

omit [DecidableEq ι] in
/-- Membership in the set of the values of the linking form, unfolded. -/
theorem mem_linkingFormValues {A : Matrix ι ι ℤ} {r : ℚ} :
    r ∈ A.linkingFormValues ↔ ∃ y : ι → ℚ,
      (∀ i, ∃ k : ℤ, (A.map (Int.cast : ℤ → ℚ) *ᵥ y) i = k) ∧
        ∃ k : ℤ, y ⬝ᵥ (A.map (Int.cast : ℤ → ℚ) *ᵥ y) = r + k :=
  Iff.rfl

/-- The values of the linking form of `A` are values of the linking form of every matrix
`B = M A Mᵀ` with `M` an integer matrix that has an integer left inverse. -/
theorem linkingFormValues_subset_of_congr {A B M N : Matrix ι ι ℤ} (hB : B = M * A * Mᵀ)
    (hNM : N * M = 1) : A.linkingFormValues ⊆ B.linkingFormValues := by
  rintro r ⟨y, hy, k, hk⟩
  have hB' : B.map (Int.cast : ℤ → ℚ) =
      M.map (Int.cast : ℤ → ℚ) * A.map (Int.cast : ℤ → ℚ) * (M.map (Int.cast : ℤ → ℚ))ᵀ := by
    rw [hB]
    exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      (congrArg₂ (· * ·) (Matrix.map_mul (f := Int.castRingHom ℚ)) Matrix.transpose_map)
  have hNM' : N.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ) = 1 := by
    have h := (Matrix.map_mul (L := N) (M := M) (f := Int.castRingHom ℚ)).symm
    rw [hNM] at h
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))
  have e : B.map (Int.cast : ℤ → ℚ) *ᵥ ((N.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ y) =
      M.map (Int.cast : ℤ → ℚ) *ᵥ (A.map (Int.cast : ℤ → ℚ) *ᵥ y) := by
    rw [hB', Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul, hNM',
      Matrix.transpose_one, Matrix.mul_one, Matrix.mulVec_mulVec]
  refine ⟨(N.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ y, fun i => ?_, k, ?_⟩
  · rw [e]
    choose kk hkk using hy
    refine ⟨∑ j, M i j * kk j, ?_⟩
    rw [Matrix.mulVec, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [hkk j]; rfl
  · rw [e, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hNM',
      Matrix.one_mulVec, hk]

/-- Congruent integer matrices have the same values of the linking form: `B = M A Mᵀ` with `M`
invertible over the integers. -/
theorem linkingFormValues_eq_of_congr {A B M N : Matrix ι ι ℤ} (hB : B = M * A * Mᵀ)
    (hNM : N * M = 1) : B.linkingFormValues = A.linkingFormValues := by
  refine Set.Subset.antisymm ?_ (linkingFormValues_subset_of_congr hB hNM)
  have hMN : M * N = 1 := mul_eq_one_comm.1 hNM
  refine linkingFormValues_subset_of_congr (M := N) (N := M) ?_ hMN
  rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNM, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, hNM, Matrix.transpose_one, Matrix.mul_one]

omit [DecidableEq ι] in
/-- Relabelling the rows and the columns of an integer matrix by a bijection does not change the
values of its linking form. -/
theorem linkingFormValues_submatrix (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    (A.submatrix e e).linkingFormValues = A.linkingFormValues := by
  have key : ∀ y : ι → ℚ, ((A.submatrix e e).map (Int.cast : ℤ → ℚ)) *ᵥ (y ∘ e) =
      (A.map (Int.cast : ℤ → ℚ) *ᵥ y) ∘ e := by
    intro y
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Equiv.sum_comp e fun j => (A (e a) j : ℚ) * y j
  ext r
  constructor
  · rintro ⟨y, hy, k, hk⟩
    have hy' : y = (y ∘ e.symm) ∘ e := by
      ext a
      simp
    rw [hy'] at hy hk
    simp only [key] at hy hk
    refine ⟨y ∘ e.symm, fun i => ?_, k, ?_⟩
    · simpa using hy (e.symm i)
    · rw [← hk, dotProduct, dotProduct]
      exact (Equiv.sum_comp e fun j => (y ∘ e.symm) j *
        (A.map (Int.cast : ℤ → ℚ) *ᵥ (y ∘ e.symm)) j).symm
  · rintro ⟨y, hy, k, hk⟩
    refine ⟨y ∘ e, fun a => ?_, k, ?_⟩
    · rw [key]
      exact hy (e a)
    · rw [key, ← hk, dotProduct, dotProduct]
      exact Equiv.sum_comp e fun j => y j * (A.map (Int.cast : ℤ → ℚ) *ᵥ y) j

omit [DecidableEq ι] in
/-- Adding to an integer matrix a row and a column that vanish off the diagonal entry `u = ±1`
does not change the values of its linking form. -/
theorem linkingFormValues_fromBlocks (A : Matrix ι ι ℤ) {u : ℤ} (hu : u * u = 1) :
    (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Unit => u)).linkingFormValues =
      A.linkingFormValues := by
  have hmap : (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Unit => u)).map (Int.cast : ℤ → ℚ) =
      Matrix.fromBlocks (A.map (Int.cast : ℤ → ℚ)) 0 0 (Matrix.of fun _ _ : Unit => (u : ℚ)) := by
    rw [Matrix.fromBlocks_map]
    congr 1
  have hmul : ∀ (y : ι → ℚ) (z : Unit → ℚ),
      Matrix.fromBlocks (A.map (Int.cast : ℤ → ℚ)) 0 0 (Matrix.of fun _ _ : Unit => (u : ℚ)) *ᵥ
        Sum.elim y z = Sum.elim (A.map (Int.cast : ℤ → ℚ) *ᵥ y) fun _ => (u : ℚ) * z () := by
    intro y z
    rw [Matrix.fromBlocks_mulVec]
    congr 1
    · simp
    · ext
      simp [Matrix.mulVec, dotProduct]
  have hu' : (u : ℚ) * u = 1 := by exact_mod_cast hu
  ext r
  rw [mem_linkingFormValues, mem_linkingFormValues, hmap]
  constructor
  · rintro ⟨y, hy, k, hk⟩
    obtain ⟨c, hc⟩ := hy (Sum.inr ())
    have hy' : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := (Sum.elim_comp_inl_inr y).symm
    rw [hy', hmul] at hc hk
    simp only [Sum.elim_inr, Function.comp_apply] at hc
    have hz : y (Sum.inr ()) = u * c := by
      calc y (Sum.inr ()) = (u * u) * y (Sum.inr ()) := by rw [hu', one_mul]
        _ = u * c := by rw [mul_assoc, hc]
    refine ⟨y ∘ Sum.inl, fun i => ?_, k - c * c * u, ?_⟩
    · obtain ⟨d, hd⟩ := hy (Sum.inl i)
      rw [hy', hmul] at hd
      exact ⟨d, hd⟩
    · rw [sumElim_dotProduct_sumElim] at hk
      have h2 : (y ∘ Sum.inr) ⬝ᵥ (fun _ : Unit => (u : ℚ) * (y ∘ Sum.inr) ()) =
          (c : ℚ) * c * u := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply]
        rw [show (default : Unit) = () from rfl, hz]
        linear_combination (c : ℚ) * c * u * hu'
      rw [h2] at hk
      push_cast
      linarith
  · rintro ⟨y, hy, k, hk⟩
    refine ⟨Sum.elim y 0, ?_, k, ?_⟩
    · rintro (i | _)
      · rw [hmul]
        exact hy i
      · rw [hmul]
        exact ⟨0, by simp⟩
    · rw [hmul, sumElim_dotProduct_sumElim, hk]
      simp [dotProduct]

/-- **The values of the linking form after a slide.**  Under the hypotheses of
`Matrix.eq_mul_mul_transpose_of_slide`, integer matrices `B` and `A` have the same values of the
linking form: `B` is congruent to `A` by a matrix that is invertible over the integers. -/
theorem linkingFormValues_eq_of_slide {A B : Matrix ι ι ℤ} (hA : A.IsSymm) (hB : B.IsSymm)
    {i j : ι} (hij : i ≠ j) {s t : ℤ} (hs : s * s = 1) (ht : t * t = 1)
    (h0 : ∀ k l, k ≠ i → l ≠ i → B k l = A k l)
    (h1 : ∀ k, k ≠ i → B i k = s * A i k + t * A j k)
    (h2 : B i i = A i i + A j j + 2 * (s * t * A i j)) :
    B.linkingFormValues = A.linkingFormValues := by
  refine linkingFormValues_eq_of_congr (eq_mul_mul_transpose_of_slide hA hB hij hs ht h0 h1 h2)
    (N := diagonal (Function.update 1 i s) * transvection i j (-t)) ?_
  have hdd : diagonal (Function.update (1 : ι → ℤ) i s) * diagonal (Function.update 1 i s) =
      1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp [hs]
    · simp [Function.update_of_ne hk]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (transvection i j (-t)),
    transvection_mul_transvection_same i j hij, neg_add_cancel, transvection_zero,
    Matrix.one_mul, hdd]

end Matrix

noncomputable section

namespace Knot

/-- **A curve that bounds a disc off another curve does not link it.**  Let `K` be a closed
continuously differentiable curve of period `2π` in `ℝ³`, and let `γ` be a continuously
differentiable curve that is the boundary circle of a continuous map `D` of the closed unit disc:
`D (e^{it}) = γ t`.  If the disc does not meet `K`, then the Gauss linking integral of `K` and `γ`
vanishes: the loop `γ` is trivial in the fundamental group of the complement of `K`, on which the
linking integral is a homomorphism (`Knot.linkingHom`). -/
theorem linkingIntegral_eq_zero_of_disc {K γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : ContinuousOn D (closedBall 0 1))
    (hDγ : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = γ t)
    (hDK : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ Set.range K) :
    linkingIntegral K γ = 0 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hne : ∀ u t, K u ≠ γ t := fun u t h => hDK _ (hmem t) ⟨u, by rw [hDγ, h]⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  -- the disc as a map into the complement of `K`
  let f : C(closedBall (0 : ℂ) 1, ↥(Set.range K)ᶜ) :=
    ⟨fun w => ⟨D w, hDK w w.2⟩,
      Continuous.subtype_mk hD.domRestrict _⟩
  -- the boundary circle of the disc
  let x₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let c : Path x₀ x₀ :=
    { toFun := fun s => ⟨Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I), hmem _⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by
        apply Subtype.ext
        simp [x₀]
      target' := by
        apply Subtype.ext
        simp [x₀] }
  have hpγ : ∀ s : I, (((c.map f.continuous) s : ↥(Set.range K)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
      γ (2 * Real.pi * s) := fun s => hDγ _
  have h := toAdd_linkingHom_mul hK hp hγ hne (c.map f.continuous) hpγ
  have h1 : Path.Homotopic.Quotient.mk (c.map f.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (f x₀)) :=
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic c (Path.refl x₀)).map f)
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (f x₀))) = 1 := rfl
  rw [h1, h2, map_one] at h
  rw [← h]
  simp

namespace Link

variable {m n : ℕ}

/-- **A component that bounds a disc off another component does not link it**, in `ℝ³`.  Let `L`
be a link in `ℝ³` and let `D` be a continuous map of the closed unit disc whose boundary circle is
the component `L k`: `D (e^{it}) = L k t`.  If the component `L j` does not meet the disc, then
the linking number of `L j` and `L k` is zero. -/
theorem linkingNumber_eq_zero_of_disc (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j k : Fin n)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : ContinuousOn D (closedBall 0 1))
    (hDk : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = L k t)
    (hDj : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ Set.range (L j)) :
    L.linkingNumber j k = 0 :=
  L.linkingNumber_eq_zero_of_linkingIntegral_eq_zero
    (linkingIntegral_eq_zero_of_disc ((L.contDiff j).of_le (by simp)) (L.periodic j)
      ((L.contDiff k).of_le (by simp)) hD hDk hDj)

/-- **A component that bounds a disc off another component does not link it**, in the 3-sphere.
Let `L` be a link in the 3-sphere and let `d : ℂ → S³` be a smooth map whose restriction to the
unit circle is the component `L k`: `d (e^{it}) = L k t`.  If the component `L j` does not meet
the image of the closed unit disc, then the linking number of `L j` and `L k` is zero.

A rotation of the sphere, isotopic to the identity, moves the link and the image of `d` off the
pole of the stereographic projection; the statement in `ℝ³` then applies. -/
theorem sphereLinkingNumber_eq_zero_of_disc
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (j k : Fin n)
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (hdk : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L k t)
    (hdj : ∀ w ∈ closedBall (0 : ℂ) 1, d w ∉ Set.range (L j)) :
    L.sphereLinkingNumber j k = 0 := by
  -- a point `p` of the sphere near the pole, off the link and off the image of `d`
  have hdE : ContDiff ℝ ∞ fun w : ℂ => (d w : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hd)
  let G : Option (Fin n) → ℂ → EuclideanSpace ℝ (Fin 4) := fun o =>
    match o with
    | none => fun w => (d w : EuclideanSpace ℝ (Fin 4))
    | some i => fun w => (L i w.re : EuclideanSpace ℝ (Fin 4))
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | i)
    · exact hdE.of_le (by simp)
    · exact ((L.contDiff_coe_sphere i).comp Complex.reCLM.contDiff).of_le (by simp)
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℂ)
    (G := G) hG (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]; norm_num)
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  -- rotate `p` to the pole
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (spherePole : EuclideanSpace ℝ (Fin 4)))
      (p := p) (by simp) hp1 hpN'
  have hfam : IsSmoothFamily fun u => L.rotate (R u) := (isSmoothFamily_const L).rotate hRs
  have h01 : L.IsotopicB (L.rotate (R 1)) := by
    have h := isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, rotate_refl] at h
    exact h
  have hmissE : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ≠ p → Manifold.sphereEquiv (R 1) x ≠ spherePole := by
    intro x hx h
    apply hx
    have h' : (R 1) (x : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← Manifold.coe_sphereEquiv, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ spherePole := fun i t =>
    hmissE (L i t) fun h => hp (some i) ⟨(t : ℂ), by simpa [G] using h⟩
  have hmissd : ∀ w, Manifold.sphereEquiv (R 1) (d w) ≠ spherePole := fun w =>
    hmissE (d w) fun h => hp none ⟨w, h⟩
  -- the rotated link comes from a link of `ℝ³`, which bounds the projected disc
  obtain ⟨k', hk', hk'proj⟩ := exists_toSphere_eq (L.rotate (R 1)) hmiss
  rw [h01.sphereLinkingNumber_eq j k, ← hk', sphereLinkingNumber_toSphere]
  refine k'.linkingNumber_eq_zero_of_disc j k
    (D := fun w => stereoProj (Manifold.sphereEquiv (R 1) (d w))) ?_ (fun t => ?_)
    (fun w hw => ?_)
  · have hc : Continuous fun w : ℂ =>
        ((Manifold.sphereEquiv (R 1) (d w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) :=
      (R 1).continuous.comp hdE.continuous
    exact (contDiffOn_stereoProj.continuousOn.comp_continuous hc fun w =>
      apply_three_ne_one_of_ne_spherePole (hmissd w)).continuousOn
  · rw [hk'proj, hdk]
    rfl
  · rintro ⟨t, ht⟩
    apply hdj w hw
    refine ⟨t, ?_⟩
    have h1 := congrArg stereoInv ht
    simp only [hk'proj] at h1
    rw [stereoInv_stereoProj_of_ne_spherePole (hmiss j t),
      stereoInv_stereoProj_of_ne_spherePole (hmissd w)] at h1
    exact ((Manifold.sphereEquiv (R 1)).injective h1.symm).symm

/-- **The linking matrix after adding an unlinked component.**  Let the link `L'` of the 3-sphere
consist of the link `L`, whose components are placed in `L'` by `ι`, and of one more component
`L' k` that has linking number zero with every other component.  If the framings `f'` extend the
framings `f`, then the linking matrix of `L'`, with its rows and columns suitably relabelled, is
the linking matrix of `L` with one more row and column, which vanish off the diagonal entry
`f' k`. -/
theorem exists_submatrix_linkingMatrix_eq_fromBlocks
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m → ℤ)
    (f' : Fin n → ℤ) (k : Fin n) (ι : Fin m ↪ Fin n) (hι : Set.range ι = {k}ᶜ)
    (hL : L'.sublink ι = L) (hf : ∀ i, f' (ι i) = f i)
    (hk : ∀ j, j ≠ k → L'.sphereLinkingNumber k j = 0) :
    ∃ e : Fin m ⊕ Unit ≃ Fin n, (L'.linkingMatrix f').submatrix e e =
      Matrix.fromBlocks (L.linkingMatrix f) 0 0 (Matrix.of fun _ _ => f' k) := by
  have hιk : ∀ a, ι a ≠ k := fun a => by
    have h : ι a ∈ Set.range ι := ⟨a, rfl⟩
    rw [hι] at h
    exact h
  let e : Fin m ⊕ Unit ≃ Fin n :=
    Equiv.ofBijective (Sum.elim ι fun _ => k) ⟨by
      rintro (a | _) (b | _) h
      · exact congrArg Sum.inl (ι.injective h)
      · exact absurd h (hιk a)
      · exact absurd h.symm (hιk b)
      · rfl, fun x => by
      by_cases hx : x = k
      · exact ⟨Sum.inr (), hx.symm⟩
      · have h : x ∈ Set.range ι := by
          rw [hι]
          exact hx
        obtain ⟨a, ha⟩ := h
        exact ⟨Sum.inl a, ha⟩⟩
  refine ⟨e, ?_⟩
  ext (a | _) (b | _)
  · show L'.linkingMatrix f' (ι a) (ι b) = L.linkingMatrix f a b
    by_cases hab : a = b
    · rw [hab, linkingMatrix_apply_self, linkingMatrix_apply_self, hf]
    · rw [linkingMatrix_apply_of_ne _ _ (fun h => hab (ι.injective h)),
        linkingMatrix_apply_of_ne _ _ hab, ← hL, sphereLinkingNumber_sublink]
  · show L'.linkingMatrix f' (ι a) k = 0
    rw [linkingMatrix_apply_of_ne _ _ (hιk a), sphereLinkingNumber_symm, hk _ (hιk a)]
  · show L'.linkingMatrix f' k (ι b) = 0
    rw [linkingMatrix_apply_of_ne _ _ (Ne.symm (hιk b)), hk _ (hιk b)]
  · show L'.linkingMatrix f' k k = f' k
    rw [linkingMatrix_apply_self]

/-- **The determinant of the linking matrix after adding an unlinked component.**  Under the
hypotheses of `Knot.Link.exists_submatrix_linkingMatrix_eq_fromBlocks` the determinant of the
linking matrix of `L'` is the framing of the new component times the determinant of the linking
matrix of `L`. -/
theorem det_linkingMatrix_eq_mul_of_forall_eq_zero
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m → ℤ)
    (f' : Fin n → ℤ) (k : Fin n) (ι : Fin m ↪ Fin n) (hι : Set.range ι = {k}ᶜ)
    (hL : L'.sublink ι = L) (hf : ∀ i, f' (ι i) = f i)
    (hk : ∀ j, j ≠ k → L'.sphereLinkingNumber k j = 0) :
    (L'.linkingMatrix f').det = f' k * (L.linkingMatrix f).det := by
  obtain ⟨e, hsub⟩ := exists_submatrix_linkingMatrix_eq_fromBlocks L L' f f' k ι hι hL hf hk
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique (Matrix.of fun _ _ : Unit => f' k), mul_comm]
  rfl

/-- **The values of the linking form after adding an unlinked component with framing `±1`.**
Under the hypotheses of `Knot.Link.exists_submatrix_linkingMatrix_eq_fromBlocks`, if the framing
of the new component is `1` or `-1`, the linking matrices of `L'` and of `L` have the same values
of the linking form (`Matrix.linkingFormValues`). -/
theorem linkingFormValues_linkingMatrix_of_forall_eq_zero
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m → ℤ)
    (f' : Fin n → ℤ) (k : Fin n) (ι : Fin m ↪ Fin n) (hι : Set.range ι = {k}ᶜ)
    (hL : L'.sublink ι = L) (hf : ∀ i, f' (ι i) = f i)
    (hk : ∀ j, j ≠ k → L'.sphereLinkingNumber k j = 0) (hk1 : f' k * f' k = 1) :
    (L'.linkingMatrix f').linkingFormValues = (L.linkingMatrix f).linkingFormValues := by
  obtain ⟨e, hsub⟩ := exists_submatrix_linkingMatrix_eq_fromBlocks L L' f f' k ι hι hL hf hk
  rw [← Matrix.linkingFormValues_submatrix _ e, hsub, Matrix.linkingFormValues_fromBlocks _ hk1]

end Link

namespace IntFramedLink

variable {m n : ℕ}

/-- **The linking matrices of isotopic framed links.**  If two framed links of the 3-sphere are
isotopic, after a relabelling of the components and a reversal of some of them, then the linking
matrix of the second one is obtained from that of the first one by a permutation of the rows and
the same permutation of the columns, followed by a change of sign of some rows and of the same
columns. -/
theorem IsotopicB.exists_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    ∃ (e : Fin n ≃ Fin m) (d : Fin n → ℤ), (∀ a, d a * d a = 1) ∧
      L'.toLink.linkingMatrix L'.framing =
        Matrix.diagonal d * (L.toLink.linkingMatrix L.framing).submatrix e e *
          Matrix.diagonal d := by
  obtain ⟨e, ε, hiso, hf⟩ := h
  set d : Fin n → ℤ := fun a => bif ε a then -1 else 1 with hd
  have hdd : ∀ a, d a * d a = 1 := fun a => by
    cases h : ε a <;> simp [hd, h]
  refine ⟨e, d, hdd, ?_⟩
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
  by_cases hab : a = b
  · subst hab
    rw [Link.linkingMatrix_apply_self, Link.linkingMatrix_apply_self, hf, mul_right_comm, hdd,
      one_mul]
  · rw [Link.linkingMatrix_apply_of_ne _ _ hab,
      Link.linkingMatrix_apply_of_ne _ _ (fun h => hab (e.injective h)),
      ← hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_reorient,
      Link.sphereLinkingNumber_sublink]
    simp only [hd, Equiv.coe_toEmbedding]
    ring

/-- **The determinant of the linking matrix is an invariant of framed links up to isotopy.**
Framed links of the 3-sphere that are isotopic, after a relabelling of the components and a
reversal of some of them, have linking matrices with the same determinant. -/
theorem IsotopicB.det_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨e, d, hdd, hM⟩ := h.exists_linkingMatrix_eq
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_submatrix_equiv_self,
    mul_right_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun a _ => hdd a,
    Finset.prod_const_one, one_mul]

/-- **The values of the linking form are an invariant of framed links up to isotopy.**  Framed
links of the 3-sphere that are isotopic, after a relabelling of the components and a reversal of
some of them, have linking matrices with the same values of the linking form
(`Matrix.linkingFormValues`). -/
theorem IsotopicB.linkingFormValues_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  obtain ⟨e, d, hdd, hM⟩ := h.exists_linkingMatrix_eq
  have hdd' : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact hdd a
  rw [← Matrix.linkingFormValues_submatrix (L.toLink.linkingMatrix L.framing) e]
  refine Matrix.linkingFormValues_eq_of_congr (M := Matrix.diagonal d) (N := Matrix.diagonal d)
    ?_ hdd'
  rw [hM, Matrix.diagonal_transpose]

/-- The absolute value of the determinant of the linking matrix is an invariant of framed links
of the 3-sphere up to isotopy, relabelling and reversal of components. -/
theorem IsotopicB.natAbs_det_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  rw [h.det_linkingMatrix_eq]

end IntFramedLink

end Knot
