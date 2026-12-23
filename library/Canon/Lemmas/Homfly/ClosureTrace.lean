import Canon.LinkPoly.Homfly
import Canon.Lemmas.LinkPoly.HomflyMove
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Braid.ClosureDiagram.Skein
import Canon.Lemmas.Hecke.SkeinDescent

/-!
# The HOMFLY-PT polynomial of a closed braid diagram as a normalised Ocneanu trace

Let `F` be a function on oriented link diagrams that satisfies the HOMFLY-PT relations
`v⁻¹ F(L₊) - v F(L₋) = z F(L₀)`, over a commutative ring.  On the closure diagram of a braid word
the function is determined by the braid of the word; as a function on braids it is invariant under
Markov moves, satisfies the skein relation of the braid group and is `1` at the braid on one
strand.  Over a field, by the descent to the Hecke algebras with quadratic relation
`T ^ 2 = z T + 1`, it is therefore the Ocneanu trace of the image of the braid, with parameter
`τ = z / (1 - v ^ 2)`, multiplied by `v ^ (e - n + 1) τ ^ (1 - n)` on braids with `n` strands and
exponent sum `e`.

## Main results

* `LinkPoly.IsHomflyPT.closureValue_eq_of_markovEquiv`, `LinkPoly.IsHomflyPT.closureValue_skein`
  and `LinkPoly.IsHomflyPT.closureValue_one`: the three properties of the function on braids,
  over a commutative ring.
* `LinkPoly.IsHomflyPT.apply_closureDiagram`: the formula on the closure diagram of a word on
  `n + 1` strands, in the form `v ^ (e - n) (τ ^ n)⁻¹ tr (π β)`.
* `LinkPoly.IsHomflyPT.apply_closureDiagram_zpow` and
  `LinkPoly.IsHomflyPT.apply_closureDiagram_pow`: the same on `n ≥ 1` strands, in the forms
  `v ^ (e - n + 1) τ ^ (1 - n) tr (π β)` and `((v⁻¹ - v) / z) ^ (n - 1) v ^ e tr (π β)`.
* `LinkPoly.IsHomflyPT.apply_closureDiagram_eq_of_skein_of_markovEquiv`: for `z ≠ 0` and
  `v ^ 2 ≠ 1` over a field, the value on the closure diagram of a word is the value at its braid
  of any function on braids that is constant on the classes of Markov equivalence, satisfies
  `v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = z P(x y)` and is `1` on one strand.
-/

namespace LinkPoly

open Braid Diagram

section Ring

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {F : (Σ D : PD, D.Orientation) → R}

/-- A function with the HOMFLY-PT relations takes the same value on two planar diagrams that
differ by a relabelling or by one oriented Reidemeister move of any form. -/
theorem IsHomflyPT.apply_eq_of_step (hF : IsHomflyPT v⁻¹ z F) (X Y : Σ D : PD, D.Orientation)
    (_ : X.1.IsPlanar) (_ : Y.1.IsPlanar)
    (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨
      ∃ τ ∈ (Set.univ : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)),
        PD.IsOrientedMove τ X Y) : F X = F Y :=
  hF.eq_of_step (h.imp id fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩)

/-- A function with the HOMFLY-PT relations takes the same value on the closure diagrams of two
words of the same braid. -/
theorem IsHomflyPT.apply_closureDiagram_congr (hF : IsHomflyPT v⁻¹ z F) {n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    F ⟨closureDiagram w, closureOrientation w⟩ = F ⟨closureDiagram w', closureOrientation w'⟩ :=
  apply_closure_eq_of_mk_eq hF.apply_eq_of_step (fun _ => Set.mem_univ _) (Set.mem_univ _) h

/-- The skein relation of a function with the HOMFLY-PT relations at a letter of a closed braid:
`v⁻¹ F(x σᵢ y) - v F(x σᵢ⁻¹ y) = z F(x y)` on the closure diagrams of the three words. -/
theorem IsHomflyPT.apply_closureDiagram_skein (hF : IsHomflyPT v⁻¹ z F) {n : ℕ}
    (x y : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    ((v⁻¹ : Rˣ) : R) * F ⟨closureDiagram (x ++ (i, true) :: y),
          closureOrientation (x ++ (i, true) :: y)⟩ -
        (v : R) * F ⟨closureDiagram (x ++ (i, false) :: y),
          closureOrientation (x ++ (i, false) :: y)⟩ =
      z * F ⟨closureDiagram (x ++ y), closureOrientation (x ++ y)⟩ := by
  obtain ⟨P, M, Z, ht, hP, hM, hZ, eP, eM, eZ⟩ := exists_isSkeinTriple_closureDiagram_mid x y i
  have h := hF.skein P M Z Fact.out ht
  rw [inv_inv] at h
  rw [← hF.invariant P ⟨_, closureOrientation (x ++ (i, true) :: y)⟩ Fact.out Fact.out (Or.inl eP),
    ← hF.invariant M ⟨_, closureOrientation (x ++ (i, false) :: y)⟩ Fact.out Fact.out (Or.inl eM),
    ← hF.invariant Z ⟨_, closureOrientation (x ++ y)⟩ Fact.out Fact.out (Or.inl eZ)]
  exact h

/-- A function with the HOMFLY-PT relations is `1` on the closure diagram of a word on one
strand: the word is empty and the diagram is the circle without crossings. -/
theorem IsHomflyPT.apply_closureDiagram_one_strand (hF : IsHomflyPT v⁻¹ z F)
    (w : List (Fin (1 - 1) × Bool)) : F ⟨closureDiagram w, closureOrientation w⟩ = 1 := by
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons a _ => exact a.1.elim0
  subst hw
  exact hF.unknot _ rfl (by decide)

/-- The value of a function on oriented diagrams at the closure diagram of a word of a braid,
as a function on the braids with any number of strands. -/
noncomputable def closureValue (F : (Σ D : PD, D.Orientation) → R) (x : Σ n, BraidGroup n) : R :=
  F ⟨closureDiagram (exists_mk_eq x.2).choose, closureOrientation (exists_mk_eq x.2).choose⟩

/-- For a function with the HOMFLY-PT relations the value at a braid is the value on the closure
diagram of any of its words. -/
theorem IsHomflyPT.closureValue_mk (hF : IsHomflyPT v⁻¹ z F) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    closureValue F ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩ =
      F ⟨closureDiagram w, closureOrientation w⟩ :=
  hF.apply_closureDiagram_congr (exists_mk_eq (BraidGroup.mk n (FreeGroup.mk w))).choose_spec

/-- For a function with the HOMFLY-PT relations the value at a braid is the same for Markov
equivalent braids. -/
theorem IsHomflyPT.closureValue_eq_of_markovEquiv (hF : IsHomflyPT v⁻¹ z F)
    {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) : closureValue F x = closureValue F y :=
  apply_closure_eq_of_markovEquiv hF.apply_eq_of_step (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _) (Set.mem_univ _) h _ _ (exists_mk_eq x.2).choose_spec
    (exists_mk_eq y.2).choose_spec

/-- For a function with the HOMFLY-PT relations the values at braids satisfy the skein relation
of the braid group: `v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = z P(x y)`. -/
theorem IsHomflyPT.closureValue_skein (hF : IsHomflyPT v⁻¹ z F) (n : ℕ) (x y : BraidGroup n)
    (i : Fin (n - 1)) :
    ((v⁻¹ : Rˣ) : R) * closureValue F ⟨n, x * BraidGroup.σ i * y⟩ -
        (v : R) * closureValue F ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
      z * closureValue F ⟨n, x * y⟩ := by
  obtain ⟨wx, rfl⟩ := exists_mk_eq x
  obtain ⟨wy, rfl⟩ := exists_mk_eq y
  have e1 : BraidGroup.mk n (FreeGroup.mk wx) * BraidGroup.σ i *
      BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ (i, true) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc]
    rfl
  have e2 : BraidGroup.mk n (FreeGroup.mk wx) * (BraidGroup.σ i)⁻¹ *
      BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ (i, false) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc]
    have f : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [f, map_inv]
    rfl
  have e3 : BraidGroup.mk n (FreeGroup.mk wx) * BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ wy)) := by
    rw [← FreeGroup.mul_mk, map_mul]
  rw [e1, e2, e3, hF.closureValue_mk, hF.closureValue_mk, hF.closureValue_mk]
  exact hF.apply_closureDiagram_skein wx wy i

/-- For a function with the HOMFLY-PT relations the value at the braid on one strand is `1`. -/
theorem IsHomflyPT.closureValue_one (hF : IsHomflyPT v⁻¹ z F) :
    closureValue F ⟨1, 1⟩ = 1 :=
  hF.apply_closureDiagram_one_strand _

end Ring

variable {K : Type*} [Field K] {v : Kˣ} {z : K} {F : (Σ D : PD, D.Orientation) → K}

/-- **The HOMFLY-PT polynomial of a closed braid diagram.** Let `F` be a function on oriented
diagrams with the HOMFLY-PT relations `v⁻¹ F(L₊) - v F(L₋) = z F(L₀)` over a field, with `z ≠ 0`,
let `τ (1 - v ^ 2) = z` and let `tr` be an Ocneanu trace with parameter `τ` on the Hecke algebras
with quadratic relation `T ^ 2 = z T + 1`.  On the closure diagram of a word `w` on `n + 1`
strands, with braid `β` of exponent sum `e`, the value of `F` is
`v ^ (e - n) * (τ ^ n)⁻¹ * tr (π β)`, where `π` sends the Artin generators to the generators of
the Hecke algebra. -/
theorem IsHomflyPT.apply_closureDiagram [Invertible (1 : K)] (hF : IsHomflyPT v⁻¹ z F)
    (hz : z ≠ 0) {τ : K} (hτ : τ * (1 - (v : K) ^ 2) = z)
    {tr : ∀ n : ℕ, HeckeAlgebraB K z 1 n →ₗ[K] K} (htr : HeckeAlgebraB.IsOcneanuTrace z 1 τ tr)
    (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    F ⟨closureDiagram w, closureOrientation w⟩ =
      (v : K) ^ (Multiplicative.toAdd (BraidGroup.exponentSum (n + 1)
          (BraidGroup.mk (n + 1) (FreeGroup.mk w))) - n) * (τ ^ n)⁻¹ *
        tr (n + 1)
          (HeckeAlgebraB.braidHom z 1 (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  rw [← hF.closureValue_mk w]
  refine HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markovEquiv (P := closureValue F)
    v.ne_zero hz hτ (fun _ _ h => hF.closureValue_eq_of_markovEquiv h) (fun m x y i => ?_)
    hF.closureValue_one htr n _
  have h := hF.closureValue_skein m x y i
  rwa [Units.val_inv_eq_inv_val] at h

/-- The HOMFLY-PT polynomial of a closed braid diagram on `n ≥ 1` strands, in the form
`v ^ (e - n + 1) * τ ^ (1 - n) * tr (π β)`. -/
theorem IsHomflyPT.apply_closureDiagram_zpow [Invertible (1 : K)] (hF : IsHomflyPT v⁻¹ z F)
    (hz : z ≠ 0) {τ : K} (hτ : τ * (1 - (v : K) ^ 2) = z)
    {tr : ∀ n : ℕ, HeckeAlgebraB K z 1 n →ₗ[K] K} (htr : HeckeAlgebraB.IsOcneanuTrace z 1 τ tr)
    {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) :
    F ⟨closureDiagram w, closureOrientation w⟩ =
      (v : K) ^ (Multiplicative.toAdd (BraidGroup.exponentSum n
          (BraidGroup.mk n (FreeGroup.mk w))) - (n : ℤ) + 1) * τ ^ (1 - (n : ℤ)) *
        tr n (HeckeAlgebraB.braidHom z 1 n (BraidGroup.mk n (FreeGroup.mk w))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hF.apply_closureDiagram hz hτ htr m w]
  have h1 : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1)
      (BraidGroup.mk (m + 1) (FreeGroup.mk w))) - ((m + 1 : ℕ) : ℤ) + 1 =
      Multiplicative.toAdd (BraidGroup.exponentSum (m + 1)
        (BraidGroup.mk (m + 1) (FreeGroup.mk w))) - m := by
    push_cast
    ring
  have h2 : 1 - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by
    push_cast
    ring
  rw [h1, h2, zpow_neg, zpow_natCast]

/-- The HOMFLY-PT polynomial of a closed braid diagram on `n ≥ 1` strands, in the form
`((v⁻¹ - v) / z) ^ (n - 1) * v ^ e * tr (π β)`. -/
theorem IsHomflyPT.apply_closureDiagram_pow [Invertible (1 : K)] (hF : IsHomflyPT v⁻¹ z F)
    (hz : z ≠ 0) {τ : K} (hτ : τ * (1 - (v : K) ^ 2) = z)
    {tr : ∀ n : ℕ, HeckeAlgebraB K z 1 n →ₗ[K] K} (htr : HeckeAlgebraB.IsOcneanuTrace z 1 τ tr)
    {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) :
    F ⟨closureDiagram w, closureOrientation w⟩ =
      (((v : K)⁻¹ - (v : K)) / z) ^ (n - 1) *
          (v : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n
            (BraidGroup.mk n (FreeGroup.mk w))) *
        tr n (HeckeAlgebraB.braidHom z 1 n (BraidGroup.mk n (FreeGroup.mk w))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hF.apply_closureDiagram hz hτ htr m w]
  generalize Multiplicative.toAdd (BraidGroup.exponentSum (m + 1)
    (BraidGroup.mk (m + 1) (FreeGroup.mk w))) = e
  generalize tr (m + 1) (HeckeAlgebraB.braidHom z 1 (m + 1)
    (BraidGroup.mk (m + 1) (FreeGroup.mk w))) = T
  change (v : K) ^ (e - m) * (τ ^ m)⁻¹ * T = (((v : K)⁻¹ - (v : K)) / z) ^ m * (v : K) ^ e * T
  have hv : (v : K) ≠ 0 := v.ne_zero
  have hτ0 : τ ≠ 0 := fun h => hz (by rw [← hτ, h, zero_mul])
  have h1 : 1 - (v : K) ^ 2 ≠ 0 := fun h => hz (by rw [← hτ, h, mul_zero])
  have key : ((v : K)⁻¹ - (v : K)) / z = ((v : K) * τ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hτ]
    field_simp
  rw [key, inv_pow, mul_pow, zpow_sub₀ hv, zpow_natCast]
  field_simp

/-- **Uniqueness on closed braids.** Let `F` be a function on oriented diagrams with the
HOMFLY-PT relations `v⁻¹ F(L₊) - v F(L₋) = z F(L₀)` over a field, with `z ≠ 0` and `v ^ 2 ≠ 1`,
and let `P` be a function on braids that is constant on the classes of Markov equivalence,
satisfies `v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = z P(x y)` and is `1` at the braid on one strand.  Then
the value of `F` on the closure diagram of a word on `n + 1` strands is the value of `P` at the
braid of the word: both are the normalised Ocneanu trace of the braid. -/
theorem IsHomflyPT.apply_closureDiagram_eq_of_skein_of_markovEquiv (hF : IsHomflyPT v⁻¹ z F)
    (hz : z ≠ 0) (hv : (v : K) ^ 2 ≠ 1) {P : (Σ n, BraidGroup n) → K}
    (hM : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y → P x = P y)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      (v : K)⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        z * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    F ⟨closureDiagram w, closureOrientation w⟩ =
      P ⟨n + 1, BraidGroup.mk (n + 1) (FreeGroup.mk w)⟩ := by
  have : Invertible (1 : K) := invertibleOne
  have h1 : 1 - (v : K) ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have hτ : z / (1 - (v : K) ^ 2) * (1 - (v : K) ^ 2) = z := div_mul_cancel₀ z h1
  obtain ⟨tr, htr⟩ := HeckeAlgebraB.exists_isOcneanuTrace z 1 (z / (1 - (v : K) ^ 2))
  rw [hF.apply_closureDiagram hz hτ htr n w,
    HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markovEquiv v.ne_zero hz hτ hM hskein hone htr n _]

end LinkPoly
