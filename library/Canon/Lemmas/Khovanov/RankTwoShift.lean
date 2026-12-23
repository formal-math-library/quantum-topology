/-
The rank two complex under a shift of the generator of the algebra.
-/
import Canon.Lemmas.Khovanov.CubeBasisChange
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange
import Canon.Lemmas.Khovanov.RankTwoHomologyPart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-!
# Shifting the generator of a rank two system

With `X' = X + a` the algebra `R[X]/(X² - hX - t)` becomes `R[X']/(X'² - h'X' - t')` for
`h' = h + 2a` and `t' = t - ha - a²`, with the same counit.  The change of basis on every circle
is an isomorphism of the two complexes of a diagram, which keeps the degree when `a` has degree
two.

## Main results

* `KhovanovB.RankTwo.sum_rankTwoIncidence_mul_shiftTransfer`: the matrices are conjugate.
* `KhovanovB.RankTwo.exists_homologyEquiv_shift`: the homology and its parts of each degree.
-/

universe w

open CategoryTheory

namespace KhovanovB

namespace RankTwo

open Diagram

/-- The change of basis from `1`, `X` to `1`, `X + a`: the row of `X` is `(-a, 1)`. -/
def shiftMatrix {R : Type*} [CommRing R] (a : R) (u v : Bool) : R :=
  if u then (if v then 1 else -a) else (if v then 0 else 1)

/-- The shift of the generator applied to every circle, as a matrix on enhanced states. -/
def shiftTransfer {R : Type*} [CommRing R] (a : R) {D : PD} (x y : EnhancedState D) : R :=
  if h : x.state = y.state then
    ∏ C, shiftMatrix a (x.label C) (y.label (cast (congrArg D.Circle h) C))
  else 0

variable {D : PD} {σ : D.State → D.Crossing → ℤ}

/-- The shift vanishes between different smoothings. -/
theorem shiftTransfer_eq_zero {R : Type*} [CommRing R] (a : R) {x y : EnhancedState D}
    (h : x.state ≠ y.state) : shiftTransfer a x y = 0 :=
  dif_neg h

/-- The shift commutes with ring homomorphisms. -/
theorem map_shiftTransfer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (x y : EnhancedState D) : f (shiftTransfer a x y) = shiftTransfer (f a) x y := by
  unfold shiftTransfer
  split_ifs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun C _ => ?_
    simp only [shiftMatrix, apply_ite f, map_one, map_zero, map_neg]
  · exact map_zero f

/-- Over the integers the two matrices of the cube are conjugate by the shift. -/
theorem sum_rankTwoIncidence_mul_shiftTransfer_int (hσ : IsSignAssignment D σ) (h t a : ℤ)
    (x z : EnhancedState D) :
    ∑ y, rankTwoIncidence h t D σ hσ x y * shiftTransfer a y z =
      ∑ y, shiftTransfer a x y *
        rankTwoIncidence (h + 2 * a) (t - h * a - a ^ 2) D σ hσ y z := by
  obtain ⟨η, -, hg⟩ := exists_gauge_edgeSum (K := ℤ) hσ
  have hP := D.isPlanar
  have hinc : ∀ (h t : ℤ) x y, rankTwoIncidence h t D σ hσ x y = η x.state *
      CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (rankTwoMulCoeff h t) (rankTwoComulCoeff h t)
        (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) * η y.state := by
    intro h t x y
    unfold rankTwoIncidence
    rw [hg (rankTwoEdgeCoeff h t D) (fun c x y hne => by
        by_contra hno
        exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)) x y,
      edgeSum_eq_abstract hP _ _ (rankTwoEdgeCoeff h t D) (fun _ _ _ => rfl) x y]
    rfl
  have hT : ∀ u v : EnhancedState D, shiftTransfer a u v = CubeCommutes.transfer (shiftMatrix a)
      (EnhancedState.equivSigma D u) (EnhancedState.equivSigma D v) := fun _ _ => rfl
  have hstate : ∀ u v : EnhancedState D,
      η u.state * shiftTransfer a u v = shiftTransfer a u v * η v.state := fun u v => by
    by_cases huv : u.state = v.state
    · rw [huv, mul_comm]
    · rw [shiftTransfer_eq_zero a huv, mul_zero, zero_mul]
  have key := CubeCommutes.cubeIncidence_mul_transfer D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall _ _ _ fun s c hs => hP.circleOf_merge_or_split s c hs)
    (g := shiftMatrix a) (m := rankTwoMulCoeff h t)
    (m' := rankTwoMulCoeff (h + 2 * a) (t - h * a - a ^ 2))
    (Δ := rankTwoComulCoeff h t) (Δ' := rankTwoComulCoeff (h + 2 * a) (t - h * a - a ^ 2))
    (fun u v γ => by
      cases u <;> cases v <;> cases γ <;>
        simp [rankTwoMulCoeff, shiftMatrix] <;> ring)
    (fun u γ₁ γ₂ => by
      cases u <;> cases γ₁ <;> cases γ₂ <;>
        simp [rankTwoComulCoeff, shiftMatrix] <;> ring)
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z)
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D), ← Equiv.sum_comp
    (EnhancedState.equivSigma D) (fun y => CubeCommutes.transfer (shiftMatrix a)
      (EnhancedState.equivSigma D x) y * _)] at key
  simp only [← hT] at key
  calc ∑ y, rankTwoIncidence h t D σ hσ x y * shiftTransfer a y z
      = η x.state * (∑ y, CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) (rankTwoMulCoeff h t) (rankTwoComulCoeff h t)
          (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) * shiftTransfer a y z) *
            η z.state := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hinc, mul_assoc (η x.state * _), hstate]
        ring
    _ = _ := by
        rw [key, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hinc, ← mul_assoc (η x.state), hstate]
        ring

/-- **The two matrices of the cube are conjugate by the shift**, over every commutative ring. -/
theorem sum_rankTwoIncidence_mul_shiftTransfer {R : Type} [CommRing R]
    (hσ : IsSignAssignment D σ) (h t a : R) (x z : EnhancedState D) :
    ∑ y, rankTwoIncidence h t D σ hσ x y * shiftTransfer a y z =
      ∑ y, shiftTransfer a x y *
        rankTwoIncidence (h + 2 * a) (t - h * a - a ^ 2) D σ hσ y z := by
  have key : ∑ y, rankTwoIncidence (MvPolynomial.X 0) (MvPolynomial.X 1) D σ hσ x y *
        shiftTransfer (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) y z =
      ∑ y, shiftTransfer (MvPolynomial.X 2) x y *
        rankTwoIncidence (MvPolynomial.X 0 + 2 * MvPolynomial.X 2)
          (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2)
          D σ hσ y z := by
    refine MvPolynomial.funext fun v => ?_
    simp only [map_sum, map_mul, map_rankTwoIncidence, map_shiftTransfer, map_add, map_sub,
      map_pow, map_ofNat, MvPolynomial.eval_X]
    exact sum_rankTwoIncidence_mul_shiftTransfer_int hσ _ _ _ x z
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![h, t, a]) key
  simp only [map_sum, map_mul, map_rankTwoIncidence, map_shiftTransfer, map_add, map_sub, map_pow,
    map_ofNat, MvPolynomial.eval₂Hom_X'] at this
  exact this

/-- Shifting back undoes the shift. -/
theorem sum_shiftTransfer_mul_neg {R : Type*} [CommRing R] (a : R) (x z : EnhancedState D) :
    ∑ y, shiftTransfer a x y * shiftTransfer (-a) y z = if x = z then 1 else 0 := by
  classical
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := z
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D).symm, Fintype.sum_sigma,
    Finset.sum_eq_single s]
  · by_cases hs : s = s'
    · subst hs
      have h1 : ∀ c : D.Circle s → Bool,
          shiftTransfer a (⟨s, l⟩ : EnhancedState D) ⟨s, c⟩ *
              shiftTransfer (-a) (⟨s, c⟩ : EnhancedState D) ⟨s, l'⟩ =
            ∏ C, shiftMatrix a (l C) (c C) * shiftMatrix (-a) (c C) (l' C) := fun c => by
        simp [shiftTransfer, Finset.prod_mul_distrib]
      simp only [EnhancedState.equivSigma, Equiv.coe_fn_symm_mk, h1]
      rw [← Fintype.prod_sum (fun C r => shiftMatrix a (l C) r * shiftMatrix (-a) r (l' C))]
      have h2 : ∀ C, ∑ r, shiftMatrix a (l C) r * shiftMatrix (-a) r (l' C) =
          if l C = l' C then 1 else 0 := fun C => by
        cases l C <;> cases l' C <;> simp [shiftMatrix]
      simp only [h2]
      by_cases hl : l = l'
      · subst hl
        simp
      · obtain ⟨C, hC⟩ := Function.ne_iff.1 hl
        rw [if_neg fun h => hl (by cases h; rfl)]
        exact Finset.prod_eq_zero (Finset.mem_univ C) (if_neg hC)
    · rw [if_neg fun h => hs (congrArg EnhancedState.state h)]
      exact Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (shiftTransfer_eq_zero _ hs)
  · exact fun u _ hu => Finset.sum_eq_zero fun c _ =>
      mul_eq_zero_of_left (shiftTransfer_eq_zero _ hu.symm) _
  · simp

/-- The shift keeps the number of crossings with the 1-smoothing. -/
theorem shiftTransfer_eq_zero_of_height {R : Type*} [CommRing R] (a : R) {x y : EnhancedState D}
    (h : x.height ≠ y.height) : shiftTransfer a x y = 0 :=
  shiftTransfer_eq_zero a fun hs => h (by simp [EnhancedState.height, hs])

section Graded

variable {R : Type} [CommRing R] {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R]
  (𝒜 : ℤ → τ) [GradedRing 𝒜]

/-- A shift by an element of degree two is homogeneous of degree zero. -/
theorem shiftTransfer_mem {a : R} (ha : a ∈ 𝒜 2) (o : D.Orientation) (x y : EnhancedState D) :
    shiftTransfer a x y ∈ 𝒜 (rankTwoDegree D o x - rankTwoDegree D o y) := by
  by_cases hs : x.state = y.state
  · obtain ⟨s, l⟩ := x
    obtain ⟨s', l'⟩ := y
    obtain rfl : s = s' := hs
    let d : Bool → ℤ := fun b => if b then -1 else 1
    have hd : ∀ m : D.Circle s → Bool, ∑ C, d (m C) =
        ((Finset.univ.filter fun C => m C = false).card : ℤ) -
          (Finset.univ.filter fun C => m C = true).card := fun m => by
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun C _ => by cases m C <;> rfl
    have hsum : rankTwoDegree D o ⟨s, l⟩ - rankTwoDegree D o ⟨s, l'⟩ =
        ∑ C, (d (l' C) - d (l C)) := by
      rw [Finset.sum_sub_distrib, hd, hd]
      simp only [rankTwoDegree, EnhancedState.qDegree, EnhancedState.height]
      ring
    rw [hsum, shiftTransfer, dif_pos rfl]
    refine SetLike.prod_mem_graded 𝒜 _ _ fun C _ => ?_
    simp only [cast_eq]
    cases l C <;> cases l' C
    · simpa [shiftMatrix, d] using SetLike.one_mem_graded 𝒜
    · simp [shiftMatrix, d, zero_mem]
    · simpa [shiftMatrix, d] using neg_mem ha
    · simpa [shiftMatrix, d] using SetLike.one_mem_graded 𝒜
  · rw [shiftTransfer_eq_zero a hs]
    exact zero_mem _

/-- **Shifting the generator carries the homology and its parts of each degree** to those of the
shifted parameters. -/
theorem exists_homologyEquiv_shift (h t : R) {a : R} (ha : a ∈ 𝒜 2) {h' t' : R}
    (eh : h' = h + 2 * a) (et : t' = t - h * a - a ^ 2) (o : D.Orientation)
    (hσ : IsSignAssignment D σ) (i : ℤ) :
    ∃ E : (rankTwoComplex h t D o σ hσ).homology i ≃ₗ[R]
        (rankTwoComplex h' t' D o σ hσ).homology i,
      ∀ (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hh' : h' ∈ 𝒜 2) (ht' : t' ∈ 𝒜 4) (j : ℤ) x,
        x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j ↔
          E x ∈ rankTwoHomologyPart h' t' 𝒜 hh' ht' D o σ hσ i j := by
  classical
  subst eh et
  let P : ℤ → Type := fun n => {x : EnhancedState D // x.height =
    n + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}
  let T : R → ∀ n, Matrix (P n) (P n) R := fun b n => Matrix.of fun x y => shiftTransfer b x.1 y.1
  have restrict : ∀ (n : ℤ) (F : EnhancedState D → R),
      (∀ y, y.height ≠ n + (Finset.univ.filter fun c : Fin D.numCrossings =>
        D.sign o c = -1).card → F y = 0) → ∑ y : P n, F y.1 = ∑ y, F y := fun n F hF => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun y : EnhancedState D => y.height = n +
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) (by simp) F]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hF y fun h => hy ?_
    simpa using h
  have hTT : ∀ b n, T b n * T (-b) n = 1 := fun b n => by
    ext x z
    rw [Matrix.mul_apply]
    simp only [T, Matrix.of_apply]
    rw [restrict n (fun y => shiftTransfer b x.1 y * shiftTransfer (-b) y z.1) fun y hy =>
      mul_eq_zero_of_left (shiftTransfer_eq_zero_of_height _ (by rw [x.2]; exact Ne.symm hy)) _,
      sum_shiftTransfer_mul_neg, Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  let L : ∀ n, (P n → R) ≃ₗ[R] (P n → R) := fun n => LinearEquiv.ofLinearMap
    (Matrix.vecMulLinear (T a n)) (Matrix.vecMulLinear (T (-a) n))
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
      rw [show T (-a) n * T a n = 1 by simpa using hTT (-a) n, Matrix.vecMul_one]
      rfl)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
      rw [hTT a n, Matrix.vecMul_one]
      rfl)
  let e : rankTwoComplex h t D o σ hσ ≅
      rankTwoComplex (h + 2 * a) (t - h * a - a ^ 2) D o σ hσ :=
    HomologicalComplex.Hom.isoOfComponents (fun n => (L n).toModuleIso) (by
      rintro n m rfl
      simp only [rankTwoComplex, CochainComplex.of_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      show Matrix.vecMul (Matrix.vecMul v (T a n)) _ = Matrix.vecMul (Matrix.vecMul v _) (T a (n + 1))
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      congr 1
      ext x z
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [T, Matrix.of_apply]
      rw [restrict n (fun y => shiftTransfer a x.1 y *
          rankTwoIncidence (h + 2 * a) (t - h * a - a ^ 2) D σ hσ y z.1) fun y hy =>
        mul_eq_zero_of_left (shiftTransfer_eq_zero_of_height _ (by rw [x.2]; exact Ne.symm hy)) _,
        restrict (n + 1) (fun y => rankTwoIncidence h t D σ hσ x.1 y * shiftTransfer a y z.1)
          fun y hy => mul_eq_zero_of_right _ (shiftTransfer_eq_zero_of_height _
            (by rw [z.2]; exact hy))]
      exact (sum_rankTwoIncidence_mul_shiftTransfer hσ h t a x.1 z.1).symm)
  let ev := HomotopyEquiv.ofIso e
  refine ⟨(ev.toHomologyIso i).toLinearEquiv, fun hh ht hh' ht' j x => ?_⟩
  have hmap := ev.map_toHomologyIso_classes i
    (S := ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg j)
    (T := ((rankTwoGradedComplex _ _ 𝒜 hh' ht' D o σ hσ).X i).deg j)
    (fun v hv => GradedModuleCatB.vecMul_mem_freeDeg 𝒜 _ _
      (fun x y => shiftTransfer_mem 𝒜 ha o x.1 y.1) hv)
    (fun v hv => GradedModuleCatB.vecMul_mem_freeDeg 𝒜 _ _
      (fun x y => shiftTransfer_mem 𝒜 (neg_mem ha) o x.1 y.1) hv)
  constructor
  · exact fun hx => hmap.le ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨x', hx', he⟩ := hmap.ge hx
    rwa [← (ev.toHomologyIso i).toLinearEquiv.injective he]

end Graded

end RankTwo

end KhovanovB
