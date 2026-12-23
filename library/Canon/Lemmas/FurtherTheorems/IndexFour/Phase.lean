import Canon.Lemmas.TensorTower.Permutation
import Canon.Lemmas.TensorTower.Lattice
import Mathlib.Analysis.Complex.Circle

/-!
# The circle acts on the infinite tensor power of the two by two matrices

A complex number `c` of modulus one multiplies the matrix unit `E_{kl}` of an even site by
`c ^ (k - l)` and that of an odd site by `c ^ (l - k)`. This star-endomorphism preserves the levels
and fixes the Jones projections, and so does the exchange of the two basis vectors at every site.

## Main definitions

* `FurtherTheorems.IndexFour.phase c`: the star-endomorphism of `c`.

## Main results

* `FurtherTheorems.IndexFour.phase_siteUnit`, `FurtherTheorems.IndexFour.phase_mem_loc`,
  `FurtherTheorems.IndexFour.phase_jones`, `FurtherTheorems.IndexFour.permute_jones`.
-/

noncomputable section

namespace FurtherTheorems.IndexFour

open TensorTower

variable {T T' : Finset ℕ}

/-- The phase of the basis vector `i` at the site `a`: `c` or `c⁻¹` for `i = 1`, according to the
parity of `a`. -/
def siteWeight (c : Circle) (a : ℕ) (i : Fin 2) : Circle :=
  if i = 0 then 1 else if Even a then c else c⁻¹

/-- The phase of a configuration. -/
def weight (c : Circle) (T : Finset ℕ) (p : Config 2 T) : Circle :=
  ∏ m : T, siteWeight c m (p m)

/-- The quotient of the phases of two configurations that agree outside `T` depends on their
restrictions to `T`. -/
theorem weight_div_weight (c : Circle) (h : T ⊆ T') {p q : Config 2 T'} (hpq : AgreeOff T p q) :
    weight c T' p / weight c T' q = weight c T (res h p) / weight c T (res h q) := by
  unfold weight
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine (Fintype.prod_of_injective (fun m : T => (⟨m.1, h m.2⟩ : T'))
    (fun m m' hm => Subtype.ext (congrArg (fun z : T' => z.1) hm)) _ _ (fun m hm => ?_)
    fun m => rfl).symm
  have hmT : m.1 ∉ T := fun h' => hm ⟨⟨m.1, h'⟩, rfl⟩
  rw [hpq m hmT, div_self']

/-- The underlying function of the action of `c` on the local algebra of `T`. -/
private def phaseMat (c : Circle) (T : Finset ℕ) (x : Loc 2 T) : Loc 2 T :=
  fun p q => ((weight c T p / weight c T q : Circle) : ℂ) * x p q

private theorem phaseMat_apply (c : Circle) (x : Loc 2 T) (p q : Config 2 T) :
    phaseMat c T x p q = ((weight c T p / weight c T q : Circle) : ℂ) * x p q := rfl

/-- The action of `c` on the local algebra of `T`. -/
def phaseLoc (c : Circle) (T : Finset ℕ) : Loc 2 T →⋆ₐ[ℂ] Loc 2 T where
  toFun := phaseMat c T
  map_one' := by
    funext p q
    rw [phaseMat_apply, Matrix.one_apply]
    split_ifs with h
    · rw [h, div_self', Circle.coe_one, one_mul]
    · rw [mul_zero]
  map_mul' x y := by
    funext p q
    rw [phaseMat_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [phaseMat_apply, phaseMat_apply, ← div_mul_div_cancel (weight c T p) (weight c T r),
      Circle.coe_mul]
    ring
  map_zero' := by
    funext p q
    exact mul_zero _
  map_add' x y := by
    funext p q
    exact mul_add _ _ _
  commutes' z := by
    funext p q
    rw [phaseMat_apply, Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · rw [h, div_self', Circle.coe_one, one_mul]
    · rw [mul_zero]
  map_star' x := by
    funext p q
    rw [phaseMat_apply, Matrix.star_apply, Matrix.star_apply, phaseMat_apply, star_mul',
      ← inv_div, Circle.coe_inv_eq_conj]
    rfl

/-- The entries of the image of a local operator. -/
theorem phaseLoc_apply (c : Circle) (x : Loc 2 T) (p q : Config 2 T) :
    phaseLoc c T x p q = ((weight c T p / weight c T q : Circle) : ℂ) * x p q := rfl

/-- The action commutes with the inclusions of local algebras. -/
theorem phaseLoc_incl (c : Circle) (h : T ⊆ T') (x : Loc 2 T) :
    phaseLoc c T' (incl h x) = incl h (phaseLoc c T x) := by
  funext p q
  rw [phaseLoc_apply, incl_apply, incl_apply, inclFun_apply, inclFun_apply, phaseLoc_apply]
  split_ifs with hpq
  · rw [weight_div_weight c h hpq]
  · rw [mul_zero]

/-- The underlying function of the action of `c`. -/
private def phaseFun (c : Circle) : TensorTower 2 → TensorTower 2 :=
  DirectLimit.lift (fun _ _ (h : _ ≤ _) => incl (n := 2) h) (fun T x => of T (phaseLoc c T x))
    (fun T T' h x => by rw [phaseLoc_incl, of_incl])

private theorem phaseFun_of (c : Circle) (x : Loc 2 T) :
    phaseFun c (of T x) = of T (phaseLoc c T x) := rfl

/-- The star-endomorphism of the infinite tensor power given by a complex number of modulus
one. -/
def phase (c : Circle) : TensorTower 2 →⋆ₐ[ℂ] TensorTower 2 where
  toFun := phaseFun c
  map_one' := by rw [← map_one (of (n := 2) (∅ : Finset ℕ)), phaseFun_of, map_one]
  map_mul' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    simp only [← map_mul, phaseFun_of]
  map_zero' := by rw [← map_zero (of (n := 2) (∅ : Finset ℕ)), phaseFun_of, map_zero]
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    simp only [← map_add, phaseFun_of]
  commutes' z := by
    rw [← AlgHomClass.commutes (of (n := 2) (∅ : Finset ℕ)) z, phaseFun_of, AlgHomClass.commutes]
  map_star' x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    simp only [← map_star, phaseFun_of]

/-- The action on a local operator. -/
theorem phase_of (c : Circle) (x : Loc 2 T) : phase c (of T x) = of T (phaseLoc c T x) := rfl

/-- The action preserves the local algebras. -/
theorem phase_mem_loc (c : Circle) {z : TensorTower 2} (hz : z ∈ loc 2 T) :
    phase c z ∈ loc 2 T := by
  obtain ⟨x, rfl⟩ := mem_loc.1 hz
  rw [phase_of]
  exact of_mem_loc _

/-- The action multiplies a matrix unit of a site by the quotient of the phases. -/
theorem phase_siteUnit (c : Circle) (a : ℕ) (k l : Fin 2) :
    phase c (siteUnit a k l) =
      ((siteWeight c a k / siteWeight c a l : Circle) : ℂ) • siteUnit a k l := by
  unfold siteUnit
  rw [phase_of, ← map_smul]
  congr 1
  funext p q
  have hw : ∀ i, weight c {a} (cstEquiv 2 a i) = siteWeight c a i := fun i =>
    Fintype.prod_unique _
  rw [phaseLoc_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h.1, ← h.2, hw, hw]
  · rw [mul_zero, mul_zero]

/-- The action fixes the Jones projections. -/
theorem phase_jones (c : Circle) (k : ℕ) : phase c (jones 2 k) = jones 2 k := by
  cases k with
  | zero => rw [jones_zero, map_zero]
  | succ k =>
    rw [jones_of_pos k.succ_pos]
    show phase c (jonesAt k (k + 1)) = jonesAt k (k + 1)
    have h : ∀ i j : Fin 2, siteWeight c k i / siteWeight c k j *
        (siteWeight c (k + 1) i / siteWeight c (k + 1) j) = 1 := by
      intro i j
      have h' : ∀ i, siteWeight c (k + 1) i = (siteWeight c k i)⁻¹ := fun i => by
        unfold siteWeight
        by_cases hi : i = 0
        · simp [hi]
        · by_cases hk : Even k <;> simp [hi, hk, Nat.even_add_one]
      rw [h', h', inv_div_inv, div_mul_div_cancel, div_self']
    have h1 : phase c (pairSum k (k + 1)) = pairSum k (k + 1) := by
      unfold pairSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, phase_siteUnit, phase_siteUnit, smul_mul_smul_comm, ← Circle.coe_mul, h,
        Circle.coe_one, one_smul]
    unfold jonesAt
    rw [map_smul, h1]

/-- A permutation of the basis vectors fixes the Jones projections. -/
theorem permute_jones {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permute σ (jones n k) = jones n k := by
  have h : ∀ a b, permute σ (pairSum (n := n) a b) = pairSum a b := by
    intro a b
    have h1 : permute σ (pairSum (n := n) a b) =
        ∑ k, ∑ l, siteUnit a (σ k) (σ l) * siteUnit b (σ k) (σ l) := by
      unfold pairSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_mul, permute_siteUnit, permute_siteUnit]
    rw [h1]
    unfold pairSum
    exact Fintype.sum_equiv σ _ (fun k => ∑ l, siteUnit a k l * siteUnit b k l) fun k =>
      Fintype.sum_equiv σ _ (fun l => siteUnit a (σ k) l * siteUnit b (σ k) l) fun _ => rfl
  cases k with
  | zero => rw [jones_zero, map_zero]
  | succ k =>
    rw [jones_of_pos k.succ_pos]
    unfold jonesAt
    rw [map_smul, h]

end FurtherTheorems.IndexFour
