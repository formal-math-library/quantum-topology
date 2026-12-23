import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The product of inhomogeneous cochains with values in a ring with trivial action

For a commutative ring `k` and a group `G` acting trivially on it, the product of a `p`-cochain
and a `q`-cochain, the first on the first `p` arguments and the second on the last `q`, satisfies
the Leibniz rule, and the classes with a given representative are those of cocycles modulo
coboundaries.
-/

universe u

open CategoryTheory

namespace groupCohomology

namespace TrivialCup

variable {k G : Type u} [CommRing k] [Group G]

/-- The `i`-th face of a tuple of group elements: the first is dropped for `i = 0`, the last for
`i = n + 1`, and the entries `i - 1` and `i` are multiplied otherwise. -/
def face {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → G) : Fin n → G :=
  Fin.cases (Fin.tail x) (fun j => Fin.contractNth j (· * ·) x) i

/-- The entries of a face. -/
theorem face_apply {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → G) (r : Fin n) :
    face i x r = if (r : ℕ) + 1 < i then x r.castSucc
      else if (r : ℕ) + 1 = i then x r.castSucc * x r.succ else x r.succ := by
  induction i using Fin.cases with
  | zero => simp [face, Fin.tail]
  | succ j => simp [face, Fin.contractNth]

/-- The differential on cochains with values in the trivial representation is the alternating
sum over the faces. -/
theorem d_trivial_apply {n : ℕ} (f : (Fin n → G) → k) (x : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial k G k) n f x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (face i x) := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ (n := n + 1)]
  simp [face, zsmul_eq_mul]
  rfl

/-- The product of a `p`-cochain and a `q`-cochain in degree `n = p + q`. -/
def mulAt {p q n : ℕ} (h : p + q = n) (f : (Fin p → G) → k) (g : (Fin q → G) → k) :
    (Fin n → G) → k :=
  fun x => f (fun i => x ⟨i, by omega⟩) * g (fun i => x ⟨p + i, by omega⟩)

/-- The Leibniz rule. -/
theorem d_mulAt {p q n : ℕ} (h : p + q = n) (f : (Fin p → G) → k) (g : (Fin q → G) → k) :
    inhomogeneousCochains.d (Rep.trivial k G k) n (mulAt h f g) =
      mulAt (show p + 1 + q = n + 1 by omega)
          (inhomogeneousCochains.d (Rep.trivial k G k) p f) g +
        (-1 : ℤ) ^ p • mulAt (show p + (q + 1) = n + 1 by omega) f
          (inhomogeneousCochains.d (Rep.trivial k G k) q g) := by
  subst h
  funext x
  refine (d_trivial_apply _ x).trans ?_
  rw [Pi.add_apply, Pi.smul_apply, mulAt, mulAt]
  erw [d_trivial_apply f, d_trivial_apply g]
  simp only [mulAt, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine AlgebraicTopology.alternating_sum_split p q _ _ _ (fun i i' hi hle => ?_)
    (fun i j hi hle => ?_) ?_
  all_goals congr 1
  all_goals congr 1
  all_goals funext r
  all_goals have := r.isLt
  all_goals simp only [face_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
    Fin.val_zero, Fin.castSucc_mk, Fin.succ_mk]
  all_goals split_ifs
  all_goals first
    | rfl
    | omega
    | contradiction
    | (congr 1; ext; simp; omega)

variable (k G) in
/-- The differential vanishes on the constant cochain of degree zero. -/
theorem d_const (c : k) :
    inhomogeneousCochains.d (Rep.trivial k G k) 0 (fun _ => c) = 0 := by
  funext x
  exact (d_trivial_apply _ x).trans (by simp [Fin.sum_univ_two]; rfl)

/-- The underlying cochain of a cocycle is killed by the differential. -/
theorem d_iCocycles {A : Rep k G} {n : ℕ} (z : cocycles A n) :
    inhomogeneousCochains.d A n (iCocycles A n z) = 0 := by
  have h := ConcreteCategory.congr_hom ((inhomogeneousCochains A).iCycles_d n (n + 1)) z
  simpa [inhomogeneousCochains.d_def] using h

/-- A cocycle has class zero exactly when it comes from a cochain one degree below. -/
theorem π_eq_zero_iff {A : Rep k G} {n : ℕ} (z : cocycles A n) :
    π A n z = 0 ↔ ∃ h, toCocycles A ((ComplexShape.up ℕ).prev n) n h = z := by
  let K := inhomogeneousCochains A
  have he : (ShortComplex.mk (K.toCycles ((ComplexShape.up ℕ).prev n) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ _ rfl)
  exact ⟨fun hz => (ShortComplex.moduleCat_exact_iff _).1 he z hz, fun ⟨y, hy⟩ => by
    rw [← hy]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ _ _) y⟩

end TrivialCup

end groupCohomology
