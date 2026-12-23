/-
The cup-one product of twisted cochains of degree two.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Kronecker

/-!
# Symmetry of the pairing of twisted cocycles of degree two

Two cocycles of degree two, with coefficients in a system of rank one and in its inverse, are paired
by a chain of degree four: one is capped with the chain and the other is evaluated on the result.
Exchanging the two changes the value by that of a cochain of degree three on the boundary of the
chain, so the pairing is symmetric if one of them vanishes on the simplices near the boundary.

## Main definitions

* `HandleCalculus.Gompf.cupOne`: the cochain of degree three.

## Main results

* `HandleCalculus.Gompf.linearCombination_cap_comm`: symmetry of the pairing.
-/

open Canon Canon.EdgeTwist Finsupp Set

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k : ℕ} (θ : EdgeTwist X R)

/-- The value of a cochain on the simplex spanned by some vertices of a simplex, measured at the
first vertex of the latter. -/
def valueAt (φ : SingularSimplex X k → R) (σ : SingularSimplex X n)
    (v : Fin (k + 1) → Fin (n + 1)) : R :=
  θ.height σ (simplexVertex (v 0)) * φ (σ.comp (affineSimplex (simplexVertex ∘ v)))

/-- A simplex spanned by vertices of a simplex spanned by vertices. -/
theorem comp_affineSimplex_comp {m : ℕ} (σ : SingularSimplex X n) (w : Fin (m + 1) → Fin (n + 1))
    (v : Fin (k + 1) → Fin (m + 1)) :
    (σ.comp (affineSimplex (simplexVertex ∘ w))).comp (affineSimplex (simplexVertex ∘ v)) =
      σ.comp (affineSimplex (simplexVertex ∘ w ∘ v)) := by
  refine ContinuousMap.ext fun t => congrArg σ ?_
  rw [affineSimplex_affineSimplex]
  exact congrFun (congrArg (fun u => ⇑(affineSimplex u))
    (funext fun i => affineSimplex_vertex _ _)) t

/-- The values on the vertices of a face. -/
theorem height_mul_valueAt {m : ℕ} (φ : SingularSimplex X k → R) (σ : SingularSimplex X n)
    (w : Fin (m + 1) → Fin (n + 1)) (v : Fin (k + 1) → Fin (m + 1)) :
    θ.height σ (simplexVertex (w 0)) *
        valueAt θ φ (σ.comp (affineSimplex (simplexVertex ∘ w))) v = valueAt θ φ σ (w ∘ v) := by
  have h : θ.height σ (simplexVertex (w 0)) *
      θ.height (σ.comp (affineSimplex (simplexVertex ∘ w))) (simplexVertex (v 0)) =
        θ.height σ (simplexVertex (w (v 0))) := by
    have := θ.height_affine σ (simplexVertex ∘ w) (simplexVertex (v 0))
    rwa [affineSimplex_vertex] at this
  simp only [valueAt, comp_affineSimplex_comp, Function.comp_apply, ← h, Units.val_mul, mul_assoc]

/-- A face is the simplex spanned by its vertices. -/
theorem face_eq_comp (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    σ.face i = σ.comp (affineSimplex (simplexVertex ∘ i.succAbove)) :=
  ContinuousMap.ext fun t => congrArg σ (map_eq_affineSimplex _ t)

/-- The values of a cocycle on the faces of a simplex spanned by some vertices. -/
theorem sum_valueAt_eq_zero {φ : SingularSimplex X k → R} (hφ : θ.coboundary k φ = 0)
    (σ : SingularSimplex X n) (w : Fin (k + 2) → Fin (n + 1)) :
    ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * valueAt θ φ σ (w ∘ i.succAbove) = 0 := by
  have h := congrFun hφ (σ.comp (affineSimplex (simplexVertex ∘ w)))
  rw [coboundary_apply, Pi.zero_apply] at h
  refine Eq.trans ?_ ((congrArg ((θ.height σ (simplexVertex (w 0)) : R) * ·) h).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← height_mul_valueAt θ φ σ w i.succAbove, face_eq_comp, mul_assoc, mul_left_comm]
  rfl

/-- The cup-one product of two cochains of degree two, the first twisted by the inverse. -/
def cupOne (φ ψ : SingularSimplex X 2 → R) (σ : SingularSimplex X 3) : R :=
  valueAt θ.inv φ σ ![0, 1, 3] * valueAt θ ψ σ ![1, 2, 3] -
    valueAt θ.inv φ σ ![0, 2, 3] * valueAt θ ψ σ ![0, 1, 2]

/-- The values of a cocycle of degree two on the faces of a tetrahedron in a simplex. -/
theorem valueAt_tetrahedron {φ : SingularSimplex X 2 → R} (hφ : θ.coboundary 2 φ = 0)
    (σ : SingularSimplex X n) (a b c d : Fin (n + 1)) :
    valueAt θ φ σ ![b, c, d] - valueAt θ φ σ ![a, c, d] + valueAt θ φ σ ![a, b, d] -
      valueAt θ φ σ ![a, b, c] = 0 := by
  have h := sum_valueAt_eq_zero θ hφ σ ![a, b, c, d]
  have e : ∀ i : Fin 4, ![a, b, c, d] ∘ i.succAbove =
      ![![b, c, d], ![a, c, d], ![a, b, d], ![a, b, c]] i := fun i => by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← h, Fin.sum_univ_four, e, e, e, e]
  simp
  ring

/-- The product of two values on a face does not depend on the vertex where they are measured. -/
theorem valueAt_face_mul {m l : ℕ} (φ : SingularSimplex X k → R) (ψ : SingularSimplex X l → R)
    (σ : SingularSimplex X (m + 1)) (i : Fin (m + 2)) (v : Fin (k + 1) → Fin (m + 1))
    (w : Fin (l + 1) → Fin (m + 1)) :
    valueAt θ.inv φ (σ.face i) v * valueAt θ ψ (σ.face i) w =
      valueAt θ.inv φ σ (i.succAbove ∘ v) * valueAt θ ψ σ (i.succAbove ∘ w) := by
  rw [← height_mul_valueAt θ ψ σ i.succAbove w, ← height_mul_valueAt θ.inv φ σ i.succAbove v,
    ← face_eq_comp, inv_height, mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- Exchanging two cocycles of degree two that a chain of degree four pairs. -/
theorem linearCombination_cap_sub {φ ψ : SingularSimplex X 2 → R} (hφ : θ.inv.coboundary 2 φ = 0)
    (hψ : θ.coboundary 2 ψ = 0) (c : TwistedChains X R 4) :
    linearCombination R ψ (θ.cap (show 2 + 2 = 4 from rfl) φ c) -
        linearCombination R φ (θ.inv.cap (show 2 + 2 = 4 from rfl) ψ c) =
      linearCombination R (cupOne θ φ ψ) ((EdgeTwist.trivial X R).boundary 3 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_sub]
    congr 1
    have e : ∀ (η κ : EdgeTwist X R) (α β : SingularSimplex X 2 → R),
        linearCombination R β (η.cap (show 2 + 2 = 4 from rfl) α (single σ 1)) =
          valueAt κ α σ ![0, 1, 2] * valueAt η β σ ![2, 3, 4] := by
      intro η κ α β
      have h1 : frontIndex (show 2 ≤ 4 by omega) = ![0, 1, 2] := by decide
      have h2 : backIndex (show 2 + 2 = 4 from rfl) = ![2, 3, 4] := by decide
      rw [cap_single, realize_single, h1, h2, valueAt, valueAt]
      simp [mul_assoc]
    have e' : linearCombination R (cupOne θ φ ψ) ((EdgeTwist.trivial X R).boundary 3 (single σ 1)) =
        ∑ i : Fin 5, (-1 : R) ^ (i : ℕ) * cupOne θ φ ψ (σ.face i) := by
      rw [linearCombination_boundary, linearCombination_single, one_smul, coboundary_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (mul_one _)
    have f : ∀ i : Fin 5, cupOne θ φ ψ (σ.face i) =
        valueAt θ.inv φ σ (i.succAbove ∘ ![0, 1, 3]) * valueAt θ ψ σ (i.succAbove ∘ ![1, 2, 3]) -
          valueAt θ.inv φ σ (i.succAbove ∘ ![0, 2, 3]) *
            valueAt θ ψ σ (i.succAbove ∘ ![0, 1, 2]) := fun i =>
      congrArg₂ (· - ·) (valueAt_face_mul θ φ ψ σ i _ _) (valueAt_face_mul θ φ ψ σ i _ _)
    have p : ∀ i : Fin 5, i.succAbove ∘ ![0, 1, 3] =
        ![![1, 2, 4], ![0, 2, 4], ![0, 1, 4], ![0, 1, 4], ![0, 1, 3]] i := by decide
    have q : ∀ i : Fin 5, i.succAbove ∘ ![1, 2, 3] =
        ![![2, 3, 4], ![2, 3, 4], ![1, 3, 4], ![1, 2, 4], ![1, 2, 3]] i := by decide
    have r : ∀ i : Fin 5, i.succAbove ∘ ![0, 2, 3] =
        ![![1, 3, 4], ![0, 3, 4], ![0, 3, 4], ![0, 2, 4], ![0, 2, 3]] i := by decide
    have s : ∀ i : Fin 5, i.succAbove ∘ ![0, 1, 2] =
        ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2], ![0, 1, 2]] i := by decide
    rw [e θ θ.inv φ ψ, e θ.inv θ ψ φ, e', Fin.sum_univ_five, f, f, f, f, f, p, p, p, p, p, q, q, q,
      q, q, r, r, r, r, r, s, s, s, s, s]
    have F := valueAt_tetrahedron θ.inv hφ σ
    have G := valueAt_tetrahedron θ hψ σ
    simp only [Matrix.cons_val]
    generalize valueAt θ.inv φ σ = u at F ⊢
    generalize valueAt θ ψ σ = v at G ⊢
    norm_num
    linear_combination -G 0 1 2 3 * u ![0, 1, 3] + G 0 1 2 3 * u ![1, 3, 4] +
      G 0 1 2 4 * u ![0, 1, 4] - F 0 1 2 4 * v ![2, 3, 4] + F 0 1 3 4 * v ![0, 1, 2] -
      F 0 1 3 4 * v ![0, 1, 3] - G 0 1 3 4 * u ![0, 1, 4] + F 0 1 3 4 * v ![0, 2, 3] -
      F 0 2 3 4 * v ![0, 1, 2] + G 0 2 3 4 * u ![0, 1, 4]

variable {θ} in
/-- The cup-one product vanishes where the first cochain does. -/
theorem linearCombination_cupOne_eq_zero {φ : SingularSimplex X 2 → R} {A : Set X}
    (hφ : ∀ σ : SingularSimplex X 2, range σ ⊆ A → φ σ = 0) (ψ : SingularSimplex X 2 → R)
    {c : TwistedChains X R 3} (hc : c ∈ twistedWithin R A 3) :
    linearCombination R (cupOne θ φ ψ) c = 0 :=
  Finset.sum_eq_zero fun σ hσ => by
    have h : ∀ v, valueAt θ.inv φ σ v = 0 := fun v => by
      rw [valueAt, hφ _ ((range_comp_subset_range _ σ).trans (hc hσ)), mul_zero]
    simp [cupOne, h]

/-- **Symmetry** of the pairing of two cocycles of degree two by a chain of degree four, if one of
them vanishes on the simplices in a set that contains the boundary of the chain. -/
theorem linearCombination_cap_comm {φ ψ : SingularSimplex X 2 → R} {A : Set X}
    (hφ : θ.inv.coboundary 2 φ = 0) (hψ : θ.coboundary 2 ψ = 0)
    (hA : ∀ σ : SingularSimplex X 2, range σ ⊆ A → φ σ = 0) {c : TwistedChains X R 4}
    (hc : (EdgeTwist.trivial X R).boundary 3 c ∈ twistedWithin R A 3) :
    linearCombination R ψ (θ.cap (show 2 + 2 = 4 from rfl) φ c) =
      linearCombination R φ (θ.inv.cap (show 2 + 2 = 4 from rfl) ψ c) :=
  sub_eq_zero.1 ((linearCombination_cap_sub θ hφ hψ c).trans
    (linearCombination_cupOne_eq_zero hA ψ hc))

end HandleCalculus.Gompf
