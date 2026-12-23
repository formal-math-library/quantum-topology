import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SideWords

/-!
# Generators from lassos joined in pairs

Let `P i` and `Q i` be elements of a group such that `M i` conjugates the inverse of `P i` to
`Q i`, as do the lassos of the two sides of each circle of a cut surface with a loop across the
circle.  Conjugated by the inverse of the product `A i = P i ⋯ P 0`, the elements `P i` and `M i`
give generators, in which the sides are the lassos moved and the surface word is the product of
all lassos, `Q 0 ⋯ Q t * P t ⋯ P 0`.

## Main definitions

* `FloerTheory.AbsoluteGrading.surfaceLift A P M`: the homomorphism.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.surfaceLift_surfaceRelator`: the surface
  word. -/

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {G : Type*} [Group G] {n : ℕ} (A P M : Fin n → G)

/-- **The generators from lassos**: `P i` and `M i`, moved by the inverse of `A i`. -/
def surfaceLift : FreeGroup (Fin n ⊕ Fin n) →* G :=
  FreeGroup.lift (Sum.elim (fun i => (A i)⁻¹ * P i * A i) fun i => (A i)⁻¹ * M i * A i)

/-- The first generators. -/
@[simp] theorem surfaceLift_genA (i : Fin n) :
    surfaceLift A P M (genA i) = (A i)⁻¹ * P i * A i := by
  simp [surfaceLift, genA]

/-- The second generators. -/
@[simp] theorem surfaceLift_genB (i : Fin n) :
    surfaceLift A P M (genB i) = (A i)⁻¹ * M i * A i := by
  simp [surfaceLift, genB]

variable {A P M} {B Q : Fin n → G}

/-- A second side is the second lasso, moved. -/
theorem surfaceLift_sideB (hM : ∀ i, M i * (P i)⁻¹ * (M i)⁻¹ = Q i) (i : Fin n) :
    surfaceLift A P M (sideWord (sideB i)) = (A i)⁻¹ * Q i * A i := by
  rw [sideWord_sideB, map_mul, map_mul, map_inv, map_inv, surfaceLift_genA, surfaceLift_genB,
    ← hM i]
  group

/-- A product of a list with a recursion. -/
private theorem prod_ofFn_eq : ∀ {m : ℕ} (F H : Fin (m + 1) → G), H 0 = F 0 →
    (∀ i : Fin m, H i.succ = H i.castSucc * F i.succ) → (List.ofFn F).prod = H (Fin.last m)
  | 0, F, H, h0, _ => by simp [h0]
  | m + 1, F, H, h0, hs => by
    rw [List.ofFn_succ', List.prod_concat, prod_ofFn_eq (fun i => F i.castSucc)
      (fun i => H i.castSucc) (by simpa using h0) (fun i => ?_), ← Fin.succ_last, hs]
    rw [Fin.castSucc_succ] at *
    exact hs i.castSucc

/-- **The surface word is the product of all the lassos.** -/
theorem surfaceLift_surfaceRelator [NeZero n] (hM : ∀ i, M i * (P i)⁻¹ * (M i)⁻¹ = Q i)
    (hA0 : A 0 = P 0) (hB0 : B 0 = Q 0)
    (hA : ∀ i j : Fin n, j.val = i.val + 1 → P j * A i = A j)
    (hB : ∀ i j : Fin n, j.val = i.val + 1 → B i * Q j = B j) {t : Fin n} (ht : ∀ i, i ≤ t) :
    surfaceLift A P M (Surface.surfaceRelator n) = B t * A t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain rfl : t = Fin.last m := le_antisymm (Fin.le_last t) (ht _)
  rw [Surface.surfaceRelator, map_list_prod, List.map_ofFn]
  refine prod_ofFn_eq _ (fun i => B i * A i) ?_ fun i => ?_
  · show B 0 * A 0 = surfaceLift A P M (genA 0 * genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹)
    simp only [map_mul, map_inv, surfaceLift_genA, surfaceLift_genB, hB0, hA0, ← hM]
    group
  · show B i.succ * A i.succ = B i.castSucc * A i.castSucc *
      surfaceLift A P M (genA i.succ * genB i.succ * (genA i.succ)⁻¹ * (genB i.succ)⁻¹)
    rw [← hB i.castSucc i.succ (by simp)]
    simp only [map_mul, map_inv, surfaceLift_genA, surfaceLift_genB,
      ← hA i.castSucc i.succ (by simp), ← hM]
    group

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
