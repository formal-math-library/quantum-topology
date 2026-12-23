/-
Chains of labelled simplices of the levels of an augmented semi-simplicial space.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Duality

/-!
# Chains of labelled simplices

The combinations of labelled simplices of the levels of an augmented semi-simplicial space form a
triple complex.

## Main definitions

* `FurtherNotions.WeightFiltration.IsLabelledCycle`: the labelled cycles.
* `FurtherNotions.WeightFiltration.labelledBoundary`: the boundary of a family of combinations.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial

noncomputable section

namespace FurtherNotions.WeightFiltration

section

variable (S : Type) [TopologicalSpace S] (b q : ℕ)

/-- The formal combinations of labelled simplices. -/
abbrev LabelledChain : Type := LabelledSimplex S b q →₀ ℤ

/-- The alternating sum of the faces of the simplices. -/
def simplexBoundary : LabelledChain S b (q + 1) →ₗ[ℤ] LabelledChain S b q :=
  alternatingSum fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of S)).δ j)

/-- The alternating sum of what arises from leaving out a label. -/
def labelBoundary : LabelledChain S (b + 1) q →ₗ[ℤ] LabelledChain S b q :=
  alternatingSum fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id

variable {S b q} {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {n : ℕ}

/-- The alternating sum of the images under the maps `e j`. -/
def faceBoundary (e : Fin n → C(S, T)) : LabelledChain S b q →ₗ[ℤ] LabelledChain T b q :=
  alternatingSum fun j => Prod.map (e j ∘ ·) (singularSimplexMap q (e j))

/-- Two boundaries in a row are zero. -/
theorem simplexBoundary_simplexBoundary (z : LabelledChain S b (q + 2)) :
    simplexBoundary S b q (simplexBoundary S b (q + 1) z) = 0 := by
  unfold simplexBoundary
  refine alternatingSum_alternatingSum (fun i j hij u => ?_) z
  simp only [Prod.map_apply', id]
  rw [SSet.δ_comp_δ_apply hij]

/-- Leaving out two labels gives zero. -/
theorem labelBoundary_labelBoundary (z : LabelledChain S (b + 2) q) :
    labelBoundary S b q (labelBoundary S (b + 1) q z) = 0 := by
  unfold labelBoundary
  exact alternatingSum_alternatingSum (fun _ _ hij u => Prod.ext (funext fun k => congrArg u.1
    (DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom
      (SimplexCategory.δ_comp_δ hij)) k)) rfl) z

/-- The boundary commutes with leaving out a label. -/
theorem simplexBoundary_labelBoundary (z : LabelledChain S (b + 1) (q + 1)) :
    simplexBoundary S b q (labelBoundary S b (q + 1) z) =
      labelBoundary S b q (simplexBoundary S (b + 1) q z) := by
  unfold simplexBoundary labelBoundary
  refine alternatingSum_comm ?_ z
  exact fun _ _ _ => Prod.ext rfl rfl

/-- The boundary commutes with the alternating sums of images. -/
theorem simplexBoundary_faceBoundary (e : Fin n → C(S, T)) (z : LabelledChain S b (q + 1)) :
    simplexBoundary T b q (faceBoundary e z) = faceBoundary e (simplexBoundary S b q z) := by
  unfold simplexBoundary faceBoundary
  refine alternatingSum_comm ?_ z
  exact fun i j u => Prod.ext rfl (δ_singularSimplexMap q (e j) i u.2)

/-- The boundary without labels. -/
theorem lmapDomain_snd_simplexBoundary (z : LabelledChain S b (q + 1)) :
    lmapDomain ℤ ℤ Prod.snd (simplexBoundary S b q z) =
      simplexSum S q (lmapDomain ℤ ℤ Prod.snd z) := by
  unfold simplexBoundary
  refine lmapDomain_alternatingSum ?_ z
  exact fun _ _ => rfl

/-- Leaving out one of two labels gives zero without labels. -/
theorem lmapDomain_snd_labelBoundary (z : LabelledChain S 1 q) :
    lmapDomain ℤ ℤ Prod.snd (labelBoundary S 0 q z) = 0 := by
  unfold labelBoundary
  refine (lmapDomain_alternatingSum (g' := Prod.snd) (f' := fun _ => id) ?_ _).trans ?_
  · exact fun _ _ => rfl
  · simp [alternatingSum]

/-- The alternating sum of the images without labels. -/
theorem lmapDomain_snd_faceBoundary (e : Fin n → C(S, T)) (z : LabelledChain S b q) :
    lmapDomain ℤ ℤ Prod.snd (faceBoundary e z) =
      alternatingSum (fun j => singularSimplexMap q (e j)) (lmapDomain ℤ ℤ Prod.snd z) := by
  unfold faceBoundary
  refine lmapDomain_alternatingSum ?_ z
  exact fun _ _ => rfl

/-- Leaving out a label commutes with the alternating sums of images. -/
theorem labelBoundary_faceBoundary (e : Fin n → C(S, T)) (z : LabelledChain S (b + 1) q) :
    labelBoundary T b q (faceBoundary e z) = faceBoundary e (labelBoundary S b q z) := by
  unfold labelBoundary faceBoundary
  refine alternatingSum_comm ?_ z
  exact fun _ _ _ => Prod.ext rfl rfl

/-- Two alternating sums of faces in a row are zero. -/
theorem faceBoundary_faceBoundary {e : Fin (n + 1) → C(T, U)} {e' : Fin (n + 2) → C(S, T)}
    (h : ∀ i j : Fin (n + 1), i ≤ j → ∀ x, e i (e' j.succ x) = e j (e' i.castSucc x))
    (z : LabelledChain S b q) : faceBoundary e (faceBoundary e' z) = 0 := by
  unfold faceBoundary
  exact alternatingSum_alternatingSum (fun i j hij u => Prod.ext (funext fun k => h i j hij (u.1 k))
    (SingularSimplex.ext_toMap fun _ => h i j hij _)) z

end

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- The combinations `z p b q` of labelled simplices of the levels `Y_(p + 1)` form a **labelled
cycle**. -/
def IsLabelledCycle (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p))
    (z : ∀ p b q, LabelledChain (Y (p + 1)) b q) : Prop :=
  ∀ p b q, simplexBoundary _ b q (z p b (q + 1)) =
    labelBoundary _ b q (z p (b + 1) q) + (-1 : ℤ) ^ b • faceBoundary (d (p + 1)) (z (p + 1) b q)

/-- The **boundary** of a family of combinations of labelled simplices. -/
def labelledBoundary (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p))
    (u : ∀ p b q, LabelledChain (Y (p + 1)) b q) (p b q : ℕ) : LabelledChain (Y (p + 1)) b q :=
  simplexBoundary _ b q (u p b (q + 1)) + labelBoundary _ b q (u p (b + 1) q) +
    (-1 : ℤ) ^ b • faceBoundary (d (p + 1)) (u (p + 1) b q)

/-- Boundaries are cycles. -/
theorem isLabelledCycle_labelledBoundary
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (u : ∀ p b q, LabelledChain (Y (p + 1)) b q) : IsLabelledCycle d (labelledBoundary d u) := by
  intro p b q
  simp only [labelledBoundary, map_add, map_zsmul, simplexBoundary_simplexBoundary,
    labelBoundary_labelBoundary, simplexBoundary_labelBoundary, simplexBoundary_faceBoundary,
    labelBoundary_faceBoundary, faceBoundary_faceBoundary (hd (p + 1)), pow_succ]
  module

end FurtherNotions.WeightFiltration
