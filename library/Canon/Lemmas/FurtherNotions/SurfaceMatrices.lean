import Canon.Lemmas.GordonLitherland.Branched.InteriorLoops
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Export.Knot.SeifertCongruence
import Canon.StandardForms.AlexanderBreadth

/-!
# All Seifert matrices of one surface

A change of basis of the first homology of a Seifert surface replaces a Seifert matrix by a
congruent one, and every congruent matrix arises in this way.

## Main results

* `FurtherNotions.onSurface_transpose_mul_mul`
* `FurtherNotions.isSeifertMatrixOfSurface_iff_congruent`
* `FurtherNotions.exists_isSeifertMatrixOfSurface`
-/

open scoped Manifold ContDiff Topology Matrix
open Knot StandardForms.AlexanderBreadth

namespace FurtherNotions

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Change of basis.**  With a matrix of the Seifert form of a surface every congruent matrix is
one: each basis of the first homology is carried by smooth closed curves. -/
theorem onSurface_transpose_mul_mul (h : IsSeifertMatrix.IsOrientedSurface L F ν)
    {S P : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) (hS : IsSeifertMatrix.OnSurface F ν S) :
    IsSeifertMatrix.OnSurface F ν (Pᵀ * S * P) := by
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hconn : ConnectedSpace F := hType.connectedSpace
  obtain ⟨x₀, a, b, hsm, hrep, hA⟩ := hS
  choose g hg hb using hrep
  let b' := b.map (Matrix.toLinearEquiv b P hP)
  choose g' hg' using fun i => QuotientGroup.mk_surjective (Additive.toMul (b' i))
  choose a' hsm' hga' ha' using fun i =>
    GordonLitherland.exists_contDiff_representsLoop_notMem (isConnected_iff_connectedSpace.2 hconn)
      L.isClosed_carrier hint hedge (g' i)
  have hb' : ∀ i, b' i = Additive.ofMul (Abelianization.of (g' i)) := fun i =>
    (congrArg Additive.ofMul (hg' i)).symm
  refine ⟨x₀, a', b', hsm', fun i => ⟨g' i, hga' i, hb' i⟩, ?_⟩
  filter_upwards [hA, eventually_curveLinkingNumber_eq_sum
    (isCompact_iff_compactSpace.2 hType.compactSpace) hint hedge hν hunit
    (fun γ w hγ hw => (ho γ w hγ hw).1) a g hg hsm a' g' hga' hsm' P fun i => by
      rw [← hb' i]
      simp only [← hb, b', Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]]
    with ε hε hε' i k
  refine Eq.trans ?_ (hε' i k).symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hε l j]
  rfl

/-- The Seifert matrices of a surface do not depend on the choice of the normal field. -/
theorem onSurface_of_normal (hn : n ≠ 0) {ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (h₂ : IsSeifertMatrix.IsOrientedSurface L F ν₂)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν₂ S) :
    IsSeifertMatrix.OnSurface F ν S := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := h
  obtain ⟨-, -, -, hν₂, h1₂, ho₂⟩ := h₂
  have hconn : ConnectedSpace F := hg.connectedSpace
  obtain ⟨x₀, a, b, ha, hb, hS⟩ := hS
  refine ⟨x₀, a, b, ha, hb,
    hS.mono fun ε hε i j => (hε i j).trans (congrArg _ (funext fun t => ?_))⟩
  rw [IsSeifertMatrix.pushOff, IsSeifertMatrix.pushOff, normal_eq_of_orientedSurface hn
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) hint hedge hν.continuous.continuousOn
    hν₂.continuous.continuousOn h1 h1₂ ho ho₂ (a j (Circle.exp t)).2]

/-- **The Seifert matrices of a surface** of one size are the matrices congruent to one of them. -/
theorem isSeifertMatrixOfSurface_iff_congruent (hn : n ≠ 0) {V V' : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrixOfSurface L F V) :
    IsSeifertMatrixOfSurface L F V' ↔
      ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ V' = Pᵀ * V * P := by
  obtain ⟨ν, h, hV⟩ := hV
  constructor
  · rintro ⟨ν₂, h₂, hV'⟩
    obtain ⟨-, P, Q, hPQ, -, e⟩ :=
      Export.exists_congr_of_onSurface h hV (onSurface_of_normal hn h h₂ hV')
    exact ⟨P, Matrix.isUnit_det_of_right_inverse hPQ, e⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨ν, h, onSurface_transpose_mul_mul h hP hV⟩

/-- A connected Seifert surface of genus `g` of a link with `m + 1` components has a Seifert matrix,
and all of them have `2 g + m` rows. -/
theorem exists_isSeifertMatrixOfSurface {m g : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (h : IsConnectedSeifertSurface L F g) :
    (∃ V : Matrix (Fin (2 * g + m)) (Fin (2 * g + m)) ℤ, IsSeifertMatrixOfSurface L F V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrixOfSurface L F V → r = 2 * g + m := by
  obtain ⟨⟨ν, h⟩, hg⟩ := h
  obtain ⟨V, hV⟩ := h.exists_onSurface_of_isOfType hg
  exact ⟨⟨V, ν, h, hV⟩, fun r V' ⟨ν₂, h₂, hV'⟩ =>
    (Export.exists_congr_of_onSurface h (onSurface_of_normal m.succ_ne_zero h h₂ hV') hV).1⟩

end FurtherNotions
