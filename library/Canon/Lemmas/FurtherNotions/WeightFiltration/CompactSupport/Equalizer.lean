/-
Equalisers of regular maps to the one-point compactification of the complex points of a variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Closure
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Preimage
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Refinement

/-!
# Equalisers over the one-point compactification

Two regular maps from smooth projective varieties to the one-point compactification of the complex
points of a separated scheme agree on a closed set of pairs of points.  So fibre products over the
compactification are projective varieties.

## Main results

* `FurtherNotions.WeightFiltration.isClosedLocus_toOnePoint_eq`
-/

open CategoryTheory MvPolynomial AlgebraicGeometry Module Module.Grassmannian Set FurtherTheory
  Topology
open StatementNotions.SchemePoints

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}

/-- The complex points of a scheme locally of finite type form a locally compact space. -/
theorem weaklyLocallyCompactSpace_analyticPoints [LocallyOfFiniteType π] :
    WeaklyLocallyCompactSpace (analyticPoints (Over.mk π)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := basePoint p) (U := ⊤) trivial
  have : LocallyOfFiniteType (Over.mk π).hom := ‹_›
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_homeomorph_complexAlgebraic (X := Over.mk π) hU
  have : LocallyCompactSpace S := hS.isAlgebraic.isClosed.locallyCompactSpace
  have := e.isOpenEmbedding.locallyCompactSpace
  obtain ⟨C, hC, hpC⟩ := exists_compact_mem_nhds (⟨p, mem_pointsIn_iff.2 hpU⟩ : pointsIn U)
  exact ⟨_, hC.image continuous_subtype_val,
    (isOpen_pointsIn U).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hpC⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → SmoothProjectiveVariety}

/-- A regular function on an open `U` pulls back to a quotient of polynomials on the families whose
member at `i` has its image in `U`. -/
theorem isQuotientAt_evalHom {i : ι} {ε : (Y i).points → OnePoint (analyticPoints (Over.mk π))}
    (hε : IsRegularToOnePoint π (Y i) ε) {U : X.Opens} {y : ∀ i, (Y i).points}
    {q : analyticPoints (Over.mk π)} (hy : ε (y i) = q) (hq : q ∈ pointsIn (X := Over.mk π) U)
    {D : Type*} (κ : D → ∀ i, (Y i).points) (p : D → pointsIn (X := Over.mk π) U)
    (hp : ∀ z, ε (κ z i) = (p z).1) (s : Γ(X, U)) :
    IsQuotientAt (fun z => familyPoint Y (κ z)) (fun z => evalHom (p z).1 (p z).2 s)
      (familyPoint Y y) := by
  let E := coordinateEquiv fun i => (Y i).dim
  have hx : ∀ x, factor E (fun i => (Y i).points) ⟨familyPoint Y x, x, rfl⟩ = x :=
    factor_productPair E fun i => (Y i).points
  refine IsQuotientAt.comp (isRegularPairMap_factor E (fun i => (Y i).points) i)
    (ι := fun z => ⟨familyPoint Y (κ z), κ z, rfl⟩) (x := ⟨familyPoint Y y, y, rfl⟩) ?_
  simp only [hx]
  exact isQuotientAt_of_isRegularToOnePoint hε s hp (q := ⟨q, hq⟩) hy

/-- The families for which the images of the members at `i` and `j` are equal, or one of them is the
point at infinity, form a closed set. -/
theorem isClosedLocus_infty_or_eq [IsSeparated π] [LocallyOfFiniteType π] (i j : ι)
    {ε : (Y i).points → OnePoint (analyticPoints (Over.mk π))}
    {ε' : (Y j).points → OnePoint (analyticPoints (Over.mk π))}
    (hε : IsRegularToOnePoint π (Y i) ε) (hc : Continuous ε) (hε' : IsRegularToOnePoint π (Y j) ε')
    (hc' : Continuous ε') :
    IsClosedLocus Y
      {y | ε (y i) = OnePoint.infty ∨ ε' (y j) = OnePoint.infty ∨ ε (y i) = ε' (y j)} := by
  refine isZariskiClosedPair_of_separating fun W hW => ?_
  by_cases hWY : W ∈ familyPoint Y '' univ
  · obtain ⟨y, -, rfl⟩ := hWY
    have hy : ¬(ε (y i) = OnePoint.infty ∨ ε' (y j) = OnePoint.infty ∨ ε (y i) = ε' (y j)) :=
      fun h => hW ⟨y, h, rfl⟩
    push Not at hy
    obtain ⟨h₁, h₂, hne⟩ := hy
    obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 h₁
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 h₂
    have hpq : p ≠ q := fun h => hne (by rw [← hp, ← hq, h])
    have : IsSeparated (Over.mk π).hom := ‹_›
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := basePoint p) (U := ⊤) trivial
    obtain ⟨V, hV, hqV, -⟩ := exists_isAffineOpen_mem_and_subset (x := basePoint q) (U := ⊤) trivial
    let _ := (constHom (X := Over.mk π) U).toAlgebra
    let _ := (constHom (X := Over.mk π) V).toAlgebra
    obtain ⟨t, ht, ht₀⟩ := exists_pairHom_ne_zero (X := Over.mk π) hU hV rfl rfl
      ⟨p, mem_pointsIn_iff.2 hpU⟩ ⟨q, mem_pointsIn_iff.2 hqV⟩ hpq
    -- the families over `U × V` and their values
    let D := {z : (∀ i, (Y i).points) × pointsIn (X := Over.mk π) U × pointsIn (X := Over.mk π) V //
      ε (z.1 i) = z.2.1.1 ∧ ε' (z.1 j) = z.2.2.1}
    have hquot : ∀ t, IsQuotientAt (fun z : D => familyPoint Y z.1.1)
        (fun z => pairHom rfl rfl z.1.2.1 z.1.2.2 t) (familyPoint Y y) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simpa only [map_zero] using isQuotientAt_zero
      | tmul s s' =>
        simp only [pairHom_tmul]
        exact (isQuotientAt_evalHom hε hp.symm (mem_pointsIn_iff.2 hpU) _ _ (fun z => z.2.1) s).mul
          (isQuotientAt_evalHom hε' hq.symm (mem_pointsIn_iff.2 hqV) _ _ (fun z => z.2.2) s')
      | add s s' hs hs' => simpa only [map_add] using hs.add hs'
    obtain ⟨P, Q, hQ, h⟩ := hquot t
    have hinj : Function.Injective (familyPoint Y) := productPair_injective _ _
    obtain ⟨F, -, -, -, hF, hF'⟩ := FurtherTheory.exists_bihomogeneous_separating
      (isClosedLocus_preimage i (isZariskiClosedPair_notMem_pointsIn hε hc U))
      (hinj.mem_set_image.not.2 fun h => h ⟨p, mem_pointsIn_iff.2 hpU, hp⟩)
    obtain ⟨G, -, -, -, hG, hG'⟩ := FurtherTheory.exists_bihomogeneous_separating
      (isClosedLocus_preimage j (isZariskiClosedPair_notMem_pointsIn hε' hc' V))
      (hinj.mem_set_image.not.2 fun h => h ⟨q, mem_pointsIn_iff.2 hqV, hq⟩)
    refine ⟨F * G * P, fun φ ψ hφ hψ => ?_, ?_⟩
    · rw [map_mul, map_mul, ← h ⟨(y, ⟨p, mem_pointsIn_iff.2 hpU⟩, ⟨q, mem_pointsIn_iff.2 hqV⟩),
        hp.symm, hq.symm⟩ φ ψ hφ hψ]
      exact mul_ne_zero (mul_ne_zero (hF φ ψ hφ hψ) (hG φ ψ hφ hψ)) (mul_ne_zero (hQ φ ψ hφ hψ) ht)
    · rintro _ ⟨z, hz, rfl⟩ φ ψ hφ hψ
      rw [map_mul, map_mul]
      by_cases hzU : ε (z i) ∈ OnePoint.some '' pointsIn (X := Over.mk π) U
      · by_cases hzV : ε' (z j) ∈ OnePoint.some '' pointsIn (X := Over.mk π) V
        · obtain ⟨p', hp'U, hp'⟩ := hzU
          obtain ⟨q', hq'V, hq'⟩ := hzV
          obtain rfl : p' = q' := by
            rcases hz with hz | hz | hz
            · exact absurd (hp'.trans hz) (OnePoint.coe_ne_infty _)
            · exact absurd (hq'.trans hz) (OnePoint.coe_ne_infty _)
            · exact OnePoint.coe_injective (hp'.trans (hz.trans hq'.symm))
          exact mul_eq_zero_of_right _ ((h ⟨(z, ⟨p', hp'U⟩, ⟨p', hq'V⟩), hp'.symm, hq'.symm⟩ φ ψ hφ
            hψ).symm.trans (mul_eq_zero_of_right _ (ht₀ p' hp'U hq'V)))
        · rw [hG' _ ⟨z, hzV, rfl⟩ φ ψ hφ hψ, mul_zero, zero_mul]
      · rw [hF' _ ⟨z, hzU, rfl⟩ φ ψ hφ hψ, zero_mul, zero_mul]
  · obtain ⟨q, -, -, -, hq, hq'⟩ := FurtherTheory.exists_bihomogeneous_separating
      isClosedLocus_univ hWY
    exact ⟨q, hq, fun U hU => hq' U (image_mono (subset_univ _) hU)⟩

/-- Two regular maps to the one-point compactification agree on a closed set of families. -/
theorem isClosedLocus_toOnePoint_eq [IsSeparated π] [LocallyOfFiniteType π] (i j : ι)
    {ε : (Y i).points → OnePoint (analyticPoints (Over.mk π))}
    {ε' : (Y j).points → OnePoint (analyticPoints (Over.mk π))}
    (hε : IsRegularToOnePoint π (Y i) ε) (hc : Continuous ε) (hε' : IsRegularToOnePoint π (Y j) ε')
    (hc' : Continuous ε') : IsClosedLocus Y {y | ε (y i) = ε' (y j)} := by
  have : IsSeparated (Over.mk π).hom := ‹_›
  have := t2Space_analyticPoints (X := Over.mk π)
  have := weaklyLocallyCompactSpace_analyticPoints (π := π)
  have hi : IsClosedLocus Y {y | ε (y i) = OnePoint.infty} := isClosedLocus_preimage i hε.1
  have hj : IsClosedLocus Y {y | ε' (y j) = OnePoint.infty} := isClosedLocus_preimage j hε'.1
  convert ((isClosedLocus_infty_or_eq i j hε hc hε' hc').closure_diff (hi.union hj)).union
    (hi.inter hj) using 1
  have hclosed : IsClosed {y : ∀ i, (Y i).points | ε (y i) = ε' (y j)} :=
    isClosed_eq (hc.comp (continuous_apply i)) (hc'.comp (continuous_apply j))
  refine subset_antisymm (fun y hy => ?_) (union_subset (hclosed.closure_subset_iff.2 ?_) ?_)
  · by_cases h : ε (y i) = OnePoint.infty
    · exact Or.inr ⟨h, hy.symm.trans h⟩
    · exact Or.inl (subset_closure ⟨Or.inr (Or.inr hy), fun h' => h'.elim h fun h' =>
        h (hy.trans h')⟩)
  · rintro y ⟨h | h | h, h'⟩
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'
    · exact h
  · rintro y ⟨h, h'⟩
    exact h.trans h'.symm

end FurtherNotions.WeightFiltration
