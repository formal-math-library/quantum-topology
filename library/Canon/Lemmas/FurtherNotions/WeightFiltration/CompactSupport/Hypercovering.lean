/-
The weights of cohomology with compact supports from one hypercovering.
-/
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Algebraic
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Cover
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Equalizer
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.WeightPolynomial

/-!
# Weights of cohomology with compact supports

Let `X` be a complex variety.  Deligne's filtration of `H_c^i(X(ℂ); ℚ)` comes from the weight
spectral sequence of a hypercovering of the one-point compactification `X(ℂ)⁺` by smooth projective
varieties: `W_k` is the kernel of the pull-back to its levels `p < i - k`.  The filtration
`FurtherTheory.compactSupportWeightFiltration` is the common kernel over all semi-simplicial smooth
projective varieties over `X(ℂ)⁺` with at most `i - k` levels.  The two agree.

## Main definitions

* `FurtherNotions.WeightFiltration.onePointRegularSpace π`: the regular maps to `X(ℂ)⁺`.

## Main results

* `FurtherNotions.WeightFiltration.compactSupportWeightFiltration_eq_ker`
* `FurtherNotions.WeightFiltration.exists_compactSupportWeightFiltration_eq_ker`
-/

open AlgebraicGeometry AlgebraicTopology CategoryTheory FurtherTheory Module Module.Grassmannian
  Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] [LocallyOfFiniteType π]
  [QuasiCompact π]

/-- The regular maps to the one-point compactification of the points of a complex variety. -/
def onePointRegularSpace : RegularSpace (OnePoint (analyticPoints (Over.mk π))) where
  IsRegular ε := IsRegularToOnePoint π _ ε ∧ Continuous ε
  continuous := And.right
  comp hε hf := ⟨isRegularToOnePoint_comp hε.1 hf, hε.2.comp (continuous_of_isRegularPairMap hf)⟩
  isRegular_sumElim hε hε' := ⟨isRegularToOnePoint_sum (by simpa using hε.1) (by simpa using hε'.1),
    continuous_sumElim hε.2 hε'.2⟩
  isClosedLocus_eq i j _ _ hε hε' := isClosedLocus_toOnePoint_eq i j hε.1 hε.2 hε'.1 hε'.2
  exists_surjective := by
    obtain ⟨S, ε, hε, hc, hsurj⟩ := exists_smoothCover_onePoint π
    exact ⟨S, ε, ⟨hε, hc⟩, hsurj⟩
  exists_homeomorph := exists_homeomorph_onePoint π

variable {r : ℕ} {D : SmoothTruncation pointPair r}

variable {π} in
omit [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] in
/-- A regular map of the lowest level gives a regular augmentation of the realisation. -/
theorem isRegularAugmentation_realisationMap
    (ε : (levelSpace D).Augmentation (OnePoint (analyticPoints (Over.mk π))))
    (hε : ∀ h, IsRegularToOnePoint π _ (ε.toFun h)) :
    IsRegularAugmentation π D ε.realisationMap := by
  have key : ∀ p (hp : p < r), IsRegularToOnePoint π _ (ε.toBase p hp) := by
    intro p
    induction p with
    | zero => exact hε
    | succ p ih => exact fun hp => isRegularToOnePoint_comp (ih _) (D.isRegular_face p hp 0)
  exact fun p => ⟨ε.toBase p.1 p.2, key p.1 p.2, fun _ _ => rfl⟩

variable {π} in
omit [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] in
/-- Every regular augmentation of the realisation comes from a regular map of the lowest level. -/
theorem exists_realisationMap_eq
    {g : C(realisation D, OnePoint (analyticPoints (Over.mk π)))}
    (hg : IsRegularAugmentation π D g) :
    ∃ ε : (levelSpace D).Augmentation (OnePoint (analyticPoints (Over.mk π))),
      (∀ h, IsRegularToOnePoint π _ (ε.toFun h)) ∧ ε.realisationMap = g := by
  choose ε hε hεg using hg
  have hface p (hp : p + 1 < r) i x :
      ε ⟨p, Nat.lt_of_succ_lt hp⟩ (D.face p hp i x) = ε ⟨p + 1, hp⟩ x :=
    (hεg ⟨p, Nat.lt_of_succ_lt hp⟩ _ (stdSimplex.vertex 0)).symm.trans
      ((congrArg g (Quot.sound ⟨p, hp, i, x, _, rfl, rfl⟩).symm).trans (hεg ⟨p + 1, hp⟩ x _))
  have hc (h : 0 < r) : Continuous (ε ⟨0, h⟩) :=
    (g.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_id.prodMk continuous_const)))).congr
        fun x => hεg ⟨0, h⟩ x (stdSimplex.vertex 0)
  let η : (levelSpace D).Augmentation (OnePoint (analyticPoints (Over.mk π))) :=
    ⟨fun h => ⟨ε ⟨0, h⟩, hc h⟩, fun h x => (hface 0 h 0 x).trans (hface 0 h 1 x).symm⟩
  have key : ∀ p (hp : p < r) x, η.toBase p hp x = ε ⟨p, hp⟩ x := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih => exact fun hp x => (ih _ _).trans (hface p hp 0 x)
  refine ⟨η, fun h => hε _, ContinuousMap.ext fun u => Quot.inductionOn u fun u => ?_⟩
  exact (key u.1.1 u.1.2 u.2.1).trans (hεg u.1 u.2.1 u.2.2).symm

/-- The weights of a class with compact supports are those of its extension by zero. -/
theorem mem_compactSupportWeightFiltration_iff_onePoint
    [T2Space (analyticPoints (Over.mk π))] {i k : ℕ}
    {c : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i} :
    c ∈ compactSupportWeightFiltration π i k ↔
      compactSupportToOnePoint _ i c ∈ (onePointRegularSpace π).weightFiltration i k := by
  rw [mem_compactSupportWeightFiltration_iff, RegularSpace.mem_weightFiltration]
  refine forall₃_congr fun r _ D => ⟨fun h ε hε => ?_, fun h g hg => ?_⟩
  · exact h ε.realisationMap (isRegularAugmentation_realisationMap ε fun h0 => (hε h0).1)
  · obtain ⟨ε, hε, rfl⟩ := exists_realisationMap_eq hg
    exact h ε fun h0 => ⟨hε h0, (ε.toFun h0).continuous⟩

/-- **The weight filtration is Deligne's.**  For every hypercovering `D` of `X(ℂ)⁺` by smooth
projective varieties, regular over `X(ℂ)`, with more than `i + 1` levels, `W_k` of `H_c^i(X(ℂ); ℚ)`
is the kernel of the pull-back to the levels `p < i - k` of `D`. -/
theorem compactSupportWeightFiltration_eq_ker [T2Space (analyticPoints (Over.mk π))]
    {ε : (levelSpace D).Augmentation (OnePoint (analyticPoints (Over.mk π)))}
    (hε : ∀ h, IsRegularToOnePoint π _ (ε.toFun h)) (hD : ε.IsHypercovering) {i : ℕ}
    (hi : i + 1 < r) (k : ℕ) (h : i - k ≤ r) :
    compactSupportWeightFiltration π i k = LinearMap.ker (singularCohomologyB.map ℚ ℚ i
      (ε.comp (firstLevelsHom D h).levelSpaceHom).realisationMap ∘ₗ
        compactSupportToOnePoint _ i) := by
  ext c
  rw [mem_compactSupportWeightFiltration_iff_onePoint,
    (onePointRegularSpace π).weightFiltration_eq_ker
      (fun h0 => ⟨hε h0, (ε.toFun h0).continuous⟩) hi
      (ε.map_realisationMap_bijective ((onePointRegularSpace π).isExactBelow hD ℝ ℝ) hi).1 k h]
  rfl

/-- **Such a hypercovering exists.**  In every degree `i` the weight filtration of `H_c^i(X(ℂ); ℚ)`
is given by one hypercovering of `X(ℂ)⁺` by smooth projective varieties, regular over `X(ℂ)`. -/
theorem exists_compactSupportWeightFiltration_eq_ker [T2Space (analyticPoints (Over.mk π))]
    (i : ℕ) : ∃ (D : SmoothTruncation pointPair (i + 2))
      (ε : (levelSpace D).Augmentation (OnePoint (analyticPoints (Over.mk π)))),
      (∀ h, IsRegularToOnePoint π _ (ε.toFun h)) ∧ ε.IsHypercovering ∧
        ∀ k (h : i - k ≤ i + 2), compactSupportWeightFiltration π i k =
          LinearMap.ker (singularCohomologyB.map ℚ ℚ i
            (ε.comp (firstLevelsHom D h).levelSpaceHom).realisationMap ∘ₗ
              compactSupportToOnePoint _ i) := by
  obtain ⟨D, ε, hε, hD⟩ := (onePointRegularSpace π).exists_isHypercovering (i + 2)
  exact ⟨D, ε, fun h => (hε h).1, hD,
    compactSupportWeightFiltration_eq_ker π (fun h => (hε h).1) hD (Nat.lt_succ_self _)⟩

end FurtherNotions.WeightFiltration
