/-
The value of a dual cocycle on a fibre of a bidisc is a number of intersections.
-/
import Canon.Lemmas.FurtherNotions.TransverseCount.Meridian
import Canon.Lemmas.MixedLemmas.Duality.CapDual

/-!
# The dual cocycle of a surface on a transverse disc

Let `α` be a cocycle with compact support that is dual to a closed oriented surface in an oriented
manifold of dimension four, and let a bidisc `D² × D²` be embedded there whose outer part
`D² × S¹` lies off the support.  The value of `α` on a disc parallel to `0 × D²` is the number of
intersections of the surface with `0 × D²`.

## Main result

* `TransverseCount.IsPositiveBidisc.apply_backMap_eq_sum`
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Metric Set
open SingularSimplex (affineSimplex)
open MixedLemmas.Duality
open scoped Manifold

noncomputable section

namespace TransverseCount

/-- The size of the box. -/
theorem boxSize : (13 / 16 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by constructor <;> norm_num

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {O : singularChain Y 4 → Y → Prop}
  {e : C(↥fullHandle, Y)}

/-- **The dual cocycle of a surface on a transverse disc.** -/
theorem IsPositiveBidisc.apply_backMap_eq_sum (he : IsPositiveBidisc O e) (hO : IsOrientation O)
    {W : Set Y} (heW : ∀ q : ↥fullHandle, 13 / 16 ≤ ‖(q : Plane × Plane).2‖ → e q ∉ W)
    {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace Plane F] [IsManifold (𝓡 2) 1 F]
    {oF : Manifold.Orientation (𝓡 2) F} {a : singularChain F 2}
    (ha : Manifold.IsFundamentalCycle oF a) {f : C(F, Y)} (hf : ∀ y, f y ∈ W)
    {α : singularCochain Y ℤ 2} (hα : IsDual O W 2 2 α (singularChainPush 2 f a)) {ι : Type}
    [Fintype ι] {x : ι → F} (hx : Function.Injective x)
    (hpre : ∀ y, f y ∈ middleDisc e ↔ y ∈ range x)
    (hd : ∀ i, MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => normalPart e (f y)) (x i)) {ε : ι → ℤ}
    (hε : ∀ i, ε i = 1 ∧ oF.PreservesAt (Manifold.Orientation.euclidean 2)
        (fun y => normalPart e (f y)) (x i) ∨
      ε i = -1 ∧ oF.PreservesAt (-Manifold.Orientation.euclidean 2)
        (fun y => normalPart e (f y)) (x i)) :
    α (affineSimplex (e.comp (backMap boxSize)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
      α (affineSimplex (e.comp (backMap boxSize)) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) =
        ∑ i, ε i := by
  obtain ⟨w, hw, hwD, hfront, hF⟩ := exists_meridianCochain he.injective he.isOpen_image
  have hWN : W ⊆ (rim e)ᶜ := by
    rintro _ hy ⟨q, hq, rfl⟩
    exact heW q (le_trans (by norm_num) hq) hy
  obtain ⟨K, hK, hKW, hαK, μ, hμW, hμ, v, hv, hvμ⟩ := hα
  have h1 := he.linearCombination_cochainCup hO boxSize (isClosed_rim e).isOpen_compl hK
    (hKW.trans hWN) (fun q hq ⟨p, hp, hpq⟩ => by
      obtain rfl := he.injective hpq
      exact absurd (hp.trans hq) (by norm_num))
    (fun q hq hqK => heW q hq (hKW hqK)) hw hwD hαK (singularChainsIn_mono hWN _ hμW) hμ
  rw [hfront boxSize (by norm_num), one_mul] at h1
  have h2 := hF ha f (fun y hy => hWN (hf y) hy) hx hpre hd hε
  have h3 : Finsupp.linearCombination ℤ w (singularChainBoundary Y 3 v) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ)]
    exact (hw.mono hWN).linearCombination_eq_zero hv
  rw [hvμ, map_sub, sub_eq_zero] at h3
  exact h1.symm.trans ((linearCombination_capChain_eq_cochainCupAux 2 2 4 α w μ).symm.trans
    (h3.trans h2))

end TransverseCount
