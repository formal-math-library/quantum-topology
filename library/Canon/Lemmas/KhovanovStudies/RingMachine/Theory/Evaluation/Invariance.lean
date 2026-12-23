/-
The lasagna machine over a commutative ring: invariance (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Invariance
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Moves
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Segments

/-!
# Over a commutative ring: invariance

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Invariance`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.sectMove_segMap`: moving a class up its cap and along the parameters at a fixed
  height is moving it along the parameters first and up afterwards.
-/

open Set Filter Topology
open Lasagna.GlTwo.LevelFamily (segPath segPath_zero segPath_one segPath_mem contDiff_segPath
  segPath_rested)
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine.CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {k : Type} [CommRing k] {A : SpaceTheory k}

/-- Moving a class up its cap and along the parameters at a fixed height is moving it along the
parameters first and up afterwards. -/
theorem sectMove_segMap {i : ι} {c : ℝ → P} (hc : ContDiff ℝ ∞ c) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hdom : ∀ s, (c s, h s) ∈ (X.sect i).dom) {b : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hb : ∀ s ∈ S, (c s, b) ∈ (X.sect i).dom) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (n : ℤ) :
    A.segMap (F := fun s => (c s, b)) (hc.prodMk contDiff_const) hS
        (fun s hs => X.sect_regular' i _ (hb s hs)) hx hy (X.isLevelLink_sectLink (hb x hx))
        (X.isLevelLink_sectLink (hb y hy)) n ∘ₗ CappedSystem.sectMove X A (hdom x) (hb x hx) n =
      CappedSystem.sectMove X A (hdom y) (hb y hy) n ∘ₗ
        A.segMap (F := fun s => (c s, h s)) (hc.prodMk hh) convex_univ
          (fun s _ => X.sect_regular' i _ (hdom s)) (mem_univ x) (mem_univ y)
          (X.isLevelLink_sectLink (hdom x)) (X.isLevelLink_sectLink (hdom y)) n := by
  set F₂ : ℝ × ℝ → P × ℝ := fun q => (c q.1, h q.1 + q.2 * (b - h q.1))
  have hF₂ : ContDiff ℝ ∞ F₂ := (hc.comp contDiff_fst).prodMk ((hh.comp contDiff_fst).add
    (contDiff_snd.mul (contDiff_const.sub (hh.comp contDiff_fst))))
  have hC : Convex ℝ (S ×ˢ Icc (0 : ℝ) 1) := hS.prod (convex_Icc 0 1)
  have hreg : ∀ q ∈ S ×ˢ Icc (0 : ℝ) 1, (X.sect i).IsRegular (F₂ q) := fun q hq =>
    X.sect_regular' i _ (X.mem_sect_dom_of_convex (hdom q.1) (hb q.1 hq.1) hq.2.1 hq.2.2)
  have k0 : ∀ s, F₂ (s, 0) = (c s, h s) := fun s => by simp [F₂]
  have k1 : ∀ s, F₂ (s, 1) = (c s, b) := fun s => by simp [F₂]
  have L0 : ∀ s, (X.sect i).IsLevelLink (F₂ (s, 0)) (X.sectLink (hdom s)) := fun s =>
    (k0 s).symm ▸ X.isLevelLink_sectLink (hdom s)
  have L1 : ∀ s (hs : s ∈ S), (X.sect i).IsLevelLink (F₂ (s, 1)) (X.sectLink (hb s hs)) :=
    fun s hs => (k1 s).symm ▸ X.isLevelLink_sectLink (hb s hs)
  have m0 : ∀ s ∈ S, (s, (0 : ℝ)) ∈ S ×ˢ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hs, left_mem_Icc.2 zero_le_one⟩
  have m1 : ∀ s ∈ S, (s, (1 : ℝ)) ∈ S ×ˢ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hs, right_mem_Icc.2 zero_le_one⟩
  have up : ∀ s (hs : s ∈ S), CappedSystem.sectMove X A (hdom s) (hb s hs) n =
      A.segMap hF₂ hC hreg (m0 s hs) (m1 s hs) (L0 s) (L1 s hs) n := fun s hs =>
    pathMap_congr A (funext fun u => by simp [slabPath_eq, slabHeight, F₂, segPath]) _ _ _ _ _ _ n
  have across : A.segMap (F := fun s => (c s, b)) (hc.prodMk contDiff_const) hS
        (fun s hs => X.sect_regular' i _ (hb s hs)) hx hy (X.isLevelLink_sectLink (hb x hx))
        (X.isLevelLink_sectLink (hb y hy)) n =
      A.segMap hF₂ hC hreg (m1 x hx) (m1 y hy) (L1 x hx) (L1 y hy) n :=
    pathMap_congr A (funext fun u => by simp [F₂, segPath]) _ _ _ _ _ _ n
  have below : A.segMap (F := fun s => (c s, h s)) (hc.prodMk hh) convex_univ
        (fun s _ => X.sect_regular' i _ (hdom s)) (mem_univ x) (mem_univ y)
        (X.isLevelLink_sectLink (hdom x)) (X.isLevelLink_sectLink (hdom y)) n =
      A.segMap hF₂ hC hreg (m0 x hx) (m0 y hy) (L0 x) (L0 y) n :=
    pathMap_congr A (funext fun u => by simp [F₂, segPath]) _ _ _ _ _ _ n
  rw [up x hx, up y hy, across, below, A.segMap_segMap, A.segMap_segMap]

end KhovanovStudies.RingMachine.CappedSystem

end
