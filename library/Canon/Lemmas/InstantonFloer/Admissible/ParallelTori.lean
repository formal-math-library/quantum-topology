/-
Two parallel tori in the flat three-torus.
-/
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.InstantonFloer.Admissible.OddTorus
import Canon.Lemmas.InstantonFloer.Admissible.TouchingCurve
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Surface.TypeEuler

/-!
# Two parallel tori

Two parallel tori in the flat three-torus form one surface, the fibre of the square of the map of
one of them.  A closed curve that is odd on each torus is even on their union, whose Euler
characteristic vanishes.

## Main definitions

* `Supplements.parallelTori`: the two tori.

## Main results

* `Supplements.not_isOdd_parallelTori`: no curve is odd on them in total.
* `Supplements.finrank_topEigenspace_parallelTori`: the top summand of the homology is a line for
  a curve that is odd on each.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Supplements

open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open InstantonFloer.Admissible.TorusModel (crossTorus)
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

/-- A closed curve crosses a fibre of the square of a map to the circle in an even number of
points. -/
theorem even_ncard_mul_self {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {w : Set N} {θ : N → ℂ}
    (hθ : IsCircleMap θ) {z : Circle}
    (h : IsTransverseCurve (𝓡 3) (fun y => z * (θ y * θ y)) w) :
    Even (w ∩ {y | z * (θ y * θ y) = 1}).ncard := by
  obtain ⟨n, c, hc⟩ := exists_isCircles h
  choose m hm using fun k => exists_hasDegree_circle hθ (c k)
  rw [← Nat.not_odd_iff_even, hc.odd_ncard_iff (isCircleMap_turn (hθ.mul hθ) z) h fun k =>
    hasDegree_turn ((hm k).mul (hm k)) z, Finset.sum_add_distrib, Int.not_odd_iff_even]
  exact Even.add_self _

/-- The two tori in the three-torus where the third coordinate is an integer or half of an odd
one. -/
def parallelTori : FibreSurface (𝓡 3) (FlatTorus 3) :=
  .ofMap (θ := fun y => crossTorus.map y * crossTorus.map y)
    (isCircleMap_crossTorus.mul isCircleMap_crossTorus).contMDiff
    (isCircleMap_crossTorus.mul isCircleMap_crossTorus).norm_eq_one fun y _ h => by
      have hd := isCircleMap_crossTorus.contMDiff.mdifferentiable (by simp) y
      rw [Manifold.angularForm_mul _ hd hd (isCircleMap_crossTorus.norm_eq_one y)
        (isCircleMap_crossTorus.norm_eq_one y), ← two_smul ℝ] at h
      exact GaugeAnalysis.TwistedTorus.angularForm_thirdPhase_ne_zero y
        ((smul_eq_zero.1 h).resolve_left two_ne_zero)

/-- A curve is never odd on them in total. -/
theorem not_isOdd_parallelTori (w : Set (FlatTorus 3)) : ¬parallelTori.IsOdd w := fun ⟨_, h, ho⟩ =>
  Nat.not_odd_iff_even.2 (even_ncard_mul_self isCircleMap_crossTorus h) ho

/-- They are the fibres of the map over `1` and `-1`. -/
theorem mem_parallelTori {y : FlatTorus 3} :
    y ∈ parallelTori.carrier ↔ crossTorus.map y = 1 ∨ crossTorus.map y = -1 :=
  mul_self_eq_one_iff

/-- The translation by a half turns the map of the surface. -/
theorem exists_map_add_eq_neg :
    ∃ p : FlatTorus 3, ∀ q, crossTorus.map (p + q) = -crossTorus.map q := by
  refine ⟨proj (EuclideanSpace.single 2 (1 / 2)), fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  change GaugeAnalysis.TwistedTorus.thirdPhase _ = -GaugeAnalysis.TwistedTorus.thirdPhase _
  rw [← Manifold.FlatTorus.proj_add, GaugeAnalysis.TwistedTorus.thirdPhase,
    Manifold.FlatTorus.torusPhase_proj, Manifold.FlatTorus.torusPhase_proj, neg_eq_neg_one_mul,
    ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  congr 1
  simp [Pi.single_apply]
  ring

/-- The genus of the two tori, from their Euler characteristic, is one. -/
theorem genus_parallelTori : parallelTori.genus = 1 := by
  obtain ⟨p, hp⟩ := exists_map_add_eq_neg
  let K : Bool → Set (FlatTorus 3) := fun b => {y | crossTorus.map y = cond b 1 (-1)}
  have h1 : Surface.IsOfType (K true) 1 0 0 := isProductOf_threeTorus.1.isOfType
  have hK : ∀ b, Surface.IsOfType (K b) 1 0 0 := fun b => by
    cases b
    · exact h1.of_homeomorph ((Homeomorph.addLeft p).subtype fun q => by simp [K, hp])
    · exact h1
  have hc : Continuous crossTorus.map := isCircleMap_crossTorus.contMDiff.continuous
  have h2 := (BarNatan.Underlying.eulerCharacteristic_biUnion (s := Finset.univ) (K := K)
    (fun b _ => (isClosed_eq hc continuous_const).isCompact)
    (fun b _ b' _ h => disjoint_left.2 fun y hy hy' => h (by
      have h3 := hy.symm.trans hy'
      revert h3
      cases b <;> cases b' <;> norm_num))
    fun b _ => (hK b).eulerCharacteristic_eq_of_compact.1).2
  have h3 : ⋃ b ∈ Finset.univ, K b = parallelTori.carrier := by
    ext y
    simp [K, mem_parallelTori, or_comm]
  rw [h3] at h2
  simp [FibreSurface.genus, h2, fun b => (hK b).eulerCharacteristic_eq_of_compact.2]

/-- They are not connected. -/
theorem not_isConnected_parallelTori : ¬IsConnected parallelTori.carrier := fun h => by
  obtain ⟨p, hp⟩ := exists_map_add_eq_neg
  have hc : Continuous crossTorus.map := isCircleMap_crossTorus.contMDiff.continuous
  have h1 := h.isPreconnected.image (fun y => (crossTorus.map y).re)
    (Complex.continuous_re.comp hc).continuousOn
  have h2 : ∃ q, crossTorus.map q = 1 := by
    obtain ⟨q, hq⟩ := h.nonempty
    obtain hq | hq := mem_parallelTori.1 hq
    exacts [⟨q, hq⟩, ⟨p + q, by rw [hp, hq, neg_neg]⟩]
  obtain ⟨q, hq⟩ := h2
  obtain ⟨y, hy, h0⟩ := h1.Icc_subset
    ⟨p + q, mem_parallelTori.2 (.inr (by rw [hp, hq])), by simp [hp, hq]⟩
    ⟨q, mem_parallelTori.2 (.inl hq), by simp [hq]⟩
    (show (0 : ℝ) ∈ Icc (-1) 1 by simp)
  obtain h3 | h3 := mem_parallelTori.1 hy <;> simp [h3] at h0

/-- **The top summand for two parallel tori** is a line, if the curve is odd on each torus. -/
theorem finrank_topEigenspace_parallelTori {w : Set (FlatTorus 3)} (h : crossTorus.IsOdd w)
    {a : FloerData (FlatTorus.orientation 3) w} (d : OrientationData a) :
    finrank ℂ ↥(topEigenspace (d.mu parallelTori) d.muPoint parallelTori.genus) = 1 := by
  obtain ⟨z, h, ho⟩ := h
  obtain ⟨-, h0, -, h1⟩ := values_oddCurve h ho d
  have h2 : (d.mu parallelTori : End ℂ d.homology) = 0 :=
    h0 _ (isCircleMap_crossTorus.mul isCircleMap_crossTorus)
  rwa [topEigenspace, h2, genus_parallelTori, inf_eq_right.2]
  exact fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩

end Supplements
