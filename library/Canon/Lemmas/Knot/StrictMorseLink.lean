/-
Morse links of Euclidean 3-space whose critical points are at pairwise distinct heights.
-/
import Canon.Knot.LinkBridgeNumber
import Canon.Lemmas.Knot.StrictMorse
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Morse links with distinct critical values

A small vertical perturbation moves the critical levels of the height on a Morse link apart, those
of one component and those of different ones.  So the bridge number of a link is also the least
number of maxima in general position with respect to the height.

## Main results

* `Knot.linkBridgeNumber_eq_sInf_distinct_critical_values`
-/

open Real Set Filter Topology
open scoped Manifold ContDiff

namespace Knot

open Perturbation

variable {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- **Morse links with distinct critical values.**  Every Morse link of `ℝ³` is isotopic to a Morse
link on which the height has as many maxima and distinct critical points are at distinct
heights. -/
theorem Link.exists_isotopic_isMorse_pairwise_distinct_critical_values (hL : L.IsMorse) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧
      (∀ i j s t, deriv (L'.height i) s = 0 → deriv (L'.height j) t = 0 →
        L'.height i s = L'.height j t → L' i s = L' j t) ∧
      (⋃ i, heightMaxima (L'.component i)).encard = (⋃ i, heightMaxima (L.component i)).encard := by
  obtain ⟨ε, hε, hpert⟩ := L.exists_pos_forall_isotopic_add
  have hsmooth : ∀ i, ContDiff ℝ ∞ (L.height i) := fun i => L.contDiff_coord i 2
  have hper : ∀ i, Function.Periodic (L.height i) (2 * π) := fun i => L.periodic_coord i 2
  choose φ hφs hφp hφ0 hφ1 hcrit hconst hdist using fun i =>
    exists_plateau_perturbation (hsmooth i) (hper i) (hL i) (half_pos hε)
  -- the critical values of a component
  have hfin : ∀ i, {v | ∃ t, deriv (L.height i) t = 0 ∧ L.height i t + φ i t = v}.Finite := by
    intro i
    refine ((NondegenerateCritical.finite_critical ((hsmooth i).of_le (by norm_cast)) (hL i) 0
      (2 * π)).image fun t => L.height i t + φ i t).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := exists_int_sub_mul_mem_Ico Real.two_pi_pos t
    refine ⟨t - k * (2 * π), ⟨Ico_subset_Icc_self hk, ?_⟩, ?_⟩
    · rw [(periodic_deriv (hper i)).sub_int_mul_eq k]
      exact ht
    · simp only [(hper i).sub_int_mul_eq k, (hφp i).sub_int_mul_eq k]
  -- constants that separate the critical values of different components
  obtain ⟨δ, hδ, hδbad⟩ := (Ioo_infinite (show (0 : ℝ) < ε / (2 * (n + 1)) by positivity)
    ).exists_notMem_finite (finite_iUnion fun p : Fin n × Fin n =>
      ((hfin p.1).prod (hfin p.2)).image fun v : ℝ × ℝ => (v.2 - v.1) / ((p.1 : ℝ) - (p.2 : ℝ)))
  have hsep : ∀ i j s t, deriv (L.height i) s = 0 → deriv (L.height j) t = 0 →
      L.height i s + (φ i s + δ * i) = L.height j t + (φ j t + δ * j) → i = j := by
    intro i j s t hs ht hst
    by_contra hij
    have hij' : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h))
    refine hδbad (mem_iUnion.2 ⟨(i, j), (_, _), ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, ?_⟩)
    rw [div_eq_iff hij']
    linarith
  have hδi : ∀ i : Fin n, |δ * i| ≤ ε / 2 := fun i => by
    have hi : (i : ℝ) ≤ n + 1 := by exact_mod_cast i.2.le.trans (Nat.le_succ n)
    rw [abs_of_nonneg (mul_nonneg hδ.1.le (Nat.cast_nonneg _))]
    calc δ * i ≤ ε / (2 * (n + 1)) * (n + 1) :=
          mul_le_mul hδ.2.le hi (Nat.cast_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨L', hL', hiso⟩ := hpert (fun i t => (φ i t + δ * i) • e)
    (fun i => ((hφs i).add contDiff_const).smul contDiff_const)
    (fun i t => by simp only; rw [hφp i t])
    (fun i t => by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      linarith [abs_add_le (φ i t) (δ * i), hφ0 i t, hδi i])
    (fun i t => by
      have hd : HasDerivAt (fun t => (φ i t + δ * i) • e) (deriv (φ i) t • e) t :=
        (((hφs i).differentiable (by simp) t).hasDerivAt.add_const _).smul_const e
      rw [hd.deriv, norm_smul, he, mul_one, Real.norm_eq_abs]
      linarith [hφ1 i t])
  have hheight : ∀ i t, L'.height i t = L.height i t + (φ i t + δ * i) := by
    intro i t
    show L' i t 2 = L i t 2 + (φ i t + δ * i)
    rw [hL' i t]
    simp [e]
  have hcrit' : ∀ i t, deriv (L'.height i) t = 0 → deriv (L.height i) t = 0 := by
    intro i t ht
    refine hcrit i t ?_
    rw [← ht, ← deriv_add_const (δ * i)]
    exact congrArg (deriv · t) (funext fun s => (hheight i s).trans (add_assoc _ _ _).symm).symm
  have hev : ∀ i t, deriv (L.height i) t = 0 →
      L'.height i =ᶠ[𝓝 t] fun s => L.height i s + (φ i t + δ * i) := by
    intro i t ht
    filter_upwards [hconst i t ht] with s hs
    rw [hheight i s, hs]
  have hmax : ∀ i t, IsLocalMax (L'.height i) t ↔ IsLocalMax (L.height i) t := by
    intro i t
    constructor
    · intro h
      filter_upwards [h, hev i t (hcrit' i t h.deriv_eq_zero)] with s hs hs'
      linarith [hheight i t]
    · intro h
      filter_upwards [h, hev i t h.deriv_eq_zero] with s hs hs'
      linarith [hheight i t]
  have hdisj : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      Pairwise (Function.onFun Disjoint fun i => heightMaxima (K.component i)) := by
    intro K i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl, -⟩ ⟨t, ht, -⟩
    exact hij (K.injective ht).1.symm
  refine ⟨L', hiso, fun i t ht => ?_, fun i j s t hs ht hst => ?_, ?_⟩
  · have h0 := hcrit' i t ht
    have h1 : deriv (L'.height i) =ᶠ[𝓝 t] deriv (L.height i) := by
      filter_upwards [(hev i t h0).eventually_nhds] with u hu
      have hu' : L'.height i =ᶠ[𝓝 u] fun s => L.height i s + (φ i t + δ * i) := hu
      rw [hu'.deriv_eq, deriv_add_const]
    rw [h1.deriv_eq]
    exact hL i t h0
  · rw [hheight, hheight] at hst
    obtain rfl := hsep i j s t (hcrit' i s hs) (hcrit' j t ht) hst
    obtain ⟨k, hk⟩ := hdist i s t (hcrit' i s hs) (hcrit' i t ht) (by linarith)
    rw [show s = t + k * (2 * π) by linarith]
    exact (L'.periodic i).int_mul k t
  · rw [encard_iUnion_of_finite (hdisj L'), encard_iUnion_of_finite (hdisj L)]
    refine finsum_congr fun i => (L'.encard_setOf_isLocalMax_coord i 2).trans
      (Eq.trans ?_ (L.encard_setOf_isLocalMax_coord i 2).symm)
    exact congrArg _ (Set.ext fun t => and_congr_right fun _ => hmax i t)

/-- **The bridge number of a link in general position**: it is also the least number of maxima of
the height on the Morse links of its isotopy class on which distinct critical points are at distinct
heights. -/
theorem linkBridgeNumber_eq_sInf_distinct_critical_values :
    linkBridgeNumber L =
      sInf {b : ℕ | ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' ∧ L'.IsMorse ∧
        (∀ i j s t, deriv (L'.height i) s = 0 → deriv (L'.height j) t = 0 →
          L'.height i s = L'.height j t → L' i s = L' j t) ∧
        (⋃ i, heightMaxima (L'.component i)).encard = b} := by
  refine congrArg sInf (Set.ext fun b => ⟨?_, fun ⟨L', h, hM, _, hb⟩ => ⟨L', h, hM, hb⟩⟩)
  rintro ⟨L', h, hM, hb⟩
  obtain ⟨L'', h', hM', hd, hb'⟩ :=
    L'.exists_isotopic_isMorse_pairwise_distinct_critical_values hM
  exact ⟨L'', h.trans h', hM', hd, hb'.trans hb⟩

end Knot
