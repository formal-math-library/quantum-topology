/-
The integral over a fixed locus as an integral over the curves at the vertices of a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.VertexClass
import Canon.Lemmas.GromovWitten.ToricMaps.EulerClasses

/-!
# The integral over a fixed locus by bundles

The stable maps that a torus fixes and that have one graph are given by the curves at the vertices
of the graph.  So the integral over these maps in the virtual localisation formula is an integral
over a product of moduli spaces of stable curves.  Its integrand is a quotient of the Euler classes
of the bundles of the normalisation sequence and of the deformations and automorphisms of the
domains.

## Main results

* `GromovWitten.CurveGraph.integral_eq_productIntegral`: the integral, with one class for every
  vertex and a number for every edge.
* `GromovWitten.CurveGraph.prod_vertexTerm_mul`: the product of these classes by Euler classes.
-/

open Finset FurtherTheory FurtherNotions StableNodalCurve StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (TorusBundle vertexTerm)

variable {V E n r : ℕ} {Γ : CurveGraph (Fin V) (Fin E) n}

/-- The number of marked points of the curve at a vertex. -/
theorem fixedLocus_numPoints (hΓ : Γ.order = endsFirst E n) {v : Fin V}
    (hpt : Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    FixedLocus.numPoints (Γ.genus v) (Γ.endsAt v).length (Γ.marksAt v).length = Γ.numPoints v := by
  have h1 := length_slots hΓ v
  rw [FixedLocus.numPoints, numPoints]
  by_cases hv : Γ.IsPoint v
  · have h3 : 0 < (Γ.endsAt v).length := by
      rw [length_endsAt]
      exact card_pos.2 ((hpt hv).imp fun s hs => mem_edgeEnds.2 hs)
    have h4 : 2 * Γ.genus v + (Γ.slots v).length ≤ 2 := hv
    rw [if_pos hv, if_pos ⟨by omega, by omega⟩]
    omega
  · have h4 : 2 < 2 * Γ.genus v + (Γ.slots v).length := not_le.1 hv
    rw [if_neg hv]
    split_ifs <;> omega

variable {W : Fin V → Fin r → ℂ} {axis : Fin E → Bool → Fin r} {d : Fin E → ℕ}
  (l : Fin E → Fin r → ℤ) (κ : Fin n → ℕ)

/-- The **integral over a fixed locus** as an integral over the moduli of the curves at the vertices
of the graph. -/
theorem integral_eq_productIntegral (hΓ : Γ.order = endsFirst E n)
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) {c : Fin E → ℂ}
    (hc : ∀ k b, endWeight c (k, b) = W (Γ.ends k b) (axis k b) / d k) :
    FixedLocus.integral Γ.genus W (fun k b => (Γ.ends k b, axis k b)) l d
        (fun v => (Γ.marksAt v).map κ) =
      (∏ k, coverClass (W (Γ.ends k false) (axis k false)) (W (Γ.ends k false)) (l k) (d k)) *
        DeligneMumford.productIntegral Γ.genus Γ.numPoints
          (∏ v, Γ.atVertex v (vertexTerm (Γ.genus v) (Γ.numPoints v) (W v)
            ((Γ.endsAt v).map (endWeight c)) ((Γ.marksAt v).map κ))).1 / ∏ k, (d k : ℂ) := by
  have hz : FixedLocus.branches W (fun k b => (Γ.ends k b, axis k b)) d (fun _ => []) =
      fun v => (Γ.endsAt v).map (endWeight c) := funext fun v => by
    refine (List.nil_append _).trans (List.map_congr_left fun s hs => ?_)
    rw [hc, mem_edgeEnds.1 ((mem_endsAt s).1 hs)]
  have key (z : Fin V → List ℂ) (N : Fin V → ℕ) (hN : ∀ v, FixedLocus.numPoints (Γ.genus v)
      (z v).length ((Γ.marksAt v).map κ).length = N v) :
      DeligneMumford.productIntegral Γ.genus (fun v => FixedLocus.numPoints (Γ.genus v)
          (z v).length ((Γ.marksAt v).map κ).length)
        (∏ v, evenPullback ⟨fun y => y v, continuous_apply v⟩ (FixedLocus.vertexClass (Γ.genus v)
          (W v) (z v) ((Γ.marksAt v).map κ)) : evenRing (∀ v, Moduli _ _)).1 =
      DeligneMumford.productIntegral Γ.genus N
        (∏ v, evenPullback ⟨fun y => y v, continuous_apply v⟩ (vertexTerm (Γ.genus v) (N v)
          (W v) (z v) ((Γ.marksAt v).map κ)) : evenRing (∀ v, Moduli _ _)).1 := by
    obtain rfl := funext hN
    rfl
  refine congrArg (_ * · / _) ((key _ Γ.numPoints fun v => ?_).trans ?_)
  · rw [hz, List.length_map, List.length_map, fixedLocus_numPoints hΓ (hpt v)]
  · rw [hz]

/-- The classes of the edges and of the vertices are the quotient of the Euler classes of the
bundles of the normalisation sequence and of the domains. -/
theorem prod_vertexTerm_mul (hΓ : Γ.order = endsFirst E n)
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (hW : ∀ v i, W v i ≠ 0)
    {c : Fin E → ℂ} (hc : ∀ k, c k = W (Γ.ends k false) (axis k false) / d k) (hc0 : ∀ k, c k ≠ 0)
    (hS : ∀ v, Γ.IsPoint v → (Γ.edgeEnds v).card = 2 → ∑ s ∈ Γ.edgeEnds v, endWeight c s ≠ 0) :
    algebraMap ℂ _ (∏ k, coverClass (W (Γ.ends k false) (axis k false)) (W (Γ.ends k false)) (l k)
        (d k)) *
      (∏ v, Γ.atVertex v (vertexTerm (Γ.genus v) (Γ.numPoints v) (W v)
        ((Γ.endsAt v).map (endWeight c)) ((Γ.marksAt v).map κ))) *
      ((Γ.vertexSections W).eulerClass Γ.two_lt_numPoints *
        ((Γ.edgeSections W c fun k i => l k i * d k).moving.eulerClass Γ.two_lt_numPoints *
          (Γ.defBundle c).eulerClass Γ.two_lt_numPoints)) =
    (Γ.endValues W).eulerClass Γ.two_lt_numPoints *
      ((Γ.vertexObstructions W).eulerClass Γ.two_lt_numPoints *
        ((Γ.edgeObstructions W c fun k i => l k i * d k).eulerClass Γ.two_lt_numPoints *
          (Γ.autBundle c).eulerClass Γ.two_lt_numPoints)) *
      ∏ y, (-(Γ.markBundle c y).eulerClass Γ.two_lt_numPoints) ^ κ y := by
  classical
  have h1 := prod_congr (s₁ := univ) rfl fun v _ => congrArg (Γ.atVertex v)
    (vertexTerm_mul_eq (W v) c κ hΓ (hpt v) (hW v) hc0 (hS v))
  simp only [map_mul, prod_mul_distrib, AlgHom.commutes] at h1
  have h2 (k : Fin E) : coverClass (W (Γ.ends k false) (axis k false)) (W (Γ.ends k false)) (l k)
      (d k) * ∏ i, ∏ j ∈ Icc 0 (l k i * d k) with W (Γ.ends k false) i - (j : ℤ) * c k ≠ 0,
        (W (Γ.ends k false) i - j * c k) =
      ∏ i, ∏ j ∈ Ioo (l k i * d k) 0, (W (Γ.ends k false) i - j * c k) := by
    rw [coverClass_eq_prod, ← prod_mul_distrib, hc]
    exact prod_congr rfl fun i _ => div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun j hj =>
      (mem_filter.1 hj).2)
  have h3 : ∏ y, (-(Γ.markBundle c y).eulerClass Γ.two_lt_numPoints) ^ κ y =
      ∏ v, Γ.atVertex v (∏ y with Γ.mark y = v, Γ.markTerm c v y ^ κ y) := by
    rw [← prod_fiberwise univ Γ.mark]
    refine prod_congr rfl fun v _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun y hy => ?_
    rw [neg_eulerClass_markBundle, (mem_filter.1 hy).2, map_pow]
  have h4 (v : Fin V) : (if Γ.IsPoint v then 1 else
      ∏ i, Γ.atVertex v (dualHodgeClass _ _ (W v i))) =
      Γ.atVertex v (if Γ.IsPoint v then 1 else ∏ i, dualHodgeClass _ _ (W v i)) := by
    rw [apply_ite (Γ.atVertex v), map_one, map_prod]
  rw [eulerClass_vertexSections, eulerClass_moving_edgeSections, eulerClass_defBundle,
    eulerClass_endValues, eulerClass_vertexObstructions, eulerClass_edgeObstructions,
    eulerClass_autBundle c hpt, h3, ← prod_congr rfl fun k _ => h2 k, prod_mul_distrib, map_mul,
    prod_congr rfl fun v _ => h4 v]
  set K := algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v))) (∏ k, ∏ i,
    ∏ j ∈ Icc 0 (l k i * d k) with W (Γ.ends k false) i - (j : ℤ) * c k ≠ 0,
      (W (Γ.ends k false) i - j * c k))
  set C := algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v)))
    (∏ k, coverClass (W (Γ.ends k false) (axis k false)) (W (Γ.ends k false)) (l k) (d k))
  linear_combination C * K * h1

end GromovWitten.CurveGraph
