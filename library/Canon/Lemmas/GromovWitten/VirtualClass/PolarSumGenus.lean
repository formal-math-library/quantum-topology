/-
The genus and the stability of disjoint unions of polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSum
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Components

/-!
# Stability of disjoint unions of polar maps

A disjoint union of polar maps has the components of its parts, and it is stable if they are.

## Main results

* `GromovWitten.PolarMap.stable_sum_iff`
* `GromovWitten.PolarMap.sum_genus_sumCurve`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.PolarMap

variable {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {ν : Fin N → ℕ}
  (P : ∀ v, PolarMap (μ v)) (σ : (Σ v, Fin (n v)) ≃ Fin N)

/-- The inclusion of a part is an open embedding. -/
theorem isOpenEmbedding_inSum (v : Fin a) : IsOpenEmbedding (inSum P σ v) :=
  IsOpenEmbedding.sigmaMk (σ := fun v => (P v).curve.carrier)

theorem bijective_inSum :
    Bijective fun p : Σ v, (P v).curve.carrier => inSum P σ p.1 p.2 :=
  bijective_id

/-- The branches of nodes on a disjoint union are those of its parts. -/
theorem inSum_mem_branchSet {v : Fin a} {x : (P v).curve.carrier} :
    inSum P σ v x ∈ (sumCurve P σ).branchSet ↔ x ∈ (P v).curve.branchSet := by
  rw [NodalCurve.mem_branchSet_iff_exists_pair, NodalCurve.mem_branchSet_iff_exists_pair,
    nodePairs_sumCurve]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨w, z, hz', rfl⟩ := mem_iUnion.1 hz
    obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.1 hx
    obtain rfl : w = v := congrArg Sigma.fst hxy
    exact ⟨z, hz', injective_inSum P σ w hxy ▸ hy⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨_, mem_iUnion.2 ⟨v, z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- The special points of a disjoint union are those of its parts. -/
theorem inSum_mem_specialSet {v : Fin a} {x : (P v).curve.carrier} :
    inSum P σ v x ∈ (sumCurve P σ).specialSet ↔ x ∈ (P v).curve.specialSet := by
  refine or_congr (inSum_mem_branchSet P σ) ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨⟨w, i⟩, rfl⟩ := σ.surjective k
    rw [mark_sumCurve] at hk
    obtain rfl : w = v := congrArg Sigma.fst hk
    exact ⟨i, injective_inSum P σ w hk⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, mark_sumCurve P σ v i⟩

/-- **A disjoint union is stable** exactly when its parts are. -/
theorem stable_sum_iff (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i) :
    (∀ x : (sum P σ hσ).curve.carrier,
      (∀ y ∈ connectedComponent x, (sum P σ hσ).toFun y = (sum P σ hσ).toFun x) →
        2 < 2 * Surface.genus (connectedComponent x) +
          ((sum P σ hσ).curve.specialSet ∩ connectedComponent x).ncard) ↔
      ∀ v, ∀ x : (P v).curve.carrier,
        (∀ y ∈ connectedComponent x, (P v).toFun y = (P v).toFun x) →
          2 < 2 * Surface.genus (connectedComponent x) +
            ((P v).curve.specialSet ∩ connectedComponent x).ncard := by
  have key (v : Fin a) (x : (P v).curve.carrier) :
      ((∀ y ∈ connectedComponent (inSum P σ v x), (sum P σ hσ).toFun y = (P v).toFun x) ↔
        ∀ y ∈ connectedComponent x, (P v).toFun y = (P v).toFun x) ∧
      Surface.genus (connectedComponent (inSum P σ v x)) = Surface.genus (connectedComponent x) ∧
      ((sumCurve P σ).specialSet ∩ connectedComponent (inSum P σ v x)).ncard =
        ((P v).curve.specialSet ∩ connectedComponent x).ncard := by
    have hc := connectedComponent_apply (isOpenEmbedding_inSum P σ) (bijective_inSum P σ) v x
    refine ⟨?_, genus_connectedComponent_apply (isOpenEmbedding_inSum P σ)
      (bijective_inSum P σ) v x, ?_⟩
    · rw [hc, forall_mem_image]
      rfl
    · rw [hc, ← ncard_image_of_injective _ (injective_inSum P σ v)]
      congr 1
      ext y
      constructor
      · rintro ⟨hy, y, hyx, rfl⟩
        exact ⟨y, ⟨(inSum_mem_specialSet P σ).1 hy, hyx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
        exact ⟨(inSum_mem_specialSet P σ).2 hy, y, hyx, rfl⟩
  constructor
  · intro h v x hx
    have := h (inSum P σ v x) ((key v x).1.2 hx)
    rwa [(key v x).2.1, (key v x).2.2] at this
  · rintro h ⟨v, x⟩ hx
    have := h v x ((key v x).1.1 hx)
    rwa [← (key v x).2.1, ← (key v x).2.2] at this

/-- **The genus of a disjoint union**: the genera of the parts add up. -/
theorem sum_genus_sumCurve {γ : Fin a → ℕ} (h : ∀ v,
    (∑ᶠ K : ConnectedComponents (P v).curve.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + (P v).curve.nodes + 1 =
        γ v + Nat.card (ConnectedComponents (P v).curve.carrier)) :
    (∑ᶠ K : ConnectedComponents (sumCurve P σ).carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + (sumCurve P σ).nodes + a =
        ∑ v, γ v + Nat.card (ConnectedComponents (sumCurve P σ).carrier) := by
  have hf (v : Fin a) := finite_connectedComponents (P v).curve.carrier
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition (isOpenEmbedding_inSum P σ)
    (bijective_inSum P σ)
  have h3 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h3
  rw [h1, h2, ← h3]
  rfl

end GromovWitten.PolarMap
