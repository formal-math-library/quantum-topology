/-
Finitely many discs are isolated by conditions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Breaking
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Isolated
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Matrices

/-!
# Finiteness of the isolated discs

Let discs between two points, of all classes, be isolated by conditions which hold in the limit.  If
the degree falls by as much as the conditions ask, then these discs are finitely many.

## Main results

* `SeidelSmith.HasChains.finite_discs`: the discs.
* `SeidelSmith.finite_signedDiscs`: the discs with their classes.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [MetricSpace W] {d k : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ} {e : X → W} {x z : ↥(Tα ∩ Tβ)} {m : ℤ}
  {S P Q : Set C(closedBall (0 : ℂ) 1, X)} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}

/-- **Finitely many discs** of all classes are isolated by conditions that hold in the limit. -/
theorem HasChains.finite_discs
    (h : HasChains Tα Tβ J e x z (S ∩ {u | IsDiscBetween Tα Tβ J x z u})) (hJ : IsTamedPath Tα Tβ J)
    (hm : 0 < m)
    (hP : ∀ (u : ℕ → C(closedBall (0 : ℂ) 1, X)) y y' v,
      (∀ n, u n ∈ S ∩ {u | IsDiscBetween Tα Tβ J x z u}) → IsDiscBetween Tα Tβ J y y' v →
        TendstoOnParts e u v → v ∈ P)
    (hPdeg : ∀ y y' v, IsDiscBetween Tα Tβ J y y' v → v ∈ P → deg y' + m ≤ deg y)
    (hQ : ∀ (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (t : ℕ → ℝ) y y' v,
      (∀ n, u n ∈ S ∩ {u | IsDiscBetween Tα Tβ J x z u}) → Tendsto (fun n => |t n|) atTop atTop →
        IsDiscBetween Tα Tβ J y y' v → TendstoOnParts e (fun n => translate (t n) (u n)) v → v ∈ Q)
    (hQdeg : ∀ y y' v, IsDiscBetween Tα Tβ J y y' v → v ∈ Q → (∃ b b', v b ≠ v b') →
      deg y' < deg y)
    (he : Topology.IsEmbedding e) (hT : IsStraightPair (d := d) Tα Tβ)
    (hxz : deg x - deg z = m) (hPS : ∀ v ∈ P, IsDiscBetween Tα Tβ J x z v → v ∈ S)
    (hiso : ∀ φ : WhitneyClass Tα Tβ (x : X) z,
      ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
        ∀ᶠ u in 𝓝[S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ] w, u = w) :
    (S ∩ {u | IsDiscBetween Tα Tβ J x z u}).Finite := by
  by_contra hfin
  let f := Set.Infinite.natEmbedding _ hfin
  have : T2Space X := he.t2Space
  obtain ⟨j, hj, v, hv, hxv, hlim⟩ := h.exists_tendsto hJ x.2 hm hP hPdeg hQ hQdeg he.isInducing hxz
    fun n => (f n).2
  have hmem := fun {u : C(closedBall (0 : ℂ) 1, X)} {φ : WhitneyClass Tα Tβ (x : X) z} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hvS := hPS v hv hxv
  have hev : ∀ᶠ n in atTop, (f (j n)).1 = v := by
    refine (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩).eventually (hiso _ v ⟨hvS, hmem.2 ⟨hxv, rfl⟩⟩)
    filter_upwards [hlim.eventually (hT.eventually_mk_eq hJ hxv)] with n hn
    exact ⟨(f (j n)).2.1, hmem.2 ⟨(f (j n)).2.2, hn _⟩⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  exact (hj n.lt_succ_self).ne
    (f.injective (Subtype.ext ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm)))

/-- Finitely many discs, with their classes, are isolated by conditions. -/
theorem finite_signedDiscs {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : (S ∩ {u | IsDiscBetween Tα Tβ J (x : X) z u}).Finite) :
    Finite (SignedDiscs o J G S x z) := by
  have := h.to_subtype
  refine Finite.of_injective (fun t : SignedDiscs o J G S x z =>
    (⟨t.1.2, t.2.1.1, ((mem_moduliSpace_iff hJ x.2 z.2).1 t.2.1.2).1⟩ :
      ↥(S ∩ {u | IsDiscBetween Tα Tβ J (x : X) z u}))) fun t t' htt => ?_
  have h1 : t.1.2 = t'.1.2 := congrArg Subtype.val htt
  obtain ⟨h2, h3⟩ := (mem_moduliSpace_iff hJ x.2 z.2).1 t.2.1.2
  obtain ⟨h4, h5⟩ := (mem_moduliSpace_iff hJ x.2 z.2).1 t'.2.1.2
  refine Subtype.ext (Prod.ext (h3.symm.trans (Eq.trans ?_ h5)) h1)
  simp only [h1]

end SeidelSmith
