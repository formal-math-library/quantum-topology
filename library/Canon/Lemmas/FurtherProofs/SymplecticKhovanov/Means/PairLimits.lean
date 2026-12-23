/-
The limits of discs with conditions between any two points.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.FiniteDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairEnds

/-!
# Limits of discs with conditions

A set of discs between the points of two subsets, with conditions, converges up to breaking, and the
limits are regular.  Then the isolated discs are finitely many, and a sequence of discs over a class
of the next degree converges to such a disc or breaks into an isolated disc and a rigid one.

## Main definitions

* `SeidelSmith.HasLimits Tα Tβ J e deg m S P Q`: the discs of `S`, their limits and the rest.

## Main results

* `SeidelSmith.HasLimits.finite_discs`, `SeidelSmith.HasLimits.finite_signedDiscs`: the isolated
  discs.
* `SeidelSmith.HasLimits.exists_subseq`: **the ends**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [MetricSpace W] {d k : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The discs of `S` between any two points converge up to breaking.  Their limits on bounded parts
of the strip are in `P` and lower the degree by at least `m`.  The limits of parts that move off are
in `Q` and lower it if they are not constant. -/
structure HasLimits (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (deg : X → ℤ) (m : ℤ) (S P Q : Set C(closedBall (0 : ℂ) 1, X)) : Prop where
  hasChains : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ,
    HasChains Tα Tβ J e x z (S ∩ {u | IsDiscBetween Tα Tβ J x z u})
  mem_of_tendsto : ∀ {x z y y' v} {u : ℕ → C(closedBall (0 : ℂ) 1, X)},
    (∀ n, u n ∈ S ∩ {u | IsDiscBetween Tα Tβ J x z u}) → IsDiscBetween Tα Tβ J y y' v →
      TendstoOnParts e u v → v ∈ P
  add_le : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ P → deg y' + m ≤ deg y
  mem_of_tendsto_translate : ∀ {x z y y' v} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {t : ℕ → ℝ},
    (∀ n, u n ∈ S ∩ {u | IsDiscBetween Tα Tβ J x z u}) → Tendsto (fun n => |t n|) atTop atTop →
      IsDiscBetween Tα Tβ J y y' v → TendstoOnParts e (fun n => translate (t n) (u n)) v → v ∈ Q
  lt : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ Q → (∃ b b', v b ≠ v b') → deg y' < deg y

variable {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {deg : X → ℤ} {m : ℤ}
  {S P Q : Set C(closedBall (0 : ℂ) 1, X)} {x z : ↥(Tα ∩ Tβ)}

namespace HasLimits

variable (h : HasLimits Tα Tβ J e deg m S P Q) (hJ : IsTamedPath Tα Tβ J) (hm : 0 < m)
  (he : Topology.IsEmbedding e) (hT : IsStraightPair (d := d) Tα Tβ)
include h hJ hm he hT

/-- **The isolated discs are finitely many**. -/
theorem finite_discs (hxz : deg x - deg z = m)
    (hPS : ∀ v ∈ P, IsDiscBetween Tα Tβ J x z v → v ∈ S)
    (hiso : ∀ φ : WhitneyClass Tα Tβ (x : X) z,
      ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
        ∀ᶠ u in 𝓝[S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ] w, u = w) :
    (S ∩ {u | IsDiscBetween Tα Tβ J x z u}).Finite :=
  (h.hasChains x x.2 z z.2).finite_discs hJ hm (fun _ _ _ _ => h.mem_of_tendsto)
    (fun _ _ _ => h.add_le) (fun _ _ _ _ _ => h.mem_of_tendsto_translate) (fun _ _ _ => h.lt)
      he hT hxz hPS hiso

/-- The isolated discs, with their classes, are finitely many. -/
theorem finite_signedDiscs {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    (hdeg : ∀ φ : WhitneyClass Tα Tβ (x : X) z,
      ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ, cutSign o J φ G w ≠ 0 →
        deg x - deg z = m)
    (hPS : ∀ v ∈ P, deg x - deg z = m → IsDiscBetween Tα Tβ J x z v → v ∈ S)
    (hiso : ∀ φ : WhitneyClass Tα Tβ (x : X) z, deg x - deg z = m →
      ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
        ∀ᶠ u in 𝓝[S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ] w, u = w) :
    Finite (SignedDiscs o J G S x z) := by
  by_cases hxz : deg x - deg z = m
  · exact SeidelSmith.finite_signedDiscs hJ.1 (h.finite_discs hJ hm he hT hxz
      (fun v hv => hPS v hv hxz) fun φ => hiso φ hxz)
  · have : IsEmpty (SignedDiscs o J G S x z) := ⟨fun t => hxz (hdeg t.1.1 t.1.2 t.2.1 t.2.2)⟩
    infer_instance

/-- **The ends** of the discs over a class: a sequence of them has a subsequence that converges to a
disc of `P` or breaks into an isolated disc and a rigid one. -/
theorem exists_subseq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hP : ∀ (y y' : ↥(Tα ∩ Tβ)) v, v ∈ P → IsDiscBetween Tα Tβ J (y : X) y' v →
      deg y - deg y' = m → v ∈ S ∧ IsRegularOfIndex p Tα Tβ J (y : X) y' v k)
    (hQ : ∀ (y y' : ↥(Tα ∩ Tβ)) v (hv : IsDiscBetween Tα Tβ J (y : X) y' v), v ∈ Q →
      (∃ b b', v b ≠ v b') → deg y - deg y' = 1 →
        IsRegularOfIndex p Tα Tβ J (y : X) y' v 1 ∧ R y y' (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hxz : deg x - deg z = m + 1) {χ : WhitneyClass Tα Tβ (x : X) z}
    (w : ℕ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ((∃ w' ∈ P ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
        Tendsto (fun n => (w (j n)).1) atTop (𝓝 w')) ∨
      ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
        juxtapose φ ψ = χ ∧
        ((IsLatePair k J p R S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
            IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r (stripCurve e (w (j n)).1)) ∨
          IsEarlyPair k J p R S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
            IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0 (stripCurve e (w (j n)).1))) := by
  have hsub : S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ ⊆
      S ∩ {u | IsDiscBetween Tα Tβ J x z u} := fun u hu =>
    ⟨hu.1, ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hu.2).1⟩
  have hc : HasChains Tα Tβ J e x z (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) :=
    fun u hu => h.hasChains x x.2 z z.2 u fun n => hsub (hu n)
  obtain ⟨j, hj, ⟨v, hv, hlim⟩ | ⟨y, u, v, hu, hv, rfl, H⟩⟩ := hc.exists_tendsto_or_isSplicedAt hJ
    x.2 hm (fun _ _ _ _ hu => h.mem_of_tendsto fun n => hsub (hu n)) (fun _ _ _ => h.add_le)
      (fun _ _ _ _ _ hu => h.mem_of_tendsto_translate fun n => hsub (hu n)) (fun _ _ _ => h.lt)
        he hT z.2 hxz inter_subset_right w
  · exact ⟨j, hj, .inl ⟨v, hv, hlim⟩⟩
  · have hmem := fun {x y : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
        {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u) =>
      (mem_moduliSpace_iff hJ.1 hx hy).2 ⟨hu, rfl⟩
    have hu' := hmem x.2 hu.right_mem hu
    have hv' := hmem hu.right_mem z.2 hv
    refine ⟨j, hj, .inr ⟨⟨y, hu.right_mem⟩, _, _, u, v, rfl, ?_⟩⟩
    rcases H with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨h7, h8⟩ := hP x ⟨y, hu.right_mem⟩ u h1 hu h4
      obtain ⟨h9, h0⟩ := hQ ⟨y, hu.right_mem⟩ z v hv h2 h3 h5
      exact .inl ⟨⟨⟨h7, hu'⟩, h8, hv', h9, h0⟩, h6⟩
    · obtain ⟨h7, h8⟩ := hP ⟨y, hu.right_mem⟩ z v h2 hv h5
      obtain ⟨h9, h0⟩ := hQ x ⟨y, hu.right_mem⟩ u hu h1 h3 h4
      exact .inr ⟨⟨hu', h9, h0, ⟨h7, hv'⟩, h8⟩, h6⟩

end HasLimits

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {φ : WhitneyClass Tα Tβ (x : X) z} {w : C(closedBall (0 : ℂ) 1, X)} {n : ℕ}
  (hr : IsRegularOfIndex p Tα Tβ J (x : X) z w n) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ)
include hr hp hp' hT hJ hw

/-- A regular disc is cut out with its index only. -/
theorem IsRegularOfIndex.eq_of_isCutOutWithIndex (h : EmbeddedKahler.IsCutOutWithIndex J φ w k) :
    n = k := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p x.2 z.2 hw.2.1 hw.2.2.2
  exact (hr Φ Ψ V W ρ R hc ξ hξ).2.2.symm.trans
    (hT.isRegularOfIndex hJ hJ.complex.1 x.2 z.2 hw hp hp' h Φ Ψ V W ρ R hc ξ hξ).2.2

/-- The conditions on a regular disc with a sign are as many as its index. -/
theorem IsRegularOfIndex.eq_of_cutSign_ne_zero
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} (h : cutSign o J φ G w ≠ 0) : n = k :=
  hr.eq_of_isCutOutWithIndex hp hp' hT hJ hw
    (hasCutSign_cutSign h).2.choose_spec.2.isCutOutWithIndex

end SeidelSmith
