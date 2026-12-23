/-
The signs of rigid triangles that are cut out transversally.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.RigidSign
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Regular triangles have signs

The linearised equation at a regular holomorphic triangle of index zero is a bijection, so every
coherent system of orientations gives the triangle a sign.  Modulo two the signed count of such
triangles is the number of them.

## Main results

* `FurtherNotions.SignedEdges.exists_hasTriangleSign_of_regular`: the sign.
* `FurtherNotions.SignedEdges.odd_levelCount`: a signed count is odd when its triangles are odd in
  number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FurtherNotions.SignedEdges

section Regular

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hfam : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {Iab Ibc Iac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac Iab Ibc Iac 𝒦 G)
  (hK : K ∈ 𝒦) {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
  {ψ : N.TriClass x y v}
  (hμ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ)
  (hreg : IsRegularTriangle p K (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
    (torus (range ∘ N.curve l)) x.1 y.1 v.1 u)

include hij hjl hil hp hp' hab hbc hac hfam hK hμ hu hreg in
/-- **A regular triangle of index zero has a sign** in every coherent system, also in one for other
paths at the vertices. -/
theorem exists_hasTriangleSign_of_regular : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    o.HasTriangleSign K ψ u ε ∧ o.triangleSign K ψ u = ε := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  set J₀ : TriangleFamilySpace (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T := ⟨K, hfam⟩
  have hco := Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace N.Surface N.d)
      (v : TangentSpace 𝓘(ℝ, Fin N.d → ℂ) q), K z q (K z q v) = -v := fun z hz =>
    (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hS : FarFloer.Signs.IsTriangleSetting (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Jab Jbc Jac K :=
    FarFloer.Signs.isTriangleSetting_of_ends x.2 y.2 v.2 hab.1 hbc.1 hac.1 hfam.1 hsq
      hfam.2.2.1 hfam.2.2.2.1 hfam.2.2.2.2 fun _ _ _ _ _ _ hc => hco.exists_const hc J₀ 0
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac (J := J₀) hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' T J₀
    _ _ _ u hsm
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hzero := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (c := 0) (fun z hz => hsq z (hball hz)) hsm.2.1 hsm.2.2 hξ
  have hb := Punctured.bijective_of_surjective_of_index_eq_zero
    (isRegularZero_of_isRegularTriangle hp hp' (fun _ _ _ _ _ _ h => hco.exists_const h J₀ 0)
      hu.2.2.1 hreg hΦ hξ).2
    (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T J₀ _ _ _ u hsm Φ Ψ V W ρ R hΦ ξ hξ)
    (Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T J₀ _ _ _ u hsm hu.1 0
      (hu.2.1.symm ▸ hμ) Φ Ψ V W ρ R hΦ ξ hξ)
  have hle := exists_norm_rep_le_of_isTriangleSection hΦ hξ
  rw [← (FarFloer.Signs.contDiffAt_triangleEquation hS hp hp' hΦ hle).2] at hb
  have hgood := FarFloer.Signs.rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hfam hu
    hΦ hξ
  obtain ⟨r, hr, hr'⟩ := id hle
  exact FarFloer.Signs.exists_hasTriangleSign o hK hu (hu.2.1 ▸
      FarFloer.Signs.isOverTriangle_of_section hS hp hp' hΦ hu.1 hξ hgood hr fun q _ => hr' q)
    (fun q hq => by
      rw [Orientation.stripPoint_eq_stripMap]
      exact (hξ.2 q hq).symm)
    (FarFloer.Signs.isTriangleLinearization_of_zero hΦ hS hp hp' hgood hle hzero)
    (FarFloer.Signs.bijOn_triangleRep_of_bijective hS hp hp' hΦ hgood hle hb)

end Regular

section Count

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {z : S}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)} {n : ℤ}

/-- **A signed count is odd** when it counts an odd number of triangles that have signs. -/
theorem odd_levelCount (h1 : triangleLevelCount a b c z K x.1 y.1 v.1 n = 1)
    (hs : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      IsTriangleIndex a b c ψ 0 → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        τ.triangleSign K ψ u = 1 ∨ τ.triangleSign K ψ u = -1) :
    Odd (τ.levelCount z K x y v n) := by
  let M : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1 → Set _ :=
    triangleModuli 𝓘(ℝ, Fin d → ℂ) K
  let C := {ψ | ((∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
    ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧ (M ψ).Nonempty}
  have hU : {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ} = ⋃ ψ ∈ C, M ψ := by
    ext u
    refine Iff.trans (exists_congr fun ψ => ?_) mem_iUnion₂.symm
    exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, u, h.2.2⟩, h.2.2⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩⟩
  replace h1 : ((⋃ ψ ∈ C, M ψ).ncard : ZMod 2) = 1 := hU ▸ h1
  have hfin : (⋃ ψ ∈ C, M ψ).Finite := finite_of_ncard_ne_zero fun h => by
    rw [h, Nat.cast_zero] at h1
    exact zero_ne_one h1
  have hM : ∀ ψ ∈ C, (M ψ).Finite := fun ψ hψ => hfin.subset (subset_biUnion_of_mem hψ)
  have hdisj : C.PairwiseDisjoint M := fun ψ _ ψ' _ hne => Set.disjoint_left.2 fun u hu hu' =>
    hne (hu.2.1.symm.trans hu'.2.1)
  have hC : C.Finite := by
    have := hfin.to_subtype
    choose f hf using fun ψ : C => ψ.2.2
    refine finite_coe_iff.1 (Finite.of_injective (β := ⋃ ψ ∈ C, M ψ)
      (fun ψ => ⟨f ψ, mem_biUnion ψ.2 (hf ψ)⟩) fun ψ ψ' h => ?_)
    have h : f ψ = f ψ' := congrArg Subtype.val h
    by_contra hne
    exact Set.disjoint_left.1 (hdisj ψ.2 ψ'.2 (Subtype.coe_injective.ne hne)) (hf ψ) (h ▸ hf ψ')
  have key : τ.levelCount z K x y v n = ∑ᶠ ψ ∈ C, ∑ᶠ u ∈ M ψ, τ.triangleSign K ψ u := by
    refine finsum_congr fun ψ => ?_
    by_cases hψ : ψ ∈ C
    · simp only [hψ, finsum_true]
      exact if_pos hψ.1
    · simp only [hψ, finsum_false]
      split_ifs with h
      exacts [finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ⟨h, u, hu⟩ hψ, rfl]
  rw [← ZMod.intCast_eq_one_iff_odd, key, ← h1, hC.ncard_biUnion hM hdisj, Nat.cast_finsum_mem hC]
  refine ((Int.castAddHom (ZMod 2)).map_finsum_mem _ hC).trans (finsum_mem_congr rfl fun ψ hψ => ?_)
  refine ((Int.castAddHom (ZMod 2)).map_finsum_mem _ (hM ψ hψ)).trans ?_
  rw [← finsum_one, Nat.cast_finsum_mem (hM ψ hψ)]
  refine finsum_mem_congr rfl fun u hu => ?_
  rcases hs ψ ((hψ.1.1 0).2 rfl) u hu with h | h <;> rw [h] <;> rfl

end Count

end FurtherNotions.SignedEdges

end
