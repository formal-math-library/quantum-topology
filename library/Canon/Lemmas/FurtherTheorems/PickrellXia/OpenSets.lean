/-
Smooth coordinates inside a given open set of representations of a surface group.
-/
import Canon.Lemmas.Checks.CharacterVariety.SimplePoints
import Canon.Lemmas.Goldman.Symplectic.QuotientTangent
import Canon.Lemmas.FurtherTheorems.PickrellXia.ConjugateAverage

/-!
# Smooth coordinates inside an open set of representations

## Main results

* `FurtherTheorems.PickrellXia.exists_invariant_pos`: invariant inner products.
* `FurtherTheorems.PickrellXia.exists_isLocalParametrization_mem`: each nonempty open set of
  representations of a surface group contains an open set with smooth coordinates.
-/

open Set TopologicalSpace Goldman LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.PickrellXia

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

variable (E G) in
/-- A compact Lie group has an invariant inner product on its Lie algebra. -/
theorem exists_invariant_pos : ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
    (∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) ∧
      (∀ a b, B a b = B b a) ∧ ∀ a, a ≠ 0 → 0 < B a a := by
  obtain ⟨B, hB, hsym, hdef⟩ := LieGroup.exists_invariant_posDef E G
  rcases Checks.pos_or_neg_of_definite (B := B.toBilinForm) hsym hdef with h | h
  · exact ⟨B, hB, hsym, h⟩
  · exact ⟨-B, fun k a b => congrArg Neg.neg (hB k a b),
      fun a b => congrArg Neg.neg (hsym a b), h⟩

variable [ConnectedSpace G] {π : Type} [Group π]

/-- **Smooth coordinates in an open set**: a nonempty open set `O` of representations of a surface
group contains an open set that a nonempty open set `V` parametrises smoothly, by nonsingular
representations. -/
theorem exists_isLocalParametrization_mem {g : ℕ} (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g)
    {O : Set (π →* G)} (hO : IsOpen[homTopology π G] O) (hne : O.Nonempty) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) (ψ : V → (π →* G)), Nonempty V ∧
      IsLocalParametrization 𝓘(ℝ, E) ψ ∧ ∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y) ∧ ψ y ∈ O := by
  let _ := homTopology π G
  obtain ⟨B, hB, hsym, hpos⟩ := exists_invariant_pos E G
  have hnd : ∀ a, (∀ b, B a b = 0) → a = 0 := fun a ha => by
    by_contra h
    exact (hpos a h).ne' (ha a)
  have hM := isOpen_minimalInfinitesimalCentralizer (G := G) e B hB hsym hnd
  obtain ⟨φ, hφO, hφ⟩ :=
    (dense_minimalInfinitesimalCentralizer B hB hsym hpos hg e).inter_open_nonempty O hO hne
  obtain ⟨n, V, ψ, hψ, y, rfl, -⟩ := isSmoothPoint_of_mem_minimal e B hB hsym hnd hφ
  obtain ⟨V', ψ', y', hψ', -⟩ := hψ.exists_restrict (hO.inter hM) y ⟨hφO, hφ⟩
  exact ⟨n, V', _, ⟨y'⟩, hψ',
    fun z => ⟨isSmoothPoint_of_mem_minimal e B hB hsym hnd (ψ' z).2.2, (ψ' z).2.1⟩⟩

end FurtherTheorems.PickrellXia
