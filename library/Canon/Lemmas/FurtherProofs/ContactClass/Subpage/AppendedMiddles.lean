/-
The middles of a page and the generators of a stabilisation.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.PageIn

/-!
# The middles under a stabilisation

The generators of a placed connected sum are those of the old diagram with the crossing of the new
circles added.  The middles of the strips of a page are on old circles, so a generator passes
through them exactly when the old one does.

## Main results

* `FurtherProofs.ContactClass.HasPage.mem_middles_iff_of_appendsCrossing`: the theorem.
-/

open Set FloerAnalysis FloerAnalysis.Contact HeegaardFloer FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*} {D : AnalyticDiagram o} {Q : Set M}
  {G : κ → ℂ → M}

/-- The middle of a strip is a point of a circle. -/
theorem HasPage.exists_middle (h : HasPage D Q G) (k : κ) :
    ∃ x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i), D.inclusion x = G k (1 / 2) := by
  obtain ⟨a, b, j, F, ha, -, -, hF, hP⟩ := h.exists_isPage
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  have h1 : F (j k) (1 / 2) ∈ a (j k) ∩ D.inclusion ⁻¹' Q := by
    rw [hP.lower _ (mem_range_self k)]
    exact ⟨mem_image_of_mem _ ⟨hhalf, by norm_num⟩,
      (hP.mem_iff _ (mem_range_self k) _ hhalf).2 (by norm_num)⟩
  obtain ⟨i, hi⟩ := ha.le (mem_range_self (j k))
  exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, hi.ge h1.1⟩), hF k _ hhalf⟩

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface} {Q : Set X.carrier} {G : κ → ℂ → X.carrier}

/-- **The middles are those of the old generator.** -/
theorem HasPage.mem_middles_iff_of_appendsCrossing (hQ : HasPage D Q G)
    (hp : K.IsPlacedBy ε D' J' h) {x : D.Generator} {y : D'.Generator}
    (hxy : K.AppendsCrossing ε h x.1 y.1) :
    x ∈ middles D G ↔ y ∈ middles D' G := by
  obtain ⟨p, σ, hpx, hpy⟩ := hxy
  have hmem : ∀ {S : Type} [TopologicalSpace S] {n : ℕ} (r : Fin n → S) (z : S),
      z ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk r) ↔ ∃ i, r i = z := by
    intro S _ n r z
    rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hold, -⟩ := hp
  refine forall_congr' fun k => ?_
  obtain ⟨x₀, hx₀, hx₀k⟩ := hQ.exists_middle k
  have hι := D.isDiagram.complexStructure.isEmbedding.injective
  have hι' := D'.isDiagram.complexStructure.isEmbedding.injective
  rw [← hx₀k, ← hpx, ← hpy]
  simp only [hmem]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨_, ⟨σ.symm (some i), rfl⟩, ?_⟩
    have h1 : p i = x₀ := hι hi
    have h2 : joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) (σ.symm (some i)) =
        K.oldPart ε (p i) := by simp [joinTuple]
    rw [Function.comp_apply, h2, h1]
    exact hold _ (notMem_disc hx₀)
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    rw [← hold _ (notMem_disc hx₀)] at hi
    have h1 := h.injective (hι' hi)
    cases hσ : σ i with
    | none =>
      simp only [joinTuple, hσ, Option.elim_none] at h1
      exact absurd h1.symm (oldPart_ne_newPart hx₀ (Or.inl crossing_mem.1))
    | some l =>
      simp only [joinTuple, hσ, Option.elim_some] at h1
      obtain ⟨a, ha, hax⟩ := x.2.1
      obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
      have hl : p l ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
        Or.inl (mem_iUnion.2 ⟨π l, by rw [hπ]; exact ha (π l)⟩)
      exact ⟨_, ⟨l, rfl⟩, congrArg D.inclusion
        ((K.oldPart ε).injOn (mem_oldPart_source hl) (mem_oldPart_source hx₀) h1)⟩

end FurtherProofs.ContactClass
