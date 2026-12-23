/-
Every reachable seed of an unpunctured surface is that of a lifted triangulation.
-/
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Canon.Lemmas.Cluster.Farey.TaggedSeedRule
import Canon.Lemmas.FurtherTheorems.LoopPositivity.CuspPairs

/-!
# The clusters of an unpunctured surface

Without punctures every seed reachable from the seed of a lifted triangulation has the variables of
the edges of some lifted triangulation for its cluster.  So the variables of all pairs of cusps are
positive Laurent polynomials in each reachable cluster.

## Main results

* `FurtherTheorems.LoopPositivity.exists_triangulation_of_reachable`: the triangulation of a
  reachable seed.
* `FurtherTheorems.LoopPositivity.clusterVar_mem_positiveLaurent`: positivity for pairs of cusps.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra Cluster Cluster.Farey

namespace FurtherTheorems.LoopPositivity

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ₀ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {label : Sym2 C → Option κ₀} {π : C × C × C → D}
  {M : CuspModel H G label π} [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F]
  {E : H.Evaluation P F} {S X ι κ : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [MulAction G X] [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges} [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Algebra (MonoidAlgebra ℤ P) F]

/-- **The triangulation of a reachable seed.**  Without punctures, the variables at the edges of
some lifted triangulation are those of the cluster and, on the boundary, one. -/
theorem exists_triangulation_of_reachable (hp : ∀ c : C, ¬ IsPunctureCusp G c)
    (hR : M.ExchangeRules E) (hco : E.coeff = SemifieldSeed.coeff)
    {lab : κ → (T.arcSystem hι).Tagged} {A U : SemifieldSeed P F κ}
    (hA : M.IsTaggedSeed E lab A) (hU : A.Reachable U) :
    ∃ V : FareySet.IdealTriangulation G p cusp ι, (∀ a b, V.IsEdge s(a, b) →
      M.clusterVar E (a, false) (b, false) = 1 ∨
        ∃ i, M.clusterVar E (a, false) (b, false) = U.x i) ∧
      ∀ i, ∃ a b, V.IsEdge s(a, b) ∧ M.clusterVar E (a, false) (b, false) = U.x i := by
  obtain ⟨lab', h⟩ : ∃ lab' : κ → (T.arcSystem hι).Tagged, M.IsTaggedSeed E lab' U := by
    induction (hU : A.Reachable U) with
    | refl => exact ⟨_, hA⟩
    | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨lab', h⟩ := ih
      obtain ⟨γ, ⟨hne, hmax⟩, -⟩ :=
        (T.hasFlips_arcSystem hι).existsUnique_taggedFlip h.isLabelling.1 h.isLabelling.2 k
      exact ⟨_, h.mutate hR hco hne hmax⟩
  obtain ⟨Y, hass, hinj, hY, -⟩ :=
    ArcSystem.exists_isAssociated (S := T.arcSystem hι) h.isLabelling.1 h.isLabelling.2
  obtain ⟨V, e, hV⟩ := T.exists_arcsAt hι hinj hY
  have hplain : ∀ (σ : Set (CuspOrbit C G)) (v : C), mark σ v = (v, false) := fun σ v =>
    mark_of_not_isPunctureCusp σ (hp v)
  have hvar : ∀ {a b : C} {i : κ}, Quotient.mk _ s(a, b) = (Y i).1 →
      M.clusterVar E (a, false) (b, false) = U.x i := by
    intro a b i hi
    have hne : ¬ (T.arcSystem hι).IsEnclosing (Y i) := by
      rintro ⟨a', o, b, u, g, -, hg, -⟩
      exact hp b hg.isPunctureCusp
    rw [h.cluster_eq]
    show _ = M.taggedVar E (lab' i)
    rw [show lab' i = ((T.arcSystem hι).tag (Y i)).toggle
        ((T.arcSystem hι).unanimous (range lab')) by
      rw [(ArcSystem.isAssociated_iff (S := T.arcSystem hι) h.isLabelling.2).1 hass i,
        ArcSystem.Tagged.toggle_self],
      CuspModel.taggedVar_of_not_isEnclosing hne, M.arcVar_eq E _ hi, CuspModel.pairVar_mk,
      hplain, hplain]
  refine ⟨V, fun a b hab => ?_, fun i => ?_⟩
  · rcases (hV.isEdge_iff hab.ne).1 hab with hin | ⟨i, hi⟩
    · exact Or.inl (hR.clusterVar_boundary hab.ne hin)
    · exact Or.inr ⟨i, hvar hi⟩
  · obtain ⟨t, _, _, ht⟩ := (Y i).exists_mk
    induction t using Sym2.ind with
    | _ a b =>
      have h' : Quotient.mk _ s(a, b) = (Y i).1 := by rw [← ht]; rfl
      exact ⟨a, b, V.isEdge_of_label_eq_some (hV.1 i _ h'), hvar h'⟩

/-- **Positivity for pairs of cusps**: without punctures the variable of every pair of cusps is a
positive Laurent polynomial in every reachable cluster. -/
theorem clusterVar_mem_positiveLaurent (hp : ∀ c : C, ¬ IsPunctureCusp G c)
    (hR : M.ExchangeRules E) (hco : E.coeff = SemifieldSeed.coeff)
    {lab : κ → (T.arcSystem hι).Tagged} {A U : SemifieldSeed P F κ}
    (hA : M.IsTaggedSeed E lab A) (hU : A.Reachable U) {a b : C} (hab : a ≠ b) :
    M.clusterVar E (a, false) (b, false) ∈ U.positiveLaurent := by
  obtain ⟨V, hV, -⟩ := exists_triangulation_of_reachable hp hR hco hA hU
  refine clusterVar_mem M E V (fun a => ?_) (fun a b h => ?_) hab
  · rw [hco]
    exact Subsemiring.subset_closure (.inl (.inl ⟨a, rfl⟩))
  · rcases hV a b h with h | ⟨i, h⟩ <;> rw [h]
    · simp [U.positiveLaurent.one_mem]
    · exact ⟨Subsemiring.subset_closure (.inl (.inr ⟨i, rfl⟩)),
        Subsemiring.subset_closure (.inr ⟨i, rfl⟩)⟩

end FurtherTheorems.LoopPositivity
