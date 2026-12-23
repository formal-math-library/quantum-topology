/-
The cluster variables of a bordered surface named by tagged arcs.
-/
import Canon.Lemmas.Cluster.Farey.TaggedRule
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemIso
import Canon.Lemmas.FurtherTheory.MarkedSurface.LabelledComplex
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.Exchanges
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary

/-!
# Cluster variables named by tagged arcs

Let `(S, M)` be a bordered surface with marked points, `T` an ideal triangulation, possibly with
self-folded triangles, and `S₀` a seed with the signed adjacency matrix of `T`. Then exactly one map
of the cluster variables to the tagged arcs starts at the tagged arcs that represent the arcs of `T`
and follows mutations by flips. It is a bijection, on a closed surface with one marked point onto
the plain arcs, and turns the exchange graph into the graph of tagged flips.

## Main results

* `FurtherTheory.MarkedSurface.taggedOrbit_eq_tag_iff`: the tagged arc that represents an arc.
* `FurtherTheory.MarkedSurface.exists_seedRule`: a rule for seeds on the tagged arcs, and on the
  plain ones.
* `FurtherTheory.MarkedSurface.exists_naming`: the names of the cluster variables.
-/

open Set Function Cluster ClusterAlgebra MarkedSurface
open scoped Manifold ContDiff

namespace FurtherTheory.MarkedSurface

section Combinatorics

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Finset S} {ι : Type*} [Fintype ι] [DecidableEq ι] {P F : Type*} [CoefficientSemifield P]
  [Field F] [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F ι}
  {A : Type*} {r : A → A → Prop} {var : A → F}
  {IsSeed : (ι → A) → SemifieldSeed P F ι → Prop} {lab : ι → A} {j : A → TaggedArc (𝓡∂ 2) M}
  {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}

/-- The labels of a cluster are those of its members. -/
theorem image_cluster {U : SemifieldSeed P F ι} (hU : S₀.Reachable U) :
    φ '' {z | z.1 ∈ range U.x} = range fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ := by
  ext β
  constructor
  · rintro ⟨z, ⟨i, hi⟩, rfl⟩
    exact ⟨i, congrArg φ (Subtype.ext hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- A mutation changes the label of one variable. -/
theorem label_mutate {U : SemifieldSeed P F ι} (hU : S₀.Reachable U) (k : ι) :
    (fun i => φ ⟨(U.mutate k).x i, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨i, rfl⟩⟩) =
      update (fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩) k
        (φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩) := by
  refine eq_update_iff.2 ⟨rfl, fun i hik => congrArg φ (Subtype.ext (update_of_ne hik _ _))⟩

/-- Let a system of exchanges with a rule for seeds lie in the tagged arcs, closed under flips. A
map that starts at the labels of the rule and follows mutations by flips names every variable by the
label of the rule. -/
theorem exists_eq_of_flips (hrule : FlipSystem.SeedRule r var IsSeed) (h₁ : IsSeed lab S₀)
    (hj : Injective j)
    (hmax : ∀ Z, IsTaggedTriangulation (j '' Z) → FlipSystem.IsMaxCompatible r Z)
    (hflip : ∀ (l : ι → A) k α, Injective l →
      IsTaggedTriangulation (range (update (j ∘ l) k α)) → α ∈ range j)
    (h₀ : ∀ i, φ ⟨S₀.x i, mem_biUnion Relation.ReflTransGen.refl ⟨i, rfl⟩⟩ = j (lab i))
    (h : ∀ U (hU : S₀.Reachable U) (k : ι),
      let γ := φ ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩
      let γ' := φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩
      let Δ := φ '' {z | z.1 ∈ range U.x}
      γ' ∉ Δ ∧ IsTaggedTriangulation (insert γ' (Δ \ {γ})))
    (z : {z : F // z ∈ S₀.clusterVariables}) : ∃ a, φ z = j a ∧ var a = z.1 := by
  suffices key : ∀ U (hU : S₀.Reachable U), ∃ lab', IsSeed lab' U ∧
      ∀ i, φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ = j (lab' i) by
    obtain ⟨U, hU, i, hi⟩ := mem_iUnion₂.1 z.2
    obtain ⟨lab', hs, hn⟩ := key U hU
    obtain rfl : z = ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    exact ⟨lab' i, hn i, (congrFun (hrule.cluster_eq hs) i).symm⟩
  intro U hU
  induction hU with
  | refl => exact ⟨lab, h₁, h₀⟩
  | @tail U U' hU hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨lab', hs, hn⟩ := ih
    obtain ⟨hnot, htri⟩ := h U hU k
    have hl := (hrule.isLabelling hs).1
    simp only [image_cluster hU, hn] at hnot htri
    rw [← FlipSystem.range_update (T := fun i => j (lab' i)) (hj.comp hl)] at htri
    obtain ⟨γ, hγ⟩ := hflip lab' k _ hl htri
    rw [← hγ, show (fun i => j (lab' i)) = j ∘ lab' from rfl, ← comp_update, range_comp] at htri
    rw [← hγ] at hnot
    refine ⟨_, hrule.mutate hs (fun e => hnot ⟨k, congrArg j e.symm⟩) (hmax _ htri), fun i => ?_⟩
    rcases eq_or_ne i k with rfl | hik
    · rw [update_self, hγ]
    · rw [update_of_ne hik, ← hn i]
      exact congrArg φ (Subtype.ext (update_of_ne hik _ _))

/-- **The names of a rule for seeds.** Let a system of exchanges with a rule for seeds consist of
all tagged arcs, of the plain ones on a closed surface with one marked point. The rule names the
cluster variables by the arcs of the system, and no other map starts at the labels of the first seed
and follows mutations by flips. The seeds become the tagged triangulations by these arcs, with
mutations as flips; every seed has the signed adjacency matrix of its labels, and every flip of them
is a mutation. -/
theorem exists_naming_of_seedRule [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hr : FlipSystem.HasExchanges r ι) (hrule : FlipSystem.SeedRule r var IsSeed)
    (h₁ : IsSeed lab S₀) (hj : Injective j)
    (hmax : ∀ Z, IsTaggedTriangulation (j '' Z) ↔ FlipSystem.IsMaxCompatible r Z)
    (hrange : range j = {α | (𝓡∂ 2).boundary S = ∅ → M.card = 1 → α.notched = ∅})
    (hflip : ∀ (l : ι → A) k α, Injective l →
      IsTaggedTriangulation (range (update (j ∘ l) k α)) → α ∈ range j)
    (hmat : ∀ l U, IsSeed l U → IsTaggedSignedAdjacencyMatrix o (fun i => j (l i)) U.B) :
    ∃ φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
      (∀ φ' : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
        ((∀ i, φ' ⟨S₀.x i, mem_biUnion Relation.ReflTransGen.refl ⟨i, rfl⟩⟩ = j (lab i)) ∧
          ∀ U (hU : S₀.Reachable U) (k : ι),
            let γ := φ' ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩
            let γ' := φ' ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩
            let Δ := φ' '' {z | z.1 ∈ range U.x}
            γ' ∉ Δ ∧ IsTaggedTriangulation (insert γ' (Δ \ {γ}))) ↔ φ' = φ) ∧
      BijOn φ univ {α | (𝓡∂ 2).boundary S = ∅ → M.card = 1 → α.notched = ∅} ∧
      (∃ ψ : S₀.exchangeGraph ≃g (taggedFlipGraph (𝓡∂ 2) M).induce {Δ | Δ.1 ⊆ range φ},
        ∀ C, (ψ C).1.1 = φ '' C.cluster) ∧
      ∀ U (hU : S₀.Reachable U),
        let l := fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩
        IsTaggedTriangulation (range l) ∧ IsTaggedSignedAdjacencyMatrix o l U.B ∧
          ∀ k α, α ≠ l k → IsTaggedTriangulation (range (update l k α)) →
            α = φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ := by
  let G := (taggedFlipGraph (𝓡∂ 2) M).comap
    fun X : {X : Set A // IsTaggedTriangulation (j '' X)} => ⟨j '' X.1, X.2⟩
  obtain ⟨e, ψ, -, hψ, he⟩ := hrule.exists_iso hr h₁ Relation.ReflTransGen.refl hmax G fun X Y => by
    change (j '' X.1 \ j '' Y.1).ncard = 1 ∧ (j '' Y.1 \ j '' X.1).ncard = 1 ↔ _
    rw [← image_sdiff hj, ← image_sdiff hj, ncard_image_of_injective _ hj,
      ncard_image_of_injective _ hj]
  have hname : ∀ (U : SemifieldSeed P F ι) (hU : S₀.Reachable U) lab', IsSeed lab' U →
      ∀ i, e ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ = lab' i := fun U hU lab' hs i =>
    hrule.injective ((he _).trans (congrFun (hrule.cluster_eq hs) i))
  let χ : G ≃g (taggedFlipGraph (𝓡∂ 2) M).induce {Δ | Δ.1 ⊆ range (j ∘ e)} :=
    ⟨Equiv.ofBijective (fun X => ⟨⟨j '' X.1, X.2⟩, (image_subset_range _ _).trans
        (e.surjective.range_comp j).superset⟩)
      ⟨fun X Y h => Subtype.ext (hj.image_injective (congrArg (fun Δ => Δ.1.1) h)), fun Δ => by
        have h := image_preimage_eq_of_subset (Δ.2.trans (range_comp_subset_range e j))
        exact ⟨⟨j ⁻¹' Δ.1.1, (congrArg IsTaggedTriangulation h).mpr Δ.1.2⟩,
          Subtype.ext (Subtype.ext h)⟩⟩, Iff.rfl⟩
  refine ⟨j ∘ e, fun φ' => ⟨fun h => funext fun z => ?_, ?_⟩,
    ⟨fun z _ => hrange ▸ ⟨e z, rfl⟩, (hj.comp e.injective).injOn, fun α hα => ?_⟩,
    ⟨ψ.trans χ, fun C => (congrArg (j '' ·) (hψ C)).trans (image_comp _ _ _).symm⟩, fun U hU => ?_⟩
  · obtain ⟨a, ha, hz⟩ := exists_eq_of_flips hrule h₁ hj (fun Z => (hmax Z).1) hflip h.1 h.2 z
    exact ha.trans (congrArg j (hrule.injective (hz.trans (he z).symm)))
  · rintro rfl
    refine ⟨fun i => congrArg j (hname S₀ (.refl S₀) lab h₁ i), fun U hU k => ?_⟩
    obtain ⟨l, hs⟩ := hrule.exists_isSeed_of_reachable hr h₁ Relation.ReflTransGen.refl hU
    obtain ⟨γ, ⟨hne, hγ⟩, -⟩ := hr.existsUnique_exchange (hrule.isLabelling hs) k
    have hl := hrule.isLabelling hs
    have hnew : e ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ = γ :=
      (hname _ (hU.tail ⟨k, rfl⟩) _ (hrule.mutate hs hne hγ) k).trans (update_self ..)
    simp only [image_cluster hU, comp_apply, hname U hU l hs, hnew]
    refine ⟨fun ⟨i, hi⟩ => (hl.update hr hne hγ).1 ⟨i, hj hi⟩, ?_⟩
    have := (hmax _).2 hγ
    rwa [FlipSystem.range_update hl.1, image_insert_eq, image_sdiff hj, image_singleton,
      ← range_comp] at this
  · obtain ⟨a, rfl⟩ := hrange.symm ▸ hα
    exact ⟨e.symm a, mem_univ _, congrArg j (e.apply_symm_apply a)⟩
  · obtain ⟨l, hs⟩ := hrule.exists_isSeed_of_reachable hr h₁ Relation.ReflTransGen.refl hU
    have hl := hrule.isLabelling hs
    simp only [comp_apply, hname U hU l hs]
    refine ⟨range_comp j l ▸ (hmax _).2 hl.2, hmat l U hs, fun k α hne hα => ?_⟩
    obtain ⟨γ, rfl⟩ := hflip l k α hl.1 hα
    rw [show (fun i => j (l i)) = j ∘ l from rfl, ← comp_update, range_comp] at hα
    rw [hname _ (hU.tail ⟨k, rfl⟩) _
      (hrule.mutate hs (fun e => hne (congrArg j e)) ((hmax _).1 hα)) k, update_self]

end Combinatorics

section Lift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {M : Finset S} {G C E κ : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [FareySet.IsFareyAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E} [DecidableEq κ]
  (L : FareySet.IdealTriangulation G p cusp κ)

omit [DecidableEq κ] in
/-- **The tagged arc that represents an arc**: a loop around a puncture is represented by the
enclosed arc notched at the puncture, and any other arc by itself with both ends plain. -/
theorem taggedOrbit_eq_tag_iff (hι : L.HasEnoughEdges) (γ : Arc (𝓡∂ 2) M)
    (α : TaggedArc (𝓡∂ 2) M) :
    taggedOrbit L hι α = (L.arcSystem hι).tag (arcOrbit L γ) ↔
      (∃ r p, γ.IsEnclosingLoop r p ∧ α.arc = r ∧ α.notched = {p}) ∨
        (¬ γ.CutsOutOncePuncturedMonogon ∧ α.arc = γ ∧ α.notched = ∅) := by
  have ha : ∀ b, (taggedOrbit L hι α).arc = arcOrbit L b ↔ α.arc = b := fun b =>
    (arcOrbit_injective L).eq_iff
  have hn : ∀ N, (taggedOrbit L hι α).notched = N ↔ α.notched = markedPoint L '' N := fun N =>
    ⟨fun h => h ▸ (image_preimage_eq_of_subset fun m hm =>
      exists_markedPoint_eq L (α.notched_subset hm).2.1).symm,
      fun h => (congrArg (markedPoint L ⁻¹' ·) h).trans
        (preimage_image_eq N (markedPoint_injective L))⟩
  by_cases he : (L.arcSystem hι).IsEnclosing (arcOrbit L γ)
  · obtain ⟨a, q, hl⟩ := he
    obtain ⟨b, rfl⟩ := arcOrbit_surjective L a
    obtain ⟨h1, h2⟩ := ArcSystem.tag_of_isLoop (S := L.arcSystem hι) hl
    rw [ArcSystem.Tagged.ext_iff, h1, h2, ha, hn, image_singleton]
    refine ⟨fun h => Or.inl ⟨b, _, (isEnclosingLoop_iff L).2 ⟨q, rfl, hl⟩, h⟩, ?_⟩
    rintro (⟨r, m, hr, h⟩ | ⟨hno, -⟩)
    · obtain ⟨q', rfl, hq⟩ := (isEnclosingLoop_iff L).1 hr
      obtain ⟨e, rfl⟩ := (L.arcSystem hι).eq_of_isLoop hq hl
      rwa [← arcOrbit_injective L e]
    · exact absurd ((cutsOutOncePuncturedMonogon_iff L).2 ⟨_, q, hl⟩) hno
  · obtain ⟨h1, h2⟩ := ArcSystem.tag_of_not_isEnclosing (S := L.arcSystem hι) he
    rw [ArcSystem.Tagged.ext_iff, h1, h2, ha, hn, image_empty]
    refine ⟨fun h => Or.inr ⟨fun hc => ?_, h⟩, ?_⟩
    · obtain ⟨a, q, hl⟩ := (cutsOutOncePuncturedMonogon_iff L).1 hc
      exact he ⟨a, q, hl⟩
    · rintro (⟨r, m, hr, -⟩ | ⟨-, h⟩)
      · obtain ⟨q, -, hq⟩ := (isEnclosingLoop_iff L).1 hr
        exact absurd ⟨_, q, hq⟩ he
      · exact h

/-- **A rule for seeds on a system of tagged arcs.** Let `T` be an ideal triangulation, `S₀` a seed
with its signed adjacency matrix, and let a system of exchanges lie in the tagged arcs, maximal sets
as tagged triangulations, so that it holds the tagged arcs of `T`. Then the labellings of the system
have seeds, that of the tagged arcs of `T` being `S₀`, and each seed has the signed adjacency matrix
of its tagged arcs. -/
theorem exists_seedRule (hL : IsPositiveLift o L) (hι : L.HasEnoughEdges) {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Injective T) (hTri : IsIdealTriangulation (range T))
    {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB : IsSignedAdjacencyMatrix o T S₀.B) {A : Type*}
    {r : A → A → Prop} (hr : FlipSystem.HasExchanges r (Fin n)) {j : A → TaggedArc (𝓡∂ 2) M}
    (hj : Injective j)
    (hmax : ∀ Z, FlipSystem.IsMaxCompatible r Z → IsTaggedTriangulation (j '' Z))
    {lab : Fin n → A}
    (htag : ∀ i, taggedOrbit L hι (j (lab i)) = (L.arcSystem hι).tag (arcOrbit L (T i)))
    (hl : FlipSystem.IsLabelling r lab) :
    ∃ (var : A → F) (IsSeed : (Fin n → A) → SemifieldSeed P F (Fin n) → Prop),
      FlipSystem.SeedRule r var IsSeed ∧ IsSeed lab S₀ ∧
        ∀ lab' U, IsSeed lab' U → IsTaggedSignedAdjacencyMatrix o (fun i => j (lab' i)) U.B := by
  classical
  have hb := taggedOrbit_bijective L hι
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  have hYi : Injective fun i => arcOrbit L (T i) := (arcOrbit_injective L).comp hinj
  have hmax' : ∀ Z, FlipSystem.IsMaxCompatible r Z →
      (L.arcSystem hι).IsTaggedTriangulation ((taggedOrbit L hι ∘ j) '' Z) := fun Z hZ => by
    rw [image_comp]
    exact (isTaggedTriangulation_taggedOrbit_iff L hι _).2 (hmax Z hZ)
  have hB' := (hL.isSignedAdjacencyMatrix_iff hinj hTri S₀.B).1 hB
  obtain ⟨V, v, D, _, H, π, Mod, Ev, -, -, -, hco, hR, hseed, -, -⟩ :=
    Farey.exists_start hι hYi hY hB'
  obtain ⟨var, IsSeed, hrule, h₁⟩ :=
    Farey.exists_seedRule hr (hb.1.comp hj) hmax' hYi hY hB' hl htag
  refine ⟨var, fun l U => IsSeed l U ∧ Mod.IsTaggedSeed Ev ((taggedOrbit L hι ∘ j) ∘ l) U,
    ⟨hrule.injective, fun h => hrule.isLabelling h.1, fun h => hrule.cluster_eq h.1,
      fun {l U k γ} h hne hZ => ⟨hrule.mutate h.1 hne hZ, ?_⟩,
      fun σ h h' => hrule.relabel σ h.1 h'.1⟩,
    ⟨h₁, by rwa [show (taggedOrbit L hι ∘ j) ∘ lab =
      fun i => (L.arcSystem hι).tag (arcOrbit L (T i)) from funext htag]⟩, fun l U h => ?_⟩
  · rw [comp_update]
    refine h.2.mutate hR hco ((hb.1.comp hj).ne hne) ?_
    rw [← comp_update, range_comp]
    exact hmax' _ hZ
  · obtain ⟨Y, hass, hi, htri, -⟩ :=
      ArcSystem.exists_isAssociated h.2.isLabelling.1 h.2.isLabelling.2
    choose A' hA using fun i => arcOrbit_surjective L (Y i)
    obtain rfl : (fun i => arcOrbit L (A' i)) = Y := funext hA
    have hiA : Injective A' := fun i j e => hi (congrArg (arcOrbit L) e)
    have hideal : IsIdealTriangulation (range A') :=
      (isTriangulation_arcOrbit_iff L hι _).1 (by rwa [← range_comp])
    refine ⟨A', (isAssociatedIdealTriangulation_iff L hι _ A').2 hass,
      (hL.isSignedAdjacencyMatrix_iff hiA hideal U.B).2 (h.2.isArcMatrix
        (σ := (L.arcSystem hι).unanimous (range ((taggedOrbit L hι ∘ j) ∘ l))) hi htri
          fun i => ?_)⟩
    rw [(ArcSystem.isAssociated_iff h.2.isLabelling.2).1 hass i, ArcSystem.Tagged.toggle_self]

/-- **The labels are a system of exchanges**: all tagged arcs, and on a closed surface with one
marked point the plain ones. -/
theorem hasExchanges_labels [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (hS : IsBordered o M)
    (hι : L.HasEnoughEdges) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Injective T)
    (hTri : IsIdealTriangulation (range T)) :
    FlipSystem.HasExchanges (fun α β : {α : TaggedArc (𝓡∂ 2) M //
      (𝓡∂ 2).boundary S = ∅ → M.card = 1 → α.notched = ∅} => α.1.Compatible β.1) (Fin n) := by
  by_cases hM : (𝓡∂ 2).boundary S = ∅ ∧ M.card = 1
  · have := L.subsingleton_cuspOrbit fun a ha b hb => Finset.card_le_one.1 hM.2.le a ha b hb
    have hmono : ∀ a : Arc (𝓡∂ 2) M, ¬ a.CutsOutOncePuncturedMonogon := fun a h => by
      obtain ⟨b, q, hl⟩ := (cutsOutOncePuncturedMonogon_iff L).1 h
      exact FareySet.not_isLoopAround_of_subsingleton _ b q hl
    refine (hasExchanges_arc hM.2 hι hinj hTri).comap
      ⟨fun α => α.1.arc, fun a => ⟨⟨a, ∅, empty_subset _, hmono a⟩, fun _ _ => rfl⟩,
        fun α => Subtype.ext (TaggedArc.ext rfl (α.2 hM.1 hM.2).symm), fun _ => rfl⟩ fun α β => ?_
    have h : α.1.notched = β.1.notched := (α.2 hM.1 hM.2).trans (β.2 hM.1 hM.2).symm
    obtain ⟨m, hm⟩ : α.1.arc.ends.Nonempty := Quot.inductionOn α.1.arc fun C =>
      C.2.1.elim fun g hg => ⟨g 0, hg.2.1 ▸ mem_range_self 0, hg.2.2.1⟩
    exact ⟨fun h => h.1, fun hc => ⟨hc, fun _ _ _ _ => h ▸ Iff.rfl, fun _ => ⟨m, hm, h ▸ Iff.rfl⟩⟩⟩
  · exact (hasExchanges_taggedArc hS hM hι hinj hTri).comap
      (Equiv.subtypeUnivEquiv fun α h h' => absurd ⟨h, h'⟩ hM) fun _ _ => Iff.rfl

end Lift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- On a bordered surface exactly one tagged arc represents each arc of an ideal triangulation, and
these tagged arcs are a tagged triangulation. -/
theorem exists_taggedVersions (hS : IsBordered o M) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
    (R : Realisation o T) : ∃ lab : Fin n → TaggedArc (𝓡∂ 2) M,
      (∀ i α, (∃ r p, (T i).IsEnclosingLoop r p ∧ α.arc = r ∧ α.notched = {p}) ∨
          (¬ (T i).CutsOutOncePuncturedMonogon ∧ α.arc = T i ∧ α.notched = ∅) ↔ α = lab i) ∧
        Injective lab ∧ IsTaggedTriangulation (range lab) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -, hinj, hTri⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hb := taggedOrbit_bijective L hι
  choose lab htag using fun i => hb.2 ((L.arcSystem hι).tag (arcOrbit L (T i)))
  refine ⟨lab, fun i α => ?_, fun i j h => hinj (arcOrbit_injective L (ArcSystem.tag_injective
    ((htag i).symm.trans ((congrArg _ h).trans (htag j))))),
    (isTaggedTriangulation_taggedOrbit_iff L hι _).1 ?_⟩
  · rw [← taggedOrbit_eq_tag_iff L hι, ← htag, hb.1.eq_iff]
  · rw [← range_comp, show taggedOrbit L hι ∘ lab =
      (L.arcSystem hι).tag ∘ arcOrbit L ∘ T from funext htag, range_comp, range_comp]
    exact ArcSystem.IsTriangulation.image_tag ((isTriangulation_arcOrbit_iff L hι _).2 hTri)

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A set of labels is a tagged triangulation exactly when it is maximal among the labels. -/
theorem isTaggedTriangulation_labels_iff (Z : Set {α : TaggedArc (𝓡∂ 2) M //
      (𝓡∂ 2).boundary S = ∅ → M.card = 1 → α.notched = ∅}) :
    IsTaggedTriangulation (Subtype.val '' Z) ↔
      FlipSystem.IsMaxCompatible (fun α β => α.1.Compatible β.1) Z := by
  refine and_congr Subtype.val_injective.injOn.pairwise_image ⟨fun h a ha => ?_, fun h α hα => ?_⟩
  · refine Subtype.val_injective.mem_set_image.1 (h a.1 ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact ha b hb
  · refine ⟨⟨α, fun hS hM => ?_⟩, h _ fun b hb => hα _ ⟨b, hb, rfl⟩, rfl⟩
    rcases Z.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact (h ⟨⟨α.arc, ∅, empty_subset _, α.not_monogon⟩, fun _ _ => rfl⟩ fun _ => False.elim).elim
    · exact notched_eq_empty hM (hα _ ⟨b, hb, rfl⟩) (b.2 hS hM)

omit [CompactSpace S] [ConnectedSpace S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- An ideal triangulation of a surface without boundary has more than one arc: twice the number of
arcs is three times the number of triangles. -/
theorem exists_ne_of_boundary_eq_empty (hb : (𝓡∂ 2).boundary S = ∅) {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} (R : Realisation o T) (k : Fin n) : ∃ i, i ≠ k := by
  by_contra! hk
  let U : TopologicalSpace.Opens S := ⟨(↑M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩
  let T₀ : Surface.IdealTriangulation U (Fin R.faceCount) (Fin n ⊕ Fin R.segmentCount) :=
    R.triangulation
  have hno : ∀ e, ¬ T₀.IsBoundaryEdge e := fun e he => by
    obtain ⟨x, hx⟩ := T₀.edgeSet_nonempty e
    exact (hb ▸ (T₀.coe_mem_boundary_iff x).2 ⟨e, he, hx⟩ : (x : S) ∈ (∅ : Set S))
  have h0 : Nat.card {e // T₀.IsBoundaryEdge e} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun e => hno e.1 e.2⟩)
  have h1 : Nat.card {e // ¬ T₀.IsBoundaryEdge e} = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨Sum.inl k, hno _⟩, ?_⟩
    rintro ⟨i | i, -⟩
    · exact Subtype.ext (congrArg Sum.inl (hk i))
    · exact (hno _ ((R.isBoundaryEdge_iff (Sum.inr i)).2 rfl)).elim
  have := T₀.three_mul_card_faces
  omega

/-- **The names of the cluster variables on a bordered surface.** Let `(S, M)` be a bordered surface
with marked points and `S₀` a seed with the signed adjacency matrix of the ideal triangulation `T`.
There is one map of the cluster variables to the tagged arcs that starts at the tagged arcs that
represent the arcs of `T` and follows mutations by flips. It is a bijection onto the tagged arcs, on
a closed surface with one marked point onto the plain ones, and makes the exchange graph the graph
of flips of the tagged triangulations by these arcs. Every seed has the signed adjacency matrix of
its tagged triangulation, and a flip of it at the name of a variable is the mutation at that
variable. -/
theorem exists_naming (hS : IsBordered o M) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
    {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    ∃ φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
      (∀ φ' : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
        ((∀ i z, z.1 = S₀.x i →
            (∃ r p, (T i).IsEnclosingLoop r p ∧ (φ' z).arc = r ∧ (φ' z).notched = {p}) ∨
              (¬ (T i).CutsOutOncePuncturedMonogon ∧ (φ' z).arc = T i ∧ (φ' z).notched = ∅)) ∧
          ∀ U (hU : S₀.Reachable U) (k : Fin n),
            let γ := φ' ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩
            let γ' := φ' ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩
            let Δ := φ' '' {z | z.1 ∈ range U.x}
            γ' ∉ Δ ∧ IsTaggedTriangulation (insert γ' (Δ \ {γ}))) ↔ φ' = φ) ∧
      BijOn φ univ {α | (𝓡∂ 2).boundary S = ∅ → M.card = 1 → α.notched = ∅} ∧
      (∃ ψ : S₀.exchangeGraph ≃g (taggedFlipGraph (𝓡∂ 2) M).induce {Δ | Δ.1 ⊆ range φ},
        ∀ C, (ψ C).1.1 = φ '' C.cluster) ∧
      ∀ U (hU : S₀.Reachable U),
        let l := fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩
        IsTaggedTriangulation (range l) ∧ IsTaggedSignedAdjacencyMatrix o l U.B ∧
          ∀ k α, α ≠ l k → IsTaggedTriangulation (range (update l k α)) →
            α = φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ := by
  classical
  obtain ⟨R, hR⟩ := id hB
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, hL, hinj, hTri⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  obtain ⟨ver, hver, hvinj, hvtri⟩ := exists_taggedVersions hS R
  have hplain : ∀ i, (𝓡∂ 2).boundary S = ∅ → M.card = 1 → (ver i).notched = ∅ := fun i _ hM => by
    have := L.subsingleton_cuspOrbit fun a ha b hb => Finset.card_le_one.1 hM.le a ha b hb
    rcases (hver i _).2 rfl with ⟨r, m, h, -, -⟩ | ⟨-, -, h⟩
    · obtain ⟨q, -, hq⟩ := (isEnclosingLoop_iff L).1 h
      exact (FareySet.not_isLoopAround_of_subsingleton _ _ q hq).elim
    · exact h
  have hr := hasExchanges_labels L hS hι hinj hTri
  obtain ⟨var, IsSeed, hrule, h₁, hmat⟩ := exists_seedRule L hL hι hinj hTri hB hr
    Subtype.val_injective (fun Z => (isTaggedTriangulation_labels_iff Z).2)
    (lab := fun i => ⟨ver i, hplain i⟩)
    (fun i => (taggedOrbit_eq_tag_iff L hι _ _).2 ((hver i _).2 rfl))
    ⟨fun i j h => hvinj (congrArg Subtype.val h),
      (isTaggedTriangulation_labels_iff _).1 (by rwa [← range_comp])⟩
  obtain ⟨φ, hφ, h⟩ := exists_naming_of_seedRule hr hrule h₁ Subtype.val_injective
    isTaggedTriangulation_labels_iff Subtype.range_val
    (fun l k α _ hα => ⟨⟨α, fun hS hM => by
      obtain ⟨i, hik⟩ := exists_ne_of_boundary_eq_empty hS R k
      rcases eq_or_ne α (l i).1 with rfl | hne
      · exact (l i).2 hS hM
      · exact notched_eq_empty hM (hα.1 ⟨k, update_self ..⟩ ⟨i, update_of_ne hik ..⟩ hne)
          ((l i).2 hS hM)⟩, rfl⟩) hmat
  refine ⟨φ, fun φ' => (and_congr_left fun _ => ?_).trans (hφ φ'), h⟩
  simp only [hver]
  exact ⟨fun h i => h i _ rfl, fun h i z hz => h i ▸ congrArg φ' (Subtype.ext hz)⟩

end FurtherTheory.MarkedSurface
