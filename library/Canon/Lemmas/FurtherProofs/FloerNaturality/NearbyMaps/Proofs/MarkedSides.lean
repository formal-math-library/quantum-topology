/-
Lower and upper families of circles on marked surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.MarkedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting

/-!
# Lower and upper families on marked surfaces

Isotopies, handleslides, periodic domains and classes of discs and triangles do not depend on the
complex structure of the surface.  So lower and upper families of circles with sets of generators
for their pairs stay such on every marked surface.

## Main results

* `FurtherProofs.FloerNaturality.areEquivalentFamilies_map`: isotopies and handleslides.
* `FurtherProofs.FloerNaturality.HasDomainGuard.marked`: guards.
* `FurtherProofs.FloerNaturality.IsSideSetting.marked`: lower and upper families.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Isotopies and handleslides** are carried along by diffeomorphisms. -/
theorem areEquivalentFamilies_map {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℝ, ℂ) ∞ S']
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {d : ℕ} {z : S} {γ γ' : Fin d → Circle → S}
    (h : AreEquivalentFamilies z γ γ') :
    AreEquivalentFamilies (e z) (fun k => e ∘ γ k) fun k => e ∘ γ' k :=
  Relation.ReflTransGen.lift (fun δ : Fin d → Circle → S => fun k => e ∘ δ k)
    (fun _ _ hs => by
      have hi := fun {δ δ' : Fin d → Circle → S} (h : IsSmoothCircleIsotopy {z} δ δ') =>
        image_singleton ▸ MOV.isSmoothCircleIsotopy_map h e
      exact hs.imp hi fun ⟨_, h, h'⟩ => ⟨_, image_singleton ▸ MOV.isSmoothHandleslide_map h e,
        hi h'⟩) _ _ h

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {T T' : Set (Fin N)} {i j : Fin N}
  (X : MarkedSurface M.Surface)

/-- The circles on the marked surface are the images of the circles. -/
theorem map_mem_familySet_marked_iff {p : M.Surface} :
    X.map p ∈ ⋃ a, familySet (markedMulti M X).curve a ↔ p ∈ ⋃ a, familySet M.curve a := by
  simp only [familySet, mem_iUnion]
  exact exists_congr fun a => exists_congr fun k =>
    ⟨fun ⟨s, hs⟩ => ⟨s, X.map.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg X.map hs⟩⟩

/-- **Periodic domains on the marked surface** are periodic domains. -/
theorem blockDomains_marked_le (T : Set (Fin N)) : blockDomains (markedMulti M X) T ≤
    (blockDomains M T).comap (LinearMap.funLeft ℤ ℤ X.map).toAddMonoidHom := by
  have hc : ∀ a, circleSet ((markedMulti M X).curve a) = X.map '' circleSet (M.curve a) :=
    fun a => by simp only [circleSet, image_iUnion, ← range_comp]
  refine (AddSubgroup.closure_le _).2 ?_
  rintro P ⟨a, ha, b, hb, hab, hP⟩
  refine AddSubgroup.subset_closure ⟨a, ha, b, hb, hab, ?_⟩
  refine Manifold3.IsPeriodicDomain.comp X.map.toHomeomorph.isEmbedding ?_
  convert hP using 1
  · rfl
  · exact image_univ_of_surjective X.map.surjective
  · exact (hc a).symm
  · exact (hc b).symm
  · exact (range_comp _ _).symm

/-- **Guards** are guards on the marked surface. -/
theorem HasDomainGuard.marked {B : AddSubgroup (M.Surface → ℤ)} {B' : AddSubgroup (X.Carrier → ℤ)}
    (hB : ∀ P ∈ B', P ∘ X.map ∈ B) {W : Set M.Surface} (hij : i ≠ j) {S : Set (M.Generator i j)}
    (h : HasDomainGuard M B W S) :
    HasDomainGuard (markedMulti M X) B' (X.map '' W) (markedPoint M X i j '' S) := by
  rintro _ ⟨x, hx, rfl⟩ φ n g P hP hμ hg hW hle q hq
  obtain ⟨φ, rfl⟩ := ((M.pair i j hij).pushClass X.map X.isOrientationPreservingOn x.1
    x.1).surjective φ
  obtain ⟨q, rfl⟩ := X.map.surjective q
  exact h x hx φ n (g ∘ X.map) (P ∘ X.map) (hB P hP)
    (((M.pair i j hij).isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x x φ _).1 hμ)
    (isDomain_marked (D := M.pair i j hij) X hg) (fun p hp => hW _ (mem_image_of_mem _ hp))
    (fun p hp => hle _ fun hm => hp ((map_mem_familySet_marked_iff X).1 hm)) q
    fun hm => hq ((map_mem_familySet_marked_iff X).2 hm)

/-- **Related families** are related on the marked surface. -/
theorem IsSide.marked (h : IsSide M m T) : IsSide (markedMulti M X) m T where
  joined a ha b hb := areEquivalentFamilies_map X.map (h.joined a ha b hb)
  eq_zero P hP hpos q hq := by
    obtain ⟨q, rfl⟩ := X.map.surjective q
    exact h.eq_zero _ (blockDomains_marked_le X T hP)
      (fun p hp => hpos _ fun hm => hp ((map_mem_familySet_marked_iff X).1 hm)) q
      fun hm => hq ((map_mem_familySet_marked_iff X).2 hm)

/-- **Lower and upper families** on the marked surface. -/
theorem IsSideSetting.marked {f : Flavour} {S : ∀ a b : Fin N, Set (M.Generator a b)}
    (H : IsSideSetting M m f T T' S) :
    IsSideSetting (markedMulti M X) m f T T' fun a b => markedPoint M X a b '' S a b := by
  have hB : ∀ P ∈ blockDomains (markedMulti M X) T ⊔ blockDomains (markedMulti M X) T',
      P ∘ X.map ∈ blockDomains M T ⊔ blockDomains M T' := fun P hP =>
    sup_le ((blockDomains_marked_le X T).trans (AddSubgroup.comap_mono le_sup_left))
      ((blockDomains_marked_le X T').trans (AddSubgroup.comap_mono le_sup_right)) hP
  have hinj := fun a b => (markedPoint M X a b).injective
  exact {
    one := H.one
    ne := H.ne
    lower := H.lower.marked X
    upper := H.upper.marked X
    closed := fun a ha b hb hab => isClassClosed_markedPoint X (H.closed a ha b hb hab)
    guard := fun a ha b hb => by
      have h := HasDomainGuard.marked X hB (H.ne a ha b hb) (H.guard a ha b hb)
      rwa [← range_comp] at h
    strong := fun hf a ha b hb => by
      have h := HasDomainGuard.marked X hB (H.ne a ha b hb) (H.strong hf a ha b hb)
      rwa [image_empty] at h
    mem_lower := fun a' ha' a ha b hb h y hy x v ⟨ψ⟩ => by
      obtain ⟨y, rfl⟩ := (markedPoint M X a' a).surjective y
      obtain ⟨x, rfl⟩ := (markedPoint M X a b).surjective x
      obtain ⟨v, rfl⟩ := (markedPoint M X a' b).surjective v
      rw [(hinj a b).mem_set_image, (hinj a' b).mem_set_image]
      exact H.mem_lower a' ha' a ha b hb h y
        ((isTorsionGenerator_marked_iff (D := M.pair a' a h) m X).1 hy) x v
        (nonempty_triangleClass_of_marked X ψ)
    mem_upper := fun a ha b hb b' hb' h y hy => by
      obtain ⟨y, rfl⟩ := (markedPoint M X b b').surjective y
      exact matchesAlong_marked X (H.mem_upper a ha b hb b' hb' h y
        ((isTorsionGenerator_marked_iff (D := M.pair b b' h) m X).1 hy)) }

end FurtherProofs.FloerNaturality
