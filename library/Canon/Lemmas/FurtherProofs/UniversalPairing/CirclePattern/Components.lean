/-
The lifted discs of a colour pattern as a triangulation with its components.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Opposite
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Walls
import Canon.Lemmas.FurtherProofs.UniversalPairing.Lifts

/-!
# The components of the lifted discs

The discs of a two-coloured pattern on the boundary of a three-manifold lift to its universal cover.
The lifted discs make a triangulation on which the deck group acts.  Its components up to the group
are the boundary components with discs, and the elements that keep the component reached by an arc
are those of the image of the peripheral homomorphism of the arc.

## Main results

* `UniversalPairing.isTriangulation_faceGraph`
* `UniversalPairing.exists_isComponentSystem`
-/

open Function Manifold3 Manifold3.ColourPattern Set TopManifold Topology

noncomputable section

namespace UniversalPairing

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] (P : ColourPattern N) {p : W → N}

/-- **The lifted discs make a triangulation** on which the deck group acts. -/
theorem isTriangulation_faceGraph [T2Space N] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p) :
    IsTriangulation (Port.deckTransformations p) (P.faceGraph p) (LiftedFace.colour P) where
  toIsMedialGraph := P.isMedialGraph_faceGraph hp
  existsUnique_opposite := Canon.CirclePattern.existsUnique_opposite P hN hp
  encard_common := P.encard_common_shaded hp
  finite := by
    have := P.finite_face
    choose r hr using fun f : {f // ∃ u : P.LiftedFace p, u.1.1 = f} => f.2
    refine ⟨range r, finite_range r, fun u => ?_⟩
    obtain ⟨g, hg⟩ := LiftedFace.exists_smul_eq (u := u) hp (hr ⟨u.1.1, u, rfl⟩).symm
    exact ⟨g, ⟨_, hg.symm⟩⟩

/-- A lifted disc that meets a component over the boundary lies in it. -/
theorem subset_of_mem (u : P.LiftedFace p) {e w : W} (hu : w ∈ u.1.2)
    (hw : w ∈ connectedComponentIn (p ⁻¹' boundary 3 N) e) :
    u.1.2 ⊆ connectedComponentIn (p ⁻¹' boundary 3 N) e := by
  rw [connectedComponentIn_eq hw]
  exact u.isConnected.isPreconnected.subset_connectedComponentIn hu fun x hx =>
    P.face_subset _ (u.mem_face hx)

/-- **The components of the lifted discs.**  Let the boundary components with discs be given by
embeddings, and let arcs lead to them from the base point.  Each arc reaches a component over the
boundary, and the elements that keep the discs there are those of the image of the peripheral
homomorphism. -/
theorem exists_isComponentSystem [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hp : IsCoveringMap p) (hps : Surjective p) (e₀ : W) {I : Type} {S : I → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, PathConnectedSpace (S i)]
    [∀ i, LocallyPathConnectedSpace (S i)] (f : ∀ i, C(S i, N)) (hf : ∀ i, IsEmbedding (f i))
    (s : ∀ i, S i) (hT : ∀ i, connectedComponentIn (boundary 3 N) (f i (s i)) = range (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (hface : ∀ k : P.Face, ∃ i, (P.face k ∩ range (f i)).Nonempty)
    (hsh : ∀ i, ∃ k, P.colour k = true ∧ (P.face k ∩ range (f i)).Nonempty)
    (g : ∀ i, Path (p e₀) (f i (s i))) :
    ∃ T : I → Set (P.LiftedFace p),
      IsComponentSystem (P.faceGraph p) (LiftedFace.colour P) T fun i =>
        (peripheral (f i) (g i)).range.comap (AlgebraicTopology.deckEquiv
          (Port.isQuotientCoveringMap_deckTransformations hp hps) e₀).toMonoidHom := by
  choose e hpe hstab htrans using fun i => exists_lifted_component
    (Port.isQuotientCoveringMap_deckTransformations hp hps) e₀ (hf i) (hT i) (g i)
  have hrange : ∀ i, ∀ w ∈ connectedComponentIn (p ⁻¹' boundary 3 N) (e i), p w ∈ range (f i) :=
    fun i w hw => by
      have he : p (e i) ∈ boundary 3 N :=
        ((hT i).symm.subset.trans (connectedComponentIn_subset _ _)) ⟨s i, (hpe i).symm⟩
      rw [← hT i, ← hpe i]
      exact (isPreconnected_connectedComponentIn.image p hp.continuous.continuousOn
        ).subset_connectedComponentIn ⟨e i, mem_connectedComponentIn he, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨w, hw, rfl⟩
  have hadj : ∀ {i} {v b : P.LiftedFace p} {w}, LiftedFace.colour P v = true →
      (P.faceGraph p).Adj v b → w ∈ v.1.2 → w ∈ connectedComponentIn (p ⁻¹' boundary 3 N) (e i) →
      LiftedFace.colour P b = false ∧
        b.1.2 ⊆ connectedComponentIn (p ⁻¹' boundary 3 N) (e i) := fun {i v b w} hv hb hwv hw => by
    obtain ⟨w', hwv', hwb⟩ := hb.2
    exact ⟨eq_false_of_ne_true fun h => hb.1 (hv.trans h.symm),
      subset_of_mem P b hwb (subset_of_mem P v hwv hw hwv')⟩
  refine ⟨fun i => {u | LiftedFace.colour P u = false ∧
    u.1.2 ⊆ connectedComponentIn (p ⁻¹' boundary 3 N) (e i)}, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => h.1
  · obtain ⟨k, hk, y, hyk, hy⟩ := hsh i
    obtain ⟨w, rfl⟩ := hps y
    obtain ⟨x, hx⟩ := htrans i w hy
    have hxk : p (x • w) ∈ P.face k := by rwa [show p (x • w) = p w from x.2 w]
    set v := P.liftedFace k (x • w) hxk
    obtain ⟨b, hb⟩ := nonempty_of_ncard_ne_zero (s := {b | (P.faceGraph p).Adj v b})
      (by rw [LiftedFace.ncard_neighbours hp hk]; norm_num)
    exact ⟨b, hadj (v := v) hk hb (P.mem_liftedFace hxk) hx, v, hb⟩
  · intro i v a b hv ha hb haS
    obtain ⟨w, hwv, hwa⟩ := ha.2
    exact hadj hv hb hwv (haS.2 hwa)
  · intro i x u hu
    obtain ⟨w, hw⟩ := u.isConnected.nonempty
    have hxw : x • w ∈ (x • u).1.2 := ⟨w, hw, rfl⟩
    refine Iff.trans ⟨fun h => h.2 hxw, fun h => ⟨hu.1, subset_of_mem P _ hxw h⟩⟩
      (hstab i w (hu.2 hw) x)
  · intro i j x u hu hxu
    obtain ⟨w, hw⟩ := u.isConnected.nonempty
    by_contra hij
    refine disjoint_left.1 (hdisj i j hij) (hrange i w (hu.2 hw)) ?_
    have := hrange j (x • w) (hxu.2 ⟨w, hw, rfl⟩)
    rwa [show p (x • w) = p w from x.2 w] at this
  · intro u hu
    obtain ⟨i, y, hy, hyf⟩ := hface u.1.1
    obtain ⟨w, hw, rfl⟩ := (u.bijOn hp).surjOn hy
    obtain ⟨x, hx⟩ := htrans i w hyf
    exact ⟨i, x, hu, subset_of_mem P _ ⟨w, hw, rfl⟩ hx⟩

end UniversalPairing
