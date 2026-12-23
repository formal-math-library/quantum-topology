import Canon.Bridge.Proofs.GilmerMasbaum.TreeShape
import Canon.Lemmas.Checks.Proofs.LollipopComplement

/-!
# Incidences of lollipop trees

The proofs see a lollipop tree through the ends of its edges: `Canon.LollipopIncidence` asks these
incidences, together with slots for the three ends at every vertex, to be those of a lollipop tree
without coloured points and of genus at least two.  For a banded graph onto which an open disc with
`g` holes retracts this is the official notion `WRT.IsLollipopTree`.

## Main results

* `Published2.Links.Lollipop.lollipopIncidence_iff`: the two notions with given slots.
* `Published2.Links.Lollipop.exists_lollipopIncidence_iff`: the same for some slots.
-/

noncomputable section

open Set

namespace Published2.Links.Lollipop

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- Let an open disc with `g` holes retract by deformation onto the banded graph `G`.  The ends of
its edges, with the given slots, are the incidences of a lollipop tree in the sense of the proofs
exactly when `G` is a lollipop tree in the official sense, of genus at least two and without
univalent vertices, and the slots tell the ends at one vertex apart. -/
theorem lollipopIncidence_iff (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) (slot : Fin nE → Bool → Fin 3) :
    Canon.LollipopIncidence G.ends loop slot ↔
      WRT.IsLollipopTree G loop ∧ 2 ≤ g ∧ (∀ v, (G.halfEdges v).card ≠ 1) ∧
        ∀ h h' : Fin nE × Bool, G.ends h.1 h.2 = G.ends h'.1 h'.2 →
          slot h.1 h.2 = slot h'.1 h'.2 → h = h' := by
  classical
  have hE := Checks.BandedGraph.card_edges_add_one hF hG
  constructor
  · intro h
    have h3 : ∀ v, (G.halfEdges v).card = 3 := h.card_ends
    have hsum := Checks.BandedGraph.sum_card_halfEdges G
    have hpos := h.card_edges
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hg : 2 ≤ g := by omega
    exact ⟨⟨hF, hG, h.loop_injective, h.ends_eq_iff, .inr ⟨.inl hg, fun v => .inl (h3 v)⟩,
      fun ⟨v, hv⟩ => by have := h3 v; omega⟩, hg, fun v => by rw [h3 v]; decide, h.slot_injective⟩
  · rintro ⟨⟨-, -, hl, he, hval, -⟩, hg, hc, hs⟩
    have h3 : ∀ v, (G.halfEdges v).card = 3 := fun v =>
      ((hval.resolve_left fun h => by omega).2 v).resolve_right (hc v)
    have hT := Checks.BandedGraph.isTreeOffLoops hF hG hl he
    refine ⟨hl, he, h3, hs, fun v w => ?_, ?_⟩
    · have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hT.1.connected.preconnected v w)
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
      obtain ⟨⟨e, he', hee⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
      rcases Sym2.eq_iff.1 hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, he', false, h1, h2⟩
      · exact ⟨e, he', true, h2, h1⟩
    · have h : Nat.card {e // e ∉ range loop} = nE - g := by
        rw [show Nat.card {e // e ∉ range loop} = Nat.card ((range loop)ᶜ : Set (Fin nE)) from rfl,
          Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin, ← Set.toFinset_card,
          Set.toFinset_range, Finset.card_image_of_injective _ hl, Finset.card_univ,
          Fintype.card_fin]
      have hle : g ≤ nE := by simpa using Fintype.card_le_of_injective _ hl
      omega

/-- Let an open disc with `g` holes retract by deformation onto the banded graph `G`.  The ends of
its edges are, with some slots at the vertices, the incidences of a lollipop tree in the sense of
the proofs exactly when `G` is a lollipop tree in the official sense, of genus at least two and
without univalent vertices. -/
theorem exists_lollipopIncidence_iff
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) :
    (∃ slot, Canon.LollipopIncidence G.ends loop slot) ↔
      WRT.IsLollipopTree G loop ∧ 2 ≤ g ∧ ∀ v, (G.halfEdges v).card ≠ 1 := by
  classical
  constructor
  · rintro ⟨slot, h⟩
    obtain ⟨h1, h2, h3, -⟩ := (lollipopIncidence_iff hF hG slot).1 h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hv : ∀ v, (G.halfEdges v).card = 3 := fun v =>
      ((h1.2.2.2.2.1.resolve_left fun h => by omega).2 v).resolve_right (h3 v)
    have e : ∀ v, G.halfEdges v ≃ Fin 3 := fun v =>
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hv v])
    have hmem : ∀ h : Fin nE × Bool, h ∈ G.halfEdges (G.ends h.1 h.2) := fun h =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    refine ⟨fun x b => e (G.ends x b) ⟨(x, b), hmem (x, b)⟩,
      (lollipopIncidence_iff hF hG _).2 ⟨h1, h2, h3, fun h h' hh hs => ?_⟩⟩
    have key : ∀ v (m : h ∈ G.halfEdges v) (m' : h' ∈ G.halfEdges v),
        e v ⟨h, m⟩ = e v ⟨h', m'⟩ → h = h' := fun v m m' he =>
      congrArg Subtype.val ((e v).injective he)
    have hcast : ∀ v (hv : G.ends h'.1 h'.2 = v) (m' : h' ∈ G.halfEdges v),
        e v ⟨h', m'⟩ = e (G.ends h'.1 h'.2) ⟨h', hmem h'⟩ := by
      rintro _ rfl _
      rfl
    exact key _ (hmem h) (hh ▸ hmem h') (hs.trans (hcast _ hh.symm _).symm)

end Published2.Links.Lollipop
