/-
Forks of lollipop trees.
-/
import Canon.Lemmas.Checks.Proofs.LollipopTrunk
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.GraphLikeTree
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SubGraph

/-!
# Forks of lollipop trees

* `FurtherTheorems.GraphLikeBasis.exists_isFork`: a lollipop tree with two univalent vertices and
  more than one edge has a trivalent vertex next to two univalent ones.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_ne`: different coloured points are at
  different univalent vertices.
-/

open scoped Manifold ContDiff
open Set Function Checks.BandedGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The half-edges `h₁`, `h₂`, `h₃` form a **fork**: they are those at a trivalent vertex, and the
other ends of the first two are univalent. -/
structure IsFork (G : Skein.StripGraph F nV nE) (h₁ h₂ h₃ : Fin nE × Bool) : Prop where
  /-- The vertex is trivalent. -/
  card : (G.halfEdges (G.ends h₃.1 h₃.2)).card = 3
  /-- The half-edges are those at the vertex. -/
  eq : G.halfEdges (G.ends h₃.1 h₃.2) = {h₁, h₂, h₃}
  /-- The first edge leads to a univalent vertex. -/
  left : (G.halfEdges (G.ends h₁.1 !h₁.2)).card = 1
  /-- The second edge leads to a univalent vertex. -/
  right : (G.halfEdges (G.ends h₂.1 !h₂.2)).card = 1

/-- A tree in the plane has no loops. -/
theorem ends_ne_ends (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)))
    (hG : Topology.IsDeformationRetract G.support) (e : Fin nE) :
    G.ends e false ≠ G.ends e true := by
  classical
  intro he
  have hcard := card_edges_add_one hF hG
  let T : SimpleGraph (Fin nV) := SimpleGraph.fromEdgeSet (endPair G '' {e}ᶜ)
  have hconn : T.Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ⟨G.ends e false⟩⟩
    refine (forall_iff_of_edges hF hG (p := T.Reachable v) (fun e' => ?_) v w).1
      (SimpleGraph.Reachable.refl v)
    by_cases h : G.ends e' false = G.ends e' true
    · rw [h]
    · have hadj : T.Adj (G.ends e' false) (G.ends e' true) := (SimpleGraph.fromEdgeSet_adj _).2
        ⟨⟨e', fun h' => h (h' ▸ he), rfl⟩, h⟩
      exact ⟨fun h' => h'.trans hadj.reachable, fun h' => h'.trans hadj.symm.reachable⟩
  have h2 := hconn.card_vert_le_card_edgeSet_add_one
  have h3 : Nat.card T.edgeSet ≤ nE - 1 := by
    rw [Nat.card_coe_set_eq]
    refine (ncard_le_ncard (t := endPair G '' {e}ᶜ) ?_ (toFinite _)).trans
      ((ncard_image_le (toFinite _)).trans ?_)
    · rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact sdiff_subset
    · rw [ncard_compl]
      simp
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have := e.pos
  omega

/-- Let a set `U` contain all vertices of loops and no univalent vertex of a tree with trivalent and
univalent vertices, let at most one edge have one end in `U`, and let some trivalent vertex be
outside.  Then there is a fork outside. -/
theorem exists_isFork_of_set (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop)
    (hT : IsTreeOffLoops G loop) (hv : ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1)
    {U : Set (Fin nV)} (hU : {e | ¬(G.ends e false ∈ U ↔ G.ends e true ∈ U)}.Subsingleton)
    (hl : ∀ i, G.ends (loop i) false ∈ U) (hM : ∃ v ∉ U, (G.halfEdges v).card = 3) :
    ∃ h₁ h₂ h₃, IsFork G h₁ h₂ h₃ := by
  classical
  set M := Finset.univ.filter fun v => v ∉ U ∧ (G.halfEdges v).card = 3 with hMdef
  have hM' : ∀ v, v ∈ M ↔ v ∉ U ∧ (G.halfEdges v).card = 3 := fun v => by simp [hMdef]
  have h1 := card_add_two_le he hT (M := M) (hM.imp fun v h => (hM' v).2 h)
    (fun v h => ((hM' v).1 h).2) fun i h => ((hM' _).1 h).1 (hl i)
  set B := Finset.univ.filter fun e => ¬(G.ends e false ∈ M ↔ G.ends e true ∈ M) with hB
  set S := B.filter fun e => G.ends e false ∈ U ↔ G.ends e true ∈ U with hS
  have h2 : B.card ≤ S.card + 1 := by
    rw [← Finset.card_filter_add_card_filter_not (s := B)
      (p := fun e => G.ends e false ∈ U ↔ G.ends e true ∈ U)]
    refine Nat.add_le_add_left (Finset.card_le_one.2 fun e h e' h' => ?_) _
    exact hU (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2
  let φ : Fin nE → Fin nE × Bool := fun e => (e, !decide (G.ends e false ∈ M))
  have hφ : ∀ e ∈ S, G.ends e (φ e).2 ∈ M ∧ (G.halfEdges (G.ends e !(φ e).2)).card = 1 := by
    intro e h
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h
    replace h3 := (Finset.mem_filter.1 h3).2
    have key : ∀ b, G.ends e b ∈ M → G.ends e (!b) ∉ M → (G.halfEdges (G.ends e !b)).card = 1 := by
      intro b h5 h6
      refine (hv _).resolve_left fun h7 => h6 ((hM' _).2 ⟨fun h8 => ((hM' _).1 h5).1 ?_, h7⟩)
      cases b
      · exact h4.2 h8
      · exact h4.1 h8
    by_cases h5 : G.ends e false ∈ M
    · rw [show (φ e).2 = false by simp [φ, h5]]
      exact ⟨h5, key false h5 fun h6 => h3 (iff_of_true h5 h6)⟩
    · have h6 : G.ends e true ∈ M := by_contra fun h6 => h3 (iff_of_false h5 h6)
      rw [show (φ e).2 = true by simp [φ, h5]]
      exact ⟨h6, key true h6 h5⟩
  obtain ⟨e₁, h₁, e₂, h₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := M) (f := fun e => G.ends e (φ e).2) (by omega) fun e h => (hφ e h).1
  set v := G.ends e₁ (φ e₁).2 with hv'
  have hcard := ((hM' v).1 (hφ e₁ h₁).1).2
  have hsub : ({φ e₁, φ e₂} : Finset (Fin nE × Bool)) ⊆ G.halfEdges v := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Skein.StripGraph.halfEdges,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv'.symm, heq.symm⟩
  have h3 : ({φ e₁, φ e₂} : Finset (Fin nE × Bool)).card = 2 :=
    Finset.card_pair fun h => hne (congrArg Prod.fst h)
  obtain ⟨h₃, hh⟩ := Finset.card_eq_one.1 (show (G.halfEdges v \ {φ e₁, φ e₂}).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, h3, hcard])
  have hmem : h₃ ∈ G.halfEdges v := Finset.sdiff_subset (hh ▸ Finset.mem_singleton_self h₃)
  have hend : G.ends h₃.1 h₃.2 = v := (Finset.mem_filter.1 hmem).2
  refine ⟨φ e₁, φ e₂, h₃, hend ▸ hcard, ?_, (hφ e₁ h₁).2, (hφ e₂ h₂).2⟩
  rw [hend, ← Finset.union_sdiff_of_subset hsub, hh]
  ext x
  simp

/-- The half-edge at a univalent vertex. -/
theorem eq_of_card_eq_one {h h' : Fin nE × Bool} (h1 : (G.halfEdges (G.ends h.1 h.2)).card = 1)
    (hh : G.ends h'.1 h'.2 = G.ends h.1 h.2) : h' = h := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
  have key : ∀ x : Fin nE × Bool, G.ends x.1 x.2 = G.ends h.1 h.2 → x = k := fun x hx => by
    have : x ∈ G.halfEdges (G.ends h.1 h.2) := by simpa [Skein.StripGraph.halfEdges] using hx
    simpa [hk] using this
  rw [key h' hh, key h rfl]

/-- If an edge of a connected graph joins two univalent vertices, it is the only one. -/
theorem eq_of_ends_univalent (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) {e : Fin nE}
    (h : ∀ b, (G.halfEdges (G.ends e b)).card = 1) (e' : Fin nE) : e' = e := by
  have key : ∀ e' b b', G.ends e' b' = G.ends e b → e' = e := fun e' b b' hb =>
    congrArg Prod.fst (eq_of_card_eq_one (h := (e, b)) (h' := (e', b')) (h b) hb)
  obtain ⟨b, hb⟩ := (forall_iff_of_edges hF hG (p := fun v => ∃ b, v = G.ends e b)
    (fun e' => ⟨fun ⟨b, hb⟩ => ⟨true, by rw [key e' b false hb]⟩,
      fun ⟨b, hb⟩ => ⟨false, by rw [key e' b true hb]⟩⟩) (G.ends e false) (G.ends e' false)).1
    ⟨false, rfl⟩
  exact key e' b false hb

/-- **Forks.**  A lollipop tree with two univalent vertices and more than one edge has a fork. -/
theorem exists_isFork (hG : IsGraphLikeTree G loop) (hnE : nE ≠ 1) {u u' : Fin nV} (huu : u ≠ u')
    (hu : (G.halfEdges u).card = 1) (hu' : (G.halfEdges u').card = 1) :
    ∃ h₁ h₂ h₃, IsFork G h₁ h₂ h₃ := by
  have hone : ∀ {g : ℕ}, Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) →
      Topology.IsDeformationRetract G.support → ∀ e b, (G.halfEdges (G.ends e b)).card = 1 →
        (G.halfEdges (G.ends e !b)).card ≠ 1 := fun hF hr e b h h' => hnE (by
    have h1 := eq_of_ends_univalent hF hr (e := e) fun b' => by
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [h, h']
    have := Fintype.card_eq_one_iff.2 ⟨e, h1⟩
    simpa using this)
  have hedge : ∀ {v}, (G.halfEdges v).card = 1 → ∃ e b, G.ends e b = v := fun {v} h => by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h
    exact ⟨k.1, k.2, (Finset.mem_filter.1 (hk ▸ Finset.mem_singleton_self k :
      k ∈ G.halfEdges v)).2⟩
  rcases hG with ⟨hF, hr, hl, he, hs, ht⟩ | ⟨rfl, hF, hr, hv⟩
  · have hv := (hs.resolve_left fun h => hnE h.2.2).2
    obtain ⟨e₀, U, hU, hlU, huU⟩ := ht ⟨u, hu⟩
    refine exists_isFork_of_set he (isTreeOffLoops hF hr hl he) hv (U := U) (fun e h e' h' => ?_)
      hlU ?_
    · rw [not_not.1 fun h1 => h ((hU e).2 h1), not_not.1 fun h1 => h' ((hU e').2 h1)]
    · have key : ∀ e b, (G.halfEdges (G.ends e b)).card = 1 → e ≠ e₀ →
          ∃ v ∉ U, (G.halfEdges v).card = 3 := fun e b h hne => by
        refine ⟨G.ends e !b, fun h' => huU _ h ?_, (hv _).resolve_right (hone hF hr e b h)⟩
        cases b
        exacts [((hU e).2 hne).2 h', ((hU e).2 hne).1 h']
      obtain ⟨e, b, rfl⟩ := hedge hu
      obtain ⟨e', b', rfl⟩ := hedge hu'
      by_cases hne : e = e₀
      · refine key e' b' hu' fun hne' => hone hF hr e b hu ?_
        obtain rfl : e' = e := hne'.trans hne.symm
        obtain rfl : b' = !b := Bool.eq_not_of_ne fun h => huu (h ▸ rfl)
        exact hu'
      · exact key e b hu hne
  · have he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop := fun e =>
      iff_of_false (ends_ne_ends hF hr e) fun ⟨i, _⟩ => i.elim0
    replace hv := hv.resolve_left fun h => huu (by
      have := h.1
      subst this
      exact Subsingleton.elim _ _)
    refine exists_isFork_of_set he (isTreeOffLoops hF hr (injective_of_subsingleton _) he) hv
      (U := ∅) (fun e h => (h Iff.rfl).elim) (fun i => i.elim0) ?_
    obtain ⟨e, b, rfl⟩ := hedge hu
    exact ⟨_, notMem_empty _, (hv _).resolve_right (hone hF hr e b hu)⟩

/-- Different points of a handlebody are at different univalent vertices. -/
theorem IsFlatPresentation.exists_ne [T2Space F] [IsManifold (𝓡 2) ∞ F]
    {S E : BordismB.ExtendedSurface} {P : WRT.BandedPoints S} {H : BordismB.ExtendedBordismB E S}
    {κ : H.toBordismB.carrier → F × ℝ} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    (hκ : IsFlatPresentation G o point P H κ) (hP : 2 ≤ P.count) :
    ∃ u u', u ≠ u' ∧ (G.halfEdges u).card = 1 ∧ (G.halfEdges u').card = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨h, hh, -, ε, -, hε⟩ := hκ.ends ⟨0, by omega⟩
  obtain ⟨h', hh', -, ε', -, hε'⟩ := hκ.ends ⟨1, by omega⟩
  replace hh := (Finset.mem_filter.1 hh).2
  refine ⟨_, _, fun hu => ?_, hh, (Finset.mem_filter.1 hh').2⟩
  obtain rfl := eq_of_card_eq_one hh hu.symm
  have h1 := hε 0 h0
  have h2 := hε' 0 h0
  rw [mul_zero] at h1 h2
  have h3 := H.toBordismB.isOpenEmbedding_outCollar.injective (hκ.injective (h1.trans h2.symm))
  simpa using (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd h3)).1

end FurtherTheorems.GraphLikeBasis
