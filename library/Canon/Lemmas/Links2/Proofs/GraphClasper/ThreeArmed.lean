import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.TreeCompare
import Canon.Manifold3.FiniteType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.NodeArm

/-!
# Claspers with one node and three arms

`Canon.GraphClasper.IsThreeArmed` says of a graph clasper of the proofs that its edges are three
arms running from the node `v` to leaves.  The official notion is that of a Y-graph: a connected
graph clasper with one node, three leaves and no disk-leaf, `Clasper.GraphClasper.IsYGraph`.

## Main results

* `Published2.Links.GraphClasper.exists_isThreeArmed_iff`: the graph claspers of the proofs with
  three arms are the connected ones with one node, three leaves and no disk-leaf.
* `Published2.Links.GraphClasper.isYGraph_iff`: an official graph clasper is a Y-graph exactly when
  the clasper of the proofs that any of its atlases gives has three arms.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Arms

variable {o : Canon.ManifoldOrientation (𝓡 3) M} {P : Canon.GraphClasper o}
  {i k : Fin P.numEdges × Bool}

/-- The constituents at the two ends of an edge are adjacent. -/
theorem adjacent_attach (h : i.1 = k.1) : P.Adjacent (P.attach i).1 (P.attach k).1 :=
  ⟨(P.attach i).2, (P.attach k).2, by
    simpa only [Canon.GraphClasper.attach, Sigma.eta, Equiv.apply_symm_apply] using h⟩

/-- A leaf has only one end. -/
theorem eq_of_attach_leaf (hi : P.kind (P.attach i).1 = .leaf)
    (h : (P.attach i).1 = (P.attach k).1) : i = k := by
  refine P.endEquiv.symm.injective ?_
  change P.attach i = P.attach k
  generalize P.attach i = x at hi h
  generalize P.attach k = y at h
  obtain ⟨u, p⟩ := x
  obtain ⟨w, q⟩ := y
  obtain rfl : u = w := h
  have h1 : (P.kind u).numEnds = 1 := by rw [show P.kind u = .leaf from hi]; rfl
  exact congrArg (Sigma.mk u) (Fin.ext (by have := p.2; have := q.2; omega))

/-- Every constituent has an end. -/
theorem exists_attach_eq (u : Fin P.numConstituents) : ∃ i, (P.attach i).1 = u := by
  have h : 0 < (P.kind u).numEnds := by cases P.kind u <;> decide
  exact ⟨P.endEquiv ⟨u, ⟨0, h⟩⟩, by rw [Canon.GraphClasper.attach, Equiv.symm_apply_apply]⟩

/-- **Claspers with three arms.**  The edges of a graph clasper are three arms from a node to leaves
exactly when the clasper is connected and has one node, three leaves and no disk-leaf. -/
theorem exists_isThreeArmed_iff : (∃ v a, P.IsThreeArmed v a) ↔ P.IsConnected ∧ P.numNodes = 1 ∧
    Nat.card {v // P.kind v = .leaf} = 3 ∧ ∀ v, P.kind v ≠ .diskLeaf := by
  constructor
  · rintro ⟨v, a, h⟩
    have hall : ∀ u, u = v ∨ ∃ j, u = (P.attach (P.farEnd (a j))).1 := fun u => by
      obtain ⟨i, rfl⟩ := exists_attach_eq u
      obtain ⟨j, rfl | rfl⟩ := h.cover i
      exacts [Or.inl (h.attach_fst j), Or.inr ⟨j, rfl⟩]
    have hadj : ∀ j, P.Adjacent v (P.attach (P.farEnd (a j))).1 ∧
        P.Adjacent (P.attach (P.farEnd (a j))).1 v := fun j =>
      ⟨h.attach_fst j ▸ adjacent_attach rfl, h.attach_fst j ▸ adjacent_attach rfl⟩
    refine ⟨⟨v.pos, fun u w => ?_⟩, ?_, ?_, fun u hu => ?_⟩
    · have hu : P.InSameComponent u v := by
        obtain rfl | ⟨j, rfl⟩ := hall u
        exacts [.refl, .single (hadj j).2]
      have hw : P.InSameComponent v w := by
        obtain rfl | ⟨j, rfl⟩ := hall w
        exacts [.refl, .single (hadj j).1]
      exact hu.trans hw
    · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u w => Subtype.ext ?_⟩, ⟨⟨v, h.kind_node⟩⟩⟩
      have key : ∀ u, P.kind u = .node → u = v := fun u hu => by
        obtain rfl | ⟨j, rfl⟩ := hall u
        exacts [rfl, Canon.Clasper.Constituent.noConfusion (hu.symm.trans (h.kind_leaf j))]
      exact (key u u.2).trans (key w w.2).symm
    · refine (Nat.card_congr (Equiv.ofBijective (fun j => (⟨_, h.kind_leaf j⟩ :
        {v // P.kind v = .leaf})) ⟨fun j l hjl => h.edge_injective ?_, fun u => ?_⟩)).symm.trans
          (Nat.card_fin 3)
      · have h1 := eq_of_attach_leaf (h.kind_leaf j) (congrArg Subtype.val hjl)
        change (P.farEnd (a j)).1 = (P.farEnd (a l)).1
        rw [h1]
      · obtain hu | ⟨j, hj⟩ := hall u.1
        · exact Canon.Clasper.Constituent.noConfusion
            (h.kind_node.symm.trans ((congrArg P.kind hu).symm.trans u.2))
        · exact ⟨j, Subtype.ext hj.symm⟩
    · obtain rfl | ⟨j, rfl⟩ := hall u
      exacts [Canon.Clasper.Constituent.noConfusion (hu.symm.trans h.kind_node),
        Canon.Clasper.Constituent.noConfusion (hu.symm.trans (h.kind_leaf j))]
  · rintro ⟨hc, hn, hl, hd⟩
    obtain ⟨hsub, ⟨⟨v, hv⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 hn
    have hkind : ∀ u, u = v ∨ P.kind u = .leaf := fun u => by
      rcases hu : P.kind u with _ | _ | _
      exacts [Or.inl (congrArg Subtype.val (hsub.elim ⟨u, hu⟩ ⟨v, hv⟩)), Or.inr rfl,
        absurd hu (hd u)]
    -- the far end of a leaf is at the node
    have hfar : ∀ i, P.kind (P.attach i).1 = .leaf → (P.attach (P.farEnd i)).1 = v := fun i hi => by
      refine (hkind _).resolve_right fun hi' => ?_
      have key : ∀ w, P.InSameComponent (P.attach i).1 w →
          w = (P.attach i).1 ∨ w = (P.attach (P.farEnd i)).1 := fun w hw => by
        induction hw with
        | refl => exact Or.inl rfl
        | @tail x y _ hxy ih =>
          obtain ⟨p, q, hpq⟩ := hxy
          have hx : P.attach (P.endEquiv ⟨x, p⟩) = ⟨x, p⟩ := P.endEquiv.symm_apply_apply _
          have hy : P.attach (P.endEquiv ⟨y, q⟩) = ⟨y, q⟩ := P.endEquiv.symm_apply_apply _
          have h1 : (P.endEquiv ⟨x, p⟩).1 = i.1 := by
            rcases ih with ih | ih
            · rw [eq_of_attach_leaf (k := P.endEquiv ⟨x, p⟩) hi (by rw [hx]; exact ih.symm)]
            · change _ = (P.farEnd i).1
              rw [eq_of_attach_leaf (k := P.endEquiv ⟨x, p⟩) hi' (by rw [hx]; exact ih.symm)]
          rcases P.eq_or_eq_farEnd (hpq.symm.trans h1) with h2 | h2 <;> rw [h2] at hy
          exacts [Or.inl (congrArg Sigma.fst hy).symm, Or.inr (congrArg Sigma.fst hy).symm]
      rcases key v (hc.2 _ v) with h | h
      exacts [Canon.Clasper.Constituent.noConfusion (hv.symm.trans (h ▸ hi)),
        Canon.Clasper.Constituent.noConfusion (hv.symm.trans (h ▸ hi'))]
    have h3 : (P.kind v).numEnds = 3 := by rw [hv]; rfl
    let a : Fin 3 → Fin P.numEdges × Bool := fun j => P.endEquiv ⟨v, Fin.cast h3.symm j⟩
    have ha : ∀ j, P.attach (a j) = ⟨v, Fin.cast h3.symm j⟩ := fun j =>
      P.endEquiv.symm_apply_apply _
    have hinj : Injective a := fun j l h => by simpa using P.endEquiv.injective h
    have hsurj : ∀ i, (P.attach i).1 = v → ∃ j, i = a j := fun i hi => by
      obtain ⟨⟨u, p⟩, rfl⟩ := P.endEquiv.surjective i
      obtain rfl : u = v := by rw [← hi, Canon.GraphClasper.attach, Equiv.symm_apply_apply]
      exact ⟨Fin.cast h3 p, rfl⟩
    have hex : ∀ u : {u // P.kind u = .leaf}, ∃ j, (P.attach (P.farEnd (a j))).1 = u := fun u => by
      obtain ⟨i, hi⟩ := exists_attach_eq u.1
      obtain ⟨j, hj⟩ := hsurj _ (hfar i (hi ▸ u.2))
      exact ⟨j, by rw [← hj, P.farEnd_farEnd, hi]⟩
    choose f hf using hex
    have hfb : Bijective f := Injective.bijective_of_nat_card_le
      (fun u w h => Subtype.ext (by rw [← hf u, ← hf w, h])) (by rw [hl, Nat.card_fin])
    have hleaf : ∀ j, P.kind (P.attach (P.farEnd (a j))).1 = .leaf := fun j => by
      obtain ⟨u, rfl⟩ := hfb.2 j
      exact hf u ▸ u.2
    refine ⟨v, a, hv, fun j => congrArg Sigma.fst (ha j), fun j p => ?_, hleaf, fun i => ?_,
      fun j l h => ?_⟩
    · rw [Canon.GraphClasper.nearChart, ha]
      rfl
    · rcases hkind (P.attach i).1 with hi | hi
      · obtain ⟨j, hj⟩ := hsurj i hi
        exact ⟨j, Or.inl hj⟩
      · obtain ⟨j, hj⟩ := hsurj _ (hfar i hi)
        exact ⟨j, Or.inr (by rw [← hj, P.farEnd_farEnd])⟩
    · rcases P.eq_or_eq_farEnd h with h | h
      · exact hinj h
      · have h1 := hleaf l
        rw [← h, ha, hv] at h1
        exact Canon.Clasper.Constituent.noConfusion h1

end Arms

variable {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **Y-graphs are the claspers with three arms.**  Let `G` be an official graph clasper, and `h`
any atlas of star charts for it.  The clasper of the proofs given by `h` has three arms exactly when
`G` is a Y-graph. -/
theorem isYGraph_iff [T2Space M] {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    G.IsYGraph ↔ ∃ v a, (h.toOtherClasper Clasper.ModelBridge.forthModel).IsThreeArmed v a := by
  set P := h.toOtherClasper Clasper.ModelBridge.forthModel
  let e := Clasper.constituentEquiv G.numLeaves G.numDiskLeaves G.numNodes
  have hcon : P.IsConnected ↔ IsConnected G.carrier :=
    (G.isConnected_other_iff P (e := e) fun v w _ => h.adjacent_toOtherClasper_iff _ v w).trans
      ⟨h.isConnected_of_incidenceGraph, h.connected_incidenceGraph⟩
  have hleaf : Nat.card {v // P.kind v = .leaf} = G.numLeaves := by
    refine Eq.trans (Nat.card_congr ((Equiv.subtypeEquiv e fun _ => Iff.rfl).trans
      (Equiv.ofBijective (fun l : Fin G.numLeaves => (⟨Sum.inl l, rfl⟩ :
        {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes //
          Clasper.kindOf c = .leaf})) ⟨fun a b hab => ?_, fun c => ?_⟩).symm)) (Nat.card_fin _)
    · simpa using congrArg Subtype.val hab
    · rcases c with ⟨l | d | u, hc⟩
      exacts [⟨l, rfl⟩, Canon.Clasper.Constituent.noConfusion hc,
        Canon.Clasper.Constituent.noConfusion hc]
  have hdisk : (∀ v, P.kind v ≠ .diskLeaf) ↔ G.numDiskLeaves = 0 := by
    refine ⟨fun hv => ?_, fun h0 v hv => ?_⟩
    · by_contra h0
      exact hv (e.symm (.inr (.inl ⟨0, Nat.pos_of_ne_zero h0⟩)))
        (congrArg Clasper.kindOf (e.apply_symm_apply _))
    · change Clasper.kindOf (e v) = _ at hv
      rcases hc : e v with l | d | u <;> rw [hc] at hv
      exacts [Canon.Clasper.Constituent.noConfusion hv, (h0 ▸ d).elim0,
        Canon.Clasper.Constituent.noConfusion hv]
  rw [exists_isThreeArmed_iff, hcon, hleaf, hdisk, h.numNodes_toOtherClasper]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩, fun ⟨h4, h1, h2, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

end Published2.Links.GraphClasper
