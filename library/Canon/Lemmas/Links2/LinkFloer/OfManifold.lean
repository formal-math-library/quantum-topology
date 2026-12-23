/-
Heegaard diagrams of links on the abstract surface of a Heegaard diagram in a three-manifold.
-/
import Canon.Lemmas.Checks.Manifold3.LinkDiagramArcs
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Published2.LinkFloer.Diagram

/-!
# Heegaard diagrams of a link in a three-manifold

A Heegaard diagram in a three-manifold that is compatible with an oriented link, with a complex
structure on its surface, pulls back to a Heegaard diagram of a link on the abstract surface.  Its
components are those of the link in the manifold.

## Main results

* `Published2.LinkFloer.LinkDiagram.ofComplex`: the diagram on the abstract surface.
* `Published2.LinkFloer.LinkDiagram.exists_component_equiv`: its components are those of the link.
-/

open scoped Manifold ContDiff
open Set Topology FloerAnalysis HeegaardFloer

namespace Published2.LinkFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
  {g k l : ℕ} {H₁ H₂ : Set M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- A complex structure on a Heegaard surface carries the components of the abstract surface
without some circles to those of the Heegaard surface without their images. -/
theorem mem_connectedComponentIn_compl_iff (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {n : ℕ}
    {γ : Fin n → Circle → M} {c : Fin n → Circle → S} (hc : ∀ i u, ι (c i u) = γ i u) (p q : S) :
    q ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p ↔
      ι q ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet γ) (ι p) := by
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding h.isEmbedding
    (PointedDiagram.image_compl_lifts h hc), h.isEmbedding.injective.mem_set_image]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- Two pushed arcs with a common point are the same. -/
theorem eq_of_mem_of_mem {L : Knot.Link 𝓘(ℝ, E) M l} {A B C : Set M} {p q : Fin k → M}
    {s : Fin k → Set M} (h : Checks.LinkArcs.ArePushedArcs L A B C p q s) {i i' : Fin k} {x : M}
    (hx : x ∈ s i) (hx' : x ∈ s i') : i = i' := by
  obtain ⟨D, -, hdisj, -, hs⟩ := h.pushed
  by_contra hne
  rw [hs] at hx hx'
  exact disjoint_left.1 (hdisj hne) (image_subset_range _ _ hx) (image_subset_range _ _ hx')

variable [FiniteDimensional ℝ E] {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' z' : Fin k → S} {L : Knot.Link 𝓘(ℝ, E) M l}

/-- The Heegaard diagram of a link on the abstract surface of a Heegaard diagram of an oriented link
in a three-manifold. -/
abbrev LinkDiagram.ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) (hz : ∀ i, ι (z' i) = z i)
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) : LinkDiagram where
  toPointedDiagram := PointedDiagram.ofComplex h hd hab hw
  z := z'
  basepoint_injective := by
    have hw' : Function.Injective w' := fun i j hij =>
      h.isPointed.basepoint_injective (by rw [← hw i, ← hw j, hij])
    have hz' : Function.Injective z' := fun i j hij =>
      hL.isPointed.2.basepoint_injective (by rw [← hz i, ← hz j, hij])
    exact Function.Injective.sumElim hw' hz' fun i j hij => disjoint_left.1 hL.disjoint_basepoints
      ⟨i, rfl⟩ ⟨j, by rw [← hz j, ← hw i]; exact congrArg ι hij.symm⟩
  lower_component_z p hp := by
    have hS := PointedDiagram.image_compl_lifts h.complexStructure fun i u => (hab i u).1
    simp only [mem_connectedComponentIn_compl_iff h.complexStructure (fun i u => (hab i u).1), hz]
    exact hL.isPointed.2.lower_component _ (hS ▸ mem_image_of_mem ι hp)
  upper_component_z p hp := by
    have hS := PointedDiagram.image_compl_lifts h.complexStructure fun i u => (hab i u).2
    simp only [mem_connectedComponentIn_compl_iff h.complexStructure (fun i u => (hab i u).2), hz]
    exact hL.isPointed.2.upper_component _ (hS ▸ mem_image_of_mem ι hp)

/-- The basepoints on one arc of the link in the manifold lie on one component of the diagram, and
the components of the diagram are those of the link: the component of a basepoint corresponds to
the component of the link that runs through it. -/
theorem LinkDiagram.exists_component_equiv (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) (hz : ∀ i, ι (z' i) = z i)
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) :
    ∃ e : (ofComplex h hd hab hw hz hL).Component ≃ Fin l,
      (∀ i, w i ∈ range (L (e ((ofComplex h hd hab hw hz hL).componentOfW i)))) ∧
        ∀ j, z j ∈ range (L (e ((ofComplex h hd hab hw hz hL).componentOfZ j))) := by
  set D := ofComplex h hd hab hw hz hL with hD
  obtain ⟨⟨hpw, hpz⟩, μ, ν, ξ, η, h₁, h₂, hcar⟩ := Checks.LinkArcs.isLinkDiagram_iff.1 hL
  have hw1 : ∀ i, w i ∈ H₁ := fun i => (hpw.basepoint_mem i).1.1
  have hw2 : ∀ i, w i ∈ H₂ := fun i => (hpw.basepoint_mem i).1.2
  have hz1 : ∀ i, z i ∈ H₁ := fun i => (hpz.basepoint_mem i).1.1
  have hz2 : ∀ i, z i ∈ H₂ := fun i => (hpz.basepoint_mem i).1.2
  have pL : ∀ i, z (μ i) ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet α) (w i) := fun i => by
    have := h₁.mem_connectedComponentIn (hz2 (μ i)) (hw2 i)
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn
      ⟨(hpz.basepoint_mem _).1, fun hα => (hpz.basepoint_mem _).2 (Or.inl hα)⟩
  have pU : ∀ i, z (μ (ν i)) ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet β) (w i) :=
    fun i => by
      have := h₂.mem_connectedComponentIn (hw1 i) (hz1 (μ (ν i)))
      rwa [inter_comm H₂] at this
  have iff : ∀ i j, D.IsJoined i j ↔ j = μ i ∨ j = μ (ν i) := fun i j => by
    refine or_congr ?_ ?_
    · rw [mem_connectedComponentIn_compl_iff h.complexStructure (fun i u => (hab i u).1), hw, hz]
      refine ⟨fun hj => (hpz.lower_component (w i) ⟨(hpw.basepoint_mem i).1, fun hα =>
        (hpw.basepoint_mem i).2 (Or.inl hα)⟩).unique hj (pL i), fun hj => hj ▸ pL i⟩
    · rw [mem_connectedComponentIn_compl_iff h.complexStructure (fun i u => (hab i u).2), hw, hz]
      refine ⟨fun hj => (hpz.upper_component (w i) ⟨(hpw.basepoint_mem i).1, fun hα =>
        (hpw.basepoint_mem i).2 (Or.inr hα)⟩).unique hj (pU i), fun hj => hj ▸ pU i⟩
  -- the components of the link through the basepoints
  choose c d s t ε hε hs ht _ using hL.crosses
  have h₁' : ∀ i, d (μ i) = c i := fun i => by
    obtain ⟨c', a', b', -, -, ha, hb, -⟩ := h₁.oriented i
    exact (L.injective ((ht _).trans ha.symm)).1.trans (L.injective (hb.trans (hs i).symm)).1
  have h₂' : ∀ i, d (μ (ν i)) = c i := fun i => by
    obtain ⟨c', a', b', -, -, ha, hb, -⟩ := h₂.oriented i
    exact (L.injective ((ht _).trans hb.symm)).1.trans (L.injective (ha.trans (hs i).symm)).1
  let f : D.Component → Fin l := Quot.lift (Sum.elim c d) (by
    rintro _ _ ⟨i, j, rfl, rfl, hij⟩
    rcases (iff i j).1 hij with rfl | rfl
    exacts [(h₁' i).symm, (h₂' i).symm])
  have ofZ : ∀ j, D.componentOfZ j = D.componentOfW (μ.symm j) := fun j =>
    (Quot.sound ⟨_, _, rfl, rfl, (iff _ _).2 (Or.inl (μ.apply_symm_apply j).symm)⟩).symm
  have ofW : ∀ κ : D.Component, ∃ i, D.componentOfW i = κ := by
    rintro ⟨i | j⟩
    exacts [⟨i, rfl⟩, ⟨_, (ofZ j).symm⟩]
  -- every component of the link carries a basepoint
  have hsurj : Function.Surjective f := fun c₀ => by
    have h0 : L c₀ 0 ∈ ⋃ i, ξ i ∪ η i := hcar ▸ L.apply_mem_carrier c₀ 0
    obtain ⟨i, hi | hi⟩ := mem_iUnion.1 h0
    · obtain ⟨c', a', b', -, -, -, hb, hξ⟩ := h₁.oriented i
      obtain ⟨r, -, hr⟩ := hξ ▸ hi
      exact ⟨D.componentOfW i, (L.injective ((hs i).trans hb.symm)).1.trans (L.injective hr).1⟩
    · obtain ⟨c', a', b', -, -, ha, -, hη⟩ := h₂.oriented i
      obtain ⟨r, -, hr⟩ := hη ▸ hi
      exact ⟨D.componentOfW i, (L.injective ((hs i).trans ha.symm)).1.trans (L.injective hr).1⟩
  -- the arcs of one component of the diagram are a closed part of the link
  let T : D.Component → Set M := fun κ => ⋃ i : {i // D.componentOfW i = κ}, ξ i ∪ η i
  have hT : ∀ κ, IsClosed (T κ) := fun κ => isClosed_iUnion_of_finite fun i => by
    obtain ⟨c', a', b', -, -, -, -, hξ⟩ := h₁.oriented i
    obtain ⟨c'', a'', b'', -, -, -, -, hη⟩ := h₂.oriented i
    rw [hξ, hη]
    exact (isCompact_Icc.image (L.contMDiff c').continuous).isClosed.union
      (isCompact_Icc.image (L.contMDiff c'').continuous).isClosed
  have joined : ∀ i j, D.IsJoined i j → D.componentOfW i = D.componentOfZ j := fun i j h =>
    Quot.sound ⟨_, _, rfl, rfl, h⟩
  have hwz : ∀ i j, w i ≠ z j := fun i j e =>
    disjoint_left.1 hL.disjoint_basepoints ⟨i, rfl⟩ ⟨j, e.symm⟩
  have mixed : ∀ i i' x, x ∈ ξ i → x ∈ η i' → D.componentOfW i = D.componentOfW i' := by
    intro i i' x hx hx'
    rcases h₁.eq_or_eq_of_mem (hz2 _) (hw2 i) hx (h₂.subset i' hx') with rfl | rfl <;>
      rcases h₂.eq_or_eq_of_mem (hw1 i') (hz1 _) hx' (h₁.subset i hx) with he | he
    · exact absurd he.symm (hwz _ _)
    · exact (joined i _ ((iff _ _).2 (Or.inl rfl))).trans <|
        (congrArg D.componentOfZ (hpz.basepoint_injective he)).trans
          (joined i' _ ((iff _ _).2 (Or.inr rfl))).symm
    · exact congrArg D.componentOfW (hpw.basepoint_injective he)
    · exact absurd he (hwz _ _)
  have hdisj : Pairwise (Function.onFun Disjoint T) := fun κ κ' hκ => by
    refine disjoint_left.2 fun x hx hx' => hκ ?_
    obtain ⟨⟨i, rfl⟩, hi⟩ := mem_iUnion.1 hx
    obtain ⟨⟨i', rfl⟩, hi'⟩ := mem_iUnion.1 hx'
    rcases hi with hi | hi <;> rcases hi' with hi' | hi'
    · exact congrArg D.componentOfW (eq_of_mem_of_mem h₁ hi hi')
    · exact mixed _ _ _ hi hi'
    · exact (mixed _ _ _ hi' hi).symm
    · exact congrArg D.componentOfW (eq_of_mem_of_mem h₂ hi hi')
  have hinj : Function.Injective f := fun κ κ' hκ => by
    obtain ⟨i, rfl⟩ := ofW κ
    obtain ⟨i', rfl⟩ := ofW κ'
    have hfin : Finite D.Component := Quot.finite _
    obtain ⟨κ₀, hκ₀⟩ := HandleCalculus.DiagramMoves.exists_subset_of_subset_iUnion hT hdisj
      (isConnected_range (L.contMDiff (c i)).continuous) (fun x hx => by
        obtain ⟨r, rfl⟩ := hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcar ▸ L.apply_mem_carrier (c i) r)
        exact mem_iUnion.2 ⟨D.componentOfW j, mem_iUnion.2 ⟨⟨j, rfl⟩, hj⟩⟩)
    have mem : ∀ j, c j = c i → D.componentOfW j = κ₀ := fun j hj => by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (mem_iUnion.2 ⟨⟨j, rfl⟩, Or.inl (h₁.mem j).2⟩)
        (hκ₀ ⟨s j, by rw [← hj, hs]⟩)
    rw [mem i rfl, mem i' hκ.symm]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ⟨s i, hs i⟩, fun j => ⟨t j, ht j⟩⟩

end Published2.LinkFloer
