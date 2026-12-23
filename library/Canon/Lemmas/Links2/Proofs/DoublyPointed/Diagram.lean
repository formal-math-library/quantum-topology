/-
The doubly pointed diagrams of the proofs and the official doubly pointed Heegaard diagrams.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.Links2.Proofs.DoublyPointed.Realisation
import Canon.Manifold3.DoublyPointedDiagram

/-!
# Doubly pointed diagrams on abstract surfaces and in three-manifolds

A `FloerAnalysis.DoublyPointed` consists of an abstract closed Riemann surface with two systems of
smooth transverse circles, one basepoint off the circles and one further point.  An official doubly
pointed Heegaard diagram, `Manifold3.IsDoublyPointedHeegaardDiagram`, lies on the Heegaard surface
of a splitting of a three-manifold.  The first are the second, seen on the surface alone.

## Main statements

* `Published2.Links.DoublyPointed.exists_isDoublyPointedHeegaardDiagram_iff`: an abstract diagram is
  carried onto an official one by an embedding of its surface into some three-manifold exactly when
  its further point lies off the circles and is not the basepoint.
* `Published2.Links.DoublyPointed.exists_doublyPointed_iff`: the official diagrams that come from an
  abstract one are those of positive genus whose circles cross as the axes of charts.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DoublyPointed

/-- A doubly pointed diagram of the proofs has as many circles of each kind as the genus. -/
theorem genus_eq (P : FloerAnalysis.DoublyPointed) : P.D.genus = P.D.d := by
  have := P.D.d_add_one
  have := P.k_eq_one
  omega

/-- Without the circles of one kind the surface of a diagram with one basepoint is connected. -/
theorem isConnected_compl {S : Type*} [TopologicalSpace S] {k : ℕ} (hk : k = 1) (m : Fin k)
    {w : Fin k → S} {A : Set S} (hw : w m ∉ A)
    (h : ∀ p ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ p) : IsConnected Aᶜ := by
  have hm : ∀ p ∈ Aᶜ, p ∈ connectedComponentIn Aᶜ (w m) := fun p hp => by
    obtain ⟨m', hm', -⟩ := h p hp
    obtain rfl : m' = m := Fin.ext (by omega)
    rw [← connectedComponentIn_eq hm']
    exact mem_connectedComponentIn hp
  refine ⟨⟨w m, hw⟩, ?_⟩
  rw [show Aᶜ = connectedComponentIn Aᶜ (w m) from
    (show Aᶜ ⊆ _ from hm).antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- **From the proofs to the official notion.**  The surface of a doubly pointed diagram of the
proofs can be embedded as the Heegaard surface of a splitting so that the diagram becomes an
official one exactly when its further point lies off all the circles and differs from the
basepoint. -/
theorem exists_isDoublyPointedHeegaardDiagram_iff (P : FloerAnalysis.DoublyPointed) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (H₁ H₂ : Set M) (ι : P.D.Surface → M),
      IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
        Manifold3.IsDoublyPointedHeegaardDiagram P.D.genus H₁ H₂
          (fun i => ι ∘ P.D.lower (Fin.cast (genus_eq P) i))
          (fun i => ι ∘ P.D.upper (Fin.cast (genus_eq P) i)) (ι (P.D.w P.m)) (ι P.z)) ↔
      P.z ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) ∧ P.z ≠ P.D.w P.m := by
  have hcast : ∀ c : Fin P.D.d → Circle → P.D.Surface,
      ⋃ i, range (c (Fin.cast (genus_eq P) i)) = ⋃ i, range (c i) := fun c =>
    (finCongr (genus_eq P)).surjective.iUnion_comp fun i => range (c i)
  constructor
  · rintro ⟨M, _, _, H₁, H₂, ι, hι, -, -, -, hz, hne⟩
    refine ⟨fun h => hz.2 ?_, fun h => hne (congrArg ι h.symm)⟩
    simp only [range_comp, ← image_iUnion, ← image_union, hcast]
    exact mem_image_of_mem ι h
  · rintro ⟨hz, hne⟩
    have hA := isConnected_compl P.k_eq_one P.m (fun h => P.D.w_notMem P.m (Or.inl h))
      P.D.lower_component
    have hB := isConnected_compl P.k_eq_one P.m (fun h => P.D.w_notMem P.m (Or.inr h))
      P.D.upper_component
    obtain ⟨M, H₁, H₂, ι, hι, hr, h⟩ := exists_isHeegaardDiagram P.D.isOfType
      (α := fun i => P.D.lower (Fin.cast (genus_eq P) i))
      (β := fun i => P.D.upper (Fin.cast (genus_eq P) i))
      (fun i => P.D.lower_isSmoothEmbedding _)
      (fun i j hij => P.D.lower_disjoint fun h => hij (Fin.cast_injective _ h)) (by rwa [hcast])
      (fun i => P.D.upper_isSmoothEmbedding _)
      (fun i j hij => P.D.upper_disjoint fun h => hij (Fin.cast_injective _ h)) (by rwa [hcast])
    have hmem : ∀ p ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j),
        ι p ∈ (H₁ ∩ H₂) \ ((⋃ i, range (ι ∘ P.D.lower (Fin.cast (genus_eq P) i))) ∪
          ⋃ j, range (ι ∘ P.D.upper (Fin.cast (genus_eq P) j))) := fun p hp => by
      refine ⟨hr ▸ mem_range_self p, ?_⟩
      simp only [range_comp, ← image_iUnion, ← image_union, hcast]
      rwa [hι.injective.mem_set_image]
    exact ⟨M.carrier, inferInstance, inferInstance, H₁, H₂, ι, hι, hr, h, hmem _ (P.D.w_notMem _),
      hmem _ hz, fun h => hne (hι.injective h).symm⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The circles of a pointed diagram, carried to a surface in a space, cross as the axes of
charts. -/
theorem exists_isCrossingChart (D : FloerAnalysis.PointedDiagram) {X : Type*} [TopologicalSpace X]
    {S : Set X} {ι : D.Surface → X} (hι : IsEmbedding ι) (hr : range ι = S) {p : X}
    (hp : p ∈ (ι '' Manifold3.circleSet D.lower) ∩ ι '' Manifold3.circleSet D.upper) :
    ∃ c, Manifold3.IsCrossingChart S (ι '' Manifold3.circleSet D.lower)
      (ι '' Manifold3.circleSet D.upper) p c := by
  rw [← image_inter hι.injective] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨c, hc, hq, h⟩ := D.exists_isCrossingChart hq
  refine ⟨((Homeomorph.Set.univ D.Surface).trans
    (hι.toHomeomorph.trans (Homeomorph.setCongr hr))).symm.transOpenPartialHomeomorph c, hc,
    congrArg ι hq, fun z hz => ?_⟩
  exact ⟨hι.injective.mem_set_image.trans (h z hz).1, hι.injective.mem_set_image.trans (h z hz).2⟩

/-- **From the official notion to the proofs.**  An official doubly pointed diagram on a closed
connected oriented three-manifold is the image of a doubly pointed diagram of the proofs under an
embedding of its surface onto the Heegaard surface exactly when its genus is positive and its
circles cross as the axes of charts. -/
theorem exists_doublyPointed_iff (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {w z : M}
    (h : Manifold3.IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z) :
    (∃ (P : FloerAnalysis.DoublyPointed) (e : g = P.D.d) (ι : P.D.Surface → M),
      IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
        (∀ i, range (ι ∘ P.D.lower (Fin.cast e i)) = range (α i)) ∧
        (∀ i, range (ι ∘ P.D.upper (Fin.cast e i)) = range (β i)) ∧
        ι (P.D.w P.m) = w ∧ ι P.z = z) ↔
      0 < g ∧ ∀ p ∈ (⋃ i, range (α i)) ∩ ⋃ i, range (β i), ∃ c : OpenPartialHomeomorph
        (H₁ ∩ H₂ : Set M) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (⋃ i, range (α i))
          (⋃ i, range (β i)) p c := by
  constructor
  · rintro ⟨P, rfl, ι, hι, hr, hα, hβ, -, -⟩
    have ha : ι '' Manifold3.circleSet P.D.lower = ⋃ i, range (α i) := by
      rw [Manifold3.circleSet, image_iUnion]
      exact iUnion_congr fun i => (range_comp _ _).symm.trans (hα i)
    have hb : ι '' Manifold3.circleSet P.D.upper = ⋃ i, range (β i) := by
      rw [Manifold3.circleSet, image_iUnion]
      exact iUnion_congr fun i => (range_comp _ _).symm.trans (hβ i)
    refine ⟨P.D.d_pos, fun p hp => ?_⟩
    rw [← ha, ← hb] at hp ⊢
    exact exists_isCrossingChart P.D hι hr hp
  rintro ⟨hg, hcross⟩
  obtain ⟨hd, hw, hz, -⟩ := h
  obtain ⟨X, _, _, _, _, _, _, oX, C, K₁, K₂, a, b, w', ι, hX, hι, hr, ha, hb, hιw⟩ :=
    FloerAnalysis.Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o hd hcross hw
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure hX.isOfType oX (finite_empty (α := X))
  obtain ⟨z', rfl⟩ : z ∈ range ι := hr ▸ hz.1
  have hr' : range (ι ∘ Φ) = H₁ ∩ H₂ := (Φ.surjective.range_comp ι).trans hr
  refine ⟨⟨hX.toPointedDiagram hoS hΦ (by omega : 0 < g + 1 - 1), (0 : Fin 1), rfl, Φ.symm z'⟩,
    rfl, ι ∘ Φ, hι.comp Φ.toHomeomorph.isEmbedding, hr', fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (a i u)))).trans (ha i)
  · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (b i u)))).trans (hb i)
  · exact (congrArg ι (Φ.apply_symm_apply w')).trans hιw
  · exact congrArg ι (Φ.apply_symm_apply z')

end Published2.Links.DoublyPointed

end
