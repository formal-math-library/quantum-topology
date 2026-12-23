/-
Two embedded Heegaard diagrams of links in the three-sphere with labels that do not fit.
-/
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links2.LinkFloer.DiagramsOfLinks

/-!
# Embedded Heegaard diagrams with other labels

* `Published2.LinkFloer.LinkDiagram.exists_embedding_ne`: a diagram of a link with two components
  with a pair of basepoints on different components.
* `Published2.LinkFloer.LinkDiagram.exists_embedding_sublink`: a diagram of a knot that is one
  component of a link with two components.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff

namespace Published2.LinkFloer.LinkDiagram

/-- A Heegaard diagram of a link with two components, for which the basepoints with some number lie
on different components of the link. -/
theorem exists_embedding_ne :
    ∃ (D : LinkDiagram) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : D.Surface → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι ∧
      Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) L ∧
      ∃ i, D.componentOfW i ≠ D.componentOfZ i := by
  let G : Grid.Diagram 4 := ⟨1, Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩
  have hG : Function.Bijective (G.comp ∘ ![0, 2]) := by decide
  obtain ⟨L, hL⟩ := G.exists_presentsAt hG
  obtain ⟨D, H₁, H₂, ι, -, -, h, hL⟩ := exists_embedding_of_presentsAt (by norm_num) hL
  obtain ⟨σ, hσ⟩ := D.exists_renumber
  have hL₁ := isLinkDiagram_comp hL σ
  obtain ⟨e, hw, hz⟩ := (D.renumber σ).exists_component_equiv_of_embedding h hL₁
  have hs : ∀ κ : (D.renumber σ).Component, ∃ i, (D.renumber σ).componentOfW i = κ := by
    rintro ⟨i | i⟩
    exacts [⟨i, rfl⟩, ⟨i, hσ i⟩]
  obtain ⟨i, hi⟩ := hs (e.symm 0)
  obtain ⟨j, hj⟩ := hs (e.symm 1)
  have hL₂ := isLinkDiagram_comp hL₁ (Equiv.swap i j)
  refine ⟨(D.renumber σ).renumber (Equiv.swap i j), L, H₁, H₂, ι, h, hL₂, i, fun hij => ?_⟩
  obtain ⟨e', hw', hz'⟩ :=
    ((D.renumber σ).renumber (Equiv.swap i j)).exists_component_equiv_of_embedding h hL₂
  obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro (hw i) (hw' i)
  obtain ⟨⟨s', hs'⟩, t', ht'⟩ := And.intro (hz j) (hz' i)
  have h₁ := (L.injective (hs.trans ht.symm)).1
  have h₂ := (L.injective (hs'.trans (ht'.trans (by simp)).symm)).1
  rw [hi, e.apply_symm_apply] at h₁
  rw [← hσ, hj, e.apply_symm_apply, ← hij, ← h₁] at h₂
  exact absurd h₂ (by norm_num)

/-- A Heegaard diagram of a knot in the three-sphere that is one component of a link with two
components. -/
theorem exists_embedding_sublink :
    ∃ (D : LinkDiagram) (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : D.Surface → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι ∧
      Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) K ∧
      ∀ i, ι (D.w i) ∈ range (L 0) ∧ ι (D.z i) ∈ range (L 0) := by
  let G : Grid.Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩
  have hG : Function.Bijective (G.comp ∘ ![0]) := by decide
  set L := G.gridLink ![0] hG.1 with hL
  have hd : ∀ i j s t, L i s ≠ L.translate (EuclideanSpace.single 0 (-2)) j t := fun i j s t h => by
    have h₁ : 0 < L i s 0 := (FloerAnalysis.Grid.gridCurve_mem_rollBox G _ s).1.1
    have h₂ : L j t 0 < (2 : ℕ) := (FloerAnalysis.Grid.gridCurve_mem_rollBox G _ t).1.2
    have h₃ : L i s 0 = L j t 0 + -2 := by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    push_cast at h₂
    linarith
  obtain ⟨D, H₁, H₂, ι, -, -, h, hK⟩ := exists_embedding_of_presentsAt (by norm_num)
    (Grid.Diagram.presentsAt_toSphere hG (G.isGridCurve_gridLink ![0] hG.1))
  refine ⟨D, L.toSphere, (L.append (L.translate (EuclideanSpace.single 0 (-2))) hd).toSphere,
    H₁, H₂, ι, h, hK, fun i => ?_⟩
  have hK' : ∀ x ∈ L.toSphere.carrier, x ∈
      range ((L.append (L.translate (EuclideanSpace.single 0 (-2))) hd).toSphere 0) := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨t, congrArg Knot.stereoInv (Knot.Link.append_castAdd L _ hd 0 t)⟩
  have h₁ : range (ι ∘ D.w) ∪ range (ι ∘ D.z) ⊆ L.toSphere.carrier :=
    hK.carrier_inter ▸ inter_subset_left
  exact ⟨hK' _ (h₁ (Or.inl ⟨i, rfl⟩)), hK' _ (h₁ (Or.inr ⟨i, rfl⟩))⟩

end Published2.LinkFloer.LinkDiagram
