import Canon.Lemmas.Links3.Proofs.FloerAnalysis.ComplexDiagram
import Canon.Lemmas.Links3.Proofs.Heegaard.DefinedManifold
import Canon.Lemmas.Links3.Proofs.Heegaard.NormalOrientation
import Canon.Other.Proofs.Floer.Heegaard.OrientedDiagram

/-!
# Heegaard diagrams of an oriented 3-manifold

A smooth Heegaard diagram is a diagram of an oriented 3-manifold when its surface is embedded as an
oriented Heegaard surface on which its circles bound disc systems. On the Riemann surface that
underlies it, this is a pointed Heegaard diagram in general position with a complex structure.

## Main results

* `Published3.Links.Heegaard.isOrientedEmbedding_iff`: one embedding of the surface.
* `Published3.Links.Heegaard.IsIsomorphism.isOrientedDiagramFor_iff`: diagrams of a manifold.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice HeegaardFloer

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

section Embedding

variable {H : PointedHeegaardDiagram} {M : Canon.ClosedOrientedManifold 3}
  {ι : H.surface → M.carrier} {U V : Set M.carrier} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [PreconnectedSpace S]
  {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S}

/-- An oriented embedding of a smooth diagram is a complex structure on a Heegaard surface on which
the circles bound disc systems. -/
theorem isOrientedEmbedding_iff_isSurfaceComplexStructure
    (hΦ : IsOrientationPreserving H.orientation (wholeFrame S).orientation
      (Φ.trans (toPlane S))) :
    H.IsOrientedEmbedding M ι U V ↔
      IsSurfaceComplexStructure (Manifold.Orientation.ofOther M.orientation) H.genus U V
          (ι ∘ Φ.symm) ∧
        BoundsDiscSystem U (U ∩ V) (fun i => ι '' H.curves.alpha i) ∧
        BoundsDiscSystem V (U ∩ V) (fun i => ι '' H.curves.beta i) := by
  rw [isSurfaceComplexStructure_iff hΦ]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h6⟩, h4, h5⟩,
    fun ⟨⟨h1, h2, h3, h6⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- **Oriented embeddings.** A smooth diagram is embedded as an oriented Heegaard surface of a
splitting on which its circles bound disc systems, exactly when smooth circles of the Riemann
surface over its circles form a pointed Heegaard diagram in general position whose complex structure
is that surface. -/
theorem isOrientedEmbedding_iff
    (hΦ : IsOrientationPreserving H.orientation (wholeFrame S).orientation (Φ.trans (toPlane S)))
    {a b : Fin (H.genus + H.numBasepoints - 1) → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (haα : ∀ i, range (a i) = Φ '' H.curves.alpha i)
    (hbβ : ∀ i, range (b i) = Φ '' H.curves.beta i) :
    H.IsOrientedEmbedding M ι U V ↔
      IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation) H.genus
        H.numBasepoints U V (fun i => (ι ∘ Φ.symm) ∘ a i) (fun i => (ι ∘ Φ.symm) ∘ b i)
        (ι ∘ H.curves.base) (ι ∘ Φ.symm) := by
  have key : ∀ h : IsSurfaceComplexStructure (Manifold.Orientation.ofOther M.orientation) H.genus
      U V (ι ∘ Φ.symm), _ := fun h =>
    HeegaardDiscs.isPointedHeegaardDiagram_iff H (ι := ι) (U := U) (V := V)
      (by simpa [comp_def] using h.isEmbedding.comp Φ.toHomeomorph.isEmbedding)
      (Bridge.isHeegaardSplitting_iff_other.1 h.isHeegaardSplitting)
      ((Φ.symm.surjective.range_comp ι).symm.trans h.range_eq)
      (α := fun i => (ι ∘ Φ.symm) ∘ a i) (β := fun i => (ι ∘ Φ.symm) ∘ b i)
      (fun i => h.isEmbedding.comp (ha i).isEmbedding)
      (fun i => h.isEmbedding.comp (hb i).isEmbedding)
      (fun i => by simp [range_comp, haα, image_image])
      fun i => by simp [range_comp, hbβ, image_image]
  rw [isOrientedEmbedding_iff_isSurfaceComplexStructure hΦ]
  exact ⟨fun ⟨h, hd⟩ => isComplexHeegaardDiagram_of_crosses h ((key h).2 hd) ha hb
    (crosses_circles hΦ ha hb haα hbβ), fun h =>
      ⟨h.complexStructure, (key h.complexStructure).1 h.isPointed⟩⟩

end Embedding

section Isomorphism

variable {H : PointedHeegaardDiagram} {M : Canon.ClosedOrientedManifold 3}
  {D : FloerAnalysis.PointedDiagram} {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface}

/-- Disc systems with the same rims, in any order. -/
theorem boundsDiscSystem_of_range_eq {M : Type*} [TopologicalSpace M] {U F : Set M} {m n : ℕ}
    {c : Fin m → Set M} {c' : Fin n → Set M} (h : BoundsDiscSystem U F c) (hc : Injective c)
    (hc' : Injective c') (hr : range c = range c') : BoundsDiscSystem U F c' := by
  let σ : Fin n ≃ Fin m := (Equiv.ofInjective c' hc').trans
    ((Equiv.setCongr hr.symm).trans (Equiv.ofInjective c hc).symm)
  have hσ : (fun i => c (σ i)) = c' := funext fun i => by
    simp [σ, Equiv.apply_ofInjective_symm]
  exact hσ ▸ HeegaardDiscs.boundsDiscSystem_comp h σ

/-- The circles of a smooth diagram are different subsets of the 3-manifold. -/
theorem injective_image_of_disjoint {X M : Type*} {n : ℕ} {ι : X → M} (hι : Injective ι)
    {c : Fin n → Set X} (hd : Pairwise (Disjoint on c))
    (hc : ∀ i, ∃ f : Circle → X, range f = c i) : Injective fun i => ι '' c i := fun i j hij => by
  by_contra hne
  obtain ⟨f, hf⟩ := hc i
  have h1 : Disjoint (c i) (c i) := by
    conv_rhs => rw [hι.image_injective hij]
    exact hd hne
  exact (range_nonempty f).ne_empty (hf.trans (disjoint_self.1 h1))

/-- Isomorphic diagrams have the same oriented embeddings. -/
theorem IsIsomorphism.isOrientedEmbedding_iff (hΦ : IsIsomorphism Φ)
    {ι : (smoothDiagram D).surface → M.carrier} {U V : Set M.carrier} :
    H.IsOrientedEmbedding M (ι ∘ Φ) U V ↔ (smoothDiagram D).IsOrientedEmbedding M ι U V := by
  let e := toPlane D.Surface
  have hH : IsOrientationPreserving H.orientation (wholeFrame D.Surface).orientation
      ((Φ.trans e.symm).trans e) := hΦ.isOrientationPreserving
  have hK : IsOrientationPreserving (smoothDiagram D).orientation
      (wholeFrame D.Surface).orientation (e.symm.trans e) := isOrientationPreserving_id _
  have hg := ((H.isSurfaceOfGenus.of_homeomorph Φ.toHomeomorph).unique
    (smoothDiagram D).isSurfaceOfGenus).1
  have hιe : (ι ∘ Φ) ∘ (Φ.trans e.symm).symm = ι ∘ e.symm.symm :=
    funext fun z => congrArg ι (Φ.apply_symm_apply z)
  rw [isOrientedEmbedding_iff_isSurfaceComplexStructure hH,
    isOrientedEmbedding_iff_isSurfaceComplexStructure hK]
  refine (and_congr_left fun _ => by rw [hg, hιe]; exact Iff.rfl).trans
    (and_congr_right fun h => ?_)
  have hι : Injective ι := h.isEmbedding.injective
  have key : ∀ {W : Set M.carrier} {m n : ℕ} {c : Fin m → Set H.surface}
      {c' : Fin n → Set (smoothDiagram D).surface}, Pairwise (Disjoint on c) →
      (∀ i, ∃ f : Circle → H.surface, range f = c i) → Pairwise (Disjoint on c') →
      (∀ i, ∃ f : Circle → (smoothDiagram D).surface, range f = c' i) →
      (range fun i => Φ '' c i) = range c' →
      (BoundsDiscSystem W (U ∩ V) (fun i => (ι ∘ Φ) '' c i) ↔
        BoundsDiscSystem W (U ∩ V) fun i => ι '' c' i) := by
    intro W m n c c' hd hc hd' hc' hr
    have h1 := injective_image_of_disjoint (hι.comp Φ.injective) hd hc
    have h2 := injective_image_of_disjoint hι hd' hc'
    have h3 : (range fun i => (ι ∘ Φ) '' c i) = range fun i => ι '' c' i := by
      rw [range_image_comp, hr, ← range_comp]
      rfl
    exact ⟨fun h => boundsDiscSystem_of_range_eq h h1 h2 h3,
      fun h => boundsDiscSystem_of_range_eq h h2 h1 h3.symm⟩
  exact and_congr
    (key H.alpha_disjoint (fun i => (H.alpha_circle i).imp fun _ => And.right)
      (smoothDiagram D).alpha_disjoint
      (fun i => ((smoothDiagram D).alpha_circle i).imp fun _ => And.right) hΦ.range_alpha)
    (key H.beta_disjoint (fun i => (H.beta_circle i).imp fun _ => And.right)
      (smoothDiagram D).beta_disjoint
      (fun i => ((smoothDiagram D).beta_circle i).imp fun _ => And.right) hΦ.range_beta)

/-- **Diagrams of an oriented 3-manifold.** A smooth diagram is a diagram of the oriented 3-manifold
`M` exactly when the pointed diagram isomorphic to it is one. -/
theorem IsIsomorphism.isOrientedDiagramFor_iff (hΦ : IsIsomorphism Φ) :
    H.IsOrientedDiagramFor M ↔ D.IsDiagramOf (Manifold.Orientation.ofOther M.orientation) := by
  let e := toPlane D.Surface
  have hK : IsOrientationPreserving (smoothDiagram D).orientation
      (wholeFrame D.Surface).orientation (e.symm.trans e) := isOrientationPreserving_id _
  have key : ∀ (ι : D.Surface → M.carrier) (U V : Set M.carrier),
      H.IsOrientedEmbedding M (ι ∘ Φ) U V ↔
        IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation) D.genus D.k U V
          (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
          (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι := fun ι U V =>
    hΦ.isOrientedEmbedding_iff.trans (Heegaard.isOrientedEmbedding_iff hK
      (fun _ => D.lower_isSmoothEmbedding _) (fun _ => D.upper_isSmoothEmbedding _)
      (fun _ => (image_id _).symm) fun _ => (image_id _).symm)
  constructor
  · rintro ⟨ι, U, V, h⟩
    have hι : (ι ∘ Φ.symm) ∘ Φ = ι := funext fun z => congrArg ι (Φ.symm_apply_apply z)
    exact ⟨U, V, ι ∘ Φ.symm, (key _ U V).1 (hι.symm ▸ h)⟩
  · rintro ⟨U, V, ι, h⟩
    exact ⟨_, U, V, (key ι U V).2 h⟩

end Isomorphism

end Published3.Links.Heegaard
