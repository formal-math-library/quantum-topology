/-
The stage of two families of smooth circles on a Heegaard surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PulledBackCircles
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStages
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced

/-!
# Stages of Heegaard diagrams

Two families of smooth circles on a Heegaard surface with a complex structure which cross
transversally, bound discs on the two sides and have connected complements are placed, with any
point off the circles, at the lower handlebody.

## Main results

* `FurtherProofs.KuperbergFramed.exists_stage`: the stage.
-/

noncomputable section

open Set Function Metric Topology Canon FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {X : ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set X.carrier} {S : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → X.carrier}
  {a b : Fin g → Circle → X.carrier}

/-- Two families of circles on a Heegaard surface as a stage. -/
theorem exists_stage
    (hι : HeegaardFloer.IsSurfaceComplexStructure (.ofOther X.orientation) g H₁ H₂ ι) (hg : 0 < g)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (b i))
    (has : ∀ i u, a i u ∈ H₁ ∩ H₂) (hbs : ∀ i u, b i u ∈ H₁ ∩ H₂)
    (hda : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hca : IsPreconnected ((H₁ ∩ H₂) \ ⋃ i, range (a i)))
    (hcb : IsPreconnected ((H₁ ∩ H₂) \ ⋃ i, range (b i)))
    (hx : ∀ i j s t, a i s = b j t → ∃ ε,
      Manifold3.IsHeegaardCrossing (.ofOther X.orientation) H₁ H₂ (a i) (b j) s t ε)
    (hna : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, X.carrier), range F ⊆ H₁ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = a i u)
    (hnb : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, X.carrier), range F ⊆ H₂ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = b i u)
    {p : X.carrier} (hp : p ∈ H₁ ∩ H₂) (hpa : ∀ i u, p ≠ a i u) (hpb : ∀ i u, p ≠ b i u) :
    ∃ (A : Stage X), A.diagram.d = g ∧ A.IsAtPoint p ∧ closure A.side = H₁ ∧ A.sideᶜ = H₂ ∧
      (range fun i => range (A.map ∘ A.diagram.lower i)) = (range fun i => range (a i)) ∧
      (range fun i => range (A.map ∘ A.diagram.upper i)) = (range fun i => range (b i)) := by
  obtain ⟨x₀, rfl⟩ := hι.range_eq.ge hp
  have : Nonempty S := ⟨x₀⟩
  choose a' ha' using fun i u => hι.range_eq.ge (has i u)
  choose b' hb' using fun i u => hι.range_eq.ge (hbs i u)
  have hra : ∀ i, ι ∘ a' i = a i := fun i => funext (ha' i)
  have hrb : ∀ i, ι ∘ b' i = b i := fun i => funext (hb' i)
  have hsa := fun i => PointedDiagram.isSmoothEmbedding_lift hι (ha' i) (ha i)
  have hsb := fun i => PointedDiagram.isSmoothEmbedding_lift hι (hb' i) (hb i)
  have hdis : ∀ {c : Fin g → Circle → X.carrier} {c' : Fin g → Circle → S},
      (∀ i, ι ∘ c' i = c i) → (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)) := fun {c c'} hc h i j hij => by
    have h' : Disjoint (ι '' range (c' i)) (ι '' range (c' j)) := by
      rw [← range_comp, ← range_comp, hc, hc]
      exact h hij
    exact h'.of_image
  have hcomp : ∀ {c : Fin g → Circle → X.carrier} {c' : Fin g → Circle → S},
      (∀ i u, ι (c' i u) = c i u) → IsPreconnected ((H₁ ∩ H₂) \ ⋃ i, range (c i)) →
      (∀ i u, ι x₀ ≠ c i u) → ∀ p ∉ ⋃ i, range (c' i), ∃! j : Fin 1,
        (fun _ => x₀) j ∈ connectedComponentIn (⋃ i, range (c' i))ᶜ p := by
    intro c c' hc h h0 p hp
    have hpre : IsPreconnected (⋃ i, range (c' i))ᶜ := by
      rw [← hι.isEmbedding.toIsInducing.isPreconnected_image,
        PointedDiagram.image_compl_lifts hι hc]
      exact h
    refine ⟨0, hpre.subset_connectedComponentIn hp subset_rfl fun hm => ?_,
      fun j _ => Subsingleton.elim j 0⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    exact h0 i u ((congrArg ι hu).symm.trans (hc i u))
  have hoff : ∀ {c : Fin g → Circle → X.carrier} {c' : Fin g → Circle → S},
      (∀ i u, ι (c' i u) = c i u) → (∀ i u, ι x₀ ≠ c i u) → x₀ ∉ ⋃ i, range (c' i) :=
    fun hc h0 hm => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
      exact h0 i u ((congrArg ι hu).symm.trans (hc i u))
  let D : PointedDiagram :=
    { genus := g
      k := 1
      d := g
      d_add_one := rfl
      d_pos := hg
      Surface := S
      isOfType := hι.isHeegaardSplitting.isOfType_inter.of_homeomorph
        ((hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).symm)
      lower := a'
      upper := b'
      w := fun _ => x₀
      lower_isSmoothEmbedding := hsa
      upper_isSmoothEmbedding := hsb
      lower_disjoint := hdis hra hda
      upper_disjoint := hdis hrb hdb
      transverse := fun i j s t e => by
        obtain ⟨ε, hε⟩ := hx i j s t (by rw [← ha', ← hb', e])
        rw [← hra, ← hrb] at hε
        have h := hι.frame _ _ s t ε
          ((Diag.isCurveFamily_of_isSmoothEmbedding hsa (hdis hra hda)).velocity_ne_zero i s)
          ((Diag.isCurveFamily_of_isSmoothEmbedding hsb (hdis hrb hdb)).velocity_ne_zero j t) hε
        exact fun h0 => by simp [h0] at h
      w_injective := fun i j _ => Subsingleton.elim i j
      w_notMem := fun _ hm => hm.elim (hoff ha' hpa) (hoff hb' hpb)
      lower_component := hcomp ha' hca hpa
      upper_component := hcomp hb' hcb hpb }
  obtain ⟨hcl, hfr⟩ := closure_interior_fst hι.isHeegaardSplitting
  have hU : (interior H₁)ᶜ = H₂ := by
    rw [interior_fst_eq hι.isHeegaardSplitting, compl_compl]
  refine ⟨⟨D, rfl, interior H₁, isOpen_interior, ι, hι.isEmbedding, hι.contMDiff,
    hι.injective_mfderiv, hι.range_eq.trans hfr.symm,
    isPositiveFrame_of_isSurfaceComplexStructure hι, fun i => ?_, fun i => ?_⟩, rfl, ?_, hcl, hU,
    ?_, ?_⟩
  · obtain ⟨F, hF, hFa⟩ := hna i
    exact ⟨F, by rwa [hcl, sdiff_empty], fun ζ u hu => (hFa ζ u hu).trans (ha' i u).symm⟩
  · obtain ⟨F, hF, hFb⟩ := hnb i
    exact ⟨F, by rwa [hU, sdiff_empty], fun ζ u hu => (hFb ζ u hu).trans (hb' i u).symm⟩
  · show ι '' range (fun _ : Fin 1 => x₀) = {ι x₀}
    rw [range_const, image_singleton]
  · exact congrArg range (funext fun i => congrArg range (hra i))
  · exact congrArg range (funext fun i => congrArg range (hrb i))

end FurtherProofs.KuperbergFramed

end
