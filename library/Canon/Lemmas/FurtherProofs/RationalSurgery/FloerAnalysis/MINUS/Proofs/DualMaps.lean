/-
Dual maps to the circle of the circles of a diagram, and the inputs of the parity at regular paths.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.CircleClasses
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.Proofs.BubbledDomain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DegenerationInputs

/-!
# Dual maps of the circles of a diagram

The circles of one family of a diagram with one basepoint do not separate, so each has a map to the
circle of degree one along it and degree zero along the others.  With them bubbling takes a
positive multiple of the surface from a domain, and so the degeneration parity has its inputs at
every regular path.

## Main results

* `FloerAnalysis.PointedDiagram.exists_dual_circleMaps`: the dual maps of both families.
* `FloerAnalysis.AnalyticData.squareInputs`: the inputs of the parity.
-/

open Set Function Canon HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A Riemann surface is diffeomorphic to an oriented surface over the real plane. -/
private theorem exists_oriented_model (S : Type) [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] [ConnectedSpace S] [T2Space S] :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : Canon.ManifoldOrientation (𝓡 2) F),
      Nonempty (F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : S, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ S h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h
  obtain ⟨oS, -⟩ := Diag.exists_complexPositive_orientation S
  set o := Manifold.ModelChange.orientation (h := h) (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oS
  let e := (Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h).symm
  exact ⟨_, inferInstance, inferInstance, ‹_›, o.toOther, ⟨e⟩⟩

/-- Disjoint circles of a Riemann surface with connected complement have dual maps to the
circle. -/
theorem MinusParity.Target.exists_dual_circleMaps (S : Type) [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] [ConnectedSpace S] [T2Space S]
    {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hconn : IsPreconnected (⋃ i, range (c i))ᶜ) :
    ∃ U : Fin n → C(S, Circle), ∀ i j,
      Circle.degree ((U i).comp ⟨c j, (hc j).isEmbedding.continuous⟩) =
        if j = i then 1 else 0 := by
  obtain ⟨F, _, _, _, o, ⟨e⟩⟩ := exists_oriented_model S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (⇑e.symm ∘ c i) := fun i =>
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (e.symm.contMDiff.comp (hc i).contMDiff)
      (e.symm.injective.comp (hc i).isEmbedding.injective) fun z => by
        rw [mfderiv_comp z (e.symm.mdifferentiable (by simp) _)
          ((hc i).contMDiff.mdifferentiableAt (by simp))]
        exact ((e.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
          ((hc i).isImmersion.injective_mfderiv (by simp) z)
  have hd' : Pairwise fun i j => Disjoint (range (⇑e.symm ∘ c i)) (range (⇑e.symm ∘ c j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact (disjoint_image_iff e.symm.injective).2 (hd hij)
  have hconn' : IsPreconnected (⋃ i, range (⇑e.symm ∘ c i))ᶜ := by
    have := hconn.image _ e.symm.continuous.continuousOn
    rwa [image_compl_eq (show Bijective ⇑e.symm from e.symm.bijective), image_iUnion,
      iUnion_congr fun i => (range_comp ⇑e.symm (c i)).symm] at this
  choose u hu hone using fun i => Diag.exists_circleMap_degree_eq_one o hf hd' hconn' i
  refine ⟨fun i => (u i).comp ⟨e.symm, e.symm.continuous⟩, fun i j => ?_⟩
  rw [ContinuousMap.comp_assoc]
  split_ifs with h
  · subst h
    exact hone j
  · exact Circle.degree_eq_zero_of_ne_neg_one fun z hz => by
      have h1 : u i (e.symm (c j z)) = 1 := hu i j h z
      replace hz : (1 : Circle) = -1 := h1.symm.trans hz
      exact absurd (congrArg (fun z : Circle => (z : ℂ)) hz) (by norm_num)

/-- **Dual maps of the circles** of a diagram with one basepoint, for either family. -/
theorem PointedDiagram.exists_dual_circleMaps (D : PointedDiagram) [Subsingleton (Fin D.k)]
    (m : Fin D.k) :
    ∃ U V : Fin D.d → C(D.Surface, Circle),
      (∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
        if j = i then 1 else 0) ∧
      ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
        if j = i then 1 else 0 := by
  have hw := D.w_notMem m
  simp only [mem_union, not_or] at hw
  obtain ⟨U, hU⟩ := MinusParity.Target.exists_dual_circleMaps D.Surface
    D.lower_isSmoothEmbedding D.lower_disjoint
    (MinusParity.isConnected_compl_of_component m hw.1 D.lower_component).isPreconnected
  obtain ⟨V, hV⟩ := MinusParity.Target.exists_dual_circleMaps D.Surface
    D.upper_isSmoothEmbedding D.upper_disjoint
    (MinusParity.isConnected_compl_of_component m hw.2 D.upper_component).isPreconnected
  exact ⟨U, V, hU, hV⟩

/-- **The inputs of the degeneration parity at a regular path** of a diagram with one
basepoint, at the marked points of the data. -/
theorem AnalyticData.squareInputs {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J} (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : D.IsMinusRegular p J) (hk : D.k = 1) {l : ℕ} {w : Fin l → D.Surface}
    (hw : range w = A.marked) : Degeneration.SquareInputs D.lower D.upper w J := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, by omega⟩
  exact A.squareInputs_of_isMinusRegular hp hp' hJ hreg hk
    (fun {_ _} T {_ _ _ _} hu hdom {_} hB {_} hP hbig =>
      A.exists_bubbled_chain_domain hJ T ⟨0, by omega⟩ hU hV hu hdom hB hP hbig) hw

end FurtherProofs.RationalSurgery.FloerAnalysis
