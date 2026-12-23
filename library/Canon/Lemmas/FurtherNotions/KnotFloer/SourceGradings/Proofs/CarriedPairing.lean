/-
The first Chern class of the structure of a generator, read on a surface carried to the diagram.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.FurtherNotions.RelativeGrading.Divisibility

/-!
# The first Chern class of a generator on another surface

Let a diffeomorphism carry a surface with two families of circles and a point to the surface of a
diagram, its circles and its basepoint.  Then the first Chern class of the structure of a generator
pairs with a periodic domain to the Euler measure of the domain plus twice its point measure at the
generator, both read on the first surface.

## Main results

* `FurtherNotions.KnotFloer.exists_hasChernPairing_carried`: the pairing.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {n : ℕ} {a c : Fin (n + 1 - 1) → Circle → S} {w : S}

/-- **The pairing read on a carried surface.** -/
theorem exists_hasChernPairing_carried
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (had : Pairwise (Disjoint on range ∘ a)) (hcd : Pairwise (Disjoint on range ∘ c))
    (hac : Crosses a c) (hA : (range fun i => range (e ∘ a i)) = range (range ∘ D.lower))
    (hC : (range fun i => range (e ∘ c i)) = range (range ∘ D.upper)) (hw : e w = D.basepoint)
    {P : Y → ℤ} (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a)
      (Manifold3.circleSet c) {w} fun p => P (D.inclusion (e p)))
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {y : D.Generator} (hy : y ∈ D.spinGenerators s)
    {v : SymmetricProductSpace S (n + 1 - 1)}
    (hv : (SymmetricProductSpace.points v).map e = SymmetricProductSpace.points y.1) :
    ∃ K : ℤ, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) P s K ∧
      (K : ℚ) = eulerMeasure (range ∘ a) (range ∘ c) (fun p => P (D.inclusion (e p))) +
        2 * pointMeasure (range ∘ a) (range ∘ c) (fun p => P (D.inclusion (e p))) v := by
  have hι := D.isDiagram.complexStructure
  have hp := D.isDiagram.isPointed
  have : ConnectedSpace Y := hp.isHeegaardSplitting.connectedSpace
  obtain ⟨f, hf, ho⟩ := SpinPairing.exists_positive_frame o
  set ι : S → Y := D.inclusion ∘ e with hιe
  have hemb : Topology.IsEmbedding ι := hι.isEmbedding.comp e.toHomeomorph.isEmbedding
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι := hι.contMDiff.comp e.contMDiff
  have hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p) := fun p => by
    rw [hιe, mfderiv_comp p (hι.contMDiff.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) p)]
    exact (hι.injective_mfderiv _).comp (e.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hsur : Surjective e := e.surjective
  have hinj : Injective e := e.injective
  have hrange : range ι = D.lowerBody ∩ D.upperBody := by
    rw [hιe, hsur.range_comp, hι.range_eq]
  -- the circles are those of the diagram
  have hdisj : ∀ {b : Fin (n + 1 - 1) → Circle → S}, Pairwise (Disjoint on range ∘ b) →
      Pairwise fun i j => Disjoint (range (e ∘ b i)) (range (e ∘ b j)) := fun hb i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective hinj (hb hij)
  have hdisj' : ∀ {b : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (D.inclusion ∘ b i)) (range (D.inclusion ∘ b j))) →
        Pairwise fun i j => Disjoint (range (b i)) (range (b j)) := fun hb i j hij =>
    disjoint_left.2 fun p hp hq => disjoint_left.1 (hb hij)
      (by rw [range_comp]; exact mem_image_of_mem _ hp)
      (by rw [range_comp]; exact mem_image_of_mem _ hq)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles (hdisj' hp.lower_disjoint) (hdisj had) hA
  obtain ⟨σ, hσ⟩ := exists_equiv_of_circles (hdisj' hp.upper_disjoint) (hdisj hcd) hC
  have hτ' : ∀ i, range (ι ∘ a i) = range (D.inclusion ∘ D.lower (τ i)) := fun i => by
    rw [hιe, comp_assoc, range_comp, hτ, ← range_comp]
  have hσ' : ∀ i, range (ι ∘ c i) = range (D.inclusion ∘ D.upper (σ i)) := fun i => by
    rw [hιe, comp_assoc, range_comp, hσ, ← range_comp]
  have hn : D.genus = n := by
    have := Fintype.card_congr τ
    simp only [Fintype.card_fin] at this
    omega
  subst hn
  have hD : Manifold3.IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => ι ∘ a i) (fun i => ι ∘ c i) fun _ => ι w := by
    have h := (FloerTheory.TriangleEdges.isPointedHeegaardDiagram_renumber hp τ σ).congr
      (fun i => hemb.comp (ha i).isEmbedding) (fun i => hemb.comp (hc i).isEmbedding) hτ' hσ'
    rwa [← hw] at h
  -- the points of the generator
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective v
  have hpy : SymmetricProductSpace.mk (e ∘ p) = y.1 := SymmetricProductSpace.ext (by
    rw [← hv, SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, Multiset.map_coe,
      List.map_ofFn])
  obtain ⟨q, hq, hqs⟩ := hy
  obtain ⟨⟨qa, hqa, hqay⟩, qc, hqc, hqcy⟩ := y.2
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpy.trans hqay.symm)
  obtain ⟨ρ', hρ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpy.trans hqcy.symm)
  obtain ⟨ρ'', hρ''⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq.trans hpy.symm)
  have hmem : ∀ {g : Circle → S} {r : S}, e r ∈ range (e ∘ g) → r ∈ range g := fun h => by
    rwa [range_comp, hinj.mem_set_image] at h
  let x : Fin (D.genus + 1 - 1) → S := fun k => p (ρ (τ k))
  have hxa : ∀ k, x k ∈ range (a k) := fun k => hmem (by
    rw [hτ, ← show qa (τ k) = e (x k) from congrFun hρ _]
    exact hqa _)
  let π : Equiv.Perm (Fin (D.genus + 1 - 1)) := ((τ.trans ρ).trans ρ'.symm).trans σ.symm
  have hxc : ∀ k, x k ∈ range (c (π k)) := fun k => hmem (by
    have h : qc (ρ'.symm (ρ (τ k))) = e (x k) := by rw [hρ']; simp [x]
    rw [hσ, show σ (π k) = ρ'.symm (ρ (τ k)) by simp [π], ← h]
    exact hqc _)
  have hs : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => ι ∘ a i) (fun i => ι ∘ c i)
      (ι w) (ι ∘ x) s := by
    rw [show ι w = D.inclusion D.basepoint from congrArg D.inclusion hw]
    exact SpinClass.isGeneratorSpinClass_of_range_eq (x := D.inclusion ∘ q) τ σ
      (τ.trans (ρ.trans ρ'')) hτ' hσ'
      (fun k => congrArg D.inclusion (congrFun hρ'' (ρ (τ k)))) hqs
  obtain ⟨W, hW, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hs
  have haf := Diag.isCurveFamily_of_isSmoothEmbedding ha had
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding hc hcd
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple hD hf ho hsm hemb hdι hrange haf
    hcf hac (fun i => ((ha i).comp_circleExp (by simp)).1)
    (fun i => ((hc i).comp_circleExp (by simp)).1) hW π hxa hxc hv hball hP
  rw [hvs] at hK
  refine ⟨K, (FurtherNotions.RelativeGrading.hasChernPairing_congr hK fun y hy => ?_).congr_range
    (fun i => hemb.comp (ha i).isEmbedding) hp.lower_isEmbedding
    (fun i => hemb.comp (hc i).isEmbedding) hp.upper_isEmbedding (τ := τ.symm) (σ := σ.symm)
    (fun i => by rw [hτ', τ.apply_symm_apply]) fun i => by rw [hσ', σ.apply_symm_apply], ?_⟩
  · obtain ⟨r, rfl⟩ := hrange.ge hy.1
    exact (hemb.injective.extend_apply (fun p => P (D.inclusion (e p))) 0 r).symm
  · rw [hKe, ← IND.pointMeasure_mk, (SymmetricProductSpace.mk_eq_mk_iff p x).2 ⟨τ.trans ρ, rfl⟩]

end FurtherNotions.KnotFloer

end
