/-
The curves of a diagram of a simply connected manifold span the winding functionals.
-/
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.CirclesSpan

/-!
# The curves of a diagram span the winding functionals

Of the `g + k - 1` circles on either side of a diagram with `k` basepoints, `g` together do not
separate, so they have dual classes, and the circles of the manifold that they become bound discs
in their handlebody.  So in a simply connected manifold the winding of the maps of the surface to
the circle along any loop is an integral combination of their windings along the circles of the
diagram.

## Main results

* `FloerAnalysis.CLS.exists_dual_subfamily`: `g` of the circles of one side with dual classes.
* `FloerAnalysis.PointedDiagram.IsDiagramOf.degree_eq_sum`: the span.
-/

open Set Function Topology Metric Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

/-- Of disjoint smooth circles of an oriented connected surface, `k` points meeting every component
of their complement, all but `k - 1` have dual classes, so any `g` of that many do. -/
theorem CLS.exists_dual_subfamily {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X]
    (o : Canon.ManifoldOrientation (𝓡 2) X) {g k n : ℕ} (hn : g + k ≤ n + 1)
    {f : Fin n → Circle → X} (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i i' => Disjoint (range (f i)) (range (f i'))) (w : Fin k → X)
    (hcomp : ∀ x ∉ ⋃ i, range (f i), ∃ m, w m ∈ connectedComponentIn (⋃ i, range (f i))ᶜ x)
    {S : Type*} [TopologicalSpace S] (j : X ≃ₜ S) {a : Fin n → C(Circle, S)}
    (ha : ∀ i, range (a i) = j '' range (f i)) (hai : ∀ i, Injective (a i)) :
    ∃ (s : Fin g → Fin n) (v : Fin g → H1 S),
      ∀ i i', degree (a (s i)) (v i') = if i = i' then 1 else 0 := by
  classical
  obtain ⟨J, hJ, hcard⟩ := Diag.exists_finset_circles_isPreconnected_compl o hf hd
    (Finset.univ.image w) fun x hx => by
      obtain ⟨m, hm⟩ := hcomp x hx
      exact ⟨w m, Finset.mem_image_of_mem w (Finset.mem_univ m), hm⟩
  have hW : (Finset.univ.image w).card ≤ k :=
    Finset.card_image_le.trans (Finset.card_univ.trans (Fintype.card_fin k)).le
  let e := J.orderEmbOfFin rfl
  have hconn : IsPreconnected (⋃ i, range (f (e i)))ᶜ := by
    have h : (⋃ i, range (f (e i))) = ⋃ i ∈ J, range (f i) := by
      rw [show (⋃ i ∈ J, range (f i)) = ⋃ i ∈ (J : Set (Fin n)), range (f i) from rfl,
        ← Finset.range_orderEmbOfFin J rfl, biUnion_range]
    rwa [h]
  obtain ⟨v, hv⟩ := CLS.exists_dual_classes o j (f := fun i => f (e i)) (fun i => hf (e i))
    (hd.comp_of_injective e.injective) hconn (a := fun i => a (e i)) (fun i => ha (e i))
    fun i => hai (e i)
  refine ⟨fun i => e (Fin.castLE (by omega) i), fun i => v (Fin.castLE (by omega) i),
    fun i i' => ?_⟩
  simp [hv, Fin.castLE_inj]

namespace PointedDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- **The circles of a diagram of a simply connected manifold span.**  The winding of the maps to
the circle along every loop of the surface is an integral combination of their windings along the
circles of the two families. -/
theorem IsDiagramOf.degree_eq_sum [SimplyConnectedSpace M] (h : D.IsDiagramOf o)
    (c : C(Circle, D.Surface)) :
    ∃ n m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle), Circle.degree (u.comp c) =
      ∑ i, n i * Circle.degree (u.comp ⟨D.lower i, (D.isCurveFamily_lower).continuous i⟩) +
      ∑ i, m i * Circle.degree (u.comp ⟨D.upper i, (D.isCurveFamily_upper).continuous i⟩) := by
  obtain ⟨H₁, H₂, ι, hD⟩ := h
  have hι := hD.complexStructure.isEmbedding
  have hsp := hD.isPointed.isHeegaardSplitting
  let j : D.Surface ≃ₜ ↥(H₁ ∩ H₂) :=
    hι.toHomeomorph.trans (Homeomorph.setCongr hD.complexStructure.range_eq)
  let cA : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.lower i, (D.isCurveFamily_lower).continuous i⟩
  let cB : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.upper i, (D.isCurveFamily_upper).continuous i⟩
  -- a smooth structure for which the circles are smooth
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hX : Canon.IsSurfaceOfType D.genus 0 D.Surface :=
    (Surface.isSurfaceOfType_standard D.genus).of_homeomorph (j.trans eS).symm
  have : T2Space D.Surface := j.isEmbedding.t2Space
  obtain ⟨_, _, o₂, hsa, hsb, -⟩ := Bridge.exists_smooth_curveSystem hX D.lower D.upper D.w
    (fun i => (D.lower_isSmoothEmbedding i).isEmbedding)
    (fun i => (D.upper_isSmoothEmbedding i).isEmbedding) D.lower_disjoint D.upper_disjoint
    fun p hp => by
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
      obtain ⟨l, u', hu'⟩ := mem_iUnion.1 hp.2
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective u'
      obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
        one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff hu'.symm (U := univ)
        Filter.univ_mem
      exact ⟨Ψ, hΨ.mem_source, hΨ.map_self, hax⟩
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  have hside : ∀ (f γ : Fin D.d → Circle → D.Surface) (cγ : Fin D.d → C(Circle, D.Surface)),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i)) → (∀ i, range (f i) = range (γ i)) →
      (∀ i, ⇑(cγ i) = γ i) → (∀ i, Injective (γ i)) →
      (Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      (∀ p ∉ ⋃ i, range (γ i), ∃! m, D.w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) →
      ∃ (s : Fin D.genus → Fin D.d) (v : Fin D.genus → H1 ↥(H₁ ∩ H₂)), ∀ i i',
        degree ((j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (cγ (s i))) (v i') =
          if i = i' then 1 else 0 := by
    intro f γ cγ hf hfr hc hinj hdγ hcomp
    have hu : (⋃ i, range (f i)) = ⋃ i, range (γ i) := iUnion_congr hfr
    refine CLS.exists_dual_subfamily o₂ (by have := D.d_add_one; omega) hf
      (fun i i' hii' => by
        show Disjoint (range (f i)) (range (f i'))
        rw [hfr, hfr]
        exact hdγ hii')
      D.w (fun x hx => hu.symm ▸ (hcomp x (hu ▸ hx)).exists) j
      (a := fun i => (j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (cγ i)) (fun i => ?_) fun i => ?_
    · rw [hfr, ← range_comp, ContinuousMap.coe_comp, hc]
      rfl
    · rw [ContinuousMap.coe_comp, hc]
      exact j.injective.comp (hinj i)
  obtain ⟨s, va, hva⟩ := hside fa D.lower cA hfa hfar (fun i => rfl)
    (fun i => (D.lower_isSmoothEmbedding i).isEmbedding.injective) D.lower_disjoint
    D.lower_component
  obtain ⟨t, vb, hvb⟩ := hside fb D.upper cB hfb hfbr (fun i => rfl)
    (fun i => (D.upper_isSmoothEmbedding i).isEmbedding.injective) D.upper_disjoint
    D.upper_component
  obtain ⟨n, m, hnm⟩ := CLS.exists_degree_eq_sum hsp
    (a := fun i => (j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (cA i))
    (b := fun i => (j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (cB i)) s t
    (fun i => (hD.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm (s i))).imp
      fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    (fun i => (hD.isPointed.upper_bounds (Fin.cast D.genus_add_k_sub_one.symm (t i))).imp
      fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    hva hvb ((j : C(D.Surface, ↥(H₁ ∩ H₂))).comp c)
  refine ⟨n, m, fun u => ?_⟩
  have hcls : ∀ γ : C(Circle, D.Surface),
      degree ((j : C(D.Surface, ↥(H₁ ∩ H₂))).comp γ) (cls (u.comp (j.symm : C(_, D.Surface)))) =
        Circle.degree (u.comp γ) := fun γ => by
    refine (degree_cls _ _).trans (congrArg _ (ContinuousMap.ext fun z => ?_))
    exact congrArg u (j.symm_apply_apply (γ z))
  have := hnm (cls (u.comp (j.symm : C(_, D.Surface))))
  simp only [hcls] at this
  exact this

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
