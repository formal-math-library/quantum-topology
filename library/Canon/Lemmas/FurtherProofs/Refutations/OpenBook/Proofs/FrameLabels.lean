/-
The handle triples in the quadruple of a frame for the surgery triangle.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedHandle

/-!
# The handle triples of a frame for the surgery triangle

In the quadruple of a frame for the surgery triangle the middle and the longitude family are
parallel to the meridian family except for one pair.  So, if each of them makes with the lower
circles a diagram of a homology sphere, the triples with the meridian family in the middle are
handle triples.

## Main results

* `FurtherProofs.OpenBook.exists_hasLoopIndex`: the index of loops for reordered circles.
* `FurtherProofs.OpenBook.isUnit_det_of_stage`: the intersection matrix of a stage.
* `FurtherProofs.OpenBook.exists_perm_meridianSystem`: the meridian family on given circles.
* `FurtherProofs.OpenBook.isHandleTriple_families`: the handle triples of a frame.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Surgery FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.OpenBook

section Order

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b b' : Fin d → Circle → S} {z : S}

/-- **Loops for reordered circles.**  The index of loops for one order and parametrisation of the
second family holds, up to a sign of the jump, for another one. -/
theorem exists_hasLoopIndex (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    (hb' : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' k)) {ρ : Equiv.Perm (Fin d)}
    (hr : ∀ k, range (b' k) = range (b (ρ k))) (k₀ : Fin d) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (w : ℤ) (x : SymmetricProductSpace S d),
      HasLoopIndex a b z (ρ k₀) w x → HasLoopIndex a b' z k₀ (ε * w) x := by
  obtain ⟨ε, hε, hj, -⟩ := exists_sign_of_range_eq (hb' k₀) (hb (ρ k₀)) (hr k₀).symm
  refine ⟨ε, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hε), fun w x h γ μ f θ j hμ hf hθ hj' => ?_⟩
  obtain ⟨s, hs⟩ := (hr k₀).subset (mem_range_self (Circle.exp θ))
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective s
  have h1 : HasCircleJump f {b' k₀ (Circle.exp θ)}ᶜ (b' k₀) j :=
    hasCircleJump_of_forall_hasJump fun t ht => by
      have e : Circle.exp t = Circle.exp θ := (hb' k₀).isEmbedding.injective (not_not.1 ht)
      simpa only [HasJump, FloerAnalysis.sidePoint, e] using hj'
  have h2 := Translates.hasJump_of_hasCircleJump (hj _ _ _ h1) (θ := θ') (by simp [hs])
  induction γ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu'⟩ := u
    have hT : torus (range ∘ b') = torus (range ∘ b) :=
      FloerTheory.BorderedUniqueness.torus_eq_of_perm hr
    have hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x u := hT ▸ hu'
    obtain ⟨h3, h4⟩ := FloerNaturality.isMaslovIndex_perm_iff (π := Equiv.refl _) (fun _ => rfl) hr
      rfl rfl hu hu'
    have hoff : offCurves (range ∘ a) (range ∘ b') = offCurves (range ∘ a) (range ∘ b) := by
      rw [offCurves, offCurves, show curveUnion (range ∘ b') = curveUnion (range ∘ b) from
        (iUnion_congr hr).trans (ρ.surjective.iUnion_comp fun k => range (b k))]
    rw [h _ μ f θ' (ε * j) ((h3 μ).1 hμ) (fun p hp n => (h4 p n).symm.trans (hf p (hoff ▸ hp) n))
      (hs ▸ hθ) h2]
    ring

end Order

section Matrix

/-- **The intersection matrix of a stage of a homology sphere is unimodular.** -/
theorem isUnit_det_of_stage {M : Canon.ClosedOrientedManifold 3} (A : MOV.Stage M)
    (hA : MOV.IsSide A.side) (hM : firstHomologyOrder M.carrier = 1) :
    IsUnit (Matrix.of fun i j =>
      algebraicIntersection (A.diagram.lower i) (A.diagram.upper j)).det := by
  have hC := A.isComplexHeegaardDiagram hA
  have : ConnectedSpace M.carrier := hC.isPointed.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hH : ∀ {g k : ℕ}, k = 1 → ∀ {H H' : Set M.carrier}
      {a b : Fin (g + k - 1) → Circle → M.carrier} {w : Fin k → M.carrier},
      IsPointedHeegaardDiagram g k H H' a b w → IsHeegaardDiagram (g + k - 1) H H' a b := by
    rintro g _ rfl H H' a b w h
    exact h.isHeegaardDiagram
  have hfam {c : Fin A.diagram.d → Circle → A.diagram.Surface}
      (h : Isotopy.IsDiagramFamily A.diagram c) :=
    isAttachingFamily_of_isDiagramFamily A.k_eq_one h (Fin.cast A.k_eq_one.symm 0)
  have hr (c : Fin A.diagram.d → Circle → A.diagram.Surface) :
      (range fun i => range (A.map ∘ c i)) =
        range (range ∘ fun i => A.map ∘ c (Fin.cast A.diagram.genus_add_k_sub_one i)) :=
    ((finCongr A.diagram.genus_add_k_sub_one).surjective.range_comp
      fun i => range (A.map ∘ c i)).symm
  exact isUnit_det_of_isHeegaardDiagram (hfam (Isotopy.isDiagramFamily_lower A.diagram))
    (hfam (Isotopy.isDiagramFamily_upper A.diagram))
    (fun i j s t h => SmallTranslate.crossingSign_ne_zero (A.diagram.transverse i j s t h))
    (hH A.k_eq_one hC.isPointed) hC.complexStructure.isEmbedding hC.complexStructure.range_eq
    (hr _) (hr _) hM

end Matrix

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t)

variable {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

omit [RiemannSurface S] in
/-- **The other upper families are parallel to the meridian family** except for the meridian. -/
theorem areParallelExcept_families {l : Fin 4} (h0 : l ≠ 0) (h1 : l ≠ 1)
    (hm : ∀ k, Continuous (F.meridianSystem k)) (hl : ∀ k, Continuous (F.families hε hε' l k)) :
    AreParallelExcept (windings F.meridianSystem hm) (windings (F.families hε hε' l) hl)
      (Fin.last t) := by
  refine ⟨Equiv.refl _, fun i hi => Or.inl ?_⟩
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast i =>
    have hγ : F.meridianSystem i.castSucc = graphCircle (F.band i) 0 := by
      simp [TriangleFrame.meridianSystem]
    fin_cases l
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · exact degree_graphCircle (F.isBand i) (h := fun s => ε * Real.sin s) (by fun_prop)
        (fun s => by simp) hγ (by simp [TriangleFrame.families, TriangleFrame.middleSystem])
    · exact degree_graphCircle (F.isBand i) (h := fun s => 2 * ε * Real.sin (s - Real.pi / 3))
        (by fun_prop) (fun s => by simp only [add_sub_right_comm, Real.sin_add_two_pi]) hγ
        (by simp [TriangleFrame.families, TriangleFrame.longitudeSystem])

variable {F}

omit [RiemannSurface S] in
/-- The meridian family of a frame on given circles is these circles in another order. -/
theorem exists_perm_meridianSystem {b : Fin (t + 1) → Circle → S} {i₀ : Fin (t + 1)}
    (e : Fin t ≃ {i // i ≠ i₀}) (he : ∀ i, range (graphCircle (F.band i) 0) = range (b (e i)))
    (hm : range (graphCircle F.meridianChart 0) = range (b i₀)) :
    ∃ ρ : Equiv.Perm (Fin (t + 1)), ρ (Fin.last t) = i₀ ∧
      ∀ k, range (F.meridianSystem k) = range (b (ρ k)) := by
  refine ⟨finSuccEquivLast.trans ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe i₀)), by simp,
    fun k => ?_⟩
  induction k using Fin.lastCases with
  | last => simpa [TriangleFrame.meridianSystem] using hm
  | cast i => simpa [TriangleFrame.meridianSystem] using he i

/-- **The triples of the quadruple of a frame** with the meridian family in the middle are handle
triples, if the last family makes with the lower circles a diagram of a homology sphere. -/
theorem isHandleTriple_families [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hs : F.IsSmall Q K circ lo hi ch q hε hε') (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {l : Fin 4} (h0 : l ≠ 0)
    (h1 : l ≠ 1) (hdet : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.families hε hε' l j)).det) :
    IsHandleTriple F.lower F.meridianSystem (F.families hε hε' l) F.base (Fin.last t) :=
  isHandleTriple_of_isUnit_det (FurtherTheory.FloerNaturality.isPointedTriple_curve
    (D := F.quadruple hs hS hc) rfl (0 : Fin 1) (i := 0) (j := 1) (by decide) h1.symm h0.symm) hdet
    (areParallelExcept_families F h0 h1 _ _)

end Frame

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
