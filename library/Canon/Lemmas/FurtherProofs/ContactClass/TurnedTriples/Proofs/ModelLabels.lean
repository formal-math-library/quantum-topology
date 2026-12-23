/-
The classes of the generators of a triple placed at a bent side.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendStage
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.BentSides
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators

/-!
# The generators of a class at a bend

A triple placed at a side of a surgered manifold is stabilised when the side is bent off its
circles.  Its generators are those of the given triple with the crossing of the two new circles
added, and this crossing is the centre of the chart of the bend.  So a generator and the one over it
have the same class (Ozsváth and Szabó, Section 10).

## Main results

* `FurtherProofs.ContactClass.IsTurnedTriple.placedGenerators_model`.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open FloerAnalysis.BendLevel FurtherProofs.NeckTriangles
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U V : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- The first two families of a triple placed at an open side make a stage. -/
def IsTurnedTriple.stage (h : IsTurnedTriple E D U e) (hU : IsOpen U) :
    MOV.Stage (reversed X₀).toClosed where
  diagram := D.pair 0 1 (by decide)
  k_eq_one := h.one
  side := U
  isOpen_side := hU
  map := e
  placed := h.placed

/-- The generators of a class are those of the stage. -/
theorem IsTurnedTriple.spinSet_stage (h : IsTurnedTriple E D U e) (hU : IsOpen U)
    (s : X₀.SpinClass) : (h.stage hU).spinSet s = placedGenerators U e s := by
  have : Subsingleton (Fin D.k) := by rw [h.one]; infer_instance
  ext x
  exact ⟨fun ⟨p, hp, hs⟩ => ⟨_, p, hp, hs⟩, fun ⟨m, p, hp, hs⟩ => ⟨p, hp, by
    rwa [Subsingleton.elim m (Fin.cast h.one.symm 0)] at hs⟩⟩

variable {ψ : OpenPartialHomeomorph X₀.carrier BirthModel.Space}
  {c : BoundaryCoordinates D.Surface 1} {δ : Fin 3 → Circle → AngleTorus}
  {e' : ModelSurface c → X₀.carrier}

/-- The generator over a generator of a class has the same class. -/
theorem IsTurnedTriple.overGenerator_mem_placedGenerators (h : IsTurnedTriple E D U e)
    (hU : IsOpen U) (hψ : MOV.IsBendChart (M := (reversed X₀).toClosed) ∅ U V ψ)
    (hoff : ∀ x ∈ circleUnion D ∪ range D.w, e x ∉ ψ.source)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (hδ : IsTorusSystem δ)
    {q : AngleTorus} (hq : q ∈ range (δ 0) ∩ range (δ 1))
    (hold : ∀ x, e x ∉ ψ.source → e' (oldMap c x) = e x)
    (hlow : e' '' (newMap c '' range (δ 0)) = ψ.symm '' range (ovalLoop 1 1))
    (hupp : e' '' (newMap c '' range (δ 1)) = ψ.symm '' range (ovalLoop (-1) 2)) {s : X₀.SpinClass}
    {x : D.Generator 0 1} (hx : x ∈ placedGenerators U e s) :
    overGenerator hc hdis hδ x hq ∈
      placedGenerators (D := modelMultiDiagram D c hc hdis hδ) V e' s := by
  obtain ⟨m, p, hpx, hp⟩ := hx
  set A := h.stage hU
  obtain ⟨σ, τ, hσ, hτ⟩ := MOV.Stage.exists_perms_of_mk_eq (A := A) (x := x) hpx
  obtain ⟨hψa, hball, hin, hout, -⟩ := hψ
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn X₀.orientation
  have hcirc : ∀ i k t, e (D.curve i k t) ∉ ψ.source := fun i k t =>
    hoff _ (.inl (mem_iUnion₂.2 ⟨i, k, mem_range_self t⟩))
  have hw := hoff _ (.inr ⟨m, rfl⟩)
  have hdisj : ∀ i k, Disjoint ψ.source (range (e ∘ D.curve i k)) := fun i k =>
    disjoint_right.2 (forall_mem_range.2 (hcirc i k))
  have hα : ∀ (i : Fin 3) {o : Set X₀.carrier}, e' '' (newMap c '' range (δ i)) = o → ∀ k,
      range (e' ∘ (Fin.snoc (fun k => oldMap c ∘ D.curve i k) (newMap c ∘ δ i) :
        Fin (D.d + 1) → Circle → ModelSurface c) k) =
          (finSuccEquivLast k).elim o fun k => range (e ∘ D.curve i k) := by
    rintro i o rfl k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last, finSuccEquivLast_last, Option.elim_none, ← range_comp, ← range_comp]
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc, Option.elim_some]
      exact congrArg range (funext fun t => hold _ (hcirc i k t))
  have h0 : e' (newMap c q) = ψ.symm 0 := by
    obtain ⟨u, hu, hu'⟩ := hlow.le (mem_image_of_mem _ (mem_image_of_mem _ hq.1))
    obtain ⟨v, hv, hv'⟩ := hupp.le (mem_image_of_mem _ (mem_image_of_mem _ hq.2))
    have hb : ∀ {a : ℝ} (ha : a ^ 2 = 1) (i : Fin 3), range (ovalLoop a i) ⊆ ψ.target := by
      rintro a ha i - ⟨u, rfl⟩
      exact hball (mem_closedBall_zero_iff.2
        ((BirthModel.norm_ovalDisc_le ha i (u : ℂ)).trans (by norm_num)))
    obtain rfl : v = u := ψ.symm.injOn (hb (by norm_num) 2 hv) (hb (one_pow 2) 1 hu)
      (hv'.trans hu'.symm)
    rw [← hv', mem_singleton_iff.1 (inter_ovalLoop.le ⟨hu, hv⟩)]
  have H := SpinClass.isGeneratorSpinClass_bend hfr hψa hball hin hout
    (fun i => A.continuous_map_comp (A.diagram.lower_isSmoothEmbedding i))
    (fun i => A.continuous_map_comp (A.diagram.upper_isSmoothEmbedding i)) (hdisj 0) (hdisj 1)
    (A.map_mem_level _) hw (fun i => (A.map_basepoint_notMem i m).1)
    (fun i => (A.map_basepoint_notMem i m).2) σ τ
    (fun k => by rw [range_comp]; exact mem_image_of_mem _ (hσ k))
    (fun k => by rw [range_comp]; exact mem_image_of_mem _ (hτ k)) finSuccEquivLast
    finSuccEquivLast (finSuccEquiv _) (hα 0 hlow) (hα 1 hupp) hp
  refine ⟨m, Fin.cons (newMap c q) (oldMap c ∘ p), ?_, ?_⟩
  · exact (gluePoint_mk p (newMap c q)).symm.trans (by rw [hpx]; rfl)
  · have hx : e' ∘ Fin.cons (newMap c q) (oldMap c ∘ p) =
        fun k => (finSuccEquiv A.diagram.d k).elim (ψ.symm 0) (e ∘ p) := funext fun k => by
      refine Fin.cases h0 (fun k => ?_) k
      obtain ⟨t, ht⟩ := hσ k
      exact hold _ (ht ▸ hcirc 0 (σ k) t)
    exact (congrArg₂ (IsGeneratorSpinClass (closure V) Vᶜ _ _ · · s) (hold _ hw) hx).mpr H

/-- **The generators of a class at a bend** are those over the generators of the class. -/
theorem IsTurnedTriple.placedGenerators_model (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hψ : MOV.IsBendChart (M := (reversed X₀).toClosed) ∅ U V ψ)
    (hoff : ∀ x ∈ circleUnion D ∪ range D.w, e x ∉ ψ.source)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (hδ : IsTorusSystem δ)
    {q : AngleTorus} (hq : range (δ 0) ∩ range (δ 1) = {q})
    (h' : IsTurnedTriple E (modelMultiDiagram D c hc hdis hδ) V e')
    (hold : ∀ x, e x ∉ ψ.source → e' (oldMap c x) = e x)
    (hlow : e' '' (newMap c '' range (δ 0)) = ψ.symm '' range (ovalLoop 1 1))
    (hupp : e' '' (newMap c '' range (δ 1)) = ψ.symm '' range (ovalLoop (-1) 2))
    (s : X₀.SpinClass) :
    placedGenerators (D := modelMultiDiagram D c hc hdis hδ) V e' s =
      {y | ∃ x ∈ placedGenerators U e s, y = overGenerator hc hdis hδ x (hq.ge rfl)} := by
  have hUo := BP.isOpen_of_isSide hU
  have hV := isSide_of_isBendOff (A := ∅) hU
    ⟨ψ, hψ.1, hψ.2.2.2.2, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩
  have key := fun {t x} => h.overGenerator_mem_placedGenerators hUo hψ hoff hc hdis hδ (hq.ge rfl)
    hold hlow hupp (s := t) (x := x)
  ext y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, p, hp, rfl⟩ := exists_eq_overGenerator hc hdis hδ y
    obtain rfl : p = q := hq.le hp
    obtain ⟨t, ht, -⟩ := MOV.Stage.existsUnique_mem_spinSet (A := h.stage hUo) hU x
    rw [h.spinSet_stage] at ht
    have hVo := BP.isOpen_of_isSide hV
    rw [← h'.spinSet_stage hVo] at hy
    obtain rfl : t = s := (MOV.Stage.existsUnique_mem_spinSet (A := h'.stage hVo) hV _).unique
      (by rw [h'.spinSet_stage hVo]; exact key ht) hy
    exact ⟨x, ht, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact key hx

end FurtherProofs.ContactClass

end
