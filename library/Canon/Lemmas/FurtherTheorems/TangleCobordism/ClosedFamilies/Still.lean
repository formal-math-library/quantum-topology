/-
Families of links whose double points keep their parameters.
-/
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Knot.Beside.FrameFacts
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Frames
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Slide

/-!
# Families whose double points keep their parameters

Let a smooth family of links begin with the link of a frame, and let its double points in the plane
keep their parameters.  If the link of a second frame runs like the last link of the family, the
trace of the family is an isotopy of the plane from the first frame to the second one.

## Main results

* `FurtherTheorems.TangleCobordism.IsParallel.isIsotopyStep`
-/

open Set Diagram
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n} {ψ : Fin F.n → ℝ → ℝ}

/-- The smooth family `Φ` begins with the link of the frame `F`, its double points in the plane keep
their parameters up to the time `1`, and the link of the frame `G` runs like its last link. -/
structure IsParallel (F : Knot.Frame X) (G : Knot.Frame Y)
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (ψ : Fin F.n → ℝ → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2
  zero : Φ 0 = F.link
  isCircleReparam : ∀ i, IsCircleReparam (ψ i)
  one : ∀ i s, G.link (e i) s = Φ 1 i (ψ i s)
  vertProj_eq_iff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j s s',
    vertProj (Φ t i s) = vertProj (Φ t j s') ↔ F.diagram i s = F.diagram j s'

namespace IsParallel

/-- The family with parameters that end at those of the second frame. -/
noncomputable def family (h : IsParallel F G Φ e ψ) (t : ℝ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n :=
  (Φ t).reparam (fun i => slide (ψ i) t)
    (fun i => (isCircleReparam_slide (h.isCircleReparam i) t).1)
    (fun i => (isCircleReparam_slide (h.isCircleReparam i) t).2.2)
    fun i => (isCircleReparam_slide (h.isCircleReparam i) t).2.1

variable (h : IsParallel F G Φ e ψ)
include h

theorem family_apply (t : ℝ) (i : Fin F.n) (s : ℝ) : h.family t i s = Φ t i (slide (ψ i) t s) := rfl

/-- The points of the diagram of the second frame. -/
theorem diagram_eq (i : Fin F.n) (s : ℝ) : G.diagram (e i) s = vertProj (Φ 1 i (ψ i s)) := by
  rw [G.isProjectionOf.1, h.one]

/-- The double points of the second frame. -/
theorem diagram_eq_iff {i j : Fin F.n} {s s' : ℝ} : G.diagram (e i) s = G.diagram (e j) s' ↔
    F.diagram i (ψ i s) = F.diagram j (ψ j s') := by
  rw [h.diagram_eq, h.diagram_eq, h.vertProj_eq_iff 1 (right_mem_Icc.2 zero_le_one)]

/-- The family carries a dart to the dart with the same parameter and the same direction. -/
theorem carriesDart_iff (d : X.1.Dart) (d' : Y.1.Dart) :
    Knot.CarriesDart F G h.family e d d' ↔ G.comp d' = e (F.comp d) ∧
      SameParam (F.comp d) (F.comp d) (F.par d) (ψ (F.comp d) (G.par d')) ∧
        Y.2.out d' = X.2.out d := by
  have hsl : ∀ t i, IsCircleReparam (slide (ψ i) t) := fun t i =>
    isCircleReparam_slide (h.isCircleReparam i) t
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · rintro ⟨hc, -, hout, u, v, hu, hv, hu₀, -, hu₁, -, huv⟩
    refine ⟨hc, ⟨rfl, ?_⟩, hout⟩
    set i := F.comp d
    set j := F.comp (X.1.rot d)
    -- the double points of two branches are isolated pairs of parameters
    have hT : IsDiscrete {p : ℝ × ℝ | F.diagram i p.1 = F.diagram j p.2 ∧
        ¬ SameParam i j p.1 p.2} := by
      refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_
      obtain ⟨U, hU, hU₁⟩ := exists_nhds_subsingleton_of_linearIndependent
        ((F.diagram.contDiff i).contDiffAt.hasStrictDerivAt (by simp))
        ((F.diagram.contDiff j).contDiffAt.hasStrictDerivAt (by simp))
        (F.diagram.transversal hp.1 hp.2)
      refine ⟨interior U, isOpen_interior, Subset.antisymm (fun q hq =>
        hU₁ q (interior_subset hq.1) p (mem_of_mem_nhds hU) hq.2.1 hp.1) ?_⟩
      exact singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hU, hp⟩
    have hmem : MapsTo (fun t => (slide (ψ i) t (u t), slide (ψ j) t (v t))) (Icc 0 1)
        {p : ℝ × ℝ | F.diagram i p.1 = F.diagram j p.2 ∧ ¬ SameParam i j p.1 p.2} := by
      intro t ht
      obtain ⟨h1, h2⟩ := huv t ht
      rw [h.family_apply, h.family_apply, h.vertProj_eq_iff t ht] at h1
      exact ⟨h1, mt (sameParam_reparam_iff (hsl t)).1 h2⟩
    have hcont : ∀ i (w : ℝ → ℝ), ContinuousOn w (Icc 0 1) →
        ContinuousOn (fun t => slide (ψ i) t (w t)) (Icc 0 1) := fun i w hw =>
      (contDiff_slide (h.isCircleReparam i)).continuous.comp_continuousOn
        (f := fun t => (t, w t)) (continuousOn_id.prodMk hw)
    have h10 := isPreconnected_Icc.constant_of_mapsTo hT ((hcont i u hu).prodMk (hcont j v hv))
      hmem (left_mem_Icc.2 zero_le_one) hI
    have h2 : slide (ψ i) 0 (u 0) = slide (ψ i) 1 (u 1) := congrArg Prod.fst h10
    rw [slide_zero, slide_one, hu₀] at h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu₁
    refine ⟨k, ?_⟩
    rw [h2, show u 1 = G.par d' + k * (2 * Real.pi) by linarith,
      (h.isCircleReparam i).add_int_mul]
    ring
  · rintro ⟨hc, hs, hout⟩
    -- the other branches at the crossings correspond too
    obtain ⟨j', hj'⟩ := e.surjective (G.comp (Y.1.rot d'))
    have hG : F.diagram (F.comp d) (ψ (F.comp d) (G.par d')) =
        F.diagram j' (ψ j' (G.par (Y.1.rot d'))) := by
      rw [← h.diagram_eq_iff, ← hc, hj']
      exact G.isMarking.apply_eq_of_fst_eq rfl
    have hGn : ¬ SameParam (F.comp d) j' (ψ (F.comp d) (G.par d')) (ψ j' (G.par (Y.1.rot d'))) := by
      rw [sameParam_reparam_iff h.isCircleReparam]
      exact fun hs => G.isMarking.not_sameParam_rot d' ⟨by rw [hc, ← hj', hs.1], hs.2⟩
    have hF : F.diagram (F.comp d) (F.par d) = F.diagram (F.comp (X.1.rot d)) (F.par (X.1.rot d)) :=
      F.isMarking.apply_eq_of_fst_eq rfl
    have hFn := F.isMarking.not_sameParam_rot d
    have hs' : SameParam (F.comp (X.1.rot d)) j' (F.par (X.1.rot d))
        (ψ j' (G.par (Y.1.rot d'))) := by
      rcases F.diagram.no_triple hF.symm
        ((F.diagram.apply_eq_of_sameParam hs).trans hG) with h1 | h1 | h1
      · exact absurd h1.symm hFn
      · exact absurd (hs.symm.trans h1) hGn
      · exact h1
    obtain rfl : F.comp (X.1.rot d) = j' := hs'.1
    have hu : ∀ {i : Fin F.n} {a b : ℝ}, SameParam i i a (ψ i b) →
        ((Function.invFun (slide (ψ i) 1) a : ℝ) : Real.Angle) = b := by
      rintro i a b ⟨-, k, hk⟩
      refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, ?_⟩
      have h1 := (hsl 1 i).apply_invFun a
      have h2 : slide (ψ i) 1 (b + k * (2 * Real.pi)) = a := by
        rw [(hsl 1 i).add_int_mul, slide_one]
        linarith
      rw [(hsl 1 i).strictMono.injective (h1.trans h2.symm)]
      ring
    have hz : ∀ i a, Function.invFun (slide (ψ i) 0) a = a := fun i a => by
      have h1 := (hsl 0 i).apply_invFun a
      rwa [slide_zero] at h1
    refine ⟨hc, hj'.symm, hout, fun t => Function.invFun (slide (ψ (F.comp d)) t) (F.par d),
      fun t => Function.invFun (slide (ψ (F.comp (X.1.rot d))) t) (F.par (X.1.rot d)),
      (continuous_invFun_slide (h.isCircleReparam _) _).continuousOn,
      (continuous_invFun_slide (h.isCircleReparam _) _).continuousOn, hz _ _, hz _ _, hu hs,
      hu hs', fun t ht => ⟨?_, fun h1 => ?_⟩⟩
    · rw [h.family_apply, h.family_apply, (hsl t _).apply_invFun, (hsl t _).apply_invFun,
        h.vertProj_eq_iff t ht]
      exact hF
    · have h2 := (sameParam_reparam_iff (hsl t)).2 h1
      rw [(hsl t _).apply_invFun, (hsl t _).apply_invFun] at h2
      exact hFn h2

/-- The crossings keep their parameters. -/
theorem mem_crossings_iff (i : Fin F.n) (s : ℝ) :
    G.diagram (e i) s ∈ G.diagram.crossings ↔ F.diagram i (ψ i s) ∈ F.diagram.crossings := by
  rw [PlaneDiagram.apply_mem_crossings_iff, PlaneDiagram.apply_mem_crossings_iff]
  constructor
  · rintro ⟨j', t, h1, h2⟩
    obtain ⟨j, rfl⟩ := e.surjective j'
    refine ⟨j, ψ j t, h.diagram_eq_iff.1 h1, fun h3 => h2 ?_⟩
    have h4 := (sameParam_reparam_iff h.isCircleReparam).1 h3
    exact ⟨congrArg e h4.1, h4.2⟩
  · rintro ⟨j, t, h1, h2⟩
    obtain ⟨t', rfl⟩ := (h.isCircleReparam j).surjective t
    refine ⟨e j, t', h.diagram_eq_iff.2 h1, fun h3 => h2 ?_⟩
    exact (sameParam_reparam_iff h.isCircleReparam).2 ⟨e.injective h3.1, h3.2⟩

/-- A component without crossings stays one. -/
theorem forall_notMem_iff (i : Fin F.n) : (∀ s, G.diagram (e i) s ∉ G.diagram.crossings) ↔
    ∀ s, F.diagram i s ∉ F.diagram.crossings := by
  simp only [h.mem_crossings_iff]
  constructor
  · intro h1 t
    obtain ⟨s, rfl⟩ := (h.isCircleReparam i).surjective t
    exact h1 s
  · exact fun h1 s => h1 _

/-- What becomes of the darts and free loops of the first frame. -/
def step (_ : IsParallel F G Φ e ψ) : Knot.MovieStep X Y :=
  (.isotopy, fun d d' => G.comp d' = e (F.comp d) ∧
      SameParam (F.comp d) (F.comp d) (F.par d) (ψ (F.comp d) (G.par d')) ∧ Y.2.out d' = X.2.out d,
    fun j j' => (G.loop j' : Fin G.n) = e (F.loop j), fun _ _ => False, fun _ _ => False)

/-- The links of the family are those of `Φ`, run with other parameters. -/
theorem runsLike_family (t : ℝ) :
    RunsLike (h.family t) (Φ t) (Equiv.refl _) fun i => slide (ψ i) t :=
  ⟨fun i => isCircleReparam_slide (h.isCircleReparam i) t, fun _ _ => rfl⟩

/-- A cobordism whose levels are the links `Φ t` is the trace of the family. -/
theorem isTrace {E : Knot.LinkCobordism F.link G.link}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier) :
    Knot.IsTrace F G E h.family e := by
  refine ⟨fun i => ?_, ?_, fun i s => ?_, fun t ht x => ?_⟩
  · exact (h.contDiff i).comp (contDiff_fst.prodMk (contDiff_slide (h.isCircleReparam i)))
  · refine Knot.Link.ext fun i s => ?_
    rw [h.family_apply, slide_zero, h.zero]
  · rw [h.family_apply, slide_one, h.one]
  · rw [hE t ht, (h.runsLike_family t).carrier_eq]

/-- The links of the family are in general position if those of `Φ` are. -/
theorem exists_isProjectionOf_family {t : ℝ} (hg : ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    ∃ D : PlaneDiagram F.n, D.IsProjectionOf (h.family t) := by
  obtain ⟨D, hD⟩ := hg
  exact ⟨_, isProjectionOf_diagramAlong hD (h.runsLike_family t)⟩

/-- The step tells what becomes of the darts and the free loops along the family. -/
theorem tracksFamily : Knot.TracksFamily F G h.family e h.step := by
  refine ⟨fun d d' => (h.carriesDart_iff d d').symm, fun _ _ => Iff.rfl, fun j d' => ?_,
    fun d j' => ?_⟩
  · refine ⟨False.elim, fun h1 => ?_⟩
    have h2 := G.isMarking.mem_crossings d'
    rw [h1] at h2
    exact (h.forall_notMem_iff _).2 (F.loop j).2 _ h2
  · refine ⟨False.elim, fun h1 => ?_⟩
    exact (h.forall_notMem_iff _).1 (h1 ▸ (G.loop j').2) _ (F.isMarking.mem_crossings d)

/-- The trace of the family is an isotopy of the plane. -/
theorem isIsotopyStep {E : Knot.LinkCobordism F.link G.link}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    Knot.IsIsotopyStep F G E h.step :=
  ⟨h.family, e, h.isTrace hE, fun t ht => h.exists_isProjectionOf_family (hg t ht), h.tracksFamily⟩

end IsParallel

end FurtherTheorems.TangleCobordism
