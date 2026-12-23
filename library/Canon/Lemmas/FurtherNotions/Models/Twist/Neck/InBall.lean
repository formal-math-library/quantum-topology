/-
Diagrams which are the two models of a neck inside a ball.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Insert

/-!
# Necks in balls

If a ball lies off the balls of two diagrams which agree outside its interior, and meets the one
in the image of the model tube and the other in that of the model discs, then both arise by
putting the models into one outer diagram.

## Main results

* `Lasagna.TubeNeck.exists_insertions_of_ball`: the insertions.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Bundle

noncomputable section

namespace Lasagna

/-- Tangent vectors over the closed unit ball are determined by their images under a ball. -/
theorem Ball.injOn_tangentMap_euclidean (b : Ball (Manifold.Orientation.euclidean 4)) :
    InjOn (tangentMap (𝓡 4) (𝓡 4) b.toFun)
      {v | v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := by
  obtain ⟨U, -, hcU, -, hinj, hpres, -⟩ := b.exists_open'
  rintro ⟨x, u⟩ hx ⟨y, v⟩ hy e
  obtain rfl : x = y := hinj (hcU hx) (hcU hy) (congrArg TotalSpace.proj e)
  obtain ⟨A, hA, -⟩ := hpres x (hcU hx)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (A.injective ?_))
  rw [hA, hA]
  exact eq_of_heq (Bundle.TotalSpace.mk.inj e).2

/-- Points of the closed unit ball are determined by their images under a ball. -/
theorem Ball.injOn_closedBall_euclidean (b : Ball (Manifold.Orientation.euclidean 4)) :
    InjOn b.toFun (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨U, -, hcU, -, hinj, -⟩ := b.exists_open'
  exact hinj.mono hcU

namespace TubeNeck

open FoldModel (neckLink)

/-- **The models in a ball of two diagrams.** -/
theorem exists_insertions_of_ball {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D D₀ : Diagram L T) (b : Ball (Manifold.Orientation.euclidean 4))
    (hb : b.image ⊆ Metric.ball 0 1) (hout : ∀ i, Disjoint (D.ball i).image b.image)
    (hball : ∀ i, EqOn (D₀.ball i).toFun (D.ball i).toFun (closedBall 0 1))
    (hc : D.surface.carrier ∩ b.image = b.toFun '' tubeSet)
    (hf : {q | q ∈ D.surface.frames ∧ q.1.proj ∈ b.image} =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) '' tubeFrames)
    (hn : {v | v ∈ D.surface.normal ∧ v.proj ∈ b.image} =
      tangentMap (𝓡 4) (𝓡 4) b.toFun '' neckNormal tubeSet)
    (hc₀ : D₀.surface.carrier ∩ b.image = b.toFun '' discsSet)
    (hf₀ : {q | q ∈ D₀.surface.frames ∧ q.1.proj ∈ b.image} =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) '' discsFrames)
    (hn₀ : {v | v ∈ D₀.surface.normal ∧ v.proj ∈ b.image} =
      tangentMap (𝓡 4) (𝓡 4) b.toFun '' neckNormal discsSet)
    (hoc : D.surface.carrier \ b.toFun '' Metric.ball 0 1 =
      D₀.surface.carrier \ b.toFun '' Metric.ball 0 1)
    (hof : {q | q ∈ D.surface.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1} =
      {q | q ∈ D₀.surface.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1})
    (hon : {v | v ∈ D.surface.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1} =
      {v | v ∈ D₀.surface.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1}) :
    ∃ (W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink)
      (O : Diagram (fun i : Option ι => i.elim neckLink L) T),
      IsTubeModel W ∧ IsDiscsModel S ∧
      IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface ∧
      IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface ∧
      O.ball none = b := by
  obtain ⟨W₀, S₀, -, -, -, hW₀, hS₀, -⟩ := exists_models
  have hsub : ∀ {W : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink}
      {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space},
      q ∈ W.surface.frames → q.1.proj ∈ closedBall (0 : Space) 1 ∧
        q.2.proj ∈ closedBall (0 : Space) 1 := fun {W q} hq =>
    have h := W.surface.proj_mem_carrier_of_mem_frames hq
    ⟨W.carrier_subset' h.1, W.carrier_subset' h.2⟩
  -- both diagrams cross the sphere of the ball as the models cross the unit sphere
  have hcross : ∀ (E : Diagram L T) (M : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink),
      E.surface.carrier ∩ b.image = b.toFun '' M.surface.carrier →
      {q | q ∈ E.surface.frames ∧ q.1.proj ∈ b.image} =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
          M.surface.frames →
      {v | v ∈ E.surface.normal ∧ v.proj ∈ b.image} =
        tangentMap (𝓡 4) (𝓡 4) b.toFun '' M.surface.normal →
      E.surface.Crosses b neckLink := by
    intro E M h1 h2 h3
    obtain ⟨U, hU, hcU, hs, -, -, -⟩ := b.exists_open'
    refine M.crosses_standard'.comp (q := b.toFun) (b := b) hU hs ?_ rfl (fun p => ?_)
      (fun Q hQ _ => (h2.superset ⟨Q, hQ, rfl⟩).1) fun v hv _ => (h3.superset ⟨v, hv, rfl⟩).1
    · rintro _ ⟨y, hy, rfl⟩
      exact hcU hy
    · have hp : (Ball.standard.sphereMap p : Space) ∈ closedBall (0 : Space) 1 :=
        sphere_subset_closedBall p.2
      refine ⟨fun h => ?_, fun h => (h1.superset (mem_image_of_mem _ h)).1⟩
      obtain ⟨y, hy, e⟩ := h1.subset ⟨h, mem_image_of_mem _ hp⟩
      exact b.injOn_closedBall_euclidean (M.carrier_subset' hy) hp e ▸ hy
  -- the model inside is the given one
  have hinside : ∀ (E : Diagram L T)
      (M D₁ : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink),
      E.surface.carrier ∩ b.image = b.toFun '' M.surface.carrier →
      {q | q ∈ E.surface.frames ∧ q.1.proj ∈ b.image} =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
          M.surface.frames →
      {v | v ∈ E.surface.normal ∧ v.proj ∈ b.image} =
        tangentMap (𝓡 4) (𝓡 4) b.toFun '' M.surface.normal →
      b.toFun '' D₁.surface.carrier = E.surface.carrier ∩ b.image →
      Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
        D₁.surface.frames = {q | q ∈ E.surface.frames ∧ q.1.proj ∈ b.image} →
      tangentMap (𝓡 4) (𝓡 4) b.toFun '' D₁.surface.normal =
        {v | v ∈ E.surface.normal ∧ v.proj ∈ b.image} →
      D₁.surface.carrier = M.surface.carrier ∧ D₁.surface.frames = M.surface.frames ∧
        D₁.surface.normal = M.surface.normal := by
    intro E M D₁ h1 h2 h3 g1 g2 g3
    refine ⟨(b.injOn_closedBall_euclidean.image_eq_image_iff D₁.carrier_subset'
      M.carrier_subset').1 (g1.trans h1), ?_, ?_⟩
    · have hi : InjOn (Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun)
          (tangentMap (𝓡 4) (𝓡 4) b.toFun))
          {q | q.1.proj ∈ closedBall (0 : Space) 1 ∧ q.2.proj ∈ closedBall (0 : Space) 1} :=
        fun q hq q' hq' e => Prod.ext (b.injOn_tangentMap_euclidean hq.1 hq'.1 (congrArg Prod.fst e))
          (b.injOn_tangentMap_euclidean hq.2 hq'.2 (congrArg Prod.snd e))
      exact (hi.image_eq_image_iff (fun q hq => hsub hq) fun q hq => hsub hq).1 (g2.trans h2)
    · exact (b.injOn_tangentMap_euclidean.image_eq_image_iff
        (fun v hv => D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hv))
        fun v hv => M.carrier_subset' (M.surface.proj_mem_carrier_of_mem_normal hv)).1 (g3.trans h3)
  obtain ⟨hW1, hW2, hW3⟩ := hW₀
  obtain ⟨hS1, hS2, hS3⟩ := hS₀
  rw [← hW1] at hc; rw [← hW2] at hf; rw [← hW3] at hn
  rw [← hS1] at hc₀; rw [← hS2] at hf₀; rw [← hS3] at hn₀
  have hout₀ : ∀ i, Disjoint (D₀.ball i).image b.image := fun i => by
    rw [show (D₀.ball i).image = (D.ball i).image from (hball i).image_eq]
    exact hout i
  obtain ⟨W, O, hW, hOb, hOs, hOc, hOf, hOn, hWc, hWf, hWn⟩ :=
    D.exists_insertion_of_crosses_outer b neckLink hb hout (hcross D W₀ hc hf hn)
  obtain ⟨S, O', hS, hOb', hOs', hOc', hOf', hOn', hSc, hSf, hSn⟩ :=
    D₀.exists_insertion_of_crosses_outer b neckLink hb hout₀ (hcross D₀ S₀ hc₀ hf₀ hn₀)
  obtain ⟨w1, w2, w3⟩ := hinside D W₀ W hc hf hn hWc hWf hWn
  obtain ⟨s1, s2, s3⟩ := hinside D₀ S₀ S hc₀ hf₀ hn₀ hSc hSf hSn
  refine ⟨W, S, O, ⟨w1.trans hW1, w2.trans hW2, w3.trans hW3⟩,
    ⟨s1.trans hS1, s2.trans hS2, s3.trans hS3⟩, hW, ?_, hOb⟩
  obtain ⟨h1, h2, hcu, hfu, hnu⟩ := hS
  refine ⟨fun e => e.elim, fun i p hp => (h2 i p hp).trans ?_, ?_, ?_, ?_⟩
  · rw [hOs', hOs]
    exact hball i hp
  · rw [hcu, hOc', hOc, hoc, hOb', hOb]
  · rw [hfu, hOf', hOf, hof, hOb', hOb]
  · rw [hnu, hOn', hOn, hon, hOb', hOb]

end TubeNeck

end Lasagna

end
