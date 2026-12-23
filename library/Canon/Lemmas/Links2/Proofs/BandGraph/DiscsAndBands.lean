import Canon.Other.Proofs.Lemmas.Topology.DiscsAndBands
import Canon.Published2.BandGraph

/-!
# Discs joined by bands as ribbon graphs

`Canon.IsDiscsAndBands` describes a space that consists of compact contractible pieces, the discs,
and of bands that join them along a connected graph. A connected official ribbon graph that fills
its space is of this kind. Conversely, discs joined by bands are a ribbon graph when there are
finitely many of them, the discs are closed discs and the bands meet them in their boundaries.

## Main results

* `Published2.Links.BandGraph.exists_bandGraph_iff`: the comparison.
-/

open Set Metric

namespace Published2.Links.BandGraph

variable {X V E : Type*} [TopologicalSpace X] [T2Space X] {disc : V → ℝ × ℝ → X}
  {param : E → ℝ × ℝ → X} {endV : E → Bool → V}

/-- An embedded closed disc is contractible. -/
theorem contractibleSpace_image {d : ℝ × ℝ → X} (hd : ContinuousOn d (closedBall 0 1))
    (hi : InjOn d (closedBall 0 1)) : ContractibleSpace (d '' closedBall 0 1) := by
  have : ContractibleSpace (closedBall (0 : ℝ × ℝ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have hc : Continuous (Equiv.Set.imageOfInjOn d _ hi) :=
    (continuousOn_iff_continuous_domRestrict.1 hd).subtype_mk _
  exact (hc.homeoOfEquivCompactToT2).symm.contractibleSpace

/-- **Connected ribbon graphs are discs joined by bands.** Let discs be given by maps of the square
and bands by maps of the square whose second coordinate runs along the band. They form a connected
ribbon graph that fills the Hausdorff space exactly when they are discs joined by bands, in the
sense of `Canon.IsDiscsAndBands`, and moreover there are finitely many of them, the discs are
embedded squares, and the bands meet the discs only in their boundaries. -/
theorem exists_bandGraph_iff :
    (∃ G : BandGraph V E X, G.disc = disc ∧ (∀ e s t, G.band e (s, t) = param e (t, 2 * s - 1)) ∧
      G.ends = endV ∧ G.surface = univ ∧ Nonempty V ∧
        ∀ v w, Relation.EqvGen (fun v w => ∃ e, endV e false = v ∧ endV e true = w) v w) ↔
      Canon.IsDiscsAndBands (fun v => disc v '' closedBall 0 1) param endV ∧ Finite V ∧ Finite E ∧
        ∀ v, ContinuousOn (disc v) (closedBall 0 1) ∧ InjOn (disc v) (closedBall 0 1) ∧
          ∀ e, ∀ q ∈ closedBall (0 : ℝ × ℝ) 1,
            disc v q ∈ param e '' Canon.discBandSquare → ‖q‖ = 1 := by
  constructor
  · rintro ⟨G, rfl, hG, rfl, hsurf, hne, hconn⟩
    have hparam (e : E) (p : ℝ × ℝ) : param e p = G.band e ((p.2 + 1) / 2, p.1) := by
      rw [hG]
      exact congrArg (param e) (Prod.ext rfl (by ring))
    have hmem {p : ℝ × ℝ} (hp : p ∈ Canon.discBandSquare) :
        ((p.2 + 1) / 2, p.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, hp.1⟩
    have heq {p p' : ℝ × ℝ} (h : ((p.2 + 1) / 2, p.1) = ((p'.2 + 1) / 2, p'.1)) : p = p' :=
      Prod.ext (congrArg Prod.snd h) (by linarith [congrArg Prod.fst h])
    have hinj (v : V) : InjOn (G.disc v) (closedBall 0 1) := fun p hp p' hp' h =>
      (G.disc_injective v v p hp p' hp' h).2
    refine ⟨⟨fun v => (isCompact_closedBall _ _).image_of_continuousOn (G.continuousOn_disc v),
      fun v => contractibleSpace_image (G.continuousOn_disc v) (hinj v), fun v w hvw => ?_,
      fun e => ?_, fun e p hp p' hp' h => ?_, fun e e' hee => ?_, fun e v => ?_, fun x => ?_, hne,
      hconn⟩, G.finite_vertices, G.finite_edges, fun v => ⟨G.continuousOn_disc v, hinj v, ?_⟩⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
      exact hvw (G.disc_injective w v p' hp' p hp h).1.symm
    · exact ((G.continuousOn_band e).comp (by fun_prop) fun p hp => hmem hp).congr fun p _ =>
        hparam e p
    · rw [hparam, hparam] at h
      exact heq (G.band_injective e e _ (hmem hp) _ (hmem hp') h).2
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
      rw [hparam, hparam] at h
      exact hee (G.band_injective e' e _ (hmem hp') _ (hmem hp) h).1.symm
    · have hend (b : Bool) (s : ℝ) :
          param e (s, Canon.bandEnd b) = G.band e (if b then 1 else 0, s) := by
        rw [hparam]
        cases b <;> simp [Canon.bandEnd]
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, q, hq, h⟩
        obtain ⟨b, hb⟩ : ∃ b, p.2 = Canon.bandEnd b := by
          rcases (G.attach e v _ (hmem hp) q hq ((hparam e p).symm.trans h.symm)).1 with h0 | h1
          · exact ⟨false, by simp only [Canon.bandEnd, Bool.false_eq_true, if_false]; linarith⟩
          · exact ⟨true, by simp only [Canon.bandEnd, if_true]; linarith⟩
        obtain ⟨q', hq', h'⟩ := G.band_end_mem e b p.1 hp.1
        rw [← hend, ← hb] at h'
        exact ⟨b, (G.disc_injective _ _ q' hq' q hq (h'.trans h.symm)).1, p, ⟨hp.1, hb⟩, rfl⟩
      · rintro ⟨b, rfl, ⟨s, t⟩, ⟨hs, rfl⟩, rfl⟩
        refine ⟨⟨_, ⟨hs, ?_⟩, rfl⟩, ?_⟩
        · cases b <;> simp [Canon.bandEnd]
        · rw [hend]
          exact G.band_end_mem e b s hs
    · have hx := hsurf.ge (mem_univ x)
      rcases hx with hx | hx
      · exact .inl (mem_iUnion.1 hx)
      · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx
        refine .inr ⟨e, (p.2, 2 * p.1 - 1), ⟨hp.2, ?_, ?_⟩, (hG e p.1 p.2).symm⟩
        · linarith [hp.1.1]
        · linarith [hp.1.2]
    · rintro e q hq ⟨p, hp, h⟩
      rw [hparam] at h
      exact (G.attach e v _ (hmem hp) q hq h).2
  · rintro ⟨h, hV, hE, hd⟩
    have hmem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
        (p.2, 2 * p.1 - 1) ∈ Canon.discBandSquare :=
      ⟨hp.2, by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have heq {p p' : ℝ × ℝ} (h : (p.2, 2 * p.1 - 1) = (p'.2, 2 * p'.1 - 1)) : p = p' :=
      Prod.ext (by linarith [congrArg Prod.snd h]) (congrArg Prod.fst h)
    refine ⟨⟨hV, hE, endV, disc, fun e p => param e (p.2, 2 * p.1 - 1), fun v => (hd v).1,
      fun e => (h.continuousOn e).comp (by fun_prop) fun p hp => hmem hp,
      fun v v' p hp p' hp' he => ?_, fun e e' p hp p' hp' he => ?_, fun e b s hs => ?_,
      fun e v p hp q hq he => ⟨?_, (hd v).2.2 e q hq ⟨_, hmem hp, he⟩⟩⟩, rfl, fun _ _ _ => rfl, rfl,
      eq_univ_of_forall fun x => ?_, h.nonempty, h.connected⟩
    · obtain rfl : v = v' := by
        by_contra hv
        exact (h.disjoint_disc hv).ne_of_mem ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ he
      exact ⟨rfl, (hd v).2.1 hp hp' he⟩
    · obtain rfl : e = e' := by
        by_contra hee
        exact (h.disjoint_band hee).ne_of_mem ⟨_, hmem hp, rfl⟩ ⟨_, hmem hp', rfl⟩ he
      exact ⟨rfl, heq (h.injOn e (hmem hp) (hmem hp') he)⟩
    · have hb : (2 * (if b then 1 else 0) - 1 : ℝ) = Canon.bandEnd b := by
        cases b <;> norm_num [Canon.bandEnd]
      refine ((h.band_inter_disc e (endV e b)).ge (mem_iUnion₂.2 ⟨b, rfl, (s, _), ⟨hs, ?_⟩, rfl⟩)).2
      exact hb
    · obtain ⟨b, -, ⟨s, t⟩, ⟨hs, rfl⟩, h'⟩ :=
        mem_iUnion₂.1 ((h.band_inter_disc e v).le ⟨⟨_, hmem hp, rfl⟩, q, hq, he.symm⟩)
      have := congrArg Prod.snd (h.injOn e ⟨hs, by cases b <;> simp [Canon.bandEnd]⟩ (hmem hp) h')
      cases b <;> simp only [Canon.bandEnd, Bool.false_eq_true, if_false, if_true] at this
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · rcases h.cover x with ⟨v, hv⟩ | ⟨e, p, hp, rfl⟩
      · exact .inl (mem_iUnion.2 ⟨v, hv⟩)
      · refine .inr (mem_iUnion.2 ⟨e, ((p.2 + 1) / 2, p.1), ⟨⟨?_, ?_⟩, hp.1⟩, ?_⟩)
        · linarith [hp.2.1]
        · linarith [hp.2.2]
        · exact congrArg (param e) (Prod.ext rfl (by ring))

end Published2.Links.BandGraph
