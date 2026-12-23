/-
Flat tangles on surfaces without points.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.Skein.RelativeClosed
import Canon.WRT.BandedPoints

/-!
# Flat tangles without points

On a surface without points a tangle of a handlebody is a framed link, and a flat tangle of a graph
coloured zero consists of circles round the loops.

## Main results

* `FurtherTheorems.GraphLikeBasis.FlatLinks.sum_eq`: a sum over flat tangles in which only the empty
  one counts.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.FlatLinks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}

/-- A graph coloured zero has the empty state only. -/
theorem eq_empty_of_isTangleState (h0 : ∀ e, colour e = 0) (hC : G.IsTangleState colour D C) :
    C = ∅ := by
  have he : ∀ e, IsEmpty (Fin (colour e)) := fun e => by rw [h0 e]; infer_instance
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases hC.1 hx with hd | hs
  · simp only [mem_iUnion] at hd
    obtain ⟨v, h1, hv⟩ := hd
    obtain ⟨h, -, -, -, -, k, -⟩ := hC.2.2.2 v h1 x ⟨hx, hv⟩
    exact (he h.1).false k
  · obtain ⟨e, he'⟩ := mem_iUnion.1 hs
    obtain ⟨a, -⟩ := hC.2.2.1 e x ⟨hx, he'⟩
    exact a.elim (he e).false (he e).false

/-- The empty set is a state of a graph coloured zero. -/
theorem isTangleState_empty (h0 : ∀ e, colour e = 0) : G.IsTangleState colour D ∅ := by
  refine ⟨empty_subset _, fun e b => ?_, fun e x hx => hx.1.elim, fun v _ x hx => hx.1.elim⟩
  have : IsEmpty (Fin (colour e)) := by rw [h0 e]; infer_instance
  rw [empty_inter, range_eq_empty]

/-- The state of a graph with an edge of positive colour is not empty. -/
theorem nonempty_of_isTangleState {e : Fin nE} (h0 : 0 < colour e)
    (hC : G.IsTangleState colour D C) : C.Nonempty := by
  have h := mem_range_self (f := G.endPoint colour e false) ⟨0, h0⟩
  rw [← hC.2.1 e false] at h
  exact ⟨_, h.1⟩

variable {S E : ExtendedSurface} {H : ExtendedBordismB E S}

/-- A surface without points has no cables. -/
theorem isEmpty_fin_strandCount : IsEmpty (Fin (BandedPoints.empty S).strandCount) := by
  rw [show (BandedPoints.empty S).strandCount = 0 from Fin.sum_univ_zero _]
  infer_instance

/-- Without points the empty link is a tangle. -/
theorem isTangle_coe_empty : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar
    ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier) := by
  have hi := isEmpty_fin_strandCount (S := S)
  refine ⟨(∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier).isDirectedRelLink_univ _,
    1, one_pos, fun q _ => ?_⟩
  rw [Skein.FramedLink.coe_empty]
  simp [BandedPoints.cableSet]

/-- Without points a tangle is empty exactly when its centre lines are. -/
theorem nonempty_iff_of_isRelFramingOf {T K : Set H.toBordismB.carrier}
    (h : Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) T K) :
    T.Nonempty ↔ K.Nonempty := by
  obtain ⟨-, n, m, b, a, hb, rfl, rfl⟩ := h
  have hi := isEmpty_fin_strandCount (S := S)
  constructor
  · rintro ⟨x, ⟨i, r, t, -, -⟩ | ⟨j, -⟩⟩
    · exact ⟨_, Or.inl ⟨i, r, rfl⟩⟩
    · obtain ⟨i, -⟩ := hb.2.2.2.2.2.2.2.1 j
      exact hi.elim i
  · rintro ⟨x, ⟨i, r, -⟩ | ⟨j, -⟩⟩
    · exact ⟨_, Or.inl ⟨i, r, 0, by simp, rfl⟩⟩
    · obtain ⟨i, -⟩ := hb.2.2.2.2.2.2.2.1 j
      exact hi.elim i

/-- The empty set is a tangle without centre lines. -/
theorem isRelFramingOf_empty : Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t =>
    H.toBordismB.outCollar (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) ∅ ∅ := by
  have hi := isEmpty_fin_strandCount (S := S)
  have hb : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) Fin.elim0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => hi.elim i⟩
  have he : (∅ : Set H.toBordismB.carrier) =
      Skein.bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) ∪
        Skein.arcSet (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) :=
    (eq_empty_of_forall_notMem fun x hx => hx.elim (fun ⟨i, _⟩ => i.elim0)
      fun ⟨i, _⟩ => i.elim0).symm
  have ht := (isTangle_coe_empty (H := H)).1.1
  rw [Skein.FramedLink.coe_empty] at ht
  exact ⟨ht, _, _, _, _, hb, he, (eq_empty_of_forall_notMem fun x hx =>
    hx.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨i, _⟩ => i.elim0).symm⟩

/-- A flat tangle over a graph coloured zero and circles round the loops in `s` is empty exactly
when there is no circle. -/
theorem nonempty_iff_of_image_eq (h0 : ∀ e, colour e = 0) {κ : H.toBordismB.carrier → F × ℝ}
    {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))} {Z : (Σ i, Fin (n i)) → Set F}
    {l : (Σ i, Fin (n i)) → ℝ} {T K : Set H.toBordismB.carrier} (hC : G.IsTangleState colour D C)
    (hZ : ∀ q ∈ s, 0 < l q ∧ ∃ D', G.IsTangleState (Pi.single (loop q.1) 1) D' (Z q))
    (hT : Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) T K)
    (hK : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q}) : T.Nonempty ↔ s.Nonempty := by
  rw [nonempty_iff_of_isRelFramingOf hT, ← image_nonempty (f := κ), hK,
    eq_empty_of_isTangleState h0 hC, empty_prod, empty_union]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 hx
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    obtain ⟨-, D', hD'⟩ := hZ q hq
    obtain ⟨x, hx⟩ := nonempty_of_isTangleState (e := loop q.1) (by simp) hD'
    exact ⟨(x, l q), mem_iUnion₂.2 ⟨q, hq, hx, rfl⟩⟩

variable [IsEmpty E.surface.carrier]

/-- The vector of the handlebody `H` without a tangle. -/
def emptyVector (p : ℕ) (A : ℂˣ) (H : ExtendedBordismB E S) :
    PointStateSpace p A (BandedPoints.empty S) :=
  PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H,
    ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier),
    isTangle_coe_empty⟩

/-- The vector of an empty tangle is that of the handlebody. -/
theorem mk_eq_emptyVector {p : ℕ} {A : ℂˣ} {T : Set H.toBordismB.carrier}
    (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) (h : ¬ T.Nonempty) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ = emptyVector p A H := by
  obtain rfl := not_nonempty_iff_eq_empty.1 h
  exact congrArg (PointStateSpace.mk p A) (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
    (heq_of_eq (Subtype.ext Skein.FramedLink.coe_empty.symm)))))

/-- A combination over diagrams and circles of a graph coloured zero, where every term with a circle
vanishes. -/
theorem sum_eq {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι] {δ : ℂ}
    (h0 : ∀ e, colour e = 0) (f : Finset ι → ℂ) {v : V}
    {w : (∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) → Finset ι → V}
    (h1 : ∀ D, w D ∅ = v) (h2 : ∀ D s, s.Nonempty → w D s = 0) :
    ∑ D, ∑ s, (f s * ∏ e, (TemperleyLiebB.TL.basis ℂ δ (colour e)).repr
      (TemperleyLiebB.jonesWenzl ℂ δ (colour e)) (D e)) • w D s = f ∅ • v := by
  have hsub := fun e => FurtherTheory.subsingleton_diagram ((h0 e).trans_le zero_le_one)
  rw [Fintype.sum_subsingleton _ fun e => TemperleyLiebB.Diagram.id _, Fintype.sum_eq_single ∅
    fun s hs => by rw [h2 _ s (Finset.nonempty_iff_ne_empty.2 hs), smul_zero], h1,
    Finset.prod_eq_one fun e _ =>
      FurtherTheory.repr_jonesWenzl_le_one _ ((h0 e).trans_le zero_le_one) _, mul_one]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {R : Skein.StripGraph F nV 1}

/-- The loop of a ring, a graph whose only edge is a loop, has no stick. -/
theorem stickColour_ring (σ : Fin 1 → ℕ) (i : Fin 1) :
    stickColour R id σ i = 0 :=
  Finset.sum_eq_zero fun _ hh => absurd (Subsingleton.elim _ _) (Finset.mem_filter.1 hh).2

/-- So the coloured graph of a graph-like vector of a ring is coloured zero. -/
theorem halfStickColouring_ring (σ : Fin 1 → ℕ) (e : Fin 1) :
    halfStickColouring R id σ e = 0 := by
  rw [halfStickColouring, dif_pos ⟨e, rfl⟩, stickColour_ring]

/-- There are as many circles as the colour of the loop. -/
theorem sum_loopExponent_ring (a : ℕ) :
    ∑ i, loopExponent R id (fun _ => a) i = a := by
  simp [loopExponent, stickColour_ring]

/-- The factor of a graph-like vector of a ring is one. -/
theorem relLollipopFactor_ring (A : ℂˣ) (σ : Fin 1 → ℕ) :
    relLollipopFactor R id A σ = 1 := by
  simp [relLollipopFactor, stickColour_ring]

end FurtherTheorems.GraphLikeBasis.FlatLinks
