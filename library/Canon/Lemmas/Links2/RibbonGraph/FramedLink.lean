/-
The annuli of a framed link with numbered components, as a ribbon graph of space.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Links2.RibbonGraph.Annuli
import Canon.Published3.Knot.FramedReversal
import Canon.Published3.RibbonGraph.FramedLink

/-!
# The annuli of a framed link

A framed link whose components are numbered and parametrised gives a framed oriented link without
numbers and parameters.  If a ribbon graph of space is this framed link, then its annuli are the
components of the link.

## Main definitions and results

* `Published2.RibbonGraph.unnumbered L`: the framed link `L` without numbers and parameters.
* `Published2.RibbonGraph.annuli_eq_of_isFramedLink`: the annuli of a framed link are its
  components.
* `Published2.RibbonGraph.mem_tangents_reorient_iff`: the directions of a framed link with some
  components reversed.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold

universe v u

namespace Published2.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A framed link with numbered and parametrised components, as a framed oriented link without
numbers and parameters. -/
noncomputable def unnumbered (L : Knot.FramedLink F n) :
    Lasagna.OrientedFramedLink 𝓘(ℝ, F) F where
  tangents := {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.toFun i t, a • deriv (L.toFun i) t⟩}
  framing := {v | ∃ i t, v = ⟨L.toFun i t, L.framing i t⟩}
  exists_parametrization' := by
    have hd : ∀ i t, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (L.toFun i) t (1 : ℝ) : F) = deriv (L.toFun i) t :=
      fun i t => (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans
        (fderiv_apply_one_eq_deriv (f := L.toFun i))
    refine ⟨n, L.toLink, fun i t => ⟨L.toFun i t, L.framing i t⟩, fun i t => ?_, fun i t => ?_,
      fun _ _ => rfl, fun i t c h => ?_, ?_, rfl⟩
    · refine Bundle.contMDiffAt_totalSpace.2 ⟨L.toLink.contMDiff i t, ?_⟩
      simpa using (L.contDiff_framing' i).contMDiff t
    · exact congrArg₂ (fun p v : F => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, F) F)) (L.toLink.periodic i t)
        (L.periodic_framing' i t)
    · exact L.not_tangent' i t c ((eq_of_heq (Bundle.TotalSpace.mk.inj h).2).trans
        (congrArg (c • ·) (hd i t)))
    · ext v
      refine exists_congr fun i => exists_congr fun t => exists_congr fun a =>
        and_congr_right fun _ => ?_
      exact Eq.congr_right (congrArg (Bundle.TotalSpace.mk _) (congrArg (a • ·) (hd i t).symm))

variable {o : Manifold.Orientation 𝓘(ℝ, F) F} {T : InManifold C o} {L : Knot.FramedLink F n}
  {c : F → C}

/-- The points of the components, with their vectors, are coloured points of the ribbon graph. -/
theorem mem_strands_of_isFramedLink
    (h : Published3.RibbonGraph.IsFramedLink T (unnumbered L) c) (i : Fin n) (t : ℝ) :
    (⟨L.toFun i t, deriv (L.toFun i) t, L.framing i t, c (L.toFun i t)⟩ :
      Σ x : F, TangentSpace 𝓘(ℝ, F) x × TangentSpace 𝓘(ℝ, F) x × C) ∈ T.strands := by
  rw [h.2]
  refine ⟨⟨i, t, 1, one_pos, ?_⟩, ⟨L.framing i t, ⟨i, t, rfl⟩, 1, one_pos, 0, ?_⟩, rfl⟩
  · exact congrArg (Bundle.TotalSpace.mk _) (one_smul ℝ (deriv (L.toFun i) t)).symm
  · show L.framing i t = (1 : ℝ) • L.framing i t + (0 : ℝ) • deriv (L.toFun i) t
    rw [one_smul, zero_smul, add_zero]

/-- **The annuli of a framed link are its components.** -/
theorem annuli_eq_of_isFramedLink
    (h : Published3.RibbonGraph.IsFramedLink T (unnumbered L) c) :
    annuli T = {K | ∃ i, range (L.toFun i) = K} := by
  have hclosed : ∀ i, IsClosed (range (L.toFun i)) := fun i => (L.toLink.isCompact_range i).isClosed
  have hcar : ∀ i t, L.toFun i t ∈ T.carrier := fun i t => by
    rw [← T.support_eq_carrier, T.support_eq_figure]
    exact Or.inl (mem_image_of_mem _ (mem_strands_of_isFramedLink h i t))
  have hcomp : ∀ K ∈ annuli T, ∃ i, range (L.toFun i) = K := by
    rintro _ ⟨P, rfl, r, hr, rfl⟩
    have hcov : ∀ x ∈ P.edge r, ∃ i, x ∈ range (L.toFun i) := fun x hx => by
      obtain ⟨z, hz, rfl, -⟩ := (P.isEdge r).exists_mem_strands hx
      rw [h.2] at hz
      obtain ⟨⟨i, t, a, -, ha⟩, -⟩ := hz
      exact ⟨i, t, (congrArg Bundle.TotalSpace.proj ha).symm⟩
    obtain ⟨x, hx⟩ := (P.isEdge r).nonempty
    obtain ⟨i, t, rfl⟩ := hcov x hx
    refine ⟨i, Subset.antisymm (subset_edge_of_isPreconnected P hr
      (L.toLink.isConnected_range i).isPreconnected (range_subset_iff.2 (hcar i))
      ⟨_, ⟨t, rfl⟩, hx⟩) ?_⟩
    have hrest : IsClosed (⋃ j ∈ {j | j ≠ i}, range (L.toFun j)) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (P.isEdge r).isPreconnected _ _
      (hclosed i) hrest (fun y hy => ?_) ?_).resolve_right fun h' => ?_
    · obtain ⟨j, hj⟩ := hcov y hy
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj)
    · rw [eq_empty_iff_forall_notMem]
      rintro y ⟨-, hy, hy'⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
      exact Set.disjoint_left.1 (L.toLink.pairwise_disjoint_range hj) hyj hy
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h' hx)
      exact Set.disjoint_left.1 (L.toLink.pairwise_disjoint_range hj) hxj ⟨t, rfl⟩
  refine Subset.antisymm hcomp ?_
  rintro _ ⟨i, rfl⟩
  have hz := mem_strands_of_isFramedLink h i 0
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd hz (notMem_empty _)
  obtain ⟨r, hr, -⟩ := P.exists_mem_edge_of_mem_strands hz
  have hann : P.edge r ∈ annuli P.graph := ⟨P, rfl, r, annular_of_coupons_eq_empty P h.1 r, rfl⟩
  obtain ⟨j, hj⟩ := hcomp _ hann
  obtain ⟨s, hs⟩ : L.toFun i 0 ∈ range (L.toFun j) := hj ▸ hr
  obtain rfl : j = i := (L.toLink.injective hs).1
  exact hj ▸ hann

/-- The direction vectors of a framed link with some components reversed: along the `i`-th component
they change their sign if `ε i` is true, and stay otherwise. -/
theorem mem_tangents_reorient_iff (L : Knot.FramedLink F n) (ε : Fin n → Bool) (i : Fin n) {x τ : F}
    (hx : x ∈ range (L.toFun i)) :
    (⟨x, τ⟩ : TangentBundle 𝓘(ℝ, F) F) ∈
        (unnumbered (Published3.FramedLink.reorient L ε)).tangents ↔
      (⟨x, bif ε i then -τ else τ⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ (unnumbered L).tangents := by
  obtain ⟨s, rfl⟩ := hx
  have hd : ∀ j t, deriv ((Published3.FramedLink.reorient L ε).toFun j) t =
      bif ε j then -deriv (L.toFun j) (-t) else deriv (L.toFun j) t := fun j t => by
    show deriv (fun t => L.toFun j (Knot.Link.flip (ε j) t)) t = _
    cases ε j
    · rfl
    · exact deriv_comp_neg (L.toFun j) t
  constructor
  · rintro ⟨j, t, a, ha, h⟩
    obtain ⟨h1, h2⟩ := Bundle.TotalSpace.mk.inj h
    obtain rfl : i = j := (L.toLink.injective h1).1
    refine ⟨i, Knot.Link.flip (ε i) t, a, ha, ?_⟩
    have h3 : τ = a • deriv ((Published3.FramedLink.reorient L ε).toFun i) t := eq_of_heq h2
    rw [hd] at h3
    refine (congrArg₂ (fun p v : F => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, F) F)) h1 ?_)
    rw [h3]
    cases ε i
    · rfl
    · exact (neg_eq_iff_eq_neg.2 (smul_neg _ _))
  · rintro ⟨j, t, a, ha, h⟩
    obtain ⟨h1, h2⟩ := Bundle.TotalSpace.mk.inj h
    obtain rfl : i = j := (L.toLink.injective h1).1
    refine ⟨i, Knot.Link.flip (ε i) t, a, ha, ?_⟩
    have h3 : (bif ε i then -τ else τ) = a • deriv (L.toFun i) t := eq_of_heq h2
    refine (congrArg₂ (fun p v : F => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, F) F)) (h1.trans
      (congrArg (L.toFun i) (Knot.Link.flip_flip (ε i) t).symm)) ?_)
    rw [hd]
    revert h3
    cases ε i
    · exact id
    · intro h3
      simp only [cond_true, Knot.Link.flip_true, neg_neg] at h3 ⊢
      rw [smul_neg, ← h3, neg_neg]

end Published2.RibbonGraph
