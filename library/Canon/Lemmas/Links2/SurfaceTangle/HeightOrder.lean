/-
The height order on the ends of a tangle, by points of the ends.
-/
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleStates
import Canon.Published2.SurfaceTangle.HeightOrder

/-!
# The height order by points

Two different ends of a tangle over the same boundary edge have no height in common.  As the ends
are connected, one of them is entirely above the other, and any two of their points show which.

## Main results

* `Published2.SurfaceTangle.eq_of_snd_eq`: boundary points of a tangle with the same height over one
  edge are equal.
* `Published2.SurfaceTangle.isAbove_mk_iff`: the height order by points.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The points of one component of the part of a set over the boundary lie over one boundary edge.
-/
theorem fst_mem_connectedComponentIn_of_mk_eq {B : Set (S × ℝ)}
    {p q : ↥(B ∩ Prod.fst ⁻¹' I.boundary S)}
    (h : ConnectedComponents.mk p = ConnectedComponents.mk q) :
    q.1.1 ∈ connectedComponentIn (I.boundary S) p.1.1 := by
  have hf : Continuous fun x : ↥(B ∩ Prod.fst ⁻¹' I.boundary S) => x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  exact (isPreconnected_connectedComponent.image _ hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ mem_connectedComponent) (image_subset_iff.2 fun x _ => x.2.2)
    (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h.symm))

variable [IsManifold I ∞ S] {L : Type*}

/-- Two points of a tangle over the same component of the boundary with the same height are equal.
-/
theorem eq_of_snd_eq (T : SurfaceTangle I S L) {p q : S × ℝ} (hp : p ∈ T.1.1) (hq : q ∈ T.1.1)
    (hpb : p.1 ∈ I.boundary S) (hc : q.1 ∈ connectedComponentIn (I.boundary S) p.1)
    (h : p.2 = q.2) : p = q := by
  obtain ⟨n, m, c, a, σ, ht, hB, -⟩ := T.2
  rw [hB] at hp hq
  exact ht.2.2.2 p hp q hq (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
    (Skein.TangleStack.mem_boundary_prod_real_iff.2 (connectedComponentIn_subset _ _ hc))
    (connectedComponentIn_eq hc) h

variable {T : SurfaceTangle I S L} {p q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)}

/-- The points of one end have the same label. -/
theorem mem_ends_iff_of_mk_eq [T2Space S] (h : ConnectedComponents.mk p = ConnectedComponents.mk q)
    (l : L) : p.1 ∈ T.1.2 l ↔ q.1 ∈ T.1.2 l :=
  T.mem_ends_iff_of_isPreconnected
    (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
    (image_subset_iff.2 fun x _ => ⟨x.2.1, Skein.TangleStack.mem_boundary_prod_real_iff.2 x.2.2⟩)
    (mem_image_of_mem _ mem_connectedComponent)
    (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h.symm)) l

/-- The end through `p` is above the end through `q` if these are two different ends over the same
boundary edge and `p` is higher than `q`. -/
theorem isAbove_mk_iff : T.IsAbove (ConnectedComponents.mk p) (ConnectedComponents.mk q) ↔
    ConnectedComponents.mk p ≠ ConnectedComponents.mk q ∧
      q.1.1 ∈ connectedComponentIn (I.boundary S) p.1.1 ∧ q.1.2 < p.1.2 := by
  constructor
  · intro h
    exact ⟨fun e => lt_irrefl _ (h p p rfl e).2, h p q rfl rfl⟩
  · rintro ⟨hne, hc, hlt⟩ p' q' hp hq
    have hc' : ∀ p' q' : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S),
        ConnectedComponents.mk p' = ConnectedComponents.mk p →
        ConnectedComponents.mk q' = ConnectedComponents.mk q →
        q'.1.1 ∈ connectedComponentIn (I.boundary S) p'.1.1 := fun p' q' hp hq => by
      rw [connectedComponentIn_eq (fst_mem_connectedComponentIn_of_mk_eq hp),
        connectedComponentIn_eq hc]
      exact fst_mem_connectedComponentIn_of_mk_eq hq.symm
    refine ⟨hc' p' q' hp hq, ?_⟩
    by_contra hle
    have hF : Continuous fun x : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S) ×
        ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S) => x.1.1.2 - x.2.1.2 := by fun_prop
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
      (isPreconnected_connectedComponent.prod isPreconnected_connectedComponent).intermediate_value
        (a := (p', q')) (b := (p, q)) (s := connectedComponent p ×ˢ connectedComponent q)
        ⟨ConnectedComponents.coe_eq_coe'.1 hp, ConnectedComponents.coe_eq_coe'.1 hq⟩
        ⟨mem_connectedComponent, mem_connectedComponent⟩ hF.continuousOn
        (⟨sub_nonpos.2 (not_lt.1 hle), (sub_pos.2 hlt).le⟩ : (0 : ℝ) ∈ Icc _ _)
    have hx' := ConnectedComponents.coe_eq_coe'.2 hx
    have hy' := ConnectedComponents.coe_eq_coe'.2 hy
    have e := Subtype.ext (eq_of_snd_eq T x.2.1 y.2.1 x.2.2 (hc' x y hx' hy') (sub_eq_zero.1 hxy))
    exact hne (hx'.symm.trans ((congrArg _ e).trans hy'))

end Published2.SurfaceTangle
