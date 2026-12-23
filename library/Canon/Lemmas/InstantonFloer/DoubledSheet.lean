/-
The open normal discs of the doubled space of a link, as an open product in it.
-/
import Canon.Lemmas.InstantonFloer.FibreSphere

/-!
# Sheets of normal discs in the doubled space

Let `N` be a closed neighbourhood of `K` in `Y` that is a disc bundle over `K`, and `p` a map to
`K`.  In the doubled space `HausdorffDouble N p` the open normal discs over a part of the cover form
an open set, over which the space is a product of this part with the open disc.

## Main results

* `InstantonFloer.HausdorffDouble.isOpenEmbedding_mk_inl`: the open normal discs are an open part of
  the doubled space.
* `InstantonFloer.HausdorffDouble.isOpenEmbedding_mk_inr`: so is the complement of the
  neighbourhood.
* `InstantonFloer.HausdorffDouble.isOpenEmbedding_sheetDisc`: the open normal discs are locally a
  product.
-/

open Topology Metric Set

namespace InstantonFloer.HausdorffDouble

variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {K : Set Y} {N : TubularNbhd K}
  {p : E → K}

omit [TopologicalSpace E] in
/-- A point of an open normal disc is one point of the doubled space. -/
theorem eq_of_mk_inl_eq {n m : DiskPullback N p} (hn : (n.1.2 : Y) ∈ interior N.carrier)
    (h : (Quot.mk (Rel N p) (.inl n) : HausdorffDouble N p) = Quot.mk _ (.inl m)) : n = m := by
  have h1 : Quot.mk (Rel N p) (.inl m) ∈ openDiscs {n.1.1} := h ▸ ⟨rfl, hn⟩
  exact Subtype.ext (Prod.ext h1.1.symm (Subtype.ext (congrArg proj h)))

/-- The open normal discs are an open part of the doubled space. -/
theorem isOpenEmbedding_mk_inl : IsOpenEmbedding
    fun n : {n : DiskPullback N p // (n.1.2 : Y) ∈ interior N.carrier} =>
      (Quot.mk (Rel N p) (.inl n.1) : HausdorffDouble N p) := by
  have h : Continuous fun n : DiskPullback N p => (n.1.2 : Y) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine .of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (continuous_inl.comp continuous_subtype_val))
    (fun n m hnm => Subtype.ext (eq_of_mk_inl_eq n.2 hnm)) fun W hW => ?_
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert (isOpen_interior.preimage h).isOpenMap_subtype_val W hW using 1
    ext m
    refine ⟨fun ⟨n, hn, hnm⟩ => ⟨n, hn, eq_of_mk_inl_eq n.2 hnm⟩, fun ⟨n, hn, hnm⟩ => ⟨n, hn, ?_⟩⟩
    simp only [hnm]
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨n, -, hnx⟩
    have h1 : Quot.mk (Rel N p) (.inr x) ∈ openDiscs univ := hnx ▸ ⟨mem_univ _, n.2⟩
    exact h1

/-- The complement of the neighbourhood is an open part of the doubled space. -/
theorem isOpenEmbedding_mk_inr : IsOpenEmbedding fun x : {x : Y // x ∉ N.carrier} =>
    (Quot.mk (Rel N p) (.inr ⟨x, fun h => x.2 (interior_subset h)⟩) : HausdorffDouble N p) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (continuous_inr.comp (continuous_subtype_val.subtype_mk _)))
    (fun x y h => Subtype.ext (congrArg proj h)) fun W hW => ?_
  have hW' := N.isClosed_carrier.isOpen_compl.isOpenMap_subtype_val W hW
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem ?_
    rintro n ⟨x, -, hx⟩
    have h : (x : Y) = n.1.2 := congrArg proj hx
    exact x.2 (h ▸ n.1.2.2)
  · convert hW'.preimage (continuous_subtype_val (p := (· ∈ (interior N.carrier)ᶜ))) using 1
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg proj h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by simp only [h]⟩⟩

/-- The open normal discs over the part of the cover that lies over the base of a local
trivialisation of the neighbourhood, in the normal coordinate of the trivialisation. -/
noncomputable def sheetDisc (e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract)
    (q : (p ⁻¹' e.baseSet) × ball (0 : ℂ) 1) : HausdorffDouble N p :=
  Quot.mk _ (.inl ⟨(q.1, e.toOpenPartialHomeomorph.symm
    (p q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩)), (e.proj_symm_apply' q.1.2).symm⟩)

/-- The open normal discs are locally a product. -/
theorem isOpenEmbedding_sheetDisc (hp : Continuous p)
    {e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract}
    (he : ∀ y ∈ e.source, ((y : Y) ∈ K ↔ ((e y).2 : ℂ) = 0) ∧
      ((y : Y) ∈ interior N.carrier ↔ ‖((e y).2 : ℂ)‖ < 1)) :
    IsOpenEmbedding (sheetDisc (p := p) e) := by
  let D := {n : DiskPullback N p // (n.1.2 : Y) ∈ interior N.carrier}
  let φ : (p ⁻¹' e.baseSet) × ball (0 : ℂ) 1 → D := fun q =>
    ⟨⟨(q.1, e.toOpenPartialHomeomorph.symm (p q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩)),
      (e.proj_symm_apply' q.1.2).symm⟩,
      (coe_symm_mem_iff q.1.2 he _).2.2 (mem_ball_zero_iff.1 q.2.2)⟩
  suffices h : IsOpenEmbedding φ from isOpenEmbedding_mk_inl.comp h
  have hD : Continuous fun n : D => n.1.1 := continuous_subtype_val.comp continuous_subtype_val
  let R : Set D := {n | p n.1.1.1 ∈ e.baseSet}
  have hR : IsOpen R := e.open_baseSet.preimage (hp.comp (continuous_fst.comp hD))
  have hs : ∀ n : R, n.1.1.1.2 ∈ e.source := fun n => e.mem_source.2 (n.1.1.2 ▸ n.2)
  let ψ : (p ⁻¹' e.baseSet) × ball (0 : ℂ) 1 ≃ₜ R :=
    { toFun := fun q => ⟨φ q, q.1.2⟩
      invFun := fun n => (⟨n.1.1.1.1, n.2⟩, ⟨(e n.1.1.1.2).2,
        mem_ball_zero_iff.2 ((he _ (hs n)).2.1 n.1.2)⟩)
      left_inv := fun q => Prod.ext rfl (Subtype.ext (congrArg (fun x => (x.2 : ℂ))
        (e.apply_symm_apply' q.1.2)))
      right_inv := fun n => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
        change e.toOpenPartialHomeomorph.symm (p n.1.1.1.1, (e n.1.1.1.2).2) = n.1.1.1.2
        rw [n.1.1.2]
        exact e.symm_apply_mk_proj (hs n)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_) _) _) _
        exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          (by fun_prop) fun q => e.mem_target.2 q.1.2
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp
          (hD.comp continuous_subtype_val)) _) (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp ?_)) _)
        exact e.toOpenPartialHomeomorph.continuousOn.comp_continuous (continuous_snd.comp
          (hD.comp continuous_subtype_val)) hs }
  exact hR.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding

end InstantonFloer.HausdorffDouble
