import Canon.Lemmas.FurtherNotions.EmptyColouredBoundary

/-!
# Families of bordisms with coloured boundary with an empty member

A family of bordisms with coloured boundary with an empty member has no point over an interval, so
over a compact set of parameters it is compact.  It is submersive over the simplex, so the
parameters with a non-empty member form an open and closed set.  Hence the family is empty.

## Main results

* `HigherBord.PBordSimplex.inter_halfSpace_eq_empty_of_between`: the part in the half-space.
* `HigherBord.StableBdryTuple.spatial_eq_empty_iff_of_any`: a family is empty exactly when a
  pullback of it is.
* `HigherBord.PBordStrBdryGamma.eq_empty_iff_of_joined`: being empty is constant on path components.
-/

open Filter Topology Bundle CategoryTheory Opposite Simplicial HigherCat

namespace HigherBord

variable {r n d l l' m : ℕ} {k : Fin d → ℕ}

/-- The points of the family of boxes that lie over a compact set of parameters, and between the
first and the last interval in every direction, form a compact set. -/
theorem isCompact_setOf_forall_between (I : ∀ i : Fin d, IntSimplex (k i) l)
    {N : Set (ExtSimplex l)} (hN : IsCompact N) :
    IsCompact {p : (Fin d → ℝ) × ExtSimplex l | p.2 ∈ N ∧
      ∀ i, (I i).b 0 p.2 ≤ p.1 i ∧ p.1 i ≤ (I i).a (Fin.last (k i)) p.2} := by
  have ha i := (I i).continuous_a (Fin.last (k i))
  have hb i := (I i).continuous_b 0
  let fill : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l := fun z =>
    (fun i => (1 - z.1 i) * (I i).b 0 z.2 + z.1 i * (I i).a (Fin.last (k i)) z.2, z.2)
  have hfill : Continuous fill := by fun_prop
  refine (((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hN).image
    hfill).of_isClosed_subset ?_ fun p hp => ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (hN.isClosed.preimage continuous_snd).inter (isClosed_iInter fun i =>
      (isClosed_le ((hb i).comp continuous_snd) ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst) ((ha i).comp continuous_snd)))
  · have hθ i : ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) * (I i).b 0 p.2 + θ * (I i).a (Fin.last (k i)) p.2 = p.1 i := by
      obtain ⟨θ, hθ, he⟩ := (segment_eq_image ℝ ((I i).b 0 p.2)
        ((I i).a (Fin.last (k i)) p.2)).subset
          ((segment_eq_Icc ((hp.2 i).1.trans (hp.2 i).2)).symm.subset (hp.2 i))
      exact ⟨θ, hθ, he⟩
    choose θ hθ hθe using hθ
    exact ⟨(θ, p.2), ⟨fun i _ => hθ i, hp.1⟩, Prod.ext (funext hθe) rfl⟩

/-- Let the part in the half-space of a family of bordisms that crosses the wall transversally avoid
the first and the last interval in every direction.  It is empty as soon as it has no point over
some parameter. -/
theorem PBordSimplex.inter_halfSpace_eq_empty_of_between (σ : PBordSimplex r n d k l)
    (hout : ∀ x ∈ σ.M ∩ {x | 0 ≤ firstCoord r x.1}, ∀ i,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2)
    (htr : ∀ x ∈ σ.M, firstCoord r x.1 = 0 → ∃ v ∈ verticalSpace σ.M x, firstCoord r v.1 ≠ 0)
    {s : ExtSimplex l} (hs : ∀ x ∈ σ.M ∩ {x | 0 ≤ firstCoord r x.1}, x.2.2 ≠ s) :
    σ.M ∩ {x | 0 ≤ firstCoord r x.1} = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hD (q q' : ExtSimplex l) : q.1 - q'.1 ∈ simplexDirection l := by
    rw [mem_simplexDirection]
    change ∑ j, (q.1 j - q'.1 j) = 0
    rw [Finset.sum_sub_distrib, q.2, q'.2, sub_self]
  have hsub : Prod.snd '' boxFamily σ.I ⊆
      (fun x : Total r d l => x.2.2) '' (σ.M ∩ {x | 0 ≤ firstCoord r x.1}) := by
    refine ((isPreconnected_boxFamily σ.I).image _
      continuous_snd.continuousOn).subset_of_closure_inter_subset ?_
      ⟨x.2.2, ⟨x.2, σ.subset_box x hx.1, rfl⟩, x, hx, rfl⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
      have hsub := σ.submersion x hx
      let φ : Ambient r d l →ₗ[ℝ] ℝ := (firstCoord r).comp (LinearMap.fst ℝ _ _)
      obtain h0 | h0 := (show 0 ≤ firstCoord r x.1 from h0).lt_or_eq
      · have hW : {e : Ambient r d l | 0 < φ e} ∈ 𝓝 x.toAmbient :=
          (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h0
        filter_upwards [(continuous_subtype_val.tendsto x.2.2).eventually
          (hsub.eventually_exists_eq (by rintro _ ⟨y, -, rfl⟩; exact hD y.2.2 x.2.2) hW)] with q hq
        obtain ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, hyq⟩ := hq (hD q x.2.2)
        have hy0 : 0 < firstCoord r y.1 := hy0
        exact ⟨y, ⟨hy, hy0.le⟩, Subtype.ext hyq⟩
      · obtain ⟨v, hv, hv0⟩ := htr x hx h0.symm
        have hsub' := hsub.prod_functional φ hv rfl hv0
        have hc : Continuous fun q : ExtSimplex l => (q.1, (0 : ℝ)) :=
          continuous_subtype_val.prodMk continuous_const
        have hx' : (x.2.2.1, (0 : ℝ)) = (simplexProj r d l).prod φ x.toAmbient := Prod.ext rfl h0
        filter_upwards [(hc.tendsto x.2.2).eventually (hx' ▸ hsub'.eventually_exists_eq
          (by rintro _ ⟨y, -, rfl⟩; exact ⟨hD y.2.2 x.2.2, trivial⟩) Filter.univ_mem)] with q hq
        obtain ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, hyq⟩ := hq (hx' ▸ ⟨hD q x.2.2, trivial⟩)
        exact ⟨y, ⟨hy, (congrArg (fun e => e.2) hyq).ge⟩,
          Subtype.ext (congrArg (fun e => e.1) hyq)⟩
    · rintro q ⟨hq, -⟩
      obtain ⟨u, hu, huq⟩ := mem_closure_iff_seq_limit.1 hq
      have hcl := (((σ.proper _ (fun p hp i => ?_)
        (isCompact_setOf_forall_between σ.I huq.isCompact_insert_range)).inter_right
          (isClosed_setOf_firstCoord_nonneg r d l)).image
            (continuous_snd.comp continuous_snd)).isClosed
      · obtain ⟨y, ⟨⟨hy, -⟩, hy0⟩, hyq⟩ := hcl.mem_of_tendsto huq (.of_forall fun j => by
          obtain ⟨x, hx, hxu⟩ := hu j
          exact ⟨x, ⟨⟨hx.1, Or.inr ⟨j, hxu.symm⟩, hout x hx⟩, hx.2⟩, hxu⟩)
        exact ⟨y, ⟨hy, hy0⟩, hyq⟩
      · exact ⟨((σ.I i).lt 0 _).trans_le (hp.2 i).1, (hp.2 i).2.trans_lt ((σ.I i).lt _ _)⟩
  have hbox : ((fun i => ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2, s) :
      (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := fun i => by
    have hab : (σ.I i).a 0 s < (σ.I i).b (Fin.last (k i)) s :=
      ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)
    change (σ.I i).a 0 s < ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 ∧
      ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 < (σ.I i).b (Fin.last (k i)) s
    constructor <;> linarith
  obtain ⟨y, hy, hys⟩ := hsub ⟨_, hbox, rfl⟩
  exact hs y hy hys

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **A family with an empty member is empty**, for the bordisms with coloured boundary. -/
theorem StableBdryTuple.eq_empty_of_spatial_of_any (p : StableBdryTuple F E n d m k l) {β : Fin m}
    (f : Fin (l' + 1) → Fin (l + 1)) (h : (p.spatial f).1.2 β = ∅) : p.1.2 β = ∅ := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr β
  have h0 (v : Fin r → ℝ) : extendZero r v 0 = firstCoord r v := by
    unfold extendZero firstCoord
    split_ifs <;> rfl
  have hmem (x) (hx : x ∈ σ.M) : (((x.toInf, (extendZero r 0, 0)),
      σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) : GraphInf F E d l) ∈ q.1.2 β :=
    hσG ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  have hmem' (x) (hx : x ∈ σ.M) (h : 0 ≤ firstCoord r x.1) :
      (((x.toInf, (extendZero r 0, 0)), σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) :
        GraphInf F E d l) ∈ p.1.2 β := (hG β).superset ⟨hmem x hx, h.trans_eq (h0 x.1).symm⟩
  have hempty := σ.inter_halfSpace_eq_empty_of_between (s := ExtSimplex.map f (ExtSimplex.vertex 0))
    (fun x hx i => ?_) (fun x hx hx0 => ?_) (fun x hx hxs => ?_)
  · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hz, hz0⟩ := (hG β).subset hz
    obtain ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩ := hσG.superset hz
    exact Set.eq_empty_iff_forall_notMem.1 hempty y ⟨hy, hz0.trans_eq (h0 y.1)⟩
  · have hb := p.subset_box β (hmem' x hx.1 hx.2) i
    have hn j := p.forall_notMem_of_spatial f h i j (hmem' x hx.1 hx.2)
    rw [hσI, hI]
    exact ⟨not_lt.1 fun h => hn 0 ⟨hb.1, h⟩, not_lt.1 fun h => hn (Fin.last _) ⟨h, hb.2⟩⟩
  · obtain ⟨z, hz, hzx, hz0⟩ := (htr β).1 _ (hmem x hx) ((h0 x.1).trans hx0)
    obtain ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩ := hσG.superset hz
    obtain rfl : y = x := Total.toInf_injective hzx
    exact ⟨w, hw, (h0 w.1).symm.trans_ne hz0⟩
  · refine Set.eq_empty_iff_forall_notMem.1 h
      (((extendZero r x.1, x.2.1, ExtSimplex.vertex 0), (extendZero r 0, 0)),
        σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) ?_
    have hm : GraphInf.map f (((extendZero r x.1, x.2.1, ExtSimplex.vertex 0), (extendZero r 0, 0)),
        σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) = ((x.toInf, (extendZero r 0, 0)),
          σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hxs.symm)) rfl) rfl
    change GraphInf.map f _ ∈ p.1.2 β
    rw [hm]
    exact hmem' x hx.1 hx.2

/-- An entry of a family of tuples of bordisms with coloured boundary is empty exactly when a
pullback of it is. -/
theorem StableBdryTuple.spatial_eq_empty_iff_of_any (p : StableBdryTuple F E n d m k l) (β : Fin m)
    (f : Fin (l' + 1) → Fin (l + 1)) : (p.spatial f).1.2 β = ∅ ↔ p.1.2 β = ∅ :=
  ⟨p.eq_empty_of_spatial_of_any f, fun h => (congrArg (GraphInf.map f ⁻¹' ·) h).trans rfl⟩

/-- **Being empty is constant on the path components** of the bordisms with coloured boundary. -/
theorem PBordStrBdryGamma.eq_empty_iff_of_joined {m : SegalGamma} {K : Fin d → SimplexCategory}
    {p q : (((PBordStrBdryGamma F E n d).obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) (β : Fin m) : p.1.2 β = ∅ ↔ q.1.2 β = ∅ := by
  induction (SSet.π₀.mk_eq_mk_iff _ _).1 h with
  | rel u u' e =>
    obtain ⟨e⟩ := e
    have h0 : (((PBordStrBdryGamma F E n d).obj m).obj (op K)).map (SimplexCategory.δ 1).op e.edge =
      u := e.src_eq
    have h1 : (((PBordStrBdryGamma F E n d).obj m).obj (op K)).map (SimplexCategory.δ 0).op e.edge =
      u' := e.tgt_eq
    exact ((iff_of_eq (congrArg (fun x => x.1.2 β = ∅) h0)).symm.trans
      ((StableBdryTuple.spatial_eq_empty_iff_of_any e.edge β _).trans
        (StableBdryTuple.spatial_eq_empty_iff_of_any e.edge β _).symm)).trans
          (iff_of_eq (congrArg (fun x => x.1.2 β = ∅) h1))
  | refl u => exact Iff.rfl
  | symm u u' _ ih => exact (ih h.symm).symm
  | trans u u' u'' h1 h2 ih1 ih2 =>
    exact (ih1 ((SSet.π₀.mk_eq_mk_iff _ _).2 h1)).trans (ih2 ((SSet.π₀.mk_eq_mk_iff _ _).2 h2))

end HigherBord
