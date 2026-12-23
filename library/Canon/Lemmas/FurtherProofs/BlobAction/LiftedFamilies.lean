/-
Families of homeomorphisms lift to the parts of a manifold.
-/
import Canon.Lemmas.FurtherProofs.PLTopology.PartFibres
import Canon.Lemmas.StatementNotions.PLBlobs.Parts
import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Lifts of families of homeomorphisms

A part `p : D → X` of a manifold is locally embedded.  Therefore a piecewise-linear family of
homeomorphisms of `X` that starts at the identity and fixes the boundary points of `D` lifts to `D`.

## Main results

* `PLBlob.IsPart.exists_lift`: lifting families of injective maps.
* `PLBlob.IsPart.exists_isIsotopicToId`: the end of a family of homeomorphisms lifts to a
  homeomorphism that is isotopic to the identity.
-/

open CategoryTheory Filter Opposite Set Simplicial Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- Near each point, nothing is glued. -/
theorem Gluing.exists_injOn {X W : Manifold (k + 1)} (g : Gluing X W) (x : X) :
    ∃ U ∈ 𝓝 x, InjOn g.proj U := by
  have hc (f : g.seam → X.boundary) (f' : g.seam → X.boundary) (hf : IsPL f) (hf' : IsPL f') :
      IsClosed (range fun s => (X.incl (f s), X.incl (f' s))) :=
    (isCompact_range ((X.isPL_incl.comp hf).continuous.prodMk
      (X.isPL_incl.comp hf').continuous)).isClosed
  have hne (s : g.seam) : X.incl (g.fst s) ≠ X.incl (g.snd s) := fun h =>
    disjoint_left.1 g.disjoint_range (mem_range_self s) ⟨s, (X.incl_injective h).symm⟩
  obtain ⟨U, hU, hxU, h⟩ := exists_nhds_square (x := x) (((hc _ _ g.isPL_fst g.isPL_snd).union
    (hc _ _ g.isPL_snd g.isPL_fst)).isOpen_compl.mem_nhds (by
      rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      exacts [hne s ((congrArg Prod.fst hs).trans (congrArg Prod.snd hs).symm),
        hne s ((congrArg Prod.snd hs).trans (congrArg Prod.fst hs).symm)]))
  refine ⟨U, hU.mem_nhds hxU, fun y hy z hz hyz => ?_⟩
  obtain rfl | ⟨s, hs⟩ := (g.proj_eq_iff y z).1 hyz
  · rfl
  · refine (h (mk_mem_prod hy hz) ?_).elim
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
    exacts [.inl (mem_range_self s), .inr (mem_range_self s)]

theorem GluingSequence.exists_injOn {X W : Manifold k} (h : GluingSequence X W) (x : X) :
    ∃ U ∈ 𝓝 x, InjOn h.proj U := by
  induction h with
  | homeo e => exact ⟨univ, univ_mem, (EquivLike.injective e).injOn⟩
  | glue g h ih =>
    obtain ⟨U, hU, hg⟩ := g.exists_injOn x
    obtain ⟨V, hV, hh⟩ := ih (g.proj x)
    exact ⟨U ∩ g.proj ⁻¹' V, inter_mem hU (g.isPL_proj.continuous.continuousAt hV),
      fun y hy z hz hyz => hg hy.1 hz.1 (hh hy.2 hz.2 hyz)⟩

namespace IsPart

/-- A part is locally embedded. -/
theorem exists_injOn {D W : Manifold k} {p : D → W} (hp : IsPart p) (x : D) :
    ∃ U ∈ 𝓝 x, InjOn p U := by
  obtain ⟨M, h, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  obtain ⟨U, hU, h⟩ := c.rest.exists_injOn (c.i x)
  exact ⟨c.i ⁻¹' U, c.isSum.isPL_left.continuous.continuousAt hU, fun y hy z hz hyz =>
    c.isSum.injective_left (h hy hz (by rw [c.rest_i, c.rest_i, hyz]))⟩

/-- Finitely many affine maps take the points of the manifold to those of the part over them. -/
theorem exists_finset {D W : Manifold k} {p : D → W} (hp : IsPart p) :
    ∃ B : Finset ((Fin W.ambientDim → ℝ) →ᵃ[ℝ] Fin D.ambientDim → ℝ),
      ∀ y : D, ∃ b ∈ B, (y : Fin D.ambientDim → ℝ) = b (p y) := by
  classical
  have hcube : (interior (cube k)).Nonempty := by
    rw [cube, ← pi_univ_Icc, interior_pi_set finite_univ]
    exact univ_pi_nonempty_iff.2 fun i => by simp
  have h (x : D) : ∃ U ∈ 𝓝 x, ∃ B : Finset ((Fin W.ambientDim → ℝ) →ᵃ[ℝ] Fin D.ambientDim → ℝ),
      ∀ y : D, y ∈ U → ∃ b ∈ B, (y : Fin D.ambientDim → ℝ) = b (p y) := by
    obtain ⟨U, hU, hpU⟩ := hp.exists_injOn x
    obtain ⟨C, hC, hCx, ⟨e⟩⟩ := (D.isLocallyCube x x.2).exists_subset x.2
      (mem_nhds_subtype_iff_nhdsWithin.1 hU)
    have hCD : C ⊆ D.carrier := fun y hy => (hC hy).1
    have hCU (y : C) : inclusion hCD y ∈ U := by
      obtain ⟨z, hz, hzy⟩ := (hC y.2).2
      exact (Subtype.ext hzy : z = inclusion hCD y) ▸ hz
    have he : IsPL (inclusion hCD ∘ e.symm) := (isPL_inclusion hCD).comp e.symm.isPL
    obtain ⟨B, hB⟩ := exists_finset_of_eq_imp_eq (convex_Icc 0 1) hcube isCompact_Icc
      (hp.isPL.comp he) he fun y z hyz => hpU (hCU _) (hCU _) hyz
    refine ⟨Subtype.val ⁻¹' C, preimage_coe_mem_nhds_subtype.2 hCx, B, fun y hy => ?_⟩
    have := hB (e ⟨y, hy⟩)
    simpa using this
  choose U hU B hB using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨t.biUnion B, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  obtain ⟨b, hb, h⟩ := hB x y hy
  exact ⟨b, Finset.mem_biUnion.2 ⟨x, hx, hb⟩, h⟩

variable {D X : Manifold (k + 1)} {p : D → X} (hp : IsPart p)
include hp

/-- A lift of a continuous map is continuous where it is unique. -/
theorem continuousAt_lift {Z : Type*} [TopologicalSpace Z] {f : Z → D} {z : Z}
    (hf : ContinuousAt (p ∘ f) z) (hz : f z ∉ D.rim) : ContinuousAt f z := by
  refine continuousAt_def.2 fun U hU => ?_
  obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 hU
  have hc : IsClosed (p '' Vᶜ) := (hV.isClosed_compl.isCompact.image hp.isPL.continuous).isClosed
  filter_upwards [hf (hc.isOpen_compl.mem_nhds fun ⟨y, hy, h⟩ =>
    hy (hp.eq_of_apply_eq hz h.symm ▸ hzV))] with y hy
  by_contra h
  exact hy ⟨f y, fun h' => h (hVU h'), rfl⟩

/-- **Lifts of families.**  A family of injective maps that starts at the identity and fixes the
boundary points of a part lifts to the part. -/
theorem exists_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set E}
    [CompactSpace T] [PreconnectedSpace T] {F : T → X → X} (t₀ : T) (hF : IsPLFamily F)
    (hi : ∀ t, (F t).Injective) (h0 : ∀ x, F t₀ x = x)
    (hr : ∀ t, ∀ y ∈ D.rim, F t (p y) = p y) :
    ∃ h : T → D → D, IsPLFamily h ∧ (∀ t y, p (h t y) = F t (p y)) ∧
      (∀ t, ∀ y ∈ D.rim, h t y = y) ∧ ∀ y, h t₀ y = y := by
  classical
  have hc : Continuous fun z : T × X => F z.1 z.2 :=
    (IsPL.continuous hF).comp
      (f := fun z : T × X => (⟨(z.1, z.2), z.1.2, z.2.2⟩ : (T ×ˢ X.carrier : Set _))) (by fun_prop)
  have hcp : Continuous fun z : T × D => F z.1 (p z.2) :=
    hc.comp (continuous_fst.prodMk (hp.isPL.continuous.comp continuous_snd))
  -- interior points move in the interior
  have key (t) {y z : D} (hy : y ∉ D.rim) (hz : p z = F t (p y)) : z ∉ D.rim := fun hz' =>
    hy (hp.eq_of_apply_eq hy (hi t ((hr t z hz').trans hz)).symm ▸ hz')
  have hex (t) (y : D) (hy : y ∉ D.rim) : F t (p y) ∈ range p := by
    have hcy : Continuous fun t => F t (p y) := hc.comp (continuous_id.prodMk continuous_const)
    have h : (fun t => F t (p y)) ⁻¹' interior (range p) = (fun t => F t (p y)) ⁻¹' range p := by
      refine (preimage_mono interior_subset).antisymm fun s ⟨z, hz⟩ => ?_
      have := hp.notMem_closure (key s hy hz)
      rwa [closure_compl, notMem_compl_iff, hz] at this
    have : IsClopen ((fun t => F t (p y)) ⁻¹' range p) :=
      ⟨(isCompact_range hp.isPL.continuous).isClosed.preimage hcy, h ▸ isOpen_interior.preimage hcy⟩
    exact (this.eq_univ ⟨t₀, y, (h0 _).symm⟩).ge (mem_univ t)
  choose! h hh using hex
  let H (t : T) (y : D) : D := if y ∈ D.rim then y else h t y
  have hH (t y) : p (H t y) = F t (p y) := by
    by_cases hy : y ∈ D.rim
    · exact (congrArg p (if_pos hy)).trans (hr t y hy).symm
    · exact (congrArg p (if_neg hy)).trans (hh t y hy)
  have hHr (t) {y} (hy : y ∈ D.rim) : H t y = y := if_pos hy
  have hH' (t) {y} (hy : y ∉ D.rim) : H t y ∉ D.rim := key t hy (hH t y)
  have hH0 (y) : H t₀ y = y := by
    by_cases hy : y ∈ D.rim
    exacts [hHr t₀ hy, (hp.eq_of_apply_eq hy ((hH t₀ y).trans (h0 _)).symm).symm]
  have hHc : Continuous fun z : T × D => H z.1 z.2 := by
    have hint (t) {y : D} (hy : y ∉ D.rim) : ContinuousAt (fun z : T × D => H z.1 z.2) (t, y) :=
      hp.continuousAt_lift (by simpa only [Function.comp_def, hH] using hcp.continuousAt) (hH' t hy)
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases hy : y ∈ D.rim
    swap
    · exact hint t hy
    refine continuousAt_def.2 fun U hU => ?_
    replace hU : U ∈ 𝓝 y := hHr t hy ▸ hU
    obtain ⟨W, hW, hpW⟩ := hp.exists_injOn y
    obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU hW)
    have hyV : y ∈ interior V := mem_interior_iff_mem_nhds.2 hV
    have hfr : frontier (interior V) ⊆ V \ interior V :=
      isOpen_interior.frontier_eq.subset.trans
        (sdiff_subset_sdiff_left (closure_minimal interior_subset hVc))
    have hK : IsClosed (p '' frontier (interior V)) :=
      (isClosed_frontier.isCompact.image hp.isPL.continuous).isClosed
    -- the paths of points near `y` do not meet the frontier
    have hO := isClosedMap_snd_of_compactSpace _ (hK.preimage hcp)
    have hyO : y ∉ Prod.snd '' ((fun z : T × D => F z.1 (p z.2)) ⁻¹'
        (p '' frontier (interior V))) := by
      rintro ⟨⟨s, _⟩, ⟨z, hz, hzy⟩, rfl⟩
      have := hpW (hVU (hfr hz).1).2 (mem_of_mem_nhds hW) (hzy.trans (hr s _ hy))
      exact (hfr hz).2 (this ▸ hyV)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (inter_mem (isOpen_interior.mem_nhds hyV) (hO.isOpen_compl.mem_nhds hyO))] with ⟨s, z⟩ hz
    have hγ : Continuous fun s => H s z := by
      by_cases hz' : z ∈ D.rim
      · simpa only [hHr _ hz'] using continuous_const
      · exact continuous_iff_continuousAt.2 fun s =>
          (hint s hz').comp (f := fun s => (s, z)) (by fun_prop)
    have hcl : frontier ((fun s => H s z) ⁻¹' interior V) = ∅ :=
      subset_eq_empty (hγ.frontier_preimage_subset _) <| eq_empty_of_forall_notMem fun s hs =>
        hz.2 ⟨(s, z), ⟨_, hs, hH s z⟩, rfl⟩
    obtain h' | h' := frontier_eq_empty_iff.1 hcl
    · have ht₀ : H t₀ z ∈ interior V := (hH0 z).symm ▸ hz.1
      exact (notMem_empty t₀ (h'.subset ht₀)).elim
    · exact (hVU (interior_subset (h'.ge (mem_univ s)))).1
  refine ⟨H, isPL_iff.2 ⟨?_, fun x => ?_⟩, hH, fun t y hy => hHr t hy, hH0⟩
  · exact hHc.comp (f := fun z : (T ×ˢ D.carrier : Set _) =>
      ((⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩) : T × D)) (by fun_prop)
  · obtain ⟨A, hA⟩ := (hF.comp hp.isPL.isPLFamily).exists_finset
      ((isCompact_iff_compactSpace.2 inferInstance).prod D.isCompact)
    obtain ⟨B, hB⟩ := hp.exists_finset
    refine ⟨univ, univ_mem, Finset.image₂ (fun b a => b.comp a) B A, fun z _ => ?_⟩
    obtain ⟨a, ha, hza⟩ := hA z
    obtain ⟨b, hb, hzb⟩ := hB (H ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩)
    refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, hzb.trans ?_⟩
    rw [hH]
    exact congrArg b hza

open homeoGroup in
/-- The end of a family of homeomorphisms that starts at the identity and fixes the boundary points
of a part lifts to a homeomorphism of the part that is isotopic to the identity. -/
theorem exists_isIsotopicToId (f : (homeoGroup X) _⦋1⦌)
    (h0 : ∀ x, member f (stdSimplex.vertex 0) x = x)
    (hr : ∀ t, ∀ y ∈ D.rim, member f t (p y) = p y) :
    ∃ e : D.Homeo D, IsIsotopicToId e ∧ ∀ y, p (e y) = member f (stdSimplex.vertex 1) (p y) := by
  have hmem (i : Fin 2) : Pi.single i (1 : ℝ) ∈ stdSimplex ℝ (Fin 2) :=
    (stdSimplex.vertex (S := ℝ) i).2
  let θ (t : Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin 2) :=
    ⟨AffineMap.lineMap (Pi.single 0 1) (Pi.single 1 1) t.1,
      (convex_stdSimplex ℝ (Fin 2)).lineMap_mem (hmem 0) (hmem 1) t.2⟩
  have hθ : IsPL θ := isPL_of_affine (by fun_prop)
    (AffineMap.lineMap (Pi.single 0 1) (Pi.single 1 1)) fun _ => rfl
  have hθ0 : θ 0 = stdSimplex.vertex 0 := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  have hθ1 : θ 1 = stdSimplex.vertex 1 := Subtype.ext (AffineMap.lineMap_apply_one _ _)
  obtain ⟨h, hh, hph, hhr, hh0⟩ := hp.exists_lift (0 : Icc (0 : ℝ) 1)
    ((isPLFamily_member f).comp_param hθ) (fun t => (member f (θ t)).injective)
    (fun x => by rw [hθ0]; exact h0 x) fun t => hr (θ t)
  obtain ⟨h', hh', hph', hhr', -⟩ := hp.exists_lift (0 : Icc (0 : ℝ) 1)
    ((isPLFamily_member_symm f).comp_param hθ) (fun t => (member f (θ t)).symm.injective)
    (fun x => by rw [hθ0]; exact (member f _).symm_apply_eq.2 (h0 x).symm)
    fun t y hy => (member f (θ t)).symm_apply_eq.2 (hr (θ t) y hy).symm
  have inv {h h' : Icc (0 : ℝ) 1 → D → D} (hhr : ∀ t, ∀ y ∈ D.rim, h t y = y)
      (hhr' : ∀ t, ∀ y ∈ D.rim, h' t y = y) (t) (H : ∀ y, p (h' t (h t y)) = p y) (y) :
      h' t (h t y) = y := by
    by_cases hy : y ∈ D.rim
    · rw [hhr t y hy, hhr' t y hy]
    · exact (hp.eq_of_apply_eq hy (H y).symm).symm
  let H (t : Icc (0 : ℝ) 1) : D.Homeo D :=
    { toFun := h t
      invFun := h' t
      left_inv := inv hhr hhr' t fun y => by
        rw [hph', hph]
        exact (member f (θ t)).symm_apply_apply _
      right_inv := inv hhr' hhr t fun y => by
        rw [hph, hph']
        exact (member f (θ t)).apply_symm_apply _
      continuous_toFun := (hh.isPL t).continuous
      continuous_invFun := (hh'.isPL t).continuous
      isPL_toFun := hh.isPL t
      isPL_invFun := hh'.isPL t }
  exact ⟨H 1, ⟨H, IsPL.comp hh (isPL_prod_snd.prodMk isPL_prod_fst), hh0, fun _ => rfl, hhr⟩,
    fun y => (hph 1 y).trans (by rw [hθ1])⟩

end IsPart

end PLBlob

end
