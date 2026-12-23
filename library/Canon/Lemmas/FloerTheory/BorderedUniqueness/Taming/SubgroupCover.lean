/-
The covering space of a subgroup of the fundamental group.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.Topology.Covering.Quotient

/-!
# The covering of a subgroup

The orbits of a subgroup in a quotient covering cover the base: over a small open set there is one
sheet for each coset.  Applied to the universal covering this gives, for each subgroup of the
fundamental group, a covering in which exactly the classes in the subgroup fix a chosen point.

## Main results

* `FloerTheory.BorderedUniqueness.isCoveringMap_of_orbits`: the covering by orbits.
* `FloerTheory.BorderedUniqueness.exists_pathConnectedSpace_isCoveringMap`: the covering of a
  subgroup.
-/

open Set Topology Function

universe u

namespace FloerTheory.BorderedUniqueness

variable {E X Y G : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G E] {p : E → X} {q : E → Y} {π : Y → X}

/-- The orbits of a subgroup in a quotient covering form a covering of the base. -/
theorem isCoveringMap_of_orbits (hp : IsQuotientCoveringMap p G) {H : Subgroup G}
    (hq : IsOpenQuotientMap q) (hqH : ∀ {a b}, q a = q b ↔ a ∈ MulAction.orbit H b)
    (hπq : ∀ a, π (q a) = p a) : IsCoveringMap π := by
  have := hp.toContinuousConstSMul
  have hfree := hp.isCancelSMul
  have hπ : Continuous π :=
    hq.isQuotientMap.continuous_iff.2 ((funext hπq : π ∘ q = p) ▸ hp.isCoveringMap.continuous)
  intro x
  obtain ⟨e, rfl⟩ := hp.surjective x
  obtain ⟨N, hN, hdisj⟩ := hp.disjoint e
  obtain ⟨U, hUN, hU, heU⟩ := mem_nhds_iff.1 hN
  have hinj : ∀ u ∈ U, ∀ v ∈ U, ∀ g : G, g • u = v → g = 1 := fun u hu v hv g h =>
    hdisj g ⟨v, ⟨u, hUN hu, h⟩, hUN hv⟩
  have hpU : InjOn p U := fun u hu v hv h => by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h
    change g • v = u at hg
    rw [hinj v hv u hu g hg, one_smul] at hg
    exact hg.symm
  have hV : IsOpen (p '' U) := hp.isCoveringMap.isOpenMap U hU
  have hpemb : IsOpenEmbedding (U.domRestrict p) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hp.isCoveringMap.continuous.comp continuous_subtype_val) hpU.injective
      (hp.isCoveringMap.isOpenMap.comp hU.isOpenMap_subtype_val)
  let s : U ≃ₜ ↥(p '' U) :=
    hpemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict p U))
  let J := Quotient (QuotientGroup.rightRel H)
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let sheet : ↥(p '' U) × J → π ⁻¹' (p '' U) := fun w => ⟨q (w.2.out • (s.symm w.1 : E)), by
    show π _ ∈ p '' U
    rw [hπq, hp.map_smul]
    exact mem_image_of_mem p (s.symm w.1).2⟩
  have hsheet : ∀ w, π (sheet w) = w.1 := fun w => by
    show π (q _) = _
    rw [hπq, hp.map_smul]
    exact congrArg Subtype.val (s.apply_symm_apply w.1)
  have hbij : Bijective sheet := by
    refine ⟨fun ⟨v, j⟩ ⟨v', j'⟩ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain rfl : v = v' := Subtype.ext <| by
        have := congrArg (fun z : π ⁻¹' (p '' U) => π z) h
        rwa [hsheet, hsheet] at this
      obtain ⟨k, hk⟩ := hqH.1 (congrArg Subtype.val h)
      change (k : G) • j'.out • (s.symm v : E) = j.out • (s.symm v : E) at hk
      rw [smul_smul] at hk
      have hjk : (k : G) * j'.out = j.out := hfree.right_cancel _ _ _ hk
      refine Prod.ext rfl ?_
      rw [← Quotient.out_eq j, ← Quotient.out_eq j', ← hjk]
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
    · obtain ⟨a, rfl⟩ := hq.surjective y
      obtain ⟨u, hu, hua⟩ : p a ∈ p '' U := hπq a ▸ hy
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hua.symm
      refine ⟨(s ⟨u, hu⟩, Quotient.mk _ g), Subtype.ext ?_⟩
      show q (_ • (s.symm (s ⟨u, hu⟩) : E)) = q (g • u)
      rw [s.symm_apply_apply]
      have hr := QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq
        (Quotient.mk (QuotientGroup.rightRel H) g)))
      refine hqH.2 ⟨⟨_, inv_mem hr⟩, ?_⟩
      show ((g * (Quotient.mk (QuotientGroup.rightRel H) g).out⁻¹)⁻¹ : G) • g • u = _
      rw [smul_smul]
      simp
  have hcont : Continuous sheet := Continuous.subtype_mk (continuous_prod_of_discrete_right.2
    fun j : J => hq.continuous.comp ((continuous_const_smul j.out).comp
      (continuous_subtype_val.comp s.symm.continuous))) _
  have hVπ : IsOpen (π ⁻¹' (p '' U)) := hV.preimage hπ
  have hopen : IsOpenMap sheet := by
    intro W hW
    rw [hVπ.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
    have : (fun w => (sheet w : Y)) '' W = ⋃ j : J, q '' ((fun u => j.out • u) ''
        (Subtype.val '' (s.symm '' ((fun v => (v, j)) ⁻¹' W)))) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨v, j⟩, hw, rfl⟩
        exact ⟨j, _, ⟨_, ⟨_, ⟨v, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨j, _, ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(v, j), hv, rfl⟩
    rw [this]
    exact isOpen_iUnion fun j => hq.isOpenMap _ ((Homeomorph.smul j.out).isOpenMap _
      (hU.isOpenMap_subtype_val _ (s.symm.isOpenMap _ (hW.preimage (by fun_prop)))))
  let H' := (Equiv.ofBijective sheet hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
    ⟨inferInstance, p '' U, mem_image_of_mem p heU, hV, hVπ, H'.symm, fun y => ?_⟩
  have h := hsheet (H'.symm y)
  rw [show sheet (H'.symm y) = y from H'.apply_symm_apply y] at h
  exact h.symm

/-- **The covering of a subgroup.**  It is path-connected, and exactly the classes in `H` fix the
chosen point. -/
theorem exists_pathConnectedSpace_isCoveringMap {W : Type u} [TopologicalSpace W]
    [PathConnectedSpace W] [LocallyPathConnectedSpace W] (hW : SemilocallySimplyConnected W)
    (x : W) (H : Subgroup (FundamentalGroup W x)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : PathConnectedSpace Y) (π : Y → W)
      (hπ : IsCoveringMap π) (e : π ⁻¹' {x}), ∀ γ, hπ.monodromy γ e = e ↔ γ ∈ H := by
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup W x)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup W x)).toMonoidHom hW
  have := hp.toContinuousConstSMul
  let π : MulAction.orbitRel.Quotient H.op E → W := Quotient.lift p fun a b h => by
    obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.1 h
    change (k : (FundamentalGroup W x)ᵐᵒᵖ) • b = a at hk
    rw [← hk, hp.map_smul]
  let q : E → MulAction.orbitRel.Quotient H.op E := Quotient.mk _
  have : ContinuousConstSMul H.op E :=
    ⟨fun k => continuous_const_smul (k : (FundamentalGroup W x)ᵐᵒᵖ)⟩
  have hqo : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have hqH : ∀ {a b}, q a = q b ↔ a ∈ MulAction.orbit H.op b :=
    fun {a b} => Quotient.eq''.trans MulAction.orbitRel_apply
  have hπ : IsCoveringMap π := isCoveringMap_of_orbits hp hqo hqH fun a => rfl
  have := hp.simplyConnectedSpace_of_bijective e
    (he ▸ (MulEquiv.opOp (FundamentalGroup W x)).bijective)
  refine ⟨_, inferInstance, hqo.surjective.pathConnectedSpace hqo.continuous, π, hπ, ⟨q e, e.2⟩,
    fun γ => ?_⟩
  -- the lift to the orbits is the image of the lift
  have hmono : ∀ δ : Path.Homotopic.Quotient x x,
      (hπ.monodromy δ ⟨q e, e.2⟩ : MulAction.orbitRel.Quotient H.op E) =
      q (hp.isCoveringMap.monodromy δ e) := fun δ => by
    induction δ using Path.Homotopic.Quotient.ind with
    | mk c =>
      show hπ.liftPath c (q e) _ 1 = q (hp.isCoveringMap.liftPath c e _ 1)
      rw [← show (ContinuousMap.mk q hqo.continuous).comp (hp.isCoveringMap.liftPath c e
          (c.source.trans e.2.symm)) = hπ.liftPath c (q e) _ from
        (hπ.eq_liftPath_iff' _).2 ⟨hp.isCoveringMap.liftPath_lifts c e _,
          congrArg q (hp.isCoveringMap.liftPath_zero c e _)⟩]
      rfl
  rw [← Subtype.val_inj, hmono, ← hp.unop_fundamentalGroupToMulOpposite_smul, he]
  let g : (FundamentalGroup W x)ᵐᵒᵖ := MulOpposite.op γ
  show q (g • (e : E)) = q e ↔ _
  rw [hqH]
  constructor
  · rintro ⟨k, hk⟩
    change (k : (FundamentalGroup W x)ᵐᵒᵖ) • (e : E) = g • (e : E) at hk
    have hkγ := hp.isCancelSMul.right_cancel _ _ _ hk
    have hm : g ∈ H.op := hkγ ▸ k.2
    exact hm
  · exact fun h => ⟨⟨g, h⟩, rfl⟩

/-- For each subgroup there is a covering in which exactly its classes fix the chosen point. -/
theorem exists_isCoveringMap_monodromy_eq_iff {W : Type u} [TopologicalSpace W]
    [PathConnectedSpace W] [LocallyPathConnectedSpace W] (hW : SemilocallySimplyConnected W)
    (x : W) (H : Subgroup (FundamentalGroup W x)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (π : Y → W) (hπ : IsCoveringMap π) (e : π ⁻¹' {x}),
      ∀ γ, hπ.monodromy γ e = e ↔ γ ∈ H :=
  let ⟨Y, i, _, h⟩ := exists_pathConnectedSpace_isCoveringMap hW x H
  ⟨Y, i, h⟩

end FloerTheory.BorderedUniqueness
