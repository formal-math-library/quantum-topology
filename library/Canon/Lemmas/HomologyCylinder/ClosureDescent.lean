/-
Path transports of a homology cylinder that descend to the closure.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Covering.TransportLoops
import Canon.Lemmas.HomologyCylinder.BoundaryCircle
import Canon.Lemmas.HomologyCylinder.ClosureLocal
import Canon.Lemmas.HomologyCylinder.HalvesGeneration
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Descent of path transports to the closure

A path transport of a homology cylinder with the same values on the two images of every loop of
the surface comes, on the loops of the surface, from a path transport of the closure.  A gauge
transformation makes it equal on the two ends, so on the boundary it is pulled back from the
surface along the folding map.  The closure is covered by the image of the interior and the image
of a collar; on the second the transport of the surface is used, changed by the tracks of the
collapse of the collar.

## Main results

* `HomologyCylinder.exists_gauge_eq_comap_fold`: the two ends made equal.
* `HomologyCylinder.exists_pathTransport_closure`: the descent.
-/

open Set Topology TopManifold PathTransport

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S) {G : Type*} [Group G]

/-- The map from the boundary of the cylinder to the surface inverting both ends. -/
theorem exists_fold : ∃ π : C(↥(manifoldBoundary 3 M.carrier), S.carrier),
    ∀ x, π ⟨M.plus x, M.plus_mem_boundary x⟩ = x ∧ π ⟨M.minus x, M.minus_mem_boundary x⟩ = x := by
  classical
  have := S.isOfType.compactSpace
  have := M.isTopologicalManifold.t2Space
  let p : C(S.carrier ⊕ S.carrier, ↥(manifoldBoundary 3 M.carrier)) :=
    ⟨Sum.elim (fun x => ⟨M.plus x, M.plus_mem_boundary x⟩)
      (fun x => ⟨M.minus x, M.minus_mem_boundary x⟩),
      continuous_sumElim.2 ⟨M.plus.continuous.subtype_mk _, M.minus.continuous.subtype_mk _⟩⟩
  have hps : Function.Surjective p := by
    rintro ⟨z, hz⟩
    rw [← M.range_union_range] at hz
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hps
  let f : C(S.carrier ⊕ S.carrier, S.carrier) :=
    ⟨Sum.elim id id, continuous_sumElim.2 ⟨continuous_id, continuous_id⟩⟩
  have hfac : Function.FactorsThrough f p := by
    rintro (x | x) (y | y) h <;> replace h := congrArg Subtype.val h
    · exact M.isEmbedding_plus.injective h
    · exact (eq_and_mem_boundary_of_plus_eq_minus h).1
    · exact (eq_and_mem_boundary_of_plus_eq_minus h.symm).1.symm
    · exact M.isEmbedding_minus.injective h
  exact ⟨hp.lift f hfac, fun x => ⟨DFunLike.congr_fun (hp.lift_comp f hfac) (.inl x),
    DFunLike.congr_fun (hp.lift_comp f hfac) (.inr x)⟩⟩

/-- A transport with the same values on the two images of every loop is, after a gauge
transformation, the same on the two ends; on the boundary it then comes from the surface. -/
theorem exists_gauge_eq_comap_fold (σ : PathTransport M.carrier G)
    (π : C(↥(manifoldBoundary 3 M.carrier), S.carrier))
    (hπ : ∀ x, π ⟨M.plus x, M.plus_mem_boundary x⟩ = x ∧
      π ⟨M.minus x, M.minus_mem_boundary x⟩ = x)
    (hσ : ∀ γ : Path S.basepoint S.basepoint,
      σ.toFun (γ.map M.plus.continuous) = σ.toFun (γ.map M.minus.continuous)) :
    ∃ (H : M.carrier → G) (τ : PathTransport S.carrier G),
      (σ.gauge H).comap ⟨Subtype.val, continuous_subtype_val⟩ = τ.comap π ∧
      (σ.gauge H).comap M.plus = τ ∧ H (M.plus S.basepoint) = 1 := by
  classical
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have : Nonempty S.carrier := ⟨S.basepoint⟩
  let sp := σ.comap M.plus
  let sm := σ.comap M.minus
  have hloop : ∀ γ : Path S.basepoint S.basepoint, sp.toFun γ = sm.toFun γ := hσ
  let h : S.carrier → G := fun y =>
    (sp.toFun (PathConnectedSpace.somePath S.basepoint y))⁻¹ *
      sm.toFun (PathConnectedSpace.somePath S.basepoint y)
  have hval : ∀ {y} (p : Path S.basepoint y), (sp.toFun p)⁻¹ * sm.toFun p = h y := by
    intro y p
    have h1 := hloop (p.trans (PathConnectedSpace.somePath S.basepoint y).symm)
    rw [sp.map_trans, sm.map_trans, toFun_symm, toFun_symm] at h1
    simp only [h]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc _ _ (sm.toFun _),
      inv_mul_cancel, mul_one]
  have hb : ∀ y ∈ S.boundary, h y = 1 := fun y hy => by
    have hj := S.isPathConnected_boundary.joinedIn S.basepoint S.basepoint_mem y hy
    rw [← hval hj.somePath, inv_mul_eq_one]
    exact σ.toFun_congr _ _ fun t => M.eq_on_boundary _ (hj.somePath_mem t)
  let H : M.carrier → G := fun z =>
    if z ∈ range M.plus then h (Function.invFun M.plus z) else 1
  have hHp : ∀ x, H (M.plus x) = h x := fun x => by
    simp only [H, mem_range_self, if_true,
      Function.leftInverse_invFun M.isEmbedding_plus.injective x]
  have hHm : ∀ x, H (M.minus x) = 1 := fun x => by
    by_cases hx : M.minus x ∈ range M.plus
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨rfl, hyb⟩ := eq_and_mem_boundary_of_plus_eq_minus hy
      rw [← hy, hHp, hb y hyb]
    · simp only [H, hx, if_false]
  let τ := (σ.gauge H).comap M.minus
  have hτ : (σ.gauge H).comap M.plus = τ := ext' fun {a b} γ => by
    change (H (M.plus a))⁻¹ * sp.toFun γ * H (M.plus b) =
      (H (M.minus a))⁻¹ * sm.toFun γ * H (M.minus b)
    rw [hHp, hHp, hHm, hHm, inv_one, one_mul, mul_one, ← hval (PathConnectedSpace.somePath _ a),
      ← hval ((PathConnectedSpace.somePath S.basepoint a).trans γ), sp.map_trans, sm.map_trans]
    group
  refine ⟨H, τ, ?_, hτ, (hHp _).trans (hb _ S.basepoint_mem)⟩
  -- the two halves of the boundary
  let jp : C(S.carrier, ↥(manifoldBoundary 3 M.carrier)) :=
    ⟨fun x => ⟨M.plus x, M.plus_mem_boundary x⟩, M.plus.continuous.subtype_mk _⟩
  let jm : C(S.carrier, ↥(manifoldBoundary 3 M.carrier)) :=
    ⟨fun x => ⟨M.minus x, M.minus_mem_boundary x⟩, M.minus.continuous.subtype_mk _⟩
  set ρ := (σ.gauge H).comap ⟨Subtype.val, continuous_subtype_val⟩ with hρ
  have hjp : ∀ {a b} (γ : Path a b), ρ.toFun (γ.map jp.continuous) =
      (τ.comap π).toFun (γ.map jp.continuous) := fun {a b} γ => by
    refine Eq.trans ?_ (τ.toFun_congr γ _ fun t => ((hπ (γ t)).1).symm)
    rw [← hτ]
    exact (σ.gauge H).toFun_congr _ _ fun _ => rfl
  have hjm : ∀ {a b} (γ : Path a b), ρ.toFun (γ.map jm.continuous) =
      (τ.comap π).toFun (γ.map jm.continuous) := fun {a b} γ => by
    refine Eq.trans ?_ (τ.toFun_congr γ _ fun t => ((hπ (γ t)).2).symm)
    exact (σ.gauge H).toFun_congr _ _ fun _ => rfl
  have hbase : jm S.basepoint = jp S.basepoint :=
    Subtype.ext (M.eq_on_boundary _ S.basepoint_mem).symm
  have := M.isTopologicalManifold.t2Space
  have hjpe : IsEmbedding jp := M.isEmbedding_plus.codRestrict _ M.plus_mem_boundary
  have hjme : IsEmbedding jm := M.isEmbedding_minus.codRestrict _ M.minus_mem_boundary
  obtain ⟨E, hE⟩ := exists_equalizer ρ (τ.comap π) (jp S.basepoint)
  have htop : E = ⊤ := by
    refine top_unique (le_of_eq_of_le (Surface.OneBoundary.sup_range_mapOfEq_eq_top jp jm
      hjpe hjme ?_ ?_ ?_ rfl hbase).symm
      (sup_le ?_ ?_))
    · ext ⟨z, hz⟩
      rw [← M.range_union_range] at hz
      simp only [mem_univ, iff_true]
      rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
    · ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        obtain ⟨rfl, hxb⟩ := eq_and_mem_boundary_of_plus_eq_minus
          ((congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm)
        exact ⟨x, hxb, hx⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨⟨x, e⟩, x, (Subtype.ext (M.eq_on_boundary x hx).symm).trans e⟩
    · exact fun x hx => Subtype.ext (M.eq_on_boundary x hx)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
      rw [FundamentalGroup.mapOfEq_rfl_apply]
      exact (hE (γ.map jp.continuous)).2 (hjp γ)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
      rw [FundamentalGroup.mapOfEq_apply]
      refine (hE ((γ.map jm.continuous).cast hbase.symm hbase.symm)).2 ?_
      rw [map_cast, map_cast]
      exact hjm γ
  refine eq_of_apply_loop_eq_of_apply_path_eq _ _ (jp S.basepoint)
    (fun γ => (hE γ).1 (htop ▸ Subgroup.mem_top _)) fun ⟨z, hz⟩ => ?_
  have hz' : z ∈ range M.plus ∪ range M.minus := M.range_union_range.symm ▸ hz
  rcases hz' with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨(PathConnectedSpace.somePath S.basepoint x).map jp.continuous, hjp _⟩
  · refine ⟨((PathConnectedSpace.somePath S.basepoint x).map jm.continuous).cast hbase.symm rfl, ?_⟩
    rw [map_cast, map_cast]
    exact hjm _

/-- **Descent.**  A transport of the cylinder with the same values on the two images of every
loop of the surface comes from the closure on those loops. -/
theorem exists_pathTransport_closure (σ : PathTransport M.carrier G)
    (hσ : ∀ γ : Path S.basepoint S.basepoint,
      σ.toFun (γ.map M.plus.continuous) = σ.toFun (γ.map M.minus.continuous)) :
    ∃ τ : PathTransport M.Closure G, ∀ γ : Path S.basepoint S.basepoint,
      τ.toFun (γ.map (M.toClosure.comp M.plus).continuous) =
        σ.toFun (γ.map M.plus.continuous) := by
  classical
  obtain ⟨π, hπ⟩ := M.exists_fold
  obtain ⟨H, τS, hY, hp, hH⟩ := M.exists_gauge_eq_comap_fold σ π hπ hσ
  set σ' := σ.gauge H
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hkO⟩ := exists_boundaryCollar M.isTopologicalManifold
  set O : Set M.carrier := k '' {p | (p.2 : ℝ) < 1}
  have hYO : manifoldBoundary 3 M.carrier ⊆ O := fun z hz =>
    ⟨(⟨z, hz⟩, 0), (show ((0 : unitInterval) : ℝ) < 1 by norm_num), hk0 _⟩
  -- the image of the collar is open and saturated
  set q := M.toClosure
  have hsat : q ⁻¹' (q '' O) = O := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro b ⟨a, ha, hab⟩
    by_cases hb : b ∈ manifoldBoundary 3 M.carrier
    · exact hYO hb
    · exact M.eq_of_toClosure_eq hb hab.symm ▸ ha
  have hV : IsOpen (q '' O) := by
    rw [← M.isQuotientMap_toClosure.isOpen_preimage, hsat]
    exact hkO
  set U : Set M.Closure := range M.interiorToClosure
  have hU : IsOpen U := M.isOpenEmbedding_toClosure_interior.isOpen_range
  have hUV : U ∪ q '' O = univ := eq_univ_of_forall fun z => by
    obtain ⟨a, rfl⟩ := M.toClosure_surjective z
    by_cases ha : a ∈ manifoldBoundary 3 M.carrier
    · exact Or.inr ⟨a, hYO ha, rfl⟩
    · exact Or.inl ⟨⟨a, ha⟩, rfl⟩
  -- the lift of the interior
  let e := M.isOpenEmbedding_toClosure_interior.isEmbedding.toHomeomorph
  let j : C(↥U, M.carrier) :=
    ⟨fun z => (e.symm z).1, continuous_subtype_val.comp e.symm.continuous⟩
  have hj : ∀ z : ↥U, q (j z) = z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply z)
  have hjY : ∀ z : ↥U, j z ∉ manifoldBoundary 3 M.carrier := fun z => (e.symm z).2
  -- the collapse of the collar
  let P : Set (↥(boundary 3 M.carrier) × unitInterval) := {p | (p.2 : ℝ) < 1}
  let kk : P ≃ₜ ↥O := (hk.isEmbedding.homeomorphImage P)
  let a : C(↥O, ↥(boundary 3 M.carrier) × unitInterval) :=
    ⟨fun z => (kk.symm z).1, continuous_subtype_val.comp kk.symm.continuous⟩
  have ha : ∀ z : ↥O, k (a z) = z := fun z => congrArg Subtype.val (kk.apply_symm_apply z)
  have haY : ∀ z : ↥O, (hz : (z : M.carrier) ∈ manifoldBoundary 3 M.carrier) →
      (a z).1 = ⟨z, hz⟩ := fun z hz => by
    have h0 : (a z).2 = 0 := hkY (a z).1 (a z).2 (show k (a z) ∈ _ from (ha z).symm ▸ hz)
    refine Subtype.ext ?_
    conv_rhs => rw [show ((⟨z, hz⟩ : ↥(manifoldBoundary 3 M.carrier)) : M.carrier) = z from rfl,
      ← ha z, show a z = ((a z).1, (0 : unitInterval)) from Prod.ext rfl h0, hk0]
  let c : C(↥O, ↥(manifoldBoundary 3 M.carrier)) := ⟨fun z => (a z).1, by fun_prop⟩
  -- the collapse of the image of the collar onto the surface
  let qO : C(↥O, ↥(q '' O)) :=
    ⟨fun z => ⟨q z, mem_image_of_mem _ z.2⟩,
      (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hqO : IsQuotientMap qO := by
    have h1 := M.isQuotientMap_toClosure.restrictPreimage_isOpen hV
    have h2 := h1.comp (Homeomorph.setCongr hsat.symm).isQuotientMap
    exact h2
  have hfac : Function.FactorsThrough (π.comp c) qO := by
    intro z z' h
    rcases toClosure_eq_iff.1 (congrArg Subtype.val h) with h | ⟨x, h⟩
    · rw [Subtype.ext h]
    · rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · change π (a z).1 = π (a z').1
        rw [haY z (h1 ▸ M.plus_mem_boundary x), haY z' (h2 ▸ M.minus_mem_boundary x)]
        simp only [h1, h2]
        exact (hπ x).1.trans (hπ x).2.symm
      · change π (a z).1 = π (a z').1
        rw [haY z (h1 ▸ M.minus_mem_boundary x), haY z' (h2 ▸ M.plus_mem_boundary x)]
        simp only [h1, h2]
        exact (hπ x).2.trans (hπ x).1.symm
  let r : C(↥(q '' O), S.carrier) := hqO.lift (π.comp c) hfac
  have hr : ∀ z : ↥O, r (qO z) = π (c z) := fun z =>
    DFunLike.congr_fun (hqO.lift_comp (π.comp c) hfac) z
  -- the tracks
  let F : ContinuousMap.Homotopy ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(manifoldBoundary 3 M.carrier), M.carrier)).comp c)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥O, M.carrier)) :=
    { toFun := fun p => k ((a p.2).1, ⟨(p.1 : ℝ) * (a p.2).2,
        mul_nonneg p.1.2.1 (a p.2).2.2.1, mul_le_one₀ p.1.2.2 (a p.2).2.2.1 (a p.2).2.2.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        change k ((a z).1, _) = ((a z).1 : M.carrier)
        conv_rhs => rw [← hk0 (a z).1]
        refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
        simp
      map_one_left := fun z => by
        change k ((a z).1, _) = (z : M.carrier)
        conv_rhs => rw [← ha z]
        refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
        simp }
  let κ : ↥(q '' O) → G := fun v =>
    if hv : (v : M.Closure) ∈ U then
      σ'.toFun (F.evalAt ⟨j ⟨v, hv⟩, hsat.le (show q (j ⟨v, hv⟩) ∈ q '' O from
        (hj ⟨v, hv⟩).symm ▸ v.2)⟩)
    else 1
  obtain ⟨τ, ⟨-, hτV⟩, -⟩ := existsUnique_of_isOpen_union hU hV hUV (σ'.comap j)
    ((τS.comap r).gauge κ) fun {x y} p hpU hpV => by
      -- the path lifted to the collar
      let J : C(↥(q '' O ∩ U), ↥O) :=
        ⟨fun z => ⟨j ⟨z, z.2.2⟩, hsat.le (show q (j ⟨z, z.2.2⟩) ∈ q '' O from
          (hj ⟨z, z.2.2⟩).symm ▸ z.2.1)⟩, by fun_prop⟩
      let p' := (p.subtypeMk fun t => (⟨hpV t, hpU t⟩ : p t ∈ q '' O ∩ U)).map J.continuous
      have hx : x ∈ U := p.source ▸ hpU 0
      have hy : y ∈ U := p.target ▸ hpU 1
      have hF := congrArg (fun s : PathTransport ↥O G => s.toFun p')
        (comap_eq_gauge_of_homotopy σ' F)
      refine Eq.trans ?_ (hF.trans ?_)
      · exact σ'.toFun_congr _ _ fun _ => rfl
      · simp only [comap_comp, gauge_toFun, hY]
        simp only [κ, hx, hy, dif_pos]
        congr 2
        refine τS.toFun_congr _ _ fun t => ?_
        change π (c (p' t)) = r ⟨p t, hpV t⟩
        rw [← hr]
        exact congrArg r (Subtype.ext (hj ⟨p t, hpU t⟩))
  refine ⟨τ, fun γ => ?_⟩
  have hpY : ∀ x, q (M.plus x) ∉ U := by
    rintro x ⟨z, hz⟩
    exact z.2 ((M.eq_of_toClosure_eq z.2 hz) ▸ M.plus_mem_boundary x)
  let P' : C(S.carrier, ↥(q '' O)) :=
    ⟨fun x => qO ⟨M.plus x, hYO (M.plus_mem_boundary x)⟩, by fun_prop⟩
  have hrP : ∀ x, r (P' x) = x := fun x => by
    change r (qO _) = x
    rw [hr, show c _ = _ from haY ⟨M.plus x, hYO (M.plus_mem_boundary x)⟩ (M.plus_mem_boundary x)]
    exact (hπ x).1
  have h1 := congrArg (fun s : PathTransport ↥(q '' O) G => s.toFun (γ.map P'.continuous)) hτV
  refine Eq.trans ?_ (h1.trans ?_)
  · exact τ.toFun_congr _ _ fun _ => rfl
  · change (κ _)⁻¹ * τS.toFun ((γ.map P'.continuous).map r.continuous) * κ _ = _
    rw [τS.toFun_congr ((γ.map P'.continuous).map r.continuous) γ (fun t => hrP (γ t)), ← hp]
    change _ * ((H _)⁻¹ * σ.toFun (γ.map M.plus.continuous) * H _) * _ = _
    simp only [κ, show ((P' S.basepoint : ↥(q '' O)) : M.Closure) ∉ U from hpY _, dif_neg,
      not_false_eq_true, hH, inv_one, one_mul, mul_one]

end HomologyCylinder

end
