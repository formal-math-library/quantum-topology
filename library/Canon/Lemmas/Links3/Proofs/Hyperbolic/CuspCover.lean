/-
Collars of all boundary tori at the cusps give coordinates at the boundary tori.
-/
import Canon.Lemmas.Links3.Hyperbolic.CuspLift
import Canon.Published3.Hyperbolic.CuspCollar
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspCover

/-!
# Coordinates at the boundary tori from collars at the cusps

Let the interior of a 3-manifold be a complete hyperbolic manifold, and let each component of the
boundary have a collar at a cusp, in the sense of `Published3.CuspCollar`.  The lift of a collar is
translated by the group of the cusp along the closed curves of the torus.  It covers all points that
are high up, so the translations form a lattice.  So disjoint collars are coordinates at the
boundary tori in the sense of `SpineCalculus.CuspCover`.

## Main results

* `Published3.Links.CuspCollars.exists_forall_mem_range_lift`: the lift of a collar covers all
  points above some height.
* `Published3.Links.CuspCollars.exists_continuousLinearEquiv`: the translations of the lift along
  the closed curves of the torus form a lattice.
* `Published3.Links.CuspCollars.exists_cuspCover`: the coordinates.
-/

open Hyperbolic Set Topology

open scoped Manifold MatrixGroups

open Canon.UpperHalfSpace3 (Gaussian.torusExp Gaussian.isOpenQuotientMap_torusExp
  Gaussian.exists_eq_add_of_torusExp_eq)

namespace Published3.Links.CuspCollars

/-- A continuous map is open if its composition with a continuous locally injective map is open. -/
theorem isOpenMap_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {k : Y → Z} (hf : Continuous f) (hk : Continuous k)
    (hi : IsLocallyInjective k) (h : IsOpenMap (k ∘ f)) : IsOpenMap f := by
  refine isOpenMap_iff_nhds_le.2 fun x N hN => ?_
  obtain ⟨V, hV, hxV, hinj⟩ := hi (f x)
  have h1 := hk.continuousAt.preimage_mem_nhds (h.image_mem_nhds
    (Filter.inter_mem hN (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV))))
  filter_upwards [h1, hV.mem_nhds hxV] with y ⟨x', hx', hxy⟩ hy
  exact hinj hx'.2 hy hxy ▸ hx'.1

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ((𝓡∂ 3).interior M)} {g : SL(2, ℂ)} {hg : S.IsCuspHoroball g} {B : Set M}
  (D : CuspCollar hg B)

/-- Near the boundary torus the lift is high up. -/
theorem exists_forall_le (h : ℝ) : ∃ c : Ioo (0 : ℝ) 1, ∀ b, b.2.2 ≤ c → h < (D.lift b).t := by
  obtain ⟨ε, hε, hh⟩ := D.exists_forall_lt h
  refine ⟨⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one⟩, fun b hb => hh _ _ _ ?_⟩
  exact (show (b.2.2 : ℝ) ≤ _ from hb).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Two points of the lift are over the same point of the collar exactly when their coordinates
differ by integers. -/
theorem proj_lift_eq_iff (b b' : ℝ × ℝ × Ioo (0 : ℝ) 1) :
    S.proj (g • D.lift b) = S.proj (g • D.lift b') ↔
      ∃ m n : ℤ, b' = (b.1 + m, b.2.1 + n, b.2.2) := by
  obtain ⟨x, y, s⟩ := b
  obtain ⟨x', y', s'⟩ := b'
  rw [← Subtype.val_inj, D.proj_lift, D.proj_lift, D.isOpenEmbedding.injective.eq_iff,
    Prod.mk.injEq, D.torus.injective.eq_iff]
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨m, n, hmn⟩ := Gaussian.exists_eq_add_of_torusExp_eq (v := (x', y')) (w := (x, y)) h.symm
    have hx : x' = x + m := congrArg Prod.fst hmn
    have hy : y' = y + n := congrArg Prod.snd hmn
    exact ⟨m, n, Prod.ext hx (Prod.ext hy (Subtype.ext (congrArg Subtype.val hs).symm))⟩
  · rintro ⟨m, n, h⟩
    obtain ⟨rfl, rfl, rfl⟩ : x' = x + m ∧ y' = y + n ∧ s' = s := by simpa using h
    exact ⟨Prod.ext (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)
      (Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩), rfl⟩

/-- Along the closed curves of the torus the lift is translated by elements of the group. -/
theorem exists_lift_add (m n : ℤ) : ∃ γ ∈ S.Γ, ∃ w : ℂ,
    (∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) ∧
      ∀ b, D.lift (b.1 + m, b.2.1 + n, b.2.2) = UpperHalfSpace.shift w (D.lift b) := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨c, hc⟩ := exists_forall_le D 1
  exact CompleteStructure.exists_mem_eq_shift_of_isCuspHoroball hg D.lift.continuous
    (D.lift.continuous.comp (by fun_prop)) (fun b => (proj_lift_eq_iff D _ _).2 ⟨m, n, rfl⟩)
    (a := (0, 0, c)) (hc _ le_rfl).le (hc _ le_rfl).le

/-- The lift is an open map. -/
theorem isOpenMap_lift : IsOpenMap D.lift := by
  refine isOpenMap_of_comp D.lift.continuous (continuous_subtype_val.comp
    (S.proj_continuous.comp (continuous_const_smul g)))
    ((S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective.comp_right
      (continuous_const_smul g) (MulAction.injective g)).comp_left Subtype.val_injective) ?_
  have h1 : IsOpenMap (inclusion (Ioo_subset_Ico_self : Ioo (0 : ℝ) 1 ⊆ Ico 0 1)) :=
    isOpen_Ioo.isOpenMap_inclusion _
  convert D.isOpenEmbedding.isOpenMap.comp
    (((D.torus.isOpenMap.comp Gaussian.isOpenQuotientMap_torusExp.isOpenMap).prodMap h1).comp
      (Homeomorph.prodAssoc ℝ ℝ (Ioo (0 : ℝ) 1)).symm.isOpenMap) using 1
  exact funext fun b => D.proj_lift _ _ _

/-- The part of the collar at a compact set of levels is compact. -/
theorem isCompact_image_level {L : Set (Ioo (0 : ℝ) 1)} (hL : IsCompact L) :
    IsCompact ((fun b => S.proj (g • D.lift b)) '' {b | b.2.2 ∈ L}) := by
  convert (isCompact_Icc.prod (isCompact_Icc.prod hL)).image (S.proj_continuous.comp
    ((continuous_const_smul g).comp D.lift.continuous)) using 1
  refine Subset.antisymm ?_ (image_mono fun b hb => hb.2.2)
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨(Int.fract b.1, Int.fract b.2.1, b.2.2), ⟨?_, ?_, hb⟩,
    (proj_lift_eq_iff D _ _).2 ⟨⌊b.1⌋, ⌊b.2.1⌋, by simp⟩⟩
  exacts [⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]

/-- The lift of a collar covers all points above some height. -/
theorem exists_forall_mem_range_lift : ∃ R, ∀ p : UpperHalfSpace, R < p.t → p ∈ range D.lift := by
  have := (CompleteStructure.t2Space_and_secondCountableTopology S).1
  obtain ⟨c, hc⟩ := exists_forall_le D 1
  -- the torus at the level `c` is below some height `T`
  obtain ⟨T, hT⟩ := CompleteStructure.exists_disjoint_closure_of_isCuspHoroball hg
    (isCompact_image_level D (isCompact_singleton (x := c)))
  have hcT : ∀ b, b.2.2 = c → (D.lift b).t ≤ T := fun b hb => not_lt.1 fun h =>
    disjoint_left.1 hT ⟨b, hb, rfl⟩ (subset_closure ⟨_, ⟨_, h, rfl⟩, rfl⟩)
  set u : Set UpperHalfSpace := D.lift '' {b | b.2.2 < c}
  have hu : IsOpen u := isOpenMap_lift D _ (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨max T 1, fun p hp => image_subset_range D.lift {b | b.2.2 < c} ?_⟩
  have hpre : IsPreconnected {p : UpperHalfSpace | max T 1 < p.t} := by
    simpa using isPreconnected_image_smul_setOf_lt_t 1 (zero_le_one.trans (le_max_right T 1))
  refine hpre.subset_of_closure_inter_subset hu ?_ ?_ hp
  · obtain ⟨a, ha⟩ := exists_forall_le D (max T 1)
    obtain ⟨s, hs⟩ := exists_between (lt_min a.2.1 c.2.1)
    exact ⟨_, ha (0, 0, ⟨s, hs.1, (hs.2.trans_le (min_le_left _ _)).trans a.2.2⟩)
      (hs.2.le.trans (min_le_left _ _)), _, hs.2.trans_le (min_le_right _ _), rfl⟩
  rintro p ⟨hpu, hp⟩
  have ht : Continuous fun q : UpperHalfSpace => q.t := continuous_snd.comp continuous_subtype_val
  -- the point `p` is over the closed part of the collar at the levels between `a` and `c`
  obtain ⟨a, ha⟩ := exists_forall_le D (p.t + 1)
  have : Inhabited (Ioo (0 : ℝ) 1) := ⟨c⟩
  obtain ⟨b, ⟨-, hbc⟩, hb⟩ := closure_minimal (t := {q | S.proj (g • q) ∈ _}) (fun q hq => by
    obtain ⟨hq, b, hb, rfl⟩ := hq
    exact ⟨b, ⟨not_lt.1 fun h => (ha b h.le).not_gt hq, hb.le⟩, rfl⟩)
    ((isCompact_image_level D isCompact_Icc).isClosed.preimage
      (S.proj_continuous.comp (continuous_const_smul g)))
    ((isOpen_lt ht continuous_const).inter_closure ⟨lt_add_one p.t, hpu⟩)
  -- so it is a translate of a point of the lift
  obtain ⟨γ, hγ, w, hγw, hw⟩ := CompleteStructure.exists_mem_eq_shift_of_isCuspHoroball hg
    (A := Unit) (F := fun _ => D.lift b) (G := fun _ => p) continuous_const continuous_const
    (fun _ => hb) (a := ()) (hc b hbc).le ((le_max_right T 1).trans hp.le)
  have hpt : p.t = (UpperHalfSpace.shift w (D.lift b)).t := congrArg UpperHalfSpace.t (hw ())
  replace hbc : b.2.2 < c := hbc.lt_of_ne fun h => (hcT b h).not_gt <|
    (le_max_left T 1).trans_lt (hp.trans_eq hpt)
  have hsub : ∀ q, UpperHalfSpace.shift (-w) (UpperHalfSpace.shift w q) = q := fun q =>
    UpperHalfSpace.ext (add_neg_cancel_right _ _) rfl
  have hadd : ∀ q, UpperHalfSpace.shift w (UpperHalfSpace.shift (-w) q) = q := fun q =>
    UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl
  -- the translate of the lift meets the lift, so the translation belongs to a closed curve
  obtain ⟨_, ⟨b₁, hb₁, h₁⟩, b₂, hb₂, rfl⟩ := mem_closure_iff.1 hpu (UpperHalfSpace.shift (-w) ⁻¹' u)
    (hu.preimage (translation (-w)).continuous) ⟨b, hbc, by rw [hw (), hsub]⟩
  have h₂ : D.lift b₂ = UpperHalfSpace.shift w (D.lift b₁) := by rw [h₁, hadd]
  obtain ⟨m, n, rfl⟩ := (proj_lift_eq_iff D b₁ b₂).1
    (by rw [h₂, ← hγw, S.proj_apply_of_mem hγ])
  obtain ⟨-, -, w', -, hw'⟩ := exists_lift_add D m n
  have hww : w = w' := add_left_cancel (congrArg UpperHalfSpace.z (h₂.symm.trans (hw' b₁)))
  exact ⟨(b.1 + m, b.2.1 + n, b.2.2), hbc, by rw [hw', hw (), hww]⟩

/-- The translations of the lift along the closed curves of the torus form a lattice. -/
theorem exists_continuousLinearEquiv : ∃ E : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ m n : ℤ, ∃ γ ∈ S.Γ,
    (∀ p, γ (g • p) = g • UpperHalfSpace.shift (E (m, n)) p) ∧
      ∀ b, D.lift (b.1 + m, b.2.1 + n, b.2.2) =
        UpperHalfSpace.shift (E (m, n)) (D.lift b) := by
  choose γ hγ W hγW hW using exists_lift_add D
  obtain ⟨c, -⟩ := exists_forall_le D 1
  obtain ⟨R, hR⟩ := exists_forall_mem_range_lift D
  have hadd (m n m' n' : ℤ) : W (m + m') (n + n') = W m n + W m' n' := by
    have h := hW m' n' (0 + m, 0 + n, c)
    rw [hW m n (0, 0, c)] at h
    have h' := (hW (m + m') (n + n') (0, 0, c)).symm.trans ((congrArg D.lift (by simp)).trans h)
    exact add_left_cancel ((congrArg UpperHalfSpace.z h').trans (add_assoc _ _ _))
  let E₀ : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (W 1 0) + (LinearMap.snd ℝ ℝ ℝ).smulRight (W 0 1)
  let f := AddMonoidHom.mk' (fun a : ℤ × ℤ => W a.1 a.2) fun _ _ => hadd _ _ _ _
  have hE₀ (m n : ℤ) : E₀ (m, n) = W m n := by
    have h : f (m • (1, 0) + n • (0, 1)) = W m n := by simp [f]
    rw [← h, map_add, map_zsmul, map_zsmul]
    simp [E₀, f]
  have hmem {γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ' : γ' ∈ S.Γ) {v : ℂ}
      (hv : ∀ p, γ' (g • p) = g • UpperHalfSpace.shift v p) : v ∈ LinearMap.range E₀ := by
    have hp : R < max R 0 + 1 := (le_max_left R 0).trans_lt (lt_add_one _)
    obtain ⟨b, hb⟩ := hR (UpperHalfSpace.mk 0 (max R 0 + 1) (by positivity)) hp
    obtain ⟨b', hb'⟩ := hR (UpperHalfSpace.shift v (D.lift b)) (by rw [hb]; exact hp)
    obtain ⟨m, n, rfl⟩ := (proj_lift_eq_iff D b b').1 (by rw [hb', ← hv, S.proj_apply_of_mem hγ'])
    exact ⟨(m, n), (hE₀ m n).trans
      (add_left_cancel (congrArg UpperHalfSpace.z ((hW m n b).symm.trans hb')))⟩
  have hsurj : Function.Surjective E₀ := by
    obtain ⟨-, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
    rw [← LinearMap.range_eq_top, ← top_le_iff,
      ← hli.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le,
      Matrix.range_cons_cons_empty]
    rintro _ (rfl | rfl)
    exacts [hmem ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert _ _))).1 h₁,
      hmem ((hstab γ₂).2 (Subgroup.subset_closure (mem_insert_of_mem _ rfl))).1 h₂]
  let E := (LinearEquiv.ofBijective E₀ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).2 hsurj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨E, fun m n => ⟨γ m n, hγ m n, ?_⟩⟩
  rw [show E (m, n) = W m n from hE₀ m n]
  exact ⟨hγW m n, hW m n⟩

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {hg : ∀ i, S.IsCuspHoroball (g i)} {B : Fin k → Set M} (D : ∀ i, CuspCollar (hg i) (B i))

/-- **Disjoint collars of all boundary tori at the cusps are coordinates at the boundary tori.** -/
theorem exists_cuspCover (hB : ⋃ i, B i = (𝓡∂ 3).boundary M)
    (hD : Pairwise (Function.onFun Disjoint fun i => range (D i).toFun)) :
    ∃ C : SpineCalculus.CuspCover S g,
      (∀ i, C.low i = 0 ∧ C.top i = 1) ∧ (∀ i z, C.torus i z = (D i).torus z) ∧
      (∀ i, C.band i = range (D i).toFun) ∧
      (∀ i z s, ∃ h : (D i).toFun ((D i).torus z, s) ∈ C.band i,
        C.coord i ⟨(D i).toFun ((D i).torus z, s), h⟩ = (z, 1 - (s : ℝ))) ∧
      ∀ i x y (s : Ioo (0 : ℝ) 1), C.lift i ((x, y), 1 - s) = g i • (D i).lift (x, y, s) := by
  choose E hE using fun i => exists_continuousLinearEquiv (D i)
  have hzero (i : Fin k) (b : B i) : (b : M) ∈ range (D i).toFun := ⟨_, (D i).apply_zero b⟩
  let level (t : ℝ) (h : 0 < t ∧ t < 1) : Ioo (0 : ℝ) 1 := ⟨1 - t, sub_pos.2 h.2, sub_lt_self 1 h.1⟩
  let lift (i : Fin k) (q : (ℝ × ℝ) × ℝ) : UpperHalfSpace :=
    if h : 0 < q.2 ∧ q.2 < 1 then g i • (D i).lift (q.1.1, q.1.2, level q.2 h)
    else UpperHalfSpace.mk 0 1 one_pos
  have hlift (i : Fin k) (v : ℝ × ℝ) (t : ℝ) (h : 0 < t ∧ t < 1) :
      lift i (v, t) = g i • (D i).lift (v.1, v.2, level t h) := dif_pos h
  have happ (i : Fin k) (y : range (D i).toFun) : (D i).toFun ((D i).homeomorph.symm y) = y :=
    congrArg Subtype.val ((D i).homeomorph.apply_symm_apply y)
  have hbd (i : Fin k) (y : range (D i).toFun) (h : (((D i).homeomorph.symm y).2 : ℝ) = 0) :
      (y : M) = ((D i).homeomorph.symm y).1 := by
    have e : (D i).homeomorph.symm y = (((D i).homeomorph.symm y).1, ⟨0, le_rfl, one_pos⟩) :=
      Prod.ext rfl (Subtype.ext h)
    exact (happ i y).symm.trans ((congrArg (D i).toFun e).trans ((D i).apply_zero _))
  refine ⟨{
    vec := E
    low := fun _ => 0
    top := fun _ => 1
    torus := fun i z => (D i).torus z
    band := fun i => range (D i).toFun
    coord := fun i => ⟨fun y => ((D i).torus.symm ((D i).homeomorph.symm y).1,
      1 - ((D i).homeomorph.symm y).2), by fun_prop⟩
    lift := lift
    isEmbedding_torus := fun i => IsEmbedding.subtypeVal.comp (D i).torus.isEmbedding
    disjoint_torus := fun i j hij => (hD hij).mono (range_subset_iff.2 fun z => hzero i _)
      (range_subset_iff.2 fun z => hzero j _)
    iUnion_torus := ?_
    isOpen_band := fun i => (D i).isOpenEmbedding.isOpen_range
    disjoint_band := hD
    range_torus_subset := fun i => range_subset_iff.2 fun z => hzero i _
    coord_mem := fun i y => ⟨sub_pos.2 ((D i).homeomorph.symm y).2.2.2,
      sub_le_self _ ((D i).homeomorph.symm y).2.2.1⟩
    torus_coord := fun i y h => ?_
    coord_lt := fun i y hy => ?_
    continuousOn_lift := fun i => ?_
    proj_lift := fun i y v h hv => ?_
    lift_add := fun i m n => ?_
    eventually_high := fun i R => ?_ }, fun i => ⟨rfl, rfl⟩, fun i z => rfl, fun i => rfl,
      fun i z s => ?_, fun i x y s => ?_⟩
  · refine (iUnion_congr fun i => ?_).trans hB
    exact (((D i).torus.surjective.range_comp Subtype.val).trans Subtype.range_val)
  · rw [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    exact hbd i y (sub_eq_self.1 h)
  · refine sub_lt_self 1 (((D i).homeomorph.symm y).2.2.1.lt_of_ne fun h => ?_)
    have := hB.le (mem_iUnion.2 ⟨i, ((D i).homeomorph.symm y).1.2⟩)
    rw [← hbd i y h.symm, ← ModelWithCorners.compl_interior] at this
    exact this hy
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < 1} =>
        g i • (D i).lift (q.1.1.1, q.1.1.2, level q.1.2 q.2) :=
      (continuous_const_smul (g i)).comp ((D i).lift.continuous.comp (by fun_prop))
    exact this.congr fun q => (hlift i q.1.1 q.1.2 q.2).symm
  · have hs := hlift i v _ ⟨sub_pos.2 ((D i).homeomorph.symm y).2.2.2, h⟩
    refine (congrArg (fun p => (S.proj p : M)) hs).trans (((D i).proj_lift _ _ _).trans
      ((congrArg (D i).toFun (Prod.ext ?_ (Subtype.ext (sub_sub_cancel 1 _)))).trans (happ i y)))
    exact (congrArg (D i).torus hv).trans ((D i).torus.apply_symm_apply _)
  · obtain ⟨γ, hγ, hγE, h⟩ := hE i m n
    refine ⟨⟨γ, hγ⟩, hγE, fun v t h0 h1 => ?_⟩
    rw [hlift i _ t ⟨h0, h1⟩, hlift i v t ⟨h0, h1⟩]
    exact (congrArg (g i • ·) (h (v.1, v.2, level t ⟨h0, h1⟩))).trans (hγE _).symm
  · obtain ⟨ε, hε, h⟩ := (D i).exists_forall_lt R
    refine ⟨1 - ε, sub_lt_self 1 hε, fun v t h0 ht h1 => ?_⟩
    rw [hlift i v t ⟨h0, h1⟩, inv_smul_smul]
    exact h _ _ _ (sub_lt_comm.1 ht)
  · have e := (D i).homeomorph.symm_apply_apply ((D i).torus z, s)
    exact ⟨mem_range_self _, Prod.ext ((congrArg (fun q => (D i).torus.symm q.1) e).trans
      ((D i).torus.symm_apply_apply z)) (congrArg (fun q => 1 - (q.2 : ℝ)) e)⟩
  · refine (hlift i (x, y) (1 - s) ⟨sub_pos.2 s.2.2, sub_lt_self 1 s.2.1⟩).trans ?_
    exact congrArg (fun s => g i • (D i).lift (x, y, s)) (Subtype.ext (sub_sub_cancel 1 _))

end Published3.Links.CuspCollars
