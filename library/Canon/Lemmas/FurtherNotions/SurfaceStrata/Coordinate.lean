/-
The coordinate of an annulus with a marked point on one side.
-/
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Extension

/-!
# Coordinates of annuli

An annulus of modulus `1` in a surface with holes is isomorphic to the closed ring `1 ≤ |z| ≤ 2`,
and there is exactly one isomorphism that takes `1` to the marked point of the closed boundary.  So
the cut of the annulus ends at one point of the other boundary circle.

## Main results

* `FurtherNotions.SurfaceStrata.exists_isCutEnd`: the end of the cut.
* `FurtherNotions.SurfaceStrata.IsCoordinate.eqOn`: there is only one coordinate.
-/

open ComplementaryLemmas.GluingStage Function Set Topology
open scoped Manifold

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- The boundary of the ring consists of two circles. -/
theorem mem_ring_diff {z : ℂ} : z ∈ ring \ interior ring ↔ ‖z‖ ∈ ({1, 2} : Set ℝ) := by
  rw [interior_ring, ← Icc_sdiff_Ioo_same one_le_two]
  rfl

section Ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {h : Prop} {Q : Set Y} {Φ : ℂ → Y}
  {Ψ : Y → ℂ}

/-- The boundary goes to the two circles. -/
theorem norm_mem_of_mem_diff (m : PieceMap h ring Q Φ Ψ) {y : Y} (hy : y ∈ Q \ interior Q) :
    ‖Ψ y‖ ∈ ({1, 2} : Set ℝ) :=
  mem_ring_diff.1 ⟨m.bijOn_symm.mapsTo hy.1, fun h => hy.2 (m.invOn.2 hy.1 ▸ m.mapsTo_interior h)⟩

/-- The two circles go to the boundary. -/
theorem mem_diff_interior (m : PieceMap h ring Q Φ Ψ) {z : ℂ} (hz : ‖z‖ ∈ ({1, 2} : Set ℝ)) :
    Φ z ∈ Q \ interior Q :=
  have hz := mem_ring_diff.2 hz
  ⟨m.bijOn.mapsTo hz.1, fun h =>
    hz.2 (m.invOn.1 hz.1 ▸ mapsTo_interior_of_bijOn m.bijOn_symm m.continuousOn_symm h)⟩

/-- A connected part of the boundary goes to one circle. -/
theorem norm_eq_of_isPreconnected (m : PieceMap h ring Q Φ Ψ) {s : Set Y} (hs : IsPreconnected s)
    (hsQ : s ⊆ Q \ interior Q) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) : ‖Ψ x‖ = ‖Ψ y‖ :=
  hs.constant_of_mapsTo (toFinite {1, 2}).isDiscrete
    (m.continuousOn_symm.mono fun _ hz => (hsQ hz).1).norm
    (fun _ hz => norm_mem_of_mem_diff m (hsQ hz)) hx hy

end Ring

/-- The circles of a ring are connected. -/
theorem isPreconnected_setOf_norm_eq {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {z : ℂ | ‖z‖ = r} :=
  isPreconnected_setOf_norm_mem (isPreconnected_singleton (x := r)) (singleton_subset_iff.2 hr)

/-- **Rigidity of the ring**: an automorphism that fixes `1` is the identity. -/
theorem eqOn_id_of_pieceMap {Φ Ψ : ℂ → ℂ} (m : PieceMap True ring ring Φ Ψ) (h1 : Φ 1 = 1) :
    EqOn Φ id ring := by
  have hin {Φ Ψ : ℂ → ℂ} (m : PieceMap True ring ring Φ Ψ) (h1 : Ψ 1 = 1) {z : ℂ} (hz : ‖z‖ = 1) :
      ‖Ψ z‖ = 1 :=
    (norm_eq_of_isPreconnected m (isPreconnected_setOf_norm_eq zero_le_one)
      (fun w hw => mem_ring_diff.2 (.inl hw)) hz norm_one).trans (by rw [h1, norm_one])
  have h1r : (1 : ℂ) ∈ ring := (mem_ring_diff.2 (.inl norm_one)).1
  have hnorm {z : ℂ} (hz : ‖z‖ ∈ ({1, 2} : Set ℝ)) : ‖Φ z‖ = ‖z‖ := by
    rcases hz with hz | hz
    · rw [hin m.symm h1 hz, hz]
    · have hz' := mem_ring_diff.2 (.inr hz)
      refine ((norm_mem_of_mem_diff m.symm hz').resolve_left fun h => ?_).trans hz.symm
      have := hin m (by rw [← h1, m.invOn.1 h1r, h1]) h
      rw [m.invOn.1 hz'.1, hz] at this
      norm_num at this
  let U : Set ℂ := {z | ‖z‖ ∈ Ioo 1 2}
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hUr : U ⊆ ring := fun _ hz => Ioo_subset_Icc_self hz
  have hcl : closure U = ring :=
    (closure_minimal hUr (isClosed_Icc.preimage continuous_norm)).antisymm ring_subset_closure
  have h0 {z : ℂ} (hz : z ∈ ring) : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz.1)
  let f : ℂ → ℂ := fun z => Φ z / z
  have hf0 : ∀ z ∈ closure U, f z ≠ 0 := fun z hz =>
    div_ne_zero (h0 (m.bijOn.mapsTo (hcl ▸ hz))) (h0 (hcl ▸ hz))
  have hf : DiffContOnCl ℂ f U := by
    refine ⟨DifferentiableOn.div (mdifferentiableOn_iff_differentiableOn.1
      ((m.mdifferentiableOn trivial).mono interior_ring.ge)) differentiableOn_id fun z hz =>
        h0 (hUr hz), ?_⟩
    rw [hcl]
    exact m.continuousOn.div continuousOn_id fun z hz => h0 hz
  have hfr {z : ℂ} (hz : z ∈ frontier U) : ‖f z‖ = 1 := by
    rw [frontier, hcl, hUo.interior_eq, show U = interior ring from interior_ring.symm] at hz
    rw [norm_div, hnorm (mem_ring_diff.1 hz),
      div_self (norm_ne_zero_iff.2 (h0 hz.1))]
  have hUb : Bornology.IsBounded U := Metric.isBounded_closedBall.subset fun z hz =>
    mem_closedBall_zero_iff.2 hz.2.le
  have hf1 {z : ℂ} (hz : z ∈ closure U) : ‖f z‖ = 1 := by
    refine (Complex.norm_le_of_forall_mem_frontier_norm_le hUb hf (fun w hw => (hfr hw).le)
      hz).antisymm ?_
    have := Complex.norm_le_of_forall_mem_frontier_norm_le hUb (hf.inv hf0) (C := 1)
      (fun w hw => by rw [Pi.inv_apply, norm_inv, hfr hw, inv_one]) hz
    rw [Pi.inv_apply, norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (hf0 z hz))).1 this
  have hconst : EqOn f (const ℂ (f (3 / 2))) ring := by
    rw [← hcl]
    have h2 : (3 / 2 : ℂ) ∈ U := by
      change ‖_‖ ∈ Ioo 1 2
      norm_num
    exact Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm (isPreconnected_setOf_norm_mem
      isPreconnected_Ioo fun t ht => (one_pos.trans ht.1).le) hUo hf h2 fun z hz =>
        ((hf1 (subset_closure hz)).trans (hf1 (subset_closure h2)).symm).le
  refine fun z hz => (div_eq_one_iff_eq (h0 hz)).1 ((hconst hz).trans ((hconst h1r).symm.trans ?_))
  change Φ 1 / 1 = 1
  rw [h1, div_one]

/-- The points `1` and `2` can be moved to each point of the two circles. -/
theorem exists_pieceMap_ring {a : ℂ} (ha : ‖a‖ ∈ ({1, 2} : Set ℝ)) :
    ∃ Φ Ψ : ℂ → ℂ, PieceMap True ring ring Φ Ψ ∧ Φ 1 = a := by
  have h (t : ℝ) (ht : t ∈ Icc 1 2) : 0 < t ∧ 2 / t ∈ Icc 1 2 :=
    have h0 := one_pos.trans_le ht.1
    ⟨h0, (one_le_div h0).2 ht.2, div_le_self two_pos.le ht.1⟩
  rcases ha with ha | ha
  · refine ⟨_, _, (pieceMap_div h (a := 2 * a) ?_).comp (pieceMap_div h (Complex.norm_ofNat 2)), ?_⟩
    · rw [norm_mul, ha, Complex.norm_ofNat, mul_one]
    · simp
  · exact ⟨_, _, pieceMap_div h ha, div_one a⟩

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}
  {c : BoundaryCoordinates X n} {i : Fin n} {Φ : ℂ → X} {Ψ : X → ℂ}

/-- Each circle of the ring goes to one hole. -/
theorem eq_of_mem_disc (m : PieceMap True ring (piece c i) Φ Ψ) {z w : ℂ}
    (hz : ‖z‖ ∈ ({1, 2} : Set ℝ)) (hzw : ‖z‖ = ‖w‖) {j k : Fin n} (hj : Φ z ∈ disc c j)
    (hk : Φ w ∈ disc c k) : j = k := by
  by_contra hjk
  have hmem {v : ℂ} (hv : ‖v‖ = ‖z‖) : Φ v ∈ piece c i \ interior (piece c i) :=
    mem_diff_interior m (hv ▸ hz)
  have hring {v : ℂ} (hv : ‖v‖ = ‖z‖) : v ∈ ring :=
    (mem_ring_diff.2 (hv ▸ hz)).1
  obtain ⟨x, -, hxj, hx⟩ := isPreconnected_closed_iff.1
    ((isPreconnected_setOf_norm_eq (norm_nonneg z)).image Φ (m.continuousOn.mono fun v => hring))
    (disc c j) (⋃ k ∈ {k | k ≠ j}, disc c k) (isCompact_disc c j).isClosed
    ((toFinite _).isClosed_biUnion fun k _ => (isCompact_disc c k).isClosed) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨l, ζ, -, hl⟩ := exists_boundaryParam_of_notMem_interior (hmem hv).1 (hmem hv).2
      have hl' := hl ▸ boundaryParam_mem_disc c l ζ
      by_cases hlj : l = j
      · exact .inl (hlj ▸ hl')
      · exact .inr (mem_biUnion hlj hl')) ⟨_, ⟨z, rfl, rfl⟩, hj⟩
    ⟨_, ⟨w, hzw.symm, rfl⟩, mem_biUnion (Ne.symm hjk) hk⟩
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
  exact disjoint_left.1 (c.pairwise_disjoint hl) hxl hxj

/-- An annulus of modulus `1` is isomorphic to the closed ring. -/
theorem exists_pieceMap_of_isAnnulusOfModulus [CompactSpace X]
    (h : RiemannSurface.IsAnnulusOfModulus
      (⟨interior (piece c i), isOpen_interior⟩ : TopologicalSpace.Opens X) 1) :
    ∃ Φ Ψ, PieceMap True ring (piece c i) Φ Ψ := by
  obtain ⟨-, ⟨b⟩⟩ := h
  have m : PieceMap True univ univ b.toEquiv.symm b.toEquiv :=
    ⟨bijOn_univ.2 b.toEquiv.symm.bijective, ⟨fun x _ => b.right_inv x, fun y _ => b.left_inv y⟩,
      b.mdifferentiable_invFun.continuous.continuousOn,
      b.mdifferentiable_toFun.continuous.continuousOn,
      fun _ => b.mdifferentiable_invFun.mdifferentiableOn⟩
  have hA : (standardAnnulus 1 : Set ℂ) = {w | ‖w‖ ∈ Ioo 1 2} := by
    change norm ⁻¹' Ioo 1 (1 + 1) = _
    rw [one_add_one_eq_two]
    rfl
  have h2 : (3 / 2 : ℂ) ∈ (standardAnnulus 1 : Set ℂ) := by
    rw [hA]
    change ‖_‖ ∈ Ioo 1 2
    norm_num
  obtain ⟨G, F, m', -⟩ := m.exists_image (contMDiff_subtype_val.mdifferentiable one_ne_zero)
    (standardAnnulus 1).isOpenEmbedding' (contMDiff_subtype_val.mdifferentiable one_ne_zero)
    (TopologicalSpace.Opens.isOpenEmbedding' _) ⟨3 / 2, h2⟩
  rw [image_univ, image_univ, Subtype.range_val, Subtype.range_val, hA] at m'
  exact exists_extension m'

end Surface

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β}
  {c : Fin β.numClosed}

/-- **The coordinate of an annulus**: the component of a closed boundary that is an annulus of
modulus `1` has one other hole, and the cut ends there. -/
theorem exists_isCutEnd (h : RiemannSurface.IsAnnulusOfModulus
      (⟨interior (connectedComponent (S.coords.point (S.closedOut c)) ∩ S.coords.surface),
        isOpen_interior⟩ : TopologicalSpace.Opens S.carrier) 1) :
    ∃ i ζ, IsCutEnd S c i ζ := by
  have := S.compactSpace
  obtain ⟨Φ₀, Ψ₀, m₀⟩ := exists_pieceMap_of_isAnnulusOfModulus h
  have hmark := boundaryParam_mem_diff (c := S.coords) (i := S.closedOut c) mem_connectedComponent
  obtain ⟨Θ, Θ', mΘ, hΘ⟩ := exists_pieceMap_ring (norm_mem_of_mem_diff m₀ (hmark (S.closedMark c)))
  have m := m₀.comp mΘ
  have h1 : (Φ₀ ∘ Θ) 1 = S.coords.boundaryParam (S.closedOut c) (S.closedMark c) := by
    rw [comp_apply, hΘ, m₀.invOn.2 (hmark _).1]
  have h2 := mem_diff_interior m (z := 2) (.inr (Complex.norm_ofNat 2))
  obtain ⟨i, ζ, hi, hζ⟩ := exists_boundaryParam_of_notMem_interior h2.1 h2.2
  refine ⟨i, ζ, fun j => ⟨fun hj => ?_, ?_⟩, ?_, _, ⟨⟨_, m⟩, h1⟩, hζ.symm⟩
  · have hj' := boundaryParam_mem_diff (connectedComponent_eq hi ▸ hj) 1
    have hval := (m.invOn.2 hj'.1).symm ▸ boundaryParam_mem_disc S.coords j 1
    rcases norm_mem_of_mem_diff m hj' with hn | hn
    · exact .inr (eq_of_mem_disc m (.inl hn) (hn.trans norm_one.symm) hval
        (h1 ▸ boundaryParam_mem_disc _ _ _))
    · exact .inl (eq_of_mem_disc m (.inr hn) (hn.trans (Complex.norm_ofNat 2).symm) hval
        (hζ ▸ boundaryParam_mem_disc _ _ _))
  · rintro (rfl | rfl)
    · exact mem_connectedComponent
    · exact connectedComponent_eq hi ▸ mem_connectedComponent
  · rintro rfl
    have := norm_eq_of_isPreconnected m
      (isPreconnected_range (continuous_boundaryParam S.coords (S.closedOut c)))
      (range_subset_iff.2 hmark) (mem_range_self ζ) (mem_range_self (S.closedMark c))
    rw [hζ, ← h1, m.invOn.1 (mem_ring_diff.2 (.inr (Complex.norm_ofNat 2))).1,
      m.invOn.1 (mem_ring_diff.2 (.inl norm_one)).1] at this
    norm_num at this

/-- An annulus has only one coordinate. -/
theorem IsCoordinate.eqOn {Φ Φ' : ℂ → S.carrier} (h : IsCoordinate S c Φ)
    (h' : IsCoordinate S c Φ') : EqOn Φ Φ' ring := by
  obtain ⟨⟨Ψ, m⟩, h1⟩ := h
  obtain ⟨⟨Ψ', m'⟩, h1'⟩ := h'
  have := eqOn_id_of_pieceMap (m'.symm.comp m) (by
    rw [comp_apply, h1, ← h1', m'.invOn.1 ⟨norm_one.ge, norm_one.trans_le one_le_two⟩])
  exact fun z hz => (m'.invOn.2 (m.bijOn.mapsTo hz)).symm.trans (congrArg Φ' (this hz))

end FurtherNotions.SurfaceStrata
