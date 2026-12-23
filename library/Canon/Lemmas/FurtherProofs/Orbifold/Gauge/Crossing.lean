/-
The bundle over a hypersurface which crosses others.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# The bundle over a hypersurface which crosses others

Near a hypersurface in an orbifold a bundle is isomorphic to a cylinder.  Over some pieces of the
hypersurface it is given as the cylinder over another bundle, with another metric.  Then the bundle
over the hypersurface may be chosen such that it is the given one over these pieces.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_bundle_of_crossing`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z]
  [OrbifoldSpace J Z] {S : MetricFrame J Z 3} {B : QuaternionBundle S}
  {c : OpenPartialHomeomorph (ℝ × Z) M} {n : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

section Piece

variable {X : Type*} [TopologicalSpace X] {i : OpenPartialHomeomorph X Z}

/-- The cylinder over a piece of the hypersurface, in the orbifold. -/
private def piece (i : OpenPartialHomeomorph X Z) (c : OpenPartialHomeomorph (ℝ × Z) M) :
    OpenPartialHomeomorph (ℝ × X) M :=
  ((OpenPartialHomeomorph.refl ℝ).prod i).trans c

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [OrbifoldSpace I M] [OrbifoldSpace J Z] in
private theorem mem_source_iff {p : ℝ × Z} :
    p ∈ (c.trans (piece i c).symm).source ↔ p ∈ c.source ∧ p.2 ∈ i.target := by
  refine and_congr_right fun hp => ?_
  show c p ∈ c.target ∧ c.symm (c p) ∈ univ ×ˢ i.target ↔ _
  rw [c.left_inv hp]
  exact ⟨fun h => h.2.2, fun h => ⟨c.map_source hp, mem_univ _, h⟩⟩

private theorem trans_symm_apply {p : ℝ × Z} (hp : p ∈ c.source) :
    c.trans (piece i c).symm p = (p.1, i.symm p.2) := by
  show ((c.symm (c p)).1, i.symm (c.symm (c p)).2) = _
  rw [c.left_inv hp]

variable [OrbifoldSpace J X] {S' : MetricFrame J X 3} {P : QuaternionBundle S'}

/-- The isomorphism with the piece may be taken at other times. -/
private theorem isCovered_comp_time (hF : B.cylinder.IsCovered F.toMetricBundle c n)
    (hP : P.cylinder.IsCovered F.toMetricBundle (piece i c) fun _ => .refl ℝ ℍ[ℝ]) {θ : ℝ × Z → ℝ}
    (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) θ) (hθc : ∀ p ∈ c.source, (θ p, p.2) ∈ c.source) :
    B.cylinder.IsCovered P.cylinder.toMetricBundle (c.trans (piece i c).symm)
      fun p => n (θ p, p.2) :=
  (hF.trans hP.symm).comp_time (j := i.symm)
    (fun _ hp => ⟨(mem_source_iff.1 hp).2, trans_symm_apply hp.1⟩) hθ fun p hp =>
      ⟨mem_source_iff.2 ⟨hθc p hp.1, (mem_source_iff.1 hp).2⟩, trans_symm_apply hp.1⟩

end Piece

variable [I.Boundaryless] [J.Boundaryless] [T2Space Z] {κ : Type*} [Finite κ] {X : κ → Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, OrbifoldSpace J (X k)] {S' : ∀ k, MetricFrame J (X k) 3}
  {P : ∀ k, QuaternionBundle (S' k)} {A : T.Stretch}

/-- **The bundle along a hypersurface which crosses others.**  Near the hypersurface `c (0, y)` a
bundle is isomorphic to a cylinder.  Over the disjoint pieces `i k` it is already a cylinder, with
another metric.  Then the bundle over the hypersurface can be changed so that it is that of the
pieces near the closed set `C`. -/
theorem QuaternionBundle.exists_bundle_of_crossing {δ : ℝ} (hδ : 0 < δ)
    (hc : c.source = Ioo (-δ) δ ×ˢ univ) (hT : S.cylinder.IsPositive T c)
    (hn : ∀ x p q, n x (p * q) = n x p * n x q) (hF : B.cylinder.IsCovered F.toMetricBundle c n)
    {i : ∀ k, OpenPartialHomeomorph (X k) Z} (hi : Pairwise (onFun Disjoint fun k => (i k).target))
    (hP : ∀ k, (P k).cylinder.toMetricBundle.IsIdentification
      (F.stretch A).toMetricBundle (((OpenPartialHomeomorph.refl ℝ).prod (i k)).trans c))
    {C : Set Z} (hC : IsClosed C) (hCi : C ⊆ ⋃ k, (i k).target) :
    ∃ (S₁ : MetricFrame J Z 3) (B₁ : QuaternionBundle S₁) (V : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (n₁ : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (W : Set Z) (hW : IsOpen W), C ⊆ W ∧
        S₁.IsPositive S (.refl Z) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        B.IsCovered B₁.toMetricBundle (.refl Z) V ∧ (∀ x p q, n₁ x (p * q) = n₁ x p * n₁ x q) ∧
        B₁.cylinder.IsCovered F.toMetricBundle c n₁ ∧ (∀ p, p.2 ∈ W → n₁ p = .refl ℝ ℍ[ℝ]) ∧
        B₁.cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle
          (c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)) := by
  classical
  have hcs {p : ℝ × Z} : p ∈ c.source ↔ |p.1| < δ := by
    rw [hc, abs_lt]
    exact and_iff_left (mem_univ p.2)
  have h0c (y : Z) : ((0 : ℝ), y) ∈ c.source := hcs.2 (by simpa using hδ)
  have hP' (k : κ) : (P k).cylinder.IsCovered F.toMetricBundle (piece (i k) c)
      fun _ => .refl ℝ ℍ[ℝ] := fun x hx => by
    obtain ⟨e, W, he⟩ := (hP k).isCovered x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  -- the isomorphism, which near `C` does not depend on the time
  have hχt := (isOpen_iUnion fun k => (i k).open_target).isClosed_compl
  obtain ⟨χ, hχ, h0, hχ1, hχ01⟩ := exists_isSmoothFunction_zero_one_nhds J hC hχt
    (disjoint_compl_right_iff_subset.2 hCi)
  obtain ⟨O, hO, hCO, hO0⟩ := eventually_nhdsSet_iff_exists.1 h0
  set m := fun p : ℝ × Z => n (χ p.2 * p.1, p.2) with hm
  have hmc : B.cylinder.IsCovered F.toMetricBundle c m := .of_forall fun p hp => by
    by_cases hk : ∃ k, p.2 ∈ (i k).target
    · obtain ⟨k, hk⟩ := hk
      have h1 := (isCovered_comp_time (θ := fun p => χ p.2 * p.1) hF (hP' k)
        ((hχ.comp contMDiff_snd).smul contMDiff_fst) fun p hp => hcs.2 (by
          rw [abs_mul, abs_of_nonneg (hχ01 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 _).2).trans_lt (hcs.1 hp))).trans
            (hP' k)
      have h2 := mem_source_iff.2 ⟨hp, hk⟩
      refine ⟨m, .rfl, (c.trans (piece (i k) c).symm).trans (piece (i k) c),
        ⟨h2, (piece (i k) c).map_target h2.2⟩, ?_, h1⟩
      filter_upwards [(c.trans (piece (i k) c).symm).open_source.mem_nhds h2] with q hq
      exact (piece (i k) c).right_inv hq.2
    · refine ⟨n, ?_, c, hp, .rfl, hF⟩
      have h2 := eventually_nhdsSet_iff_forall.1 hχ1 p.2 fun h => hk (mem_iUnion.1 h)
      filter_upwards [continuous_snd.continuousAt.eventually h2] with q hq
      show n q = n (χ q.2 * q.1, q.2)
      rw [show χ q.2 = 1 from hq, one_mul]
  -- the pieces of the hypersurface
  have h1 (k : κ) : B.IsCovered (P k).toMetricBundle (i k).symm fun y => n (0, y) :=
    MetricBundle.isCovered_of_cylinder fun y hy => by
      have h2 := mem_source_iff.2 ⟨h0c y, hy⟩
      refine ⟨_, _, 0, h2, isCovered_comp_time (θ := fun _ => 0) hF (hP' k) contMDiff_const
        fun p _ => h0c p.2, ?_⟩
      filter_upwards [(c.trans (piece (i k) c).symm).open_source.mem_nhds h2] with q hq
      exact ⟨trans_symm_apply hq.1, rfl⟩
  have h3 (k : κ) : (P k).IsCovered B.toMetricBundle (i k) fun x => (n (0, i k x)).symm :=
    (h1 k).symm
  have h4 (k : κ) : (S' k).IsPositive S (i k) := MetricFrame.isPositive_of_cylinder fun x hx => by
    have h5 := ((hP k).toIsIdentification.isPositive.trans
      ((MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive.stretch A)).trans hT.symm
    refine ⟨_, 0, ?_, h5, ?_⟩
    · exact ⟨⟨⟨⟨mem_univ _, hx⟩, h0c _⟩, mem_univ _⟩, c.map_source (h0c _)⟩
    filter_upwards [(piece (i k) c).open_source.mem_nhds ⟨⟨mem_univ _, hx⟩, h0c _⟩] with q hq
    exact c.left_inv hq.2
  -- the fibres, the metric and the connection of the pieces
  obtain ⟨η, ⟨q⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨F₁, R, hR, hF₁, h5⟩ := B.exists_withFibres (fun a => P (q.symm a))
    (fun a => h4 (q.symm a)) (fun a x _ _ => (n (0, i _ x)).injective (by simp [hn]))
    (fun a => h3 (q.symm a)) fun a a' haa' => hi (q.symm.injective.ne haa')
  have h6 (k : κ) : (P k).AgreesAlong F₁.toMetricBundle (i k) ∧
      EqOnRegular J (fun x => R (i k x)) (fun x => (n (0, i k x)).symm) (i k).source := by
    obtain ⟨a, rfl⟩ := q.symm.surjective k
    exact h5 a
  obtain ⟨S₁, B₁, ⟨hS₁, hB₁⟩, h7⟩ := exists_forall_isIdentification (F := F₁) (F' := P) (j := i) h4
    (fun k => (h6 k).1.isCovered) hi (C := fun k => C ∩ (⋃ l ∈ {l | l ≠ k}, (i l).target)ᶜ)
    (fun k => hC.inter (isOpen_biUnion fun l _ => (i l).open_target).isClosed_compl)
    fun k x hx => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hCi hx.1)
      by_contra hk
      exact hx.2 (mem_iUnion₂.2 ⟨l, fun h => hk (h ▸ hl), hl⟩)
  choose s hs hCs hid using h7
  set W := O ∩ ⋃ k, ((i k).restrOpen (s k) (hs k)).target
  have hW : IsOpen W :=
    hO.inter (isOpen_iUnion fun k => ((i k).restrOpen (s k) (hs k)).open_target)
  have hCW : C ⊆ W := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCi hx)
    refine ⟨hCO hx, mem_iUnion.2 ⟨k, hCs k ⟨hx, fun h => ?_⟩⟩⟩
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hi hl) hxl hk
  have hV : B.IsCovered B₁.toMetricBundle (.refl Z) fun y => (R y).symm := by
    have h8 := hF₁.symm.trans hB₁
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h8
    exact h8
  have hn' : B₁.cylinder.IsCovered F.toMetricBundle c fun p => (R p.2).trans (m p) := by
    have h8 := (hV.symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id).trans hmc
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_trans] at h8
    exact h8
  have hreg (z : Cover J Z) (hz : z ∈ regular) (hzW : proj z ∈ W) (t : ℝ) :
      (R (proj z)).trans (m (t, proj z)) = .refl ℝ ℍ[ℝ] := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzW.2
    have h8 := (i k).right_inv hk.1
    obtain ⟨e, he, -⟩ := h4 k _ ((i k).map_target hk.1)
    have h9 := (h6 k).2 (lift ((i k).symm (proj z))) ((he.mem_regular_iff he.lift_mem_source).1 (by
      rwa [he.apply_lift, h8, lift_mem_regular_iff])) (by
        rw [proj_lift]
        exact (i k).map_target hk.1)
    simp only [proj_lift, h8] at h9
    rw [h9, hm]
    simp only [hO0 _ hzW.1, zero_mul]
    exact LinearIsometryEquiv.symm_trans_self _
  have hid' : B₁.cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle
      (c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)) := .of_forall_exists fun p hp => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp.2.2.2
    have h8 := (hid k).cylinder.symm.trans (hP k)
    have h9 : p ∈ (((OpenPartialHomeomorph.refl ℝ).prod ((i k).restrOpen (s k) (hs k))).symm.trans
        (piece (i k) c)).source := by
      refine ⟨⟨mem_univ _, hk⟩, ⟨mem_univ _, (i k).map_target hk.1⟩, ?_⟩
      show (p.1, i k ((i k).symm p.2)) ∈ c.source
      rw [(i k).right_inv hk.1]
      exact hp.1
    refine ⟨_, h8, h9, ?_⟩
    filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds h9] with q hq
    show c q = c (q.1, i k ((i k).symm q.2))
    rw [(i k).right_inv hq.1.2.1]
  refine ⟨S₁, B₁, fun y => (R y).symm, fun p => if p.2 ∈ W then .refl ℝ ℍ[ℝ] else
    (R p.2).trans (m p), W, hW, hCW, hS₁, fun x p q => (R x).injective (by simp [hR]), hV,
      fun x p q => ?_, fun p hp => ?_, fun p hp => if_pos hp, hid'⟩
  · beta_reduce
    split_ifs
    · rfl
    · exact (congrArg _ (hR _ _ _)).trans (hn _ _ _)
  · by_cases hpW : p.2 ∈ W
    · obtain ⟨e, V, he⟩ := hid'.isCovered p ⟨hp, mem_univ _, hpW⟩
      exact ⟨e, V, he.toIsLift.congr fun z hz => ⟨(he.proj_mem_source hz).1, rfl⟩, he.isCovered,
        fun hz hz' => (he.apply_eq hz hz').trans (if_pos (he.proj_mem_source hz).2.2).symm⟩
    · obtain ⟨e, V, he⟩ := hn' p hp
      refine ⟨e, V, he.toIsLift, he.isCovered, fun {z} hz hz' => (he.apply_eq hz hz').trans ?_⟩
      by_cases h8 : (proj z : ℝ × Z).2 ∈ W
      · obtain rfl | hz' := hz'
        · rw [proj_lift] at h8
          exact absurd h8 hpW
        · exact (hreg z.2 hz'.2 h8 z.1).trans (if_pos h8).symm
      · exact (if_neg h8).symm

end FurtherProofs.Orbifold
