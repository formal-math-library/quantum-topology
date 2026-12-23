/-
The bifold of a foam exists.
-/
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalExists
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Extend
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamTetrahedra
import Canon.Lemmas.FurtherProofs.ConicalBifolds.StandardExists
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Bifolds of foams exist

The completed cobordism of a foam has a bifold structure in normal coordinates, which is given at
the two ends.  At the tetrahedral points it is the quotient of four-space by the even sign changes
of its axes.

## Main result

* `FoamBifolds.exists_foamBifold`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb GaugeAnalysis FurtherProofs.FoamMaps StatementNotions.ConicalBifold

noncomputable section

namespace FoamBifolds

variable {S S₀ S₁ Z : Set SpaceTime} {ε : ℝ}

/-- Bifolds in normal coordinates with given ends. -/
private theorem exists_bifoldAtlas_of_ends (B₀ : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S₀)
    (B₁ : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S₁) (hS : IsClosed S)
    (hK : IsCompact (S ∩ {q | q.1 ∈ Icc 0 1})) (hε : 0 < ε) (hε1 : ε < 1)
    (h₀ : ∀ q : SpaceTime, q.1 < ε → (q ∈ S₀ ↔ q ∈ S))
    (h₁ : ∀ q : SpaceTime, 1 - ε < q.1 → (q ∈ S₁ ↔ q ∈ S))
    (hB₀ : ∀ q ∈ S₀, B₀.IsConicalAt q) (hB₁ : ∀ q ∈ S₁, B₁.IsConicalAt q)
    (hP : {q | HasTetrahedralModel S q}.Finite) (hf : ∀ q ∈ S, IsSurfaceAt S q ∨
      (∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel S q (seamModel d)) ∨ q.1 ∈ Icc ε (1 - ε) ∧ HasTetrahedralModel S q) :
    ∃ A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S, (∀ q ∈ S, A.IsConicalAt q) ∧
      (∀ q, HasTetrahedralModel S q → ∃ ψ : OpenPartialHomeomorph SpaceTime SpaceTime, ψ 0 = q ∧
        IsCone A ψ ∧ (HasLocalModel S q tetrahedralCone →
          IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0)) ∧
        ∀ q : SpaceTime, (q.1 < ε / 2 → B₀.IsIsoAt A id q) ∧
          (1 - ε / 2 < q.1 → B₁.IsIsoAt A id q) := by
  set P := {q | HasTetrahedralModel S q}
  have hPε {q} (hq : q ∈ P) : q.1 ∈ Icc ε (1 - ε) := by
    obtain h | ⟨d, hd, hd', h⟩ | h := hf q (HasTetrahedralModel.mem hq)
    exacts [(HasTetrahedralModel.not_isSurfaceAt hq h).elim,
      (HasTetrahedralModel.not_isSeamAt hq (isSeamAt_of_seamModel hd hd' h)).elim, h.1]
  have hPf := hP.to_subtype
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  let O : Bool ⊕ P → Set SpaceTime := Sum.elim
    (fun b => cond b {q | 1 - ε / 2 ≤ q.1} {q | q.1 ≤ ε / 2})
    fun q => U q ∩ {r | r.1 ∈ Ioo (ε / 2) (1 - ε / 2)}
  have hO : Pairwise fun i j => Disjoint (O i) (O j) := by
    have h1 (r : SpaceTime) (h : 1 - ε / 2 ≤ r.1) (h' : r.1 ≤ ε / 2) : False := by linarith
    rintro ((_ | _) | q) ((_ | _) | q') h
    · exact (h rfl).elim
    · exact Set.disjoint_left.2 fun r hr hr' => h1 r hr' hr
    · exact Set.disjoint_left.2 fun r hr hr' => hr'.2.1.not_ge hr
    · exact Set.disjoint_left.2 fun r hr hr' => h1 r hr hr'
    · exact (h rfl).elim
    · exact Set.disjoint_left.2 fun r hr hr' => hr'.2.2.not_ge hr
    · exact Set.disjoint_left.2 fun r hr hr' => hr.2.1.not_ge hr'
    · exact Set.disjoint_left.2 fun r hr hr' => hr.2.2.not_ge hr'
    · exact (hUd q.2 q'.2 fun e => h (congrArg _ (Subtype.ext e))).mono inter_subset_left
        inter_subset_left
  have key : ∀ j : Bool ⊕ P, ∃ (S' C : Set SpaceTime)
      (B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S'), IsClosed C ∧ C ⊆ O j ∧
        (∀ q ∈ C, ∀ᶠ r in 𝓝 q, r ∈ S' ↔ r ∈ S) ∧ (∀ q ∈ S', B.IsConicalAt q) ∧
          (j = .inl false → C = {q | q.1 ≤ ε / 2} ∧ ∀ q, B₀.IsIsoAt B id q) ∧
            (j = .inl true → C = {q | 1 - ε / 2 ≤ q.1} ∧ ∀ q, B₁.IsIsoAt B id q) ∧
              ∀ q : P, j = .inr q → C ∈ 𝓝 q.1 ∧
                ∃ ψ : OpenPartialHomeomorph SpaceTime SpaceTime, ψ 0 = q ∧ IsCone B ψ ∧
                  (HasLocalModel S q tetrahedralCone →
                    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0) := by
    rintro ((_ | _) | q)
    · refine ⟨S₀, {q | q.1 ≤ ε / 2}, B₀, isClosed_le continuous_fst continuous_const, subset_rfl,
        fun q (hq : q.1 ≤ ε / 2) => ?_, hB₀, fun _ => ⟨rfl, fun q => .refl B₀ q⟩, nofun, nofun⟩
      exact (continuous_fst.continuousAt.eventually (eventually_lt_nhds (by linarith))).mono h₀
    · refine ⟨S₁, {q | 1 - ε / 2 ≤ q.1}, B₁, isClosed_le continuous_const continuous_fst,
        subset_rfl, fun q (hq : 1 - ε / 2 ≤ q.1) => ?_, hB₁, nofun,
        fun _ => ⟨rfl, fun q => .refl B₁ q⟩, nofun⟩
      exact (continuous_fst.continuousAt.eventually (eventually_gt_nhds (by linarith))).mono h₁
    · have h1 := hPε q.2
      have h2 : O (.inr q) ∈ 𝓝 q.1 := inter_mem ((hU q).2.mem_nhds (hU q).1)
        (continuous_fst.continuousAt (Ioo_mem_nhds (by linarith [h1.1]) (by linarith [h1.2])))
      obtain ⟨S', C, B, ψ, h3, h4, h5, h6, h7, h8⟩ := exists_isCone q.2 h2
      refine ⟨S', C, B, h3, h5, h6, h7, nofun, nofun, fun q' h9 => ?_⟩
      obtain rfl : q = q' := Sum.inr_injective h9
      exact ⟨h4, ψ, h8⟩
  choose S' C B hC hCO hCS hBc hB hB' hBP using key
  have h2 : closure (S \ ⋃ j, C j) ⊆ S ∩ {q | q.1 ∈ Icc 0 1} := by
    refine closure_minimal (fun q hq => ⟨hq.1, ?_, ?_⟩) (hS.inter (isClosed_Icc.preimage
      continuous_fst))
    · by_contra! h3
      exact hq.2 (mem_iUnion.2 ⟨.inl false, (hB _ rfl).1 ▸ (by linarith : q.1 ≤ ε / 2)⟩)
    · by_contra! h3
      exact hq.2 (mem_iUnion.2 ⟨.inl true, (hB' _ rfl).1 ▸ (by linarith : 1 - ε / 2 ≤ q.1)⟩)
  obtain ⟨A, hA, hA'⟩ := exists_bifoldAtlas_isConicalAt B hS hC
    (fun i j h => (hO h).mono (hCO i) (hCO j)) hCS (hK.of_isClosed_subset isClosed_closure h2)
      (fun j p hp => (hCS j p hp.1).mono fun q hq hqS => hBc j q (hq.2 hqS)) fun p hp =>
        (hf p (h2 hp).1).imp_right fun h => h.resolve_right fun h3 => by
          obtain ⟨q, hq, -, hq'⟩ := mem_closure_iff_nhds.1 hp _ (hBP _ ⟨p, h3.2⟩ rfl).1
          exact hq' (mem_iUnion.2 ⟨_, hq⟩)
  refine ⟨A, fun q hq => ?_, fun q hq => ?_, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · by_cases h3 : ∀ j, q ∉ C j
    · exact hA' q hq h3
    · push Not at h3
      obtain ⟨j, hj⟩ := h3
      have h4 := (hCS j q hj).self_of_nhds.2 hq
      exact (hA j q hj).isConicalAt ((Diffeomorph.refl _ _ _).isLocalDiffeomorph q) h4 (hBc j q h4)
  · obtain ⟨h3, ψ, h4, h5, h6⟩ := hBP (.inr ⟨q, hq⟩) ⟨q, hq⟩ rfl
    exact ⟨ψ, h4, ⟨h5.1, h5.2.trans (hA _ _ (h4 ▸ mem_of_mem_nhds h3))⟩, h6⟩
  · obtain ⟨h3, h4⟩ := hB _ rfl
    exact (h4 q).trans (hA (.inl false) q (h3 ▸ hq.le))
  · obtain ⟨h3, h4⟩ := hB' _ rfl
    exact (h4 q).trans (hA (.inl true) q (h3 ▸ hq.le))

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}
  {A₀ : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K₀ r₀)}
  {A₁ : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K₁ r₁)}

private theorem isIsoAt_id {X X' : Set CylinderSpace}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace X}
    {A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace X'}
    {B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} {q : SpaceTime} (h : B.IsIsoAt A toCylinder q)
    (h' : B.IsIsoAt A' toCylinder q) : A.IsIsoAt A' id (toCylinder q) := by
  have h1 := Function.leftInverse_invFun injective_toCylinder
  refine ((h.symm (.of_forall h1)).trans (by rwa [h1])).congr ?_
  filter_upwards [isLocalDiffeomorph_toCylinder.isOpen_range.mem_nhds ⟨q, rfl⟩] with p hp
  exact (Function.invFun_eq hp).symm

/-- **The bifold of a foam exists**, with given bifolds in normal coordinates at the ends. -/
theorem exists_foamBifold (hρ : IsBallPath F r₀ r₁ ρ)
    (hc : ∃ ε > 0, ∀ t, (t < ε → ρ t = r₀) ∧ (1 - ε < t → ρ t = r₁))
    (h₀ : ∀ p ∈ sharpSet K₀ r₀, A₀.IsConicalAt p) (h₁ : ∀ p ∈ sharpSet K₁ r₁, A₁.IsConicalAt p) :
    ∃ (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)) (δ : ℝ), 0 < δ ∧
      (∀ p ∈ foamSharpSet F ρ, A.IsConicalAt p) ∧
      (∀ q ∈ F.tetrahedralPoints, ∃ ψ : OpenPartialHomeomorph SpaceTime CylinderSpace,
        ψ 0 = toCylinder q ∧ IsCone A ψ ∧ (q ∈ F.regularTetrahedralPoints →
          IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ 0)) ∧
      ∀ p : CylinderSpace, (p.1 < δ → (WebProductCylinder.atlas A₀).IsIsoAt A id p) ∧
        (1 - δ < p.1 → (WebProductCylinder.atlas A₁).IsIsoAt A id p) := by
  obtain ⟨ε₁, hε₁, hs₀, hs₁⟩ := exists_foamSlice_eq F
  obtain ⟨ε₂, hε₂, hc⟩ := hc
  obtain ⟨ε, hε, hεε⟩ := exists_between (lt_min (lt_min hε₁ hε₂) one_pos)
  simp only [lt_min_iff] at hεε
  set X := foamSharpSet F ρ
  have hX (p : CylinderSpace) : p ∈ X ↔
      p.2 ∈ toSphere '' foamSlice F p.1 ∪ fromInfinity '' hopfLink (ρ p.1) := .rfl
  have hX₀ (p : CylinderSpace) (hp : p.1 < ε) : p ∈ univ ×ˢ sharpSet K₀ r₀ ↔ p ∈ X := by
    rw [hX, hs₀ _ (by linarith), (hc _).1 (by linarith), mem_prod, and_iff_right (mem_univ _)]
    rfl
  have hX₁ (p : CylinderSpace) (hp : 1 - ε < p.1) : p ∈ univ ×ˢ sharpSet K₁ r₁ ↔ p ∈ X := by
    rw [hX, hs₁ _ (by linarith), (hc _).2 (by linarith), mem_prod, and_iff_right (mem_univ _)]
    rfl
  obtain ⟨B₀, hB₀⟩ := exists_restrict (WebProductCylinder.atlas A₀) isLocalDiffeomorph_toCylinder
    injective_toCylinder
  obtain ⟨B₁, hB₁⟩ := exists_restrict (WebProductCylinder.atlas A₁) isLocalDiffeomorph_toCylinder
    injective_toCylinder
  have hf : ∀ q ∈ toCylinder ⁻¹' X, IsSurfaceAt (toCylinder ⁻¹' X) q ∨
      (∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel (toCylinder ⁻¹' X) q (seamModel d)) ∨
          q.1 ∈ Icc ε (1 - ε) ∧ HasTetrahedralModel (toCylinder ⁻¹' X) q := fun q hq => by
    by_cases hqF : q.2 ∈ foamSlice F q.1
    · have h2 := eventually_toCylinder_mem_iff hρ hqF
      obtain h3 | h3 := lt_or_ge q.1 ε
      · refine (isSurfaceAt_or_seamModel_of_web (K := K₀) hq ?_).imp_right .inl
        filter_upwards [h2, continuous_fst.continuousAt (Iio_mem_nhds h3)] with r h4 h5
        rw [mem_preimage, h4, hs₀ _ (h5.trans (by linarith))]
      obtain h4 | h4 := lt_or_ge (1 - ε) q.1
      · refine (isSurfaceAt_or_seamModel_of_web (K := K₁) hq ?_).imp_right .inl
        filter_upwards [h2, continuous_fst.continuousAt (Ioi_mem_nhds h4)] with r h5 h6
        rw [mem_preimage, h5, hs₁ _ (h6.trans' (by linarith))]
      have hq1 : q.1 ∈ Ioo 0 1 := ⟨hε.trans_le h3, h4.trans_lt (by linarith)⟩
      rw [foamSlice_of_mem (Ioo_subset_Icc_self hq1)] at hqF
      have key {Y} := (hasLocalModel_preimage_toCylinder_iff hρ hqF hq1 (X := Y)).2
      obtain h5 | ⟨d, hd, hd', h5⟩ | ⟨v, mid, hv, h5⟩ := F.model q hqF hq1.1 hq1.2
      exacts [.inl (isSurfaceAt_of_facetModel (key h5)), .inr (.inl ⟨d, hd, hd', key h5⟩),
        .inr (.inr ⟨⟨h3, h4⟩, v, mid, hv, key h5⟩)]
    · exact .inl (isSurfaceAt_of_notMem_foamSlice hρ hq hqF)
  obtain ⟨B, hB, hBT, hBe⟩ := exists_bifoldAtlas_of_ends B₀ B₁
    ((isClosed_foamSharpSet hρ.1 hρ.2.1).preimage
      isLocalDiffeomorph_toCylinder.contMDiff.continuous)
    (isCompact_preimage_foamSharpSet hρ) hε hεε.2 (fun q hq => hX₀ _ hq) (fun q hq => hX₁ _ hq)
    (fun q hq => (hB₀ q).2 (isConicalAt_atlas (h₀ _ hq.2)))
    (fun q hq => (hB₁ q).2 (isConicalAt_atlas (h₁ _ hq.2)))
    ((StandardPosition.finite_tetrahedralPoints F).subset fun q =>
      (hasTetrahedralModel_iff hρ).1) hf
  obtain ⟨A, hA⟩ := exists_extend isLocalDiffeomorph_toCylinder injective_toCylinder
    (f := fromLinks ρ ∘ timeEquiv.symm)
    (fun z => (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph z).comp _ _
      (isLocalDiffeomorph_fromLinks hρ.1 hρ.2.1 _))
    ((injective_fromLinks hρ.2.1).comp timeEquiv.symm.injective)
    (isClosed_foamSharpSet hρ.1 hρ.2.1) (fun p => (mem_range_toCylinder_or hρ.2.1 p).imp_right
      fun h => ⟨by
        rw [timeEquiv.symm.surjective.range_comp]
        exact h.1, h.2⟩) B
  refine ⟨A, ε / 2, half_pos hε, fun p hp => ?_, fun q hq => ?_,
    fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (mem_range_toCylinder_or hρ.2.1 p).resolve_right fun h => h.2 hp
    exact (hA q).2 (hB q hp)
  · obtain ⟨ψ, rfl, hψ, hi⟩ := hBT q ((hasTetrahedralModel_iff hρ).2 hq)
    let e := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      isLocalDiffeomorph_toCylinder.contMDiff.continuous injective_toCylinder
        isLocalDiffeomorph_toCylinder.isOpenMap).toOpenPartialHomeomorph toCylinder
    exact ⟨ψ.trans e, rfl, ⟨⟨hψ.1, trivial⟩, hψ.2.trans (hA _).1⟩, fun h =>
      (hi ((hasLocalModel_preimage_toCylinder_iff hρ hq.1 hq.2.1).2 h.2.2)).comp (g := toCylinder)
        _ _ (isLocalDiffeomorph_toCylinder _)⟩
  · obtain ⟨q, rfl⟩ | ⟨-, h2⟩ := mem_range_toCylinder_or (F := F) hρ.2.1 p
    · exact isIsoAt_id (hB₀ q).1 (((hBe q).1 hp).trans (hA q).1)
    · exact (BifoldAtlas.isIsoAt_iff_of_notMem (mt (hX₀ p (by linarith)).1 h2) h2).2
        ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p)
  · obtain ⟨q, rfl⟩ | ⟨-, h2⟩ := mem_range_toCylinder_or (F := F) hρ.2.1 p
    · exact isIsoAt_id (hB₁ q).1 (((hBe q).2 hp).trans (hA q).1)
    · exact (BifoldAtlas.isIsoAt_iff_of_notMem (mt (hX₁ p (by linarith)).1 h2) h2).2
        ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p)

end FoamBifolds
