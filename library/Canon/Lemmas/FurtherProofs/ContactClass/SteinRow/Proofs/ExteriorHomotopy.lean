/-
The fields of a wound generator and the normal field of a surgery on a binding.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookField
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.NonzeroHomotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameFields
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.ThinPieces

/-!
# Fields joined on thin discs

The manifold of a surgery on a binding and that of the binding share the exterior of a wide tube
with its tunnels.  There the normal field of the fibres is joined to the fields across the pages of
the open book.  If the generator of the cores has the class of such a field, then the fields of the
wound generators over it are joined to the normal field on the surface, on discs of the lower
circles and on discs of the translates of the cores.

## Main results

* `FurtherProofs.ContactClass.BookFrame.isJoinedOn_normal`: the normal field off the tube.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_thin_discs`: the discs.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_isJoinedOn_normal`: the fields on them.
-/

open Set Function Topology Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.SpinClass HeegaardFloer FloerTheory.NegativeDefinite
open Bridge (tunnelCylinder)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- The points off the tube of the surgery are off the binding. -/
theorem notMem_range {x : X.carrier} (hx : x ∉ S.tube.1.closedTube) : x ∉ range (K 0) := by
  rintro ⟨t, rfl⟩
  rw [← S.tube.1.core] at hx
  exact hx (S.tube.1.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, rfl⟩)

/-- The shared part is off the tube of the surgery. -/
theorem notMem_closedTube {x : X.carrier} (hx : x ∈ B.shared) :
    x ∉ S.tube.1.closedTube := fun h => by
  have := X.t2Space
  rcases hx with hx | hx
  · exact disjoint_left.1
      (disjoint_closedTube_tunnelExterior (v := -2) (by simp) B.backTube_tube_apply) h hx
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hφ := B.isTunnelCharts
    obtain ⟨⟨s, w⟩, hw, h⟩ := S.tube.1.mem_closedTube_iff_one.1 h
    have h1 : S.tube.1 0 (s, w) = backTube B.tube 0 (s, starRingEnd ℂ (w / (-2))) := by
      rw [B.backTube_tube_apply, Complex.conj_conj, mul_div_cancel₀ _ (by norm_num)]
    have h2 : B.tunnel i q ∈ (backTube B.tube).openTube := by
      rw [← h, h1, Knot.Tube.apply_mem_openTube_iff, RCLike.norm_conj, norm_div]
      norm_num
      linarith [show ‖w‖ ≤ 1 from hw]
    rw [Knot.Tube.openTube_eq_diff] at h2
    refine h2.2 (mem_iUnion.2 ⟨0, ?_⟩)
    show q ∈ B.tunnel i ⁻¹' (backTube B.tube).boundaryTorus 0
    rw [preimage_boundaryTorus hφ]
    have h3 : q ∈ B.tunnel i ⁻¹' (backTube B.tube).closedTube := h2.1
    rw [hφ.2.2 i] at h3
    exact le_antisymm hq.2 h3

/-- **The normal field and the fields across the pages** are joined off the tube. -/
theorem isJoinedOn_normal {e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e' : Fin 3 → (x : S.result.carrier) → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbc : Continuous fun x => (⟨x, b x⟩ : TangentBundle (𝓡 3) X.carrier)) :
    IsJoinedOn (S.tube.1.closedTube)ᶜ
      ((fun y => frameMap he' y (S.normal.1 y)) ∘ B.dual.toBase.symm)
      fun x => frameChange he' e B.dual.toBase.symm x (frameMap he x (b x)) := by
  set Ψ := B.dual.toBase.symm
  set U := (S.tube.1.closedTube)ᶜ
  have hU : IsOpen U := S.tube.1.isClosed_closedTube.isOpen_compl
  have hK : ∀ x ∈ U, x ∉ range (K 0) := fun x => notMem_range
  have hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ U := fun x hx =>
    (toBase_symm_at B.dual (hK x hx)).1.contMDiffWithinAt
  have h1 : ContinuousOn (fun x => frameMap he' (Ψ x) (S.normal.1 (Ψ x))) U :=
    ((continuous_frameMap he').comp S.normal.2.1.1).comp_continuousOn hΨ.continuousOn
  have h2 : ContinuousOn (fun x => frameChange he' e Ψ x (frameMap he x (b x))) U :=
    (continuousOn_frameChange he' he hU (hΨ.of_le (by simp))).clm_apply
      ((continuous_frameMap he).comp hbc).continuousOn
  refine ⟨fun p => (1 - p.1) • frameMap he' (Ψ p.2) (S.normal.1 (Ψ p.2)) +
    p.1 • frameChange he' e Ψ p.2 (frameMap he p.2 (b p.2)), ?_, fun p hp => ?_, fun x _ => ?_⟩
  · have hs : ContinuousOn (fun p : ℝ × X.carrier => p.2) (Icc 0 1 ×ˢ U) := continuousOn_snd
    exact ((continuousOn_const.sub continuousOn_fst).smul (h1.comp hs fun p hp => hp.2)).add
      (continuousOn_fst.smul (h2.comp hs fun p hp => hp.2))
  · obtain ⟨t, x⟩ := p
    obtain ⟨⟨ht0, ht1⟩, hx⟩ : t ∈ Icc (0 : ℝ) 1 ∧ x ∈ U := hp
    have hα : 0 < angularSpeed S.fibration (Ψ x) (S.normal.1 (Ψ x)) := S.normal.2.2 (Ψ x)
    have hβ : 0 < angularSpeed S.fibration (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x (b x)) := by
      have hx' : x ∉ ⋃ i, range (K i) := fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hK x hx (by rwa [Subsingleton.elim i 0] at hi)
      have h3 := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℂ)) (f := Ψ)
        (g := S.fibration) x (S.isExtended.1.mdifferentiableAt (by simp))
        ((hΨ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (b x)
      have h4 : S.fibration ∘ Ψ =ᶠ[nhds x] ρ :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => B.fibration_symm hy
      rw [h4.mfderiv_eq] at h3
      exact (hb.pos x hx').trans_eq
        (congrArg₂ (fun a c : ℂ => (starRingEnd ℂ a * c).im) (B.fibration_symm hx).symm h3)
    have hsum : frameMap he' (Ψ x) ((1 - t) • S.normal.1 (Ψ x) +
        t • mfderiv (𝓡 3) (𝓡 3) Ψ x (b x)) = (1 - t) • frameMap he' (Ψ x) (S.normal.1 (Ψ x)) +
          t • frameChange he' e Ψ x (frameMap he x (b x)) := by
      rw [map_add, map_smul, map_smul, frameMap_apply he, frameChange_frameCoord,
        ← frameMap_apply he']
    show (1 - t) • frameMap he' (Ψ x) (S.normal.1 (Ψ x)) +
          t • frameChange he' e Ψ x (frameMap he x (b x)) ≠ 0
    rw [← hsum]
    intro h0
    have h6 := congrArg (angularSpeed S.fibration (Ψ x))
      (injective_frameMap he' (Ψ x) (h0.trans (map_zero _).symm))
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h6
    rcases ht0.eq_or_lt with rfl | ht
    · linarith
    · nlinarith [mul_pos ht hβ, mul_nonneg (sub_nonneg.2 ht1) hα.le]
  · simp

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- **Thin discs.**  The lower circles of a frame bound discs of the exterior, and the translates
of the cores discs of the upper side, in a closed part of the exterior and the cylinders that has no
interior. -/
theorem IsFrame.exists_thin_discs (hF : B.IsFrame F) {n : ℕ} {w : B.Surface}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) :
    ∃ K₀ : Set S.result.carrier, interior K₀ = ∅ ∧ K₀ ⊆ B.dual.toBase.symm '' B.shared ∧
      range B.placed ⊆ K₀ ∧
      (∀ i, ∃ d : ℂ → S.result.carrier, ContinuousOn d (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ B.lowerBody ∩ K₀) ∧
        ∀ u : Circle, d u = B.placed (F.lower i u)) ∧
      ∀ j ≠ Fin.last B.number, ∃ d : ℂ → S.result.carrier, ContinuousOn d (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ B.upperBody ∩ K₀) ∧
        ∀ u : Circle, d u = B.placed (F.wound (bumpShift n) j u) := by
  have := X.t2Space
  have := S.result.t2Space
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hμ := hT.index_eq
  have hφ := B.isTunnelCharts
  have hD := hF.isComplexHeegaardDiagram hw
  have hι := hD.complexStructure.isEmbedding
  have hιr := hD.complexStructure.range_eq
  choose L hL hLr _ hLu using hD.isPointed.lower_bounds
  -- the flat discs of the tunnels
  obtain ⟨D, hDc, hDi, hDm, -, hDu⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const
    fun _ => by simp
  have hcyl : ∀ z, D z ∈ tunnelCylinder := fun z =>
    ⟨(sq_add_sq_lt_one_of_mem_tunnelPiece ⟨(hDm z).2, (hDm z).1⟩).le, (hDm z).1.le⟩
  have hoff : ∀ i z, B.tunnel i (D z) ∉ range (K 0) := fun i z =>
    notMem_range (B.notMem_closedTube (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hcyl z)⟩)))
  let E : Fin B.number → closedBall (0 : ℂ) 1 → S.result.carrier := fun i z =>
    B.dual.toBase.symm (B.tunnel i (D z))
  have hE : ∀ i, IsEmbedding (E i) := fun i =>
    (Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun z =>
      (toBase_symm_at B.dual (hoff i z)).1.continuousAt.comp
        (f := fun z => B.tunnel i (D z)) ((continuous_chart hφ i).comp hDc).continuousAt)
      fun z z' h => hDi ((hφ.1 i).2 (B.dual.toBase.symm.injective h))).isEmbedding
  -- the part
  let f : Unit ⊕ Fin (B.number + 1) ⊕ Fin B.number → Set S.result.carrier :=
    Sum.elim (fun _ => range B.placed) (Sum.elim (fun i => range (L i)) fun i => range (E i))
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hf : ∀ k, IsClosed (f k) ∧ interior (f k) = ∅ ∧ f k ⊆ B.dual.toBase.symm '' B.shared := by
    have hlow : B.lowerBody ⊆ B.dual.toBase.symm '' B.shared := fun q hq =>
      ⟨B.dual.toBase q, Or.inl hq, B.dual.toBase.symm_apply_apply q⟩
    rintro (- | i | i)
    · exact ⟨(isCompact_range hι.continuous).isClosed, interior_range_of_surface hι,
        hιr.le.trans (inter_subset_left.trans hlow)⟩
    · exact ⟨(isCompact_range (hL i).continuous).isClosed, interior_range_of_isEmbedding (hL i),
        (hLr i).trans hlow⟩
    · refine ⟨(isCompact_range (hE i).continuous).isClosed,
        interior_range_of_isEmbedding (hE i), ?_⟩
      rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hcyl z)⟩))
  have hsub : ∀ k, f k ⊆ ⋃ k, f k := subset_iUnion f
  refine ⟨⋃ k, f k, ?_, iUnion_subset fun k => (hf k).2.2, hsub (Sum.inl ()), fun i => ?_,
    fun j hj => ?_⟩
  · rw [interior_eq_empty_iff_dense_compl, compl_iUnion]
    exact dense_iInter_of_isOpen (fun k => (hf k).1.isOpen_compl) fun k =>
      interior_eq_empty_iff_dense_compl.1 (hf k).2.1
  · exact exists_disc_of_closedBall ⟨⟨L i, (hL i).continuous⟩,
      subset_inter (hLr i) (hsub (Sum.inr (Sum.inl i))), hLu i⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    refine exists_disc_of_closedBall ?_
    rw [WindingFrame.wound, update_of_ne (hμ ▸ hj)]
    set c : Circle → closedBall (0 : ℂ) 1 := fun u => ⟨(u : ℂ), MOV.circle_mem_closedBall u⟩
    have hc : IsEmbedding c := IsEmbedding.subtypeVal.codRestrict _ MOV.circle_mem_closedBall
    refine exists_disc_graphCircle (A := B.upperBody ∩ ⋃ k, f k) hι.continuous
      (fun x => ⟨(hιr.le (mem_range_self x)).2, hsub (Sum.inl ()) (mem_range_self x)⟩)
      (F.isBand _) translateHeight_spec.1.continuous translateHeight_spec.2.1
      (MOV.exists_disc_of_range_eq ((hE i).comp hc) (hι.continuous.comp
          (F.isSmoothEmbedding_core i.castSucc).contMDiff.continuous) ?_ ⟨⟨E i, (hE i).continuous⟩,
            subset_inter ?_ (hsub (Sum.inr (Sum.inr i))), fun z u hz =>
              congrArg (E i) (Subtype.ext hz)⟩)
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := (hT.level_core i.castSucc).le (mem_image_of_mem _ (mem_range_self u))
      refine ⟨v, ?_⟩
      simp only [comp_apply, E, hDu (c v) v rfl]
      rw [upperCircle, Fin.snoc_castSucc] at hv
      exact congrArg B.dual.toBase.symm hv
    · rintro _ ⟨z, rfl⟩
      show B.dual.toBase (E i z) ∈ tunnelBody (backTube B.tube) B.tunnel
      rw [B.dual.toBase.apply_symm_apply]
      exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hDm z).2⟩)

/-- **The normal field of the fibres and a field of a wound generator** are joined on the surface,
on discs of the lower circles and on discs of the translates of the cores, if the generator of the
cores below has the class of a field across the pages. -/
theorem IsFrame.exists_isJoinedOn_normal (hF : B.IsFrame F)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    {e : Fin 3 → (x : S.result.carrier) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-S.result.orientation).toFun x)
    {n k : ℕ} {σ τ : Fin (B.number + 1) → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hτ : τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hzF : ∀ (i : Fin B.number) (p : ℝ × ℝ), |p.2| < 1 → z ≠ F.band i.castSucc p)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z)
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) s)
    (hσb : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion z)
      (fun j => B.inclusion (F.core j (σ j))) (Manifold.VectorFieldClass.mk b hbr)) :
    ∃ (u : ∀ q : S.result.carrier, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (K₀ : Set S.result.carrier),
      Manifold.VectorFieldClass.mk u hu = s ∧
      IsJoinedOn K₀ (fun q => frameCoord he q (S.normal.1 q)) (fun q => frameCoord he q (u q)) ∧
      range B.placed ⊆ K₀ ∧
      (∀ i, ∃ d : ℂ → S.result.carrier, ContinuousOn d (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ B.lowerBody ∩ K₀) ∧
        ∀ u : Circle, d u = B.placed (F.lower i u)) ∧
      ∀ j ≠ Fin.last B.number, ∃ d : ℂ → S.result.carrier, ContinuousOn d (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ B.upperBody ∩ K₀) ∧
        ∀ u : Circle, d u = B.placed (F.wound (bumpShift n) j u) := by
  obtain ⟨e₁, he₁, ho₁⟩ := SpinPairing.exists_positive_frame (-X.orientation)
  obtain ⟨u, hu, u', hu', hus, hub, hH⟩ := hF.exists_homotopy he₁ ho₁ he ho hσ hk hτ hz hzF hs hσb
  obtain ⟨K₀, hK₀, hsub, hι, hl, hup⟩ := hF.exists_thin_discs (n := n) fun h => hz (Or.inl h)
  obtain ⟨Z, H, -, hZ, hHc, hH0, hH1⟩ := hH K₀ hK₀
  refine ⟨u, hu, K₀, hus, ?_, hι, hl, hup⟩
  set Ψ := B.dual.toBase.symm
  have hbase : ∀ x ∉ S.tube.1.closedTube, ContMDiffAt (𝓡 3) (𝓡 3) ∞ B.dual.toBase (Ψ x) :=
    fun x hx => B.dual.contMDiffAt_toBase _ fun h => notMem_range hx (by
      rwa [← B.dual.toBase_mem_core_iff, B.dual.toBase.apply_symm_apply] at h)
  have hU : IsOpen (S.tube.1.closedTube)ᶜ := S.tube.1.isClosed_closedTube.isOpen_compl
  have h1 := (B.isJoinedOn_normal he₁ he hb hbr.1).trans (isJoinedOn_of_mk_eq_mk he₁ he hub.symm hU
    (fun x hx => ((toBase_symm_at B.dual (notMem_range hx)).1.of_le (by simp)).contMDiffWithinAt)
    (fun x hx => ?_) (x₀ := K 0 0) fun h => notMem_range h (mem_range_self 0))
  · have hx : ∀ q ∈ K₀, ∃ x ∈ B.shared, Ψ x = q := hsub
    have h2 := h1.comp (φ := B.dual.toBase) (S' := K₀) (fun q hq => ?_) fun q hq => ?_
    · have h3 : IsJoinedOn K₀ (fun q => frameMap he q (u q)) ((fun x =>
          frameChange he e₁ Ψ x (frameMap he₁ x (u' x))) ∘ B.dual.toBase) :=
        ⟨fun p => H p.1 p.2, hHc.mono (prod_mono le_rfl hsub), fun p hp =>
          hH0 p.1 hp.1 p.2 (hsub hp.2) fun h => hZ _ h hp.2, fun q hq => by
            obtain ⟨x, hx, rfl⟩ := hx q hq
            rw [comp_apply, B.dual.toBase.apply_symm_apply]
            exact hH1 x hx⟩
      refine (h2.trans h3.symm).congr (fun q _ => ?_) fun q _ => frameMap_apply he q _
      rw [comp_apply, comp_apply, B.dual.toBase.symm_apply_apply, frameMap_apply]
    · obtain ⟨x, hx, rfl⟩ := hx q hq
      exact (hbase x (B.notMem_closedTube hx)).continuousAt.continuousWithinAt
    · obtain ⟨x, hx, rfl⟩ := hx q hq
      rw [B.dual.toBase.apply_symm_apply]
      exact B.notMem_closedTube hx
  · have hid : B.dual.toBase ∘ Ψ =ᶠ[nhds x] id :=
      Filter.Eventually.of_forall B.dual.toBase.apply_symm_apply
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq
      ((toBase_symm_at B.dual (notMem_range hx)).1.mdifferentiableAt (by simp))
      ((hbase x hx).mdifferentiableAt (by simp)) hid ?_
    rw [mfderiv_id]
    exact injective_id

end FurtherProofs.ContactClass.BookFrame

end
