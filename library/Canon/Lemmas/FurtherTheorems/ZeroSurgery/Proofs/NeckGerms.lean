/-
Onto germs pass from a filling to a stage with a sheet of necks.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CappedSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ClosedFilling
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SameFilling
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SlabSheet

/-!
# Stages with a sheet of necks

Let a stage with one filled suture have a filling with onto germs and a sheet of necks with a class
that is not zero.  Then it has a product sheet no circle of which is parallel to the filled suture.
Its one child is a stage with one filled suture, and the capped sheet is the same disc or annulus in
the filling.  So the child of the capped sheet fills the child of the sheet, has onto germs too and
lower ranks.  By induction the child of the sheet has onto germs, and so has the stage.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild_of_disc`
* `FurtherTheorems.ZeroSurgery.isGermOnto_and_classRank_child`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_necks`
-/

open private eventually_isGroupoidOnto_of_disc from Canon.KnotFloer.Proofs.Fibred.ProductSheet

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

section Child

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P₁ : Piece N} {φ φ₁ : N → ℂ}

/-- If no circle of the rim is parallel to the one filled suture, the child that is the whole thin
cut has one filled suture. -/
theorem exists_isConnected_filled (hφ : P.IsSheet φ) (hf : IsConnected P.filled)
    (hno : ∀ x, ¬ P.IsParallelToFilled φ x) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth φ ε P' →
      P'.side = {x | 0 ≤ P.cutHeight φ ε x} → IsConnected P'.filled := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hthin⟩ := B.exists_isThin
  obtain ⟨ε₁, hε₁, hthin⟩ := hthin c ⟨hc, le_rfl⟩
  refine ⟨ε₁, hε₁, fun ε hε P' hP' hside => ?_⟩
  have hB := hthin ε hε
  obtain ⟨f, g, hT⟩ := hB.exists_isTransport_children (z := fun _ => 0) (r := 0) (n := 1) hφ
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    (fun δ hδ => hthin δ ⟨hδ.1, hδ.2.trans hε.2⟩) (fun _ => P') (fun _ => hP')
    ((iUnion_const _).trans hside)
  simp only [iUnion_const] at hT
  have hmem : ∀ y ∈ P.filled, y ∈ (P.cornerCut φ c ε false).side := fun y hy => by
    have h := hB.div_lt_cutGauge (x := ⟨y, (P.filled_subset hy).1⟩) fun ⟨v, hv⟩ =>
      C.window_notMem_filled hφ v (hv ▸ hy)
    refine mem_cornerCut_side_false.2 ⟨(P.filled_subset hy).1.ge, ?_⟩
    rw [(P.filled_subset hy).1, max_eq_right hB.height_pos.le]
    exact ((div_lt_iff₀ hB.height_pos).1 h).le
  have hfill : ∀ y, y ∈ (P.cornerCut φ c ε false).filled ↔ y ∈ P.filled := fun y =>
    ⟨fun h => h.elim And.left fun ⟨_, _, z, _, hz⟩ => (hno z hz).elim, fun hy =>
      .inl ⟨hy, hmem y hy⟩⟩
  have : P'.filled = g '' P.filled := by
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun z hz => ?_)
    · have hxE : x ∈ P'.edge := (P'.filled_subset hx).1
      exact ⟨f x, (hfill _).1 ((hT.mem_filled x hxE).2 hx), hT.leftInvOn (edge_subset_side hxE)⟩
    · exact (hT.symm.mem_filled z (.inl ⟨(P.filled_subset hz).1, hmem z hz⟩)).2 ((hfill z).2 hz)
  rw [this]
  exact hf.image g (hT.continuousOn_inv.mono hmem)

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A moved sheet has no circles parallel to filled sutures if the first one has none. -/
theorem not_isParallelToFilled_of_isMovedSheet (h : P.IsMovedSheet φ P₁ φ₁)
    (hno : ∀ x, ¬ P.IsParallelToFilled φ x) (x : N) : ¬ P₁.IsParallelToFilled φ₁ x := by
  obtain ⟨e, he, hes⟩ := h.exists_motion
  intro hx
  have hrim : (P.comap e).rim (φ ∘ e) = (P.comap e).rim φ₁ := Set.ext fun y => by
    refine and_congr_right fun hy => ?_
    have h1 : 0 ≤ P.height (e y) := (show P.height (e y) = 0 from hy).ge
    have h2 : 0 ≤ P₁.height y :=
      (h.hasSameSets.height_nonneg_iff y).2 ((he.height_nonneg_iff y).1 h1)
    exact ⟨fun h' => (hes.le ⟨h1, h'⟩).2, fun h' => (hes.ge ⟨h2, h'⟩).2⟩
  refine hno (e x) (isParallelToFilled_comap.1 ((isParallelToFilled_congr hrim).2 ?_))
  exact he.isParallelToFilled (h.hasSameSets.isParallelToFilled_iff.1 hx)

/-- Off the sutures there is no circle in the rim of a disc that meets the sutures. -/
theorem false_of_circle_of_disc (hφ : P.IsSheet φ)
    (hD : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) (hs : (P.rim φ ∩ P.sutures).Nonempty)
    {g : ℂ → N} (hg : ContinuousOn g (sphere 0 1)) (hgi : InjOn g (sphere 0 1))
    (hgr : g '' sphere 0 1 ⊆ P.rim φ ∩ {x | P.sign x ≠ 0}) : False := by
  obtain ⟨f, hf, hfi, -, hfr⟩ := hφ.exists_disc_param hD
  have hv : ∀ v : Circle, (v : ℂ) ∈ sphere (0 : ℂ) 1 := fun v =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe v)
  have hfc : Continuous fun v : Circle => f v :=
    (hf.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val hv
  have he : IsEmbedding fun v : Circle => f v := (hfc.isClosedEmbedding fun v w h => Circle.ext
    (hfi (sphere_subset_closedBall (hv v)) (sphere_subset_closedBall (hv w)) h)).isEmbedding
  have hr : ∀ y ∈ P.rim φ, ∃ v : Circle, f v = y := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hfr.ge hy
    exact ⟨⟨z, hz⟩, rfl⟩
  choose k hk using fun v : Circle => hr _ (hgr (mem_image_of_mem g (hv v))).1
  have hkc : Continuous k := he.continuous_iff.2 (by
    rw [show (fun v : Circle => f v) ∘ k = fun v : Circle => g v from funext hk]
    exact hg.comp_continuous continuous_subtype_val hv)
  obtain ⟨y, hy, hys⟩ := hs
  obtain ⟨w, hw⟩ := hr y hy
  obtain ⟨v, rfl⟩ := surjective_of_injective_circle hkc (fun v v' h => Circle.ext
    (hgi (hv v) (hv v') ((hk v).symm.trans ((congrArg (fun u : Circle => f u) h).trans (hk v')))))
      w
  exact (hgr (mem_image_of_mem g (hv v))).2 (by rw [← hk v, hw]; exact hys.2)

/-- **The children of a disc.**  Taut children with both parts of the edge of a disc that crosses
the sutures twice in a piece with onto germs have onto germs. -/
theorem isGermOnto_of_isChild_of_disc [CompactSpace N] {P' : Piece N}
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hD : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) (htwo : (P.rim φ ∩ P.sutures).ncard = 2)
    (hg : IsGermOnto P.height P.sign) (hc : ∀ P', P.IsChild φ P' → P'.IsTaut)
    (hne : ∀ P', P.IsChild φ P' → (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y)
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign := by
  have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := fun x => by
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  have hopen : openSheet P.neg (starRingEnd ℂ ∘ φ) = openSheet P φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hsheet : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hsut : P.neg.sutures = P.sutures := Set.ext fun _ => and_congr Iff.rfl neg_eq_zero
  have h₂ := eventually_isGroupoidOnto_of_disc hφ.neg (by rwa [hsheet]) (by rwa [hrim, hsut])
  rw [hopen] at h₂
  exact isGermOnto_of_isChild_of_openSheet hφ
    ((eventually_isGroupoidOnto_of_disc hφ hD htwo).and h₂) hg
    (discsRetreat_cutInterior hN hφ (fun g hgc _ hgi hgr => false_of_circle_of_disc hφ hD
      (nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)) (hgc.mono sphere_subset_closedBall)
      hgi hgr) hc hne) hP'

end Child

section Cap

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {φ : N → ℂ} {χ : M → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A sheet capped by one of class zero has class zero. -/
theorem isNullSheet_of_isCappedSheet (h : IsCappedSheet ι γ P φ Q χ) (hn : IsNullSheet Q χ) :
    IsNullSheet P φ := by
  obtain ⟨θ, hθ, he⟩ := hn
  obtain ⟨U, -, hPU, hιo, -⟩ := h.isFilling.exists_nhds
  have hm : MapsTo ι P.side Q.side := fun y hy => h.isFilling.subset (mem_image_of_mem ι hy)
  exact ⟨θ ∘ ι, hθ.comp ((continuousOn_iff_continuous_domRestrict.2 hιo.continuous).mono hPU) hm,
    fun y hy => (he _ (hm hy)).trans (h.apply_image y hy)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A capped sheet none of whose circles is parallel to a filled suture is the moved sheet. -/
theorem sheet_eq_image (h : IsCappedSheet ι γ P φ Q χ) (hno : ∀ x, ¬ P.IsParallelToFilled φ x) :
    Q.sheet χ = ι '' P.sheet φ := by
  obtain ⟨e, τ, θ, hd, -, -, hcover, hpar⟩ := h.exists_charts
  obtain ⟨U, hU, hPU, hιo, -⟩ := h.isFilling.exists_nhds
  refine Subset.antisymm (fun w hw => ?_) ?_
  · by_cases hwP : w ∈ ι '' P.side
    · obtain ⟨y, hy, rfl⟩ := hwP
      exact ⟨y, ⟨hy, (h.apply_image y hy).symm.trans hw.2⟩, rfl⟩
    · -- a level in the handle would be bounded by a circle of the rim
      obtain ⟨x, hx, p, hp, rfl⟩ := hcover w ⟨hw.1, hwP⟩
      obtain ⟨hc, -, hθ⟩ := hd x hx
      have hp1 : ‖p.1‖ ≤ 1 := (not_le.1 fun hle => hwP ((hc.mem_side p hp).2 hle)).le
      have hq : ((1 : ℂ), p.2) ∈ Sutured.handleBox := ⟨by simp, hp.2⟩
      obtain ⟨y, hy, hye, -⟩ := hc.exists_edge_point hU hPU hιo hq (by simp)
      refine (hno y ((hpar y ⟨hy, ?_⟩).2 ⟨x, hx, _, hq, hye.symm⟩)).elim
      rw [← h.apply_image y (edge_subset_side hy), hye, hθ _ hq (by simp), ← hθ p hp hp1, hw.2]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨h.isFilling.subset (mem_image_of_mem ι hy.1), (h.apply_image y hy.1).trans hy.2⟩

variable [T2Space M]

/-- Both parts of the edge of a filling have points off the sutures. -/
theorem exists_sign_of_isFilling (hQ : IsFilling ι γ P Q) (hf : P.filled.Nonempty) :
    (∃ y ∈ Q.edge, Q.sign y < 0) ∧ ∃ y ∈ Q.edge, 0 < Q.sign y := by
  obtain ⟨e, η, c, fp, fm, k, hloc, -⟩ := hQ.exists_handles
  obtain ⟨x, hx⟩ := hf
  obtain ⟨-, ⟨-, -, -, -, -, -, hp, hm⟩, -⟩ := hloc x hx
  exact ⟨⟨_, hm.2.2.1 (mem_ball_self one_pos)⟩, _, hp.2.2.1 (mem_ball_self one_pos)⟩

variable [T2Space N] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]

/-- **The child of a capped product sheet.**  Let a product sheet without circles parallel to filled
sutures be capped in a taut piece with onto germs, and let the children there be taut with both
parts of the edge.  They have onto germs, and fewer classes or as many and fewer of those that
vanish on the sutures. -/
theorem isGermOnto_and_classRank_child {Q' : Piece M} {ε : ℝ} (hM : IsOrientableManifold 3 M)
    (h : IsCappedSheet ι γ P φ Q χ) (hp : IsProductSheet P φ)
    (hno : ∀ x, ¬ P.IsParallelToFilled φ x) (hQ : Q.IsTaut) (hG : IsGermOnto Q.height Q.sign)
    (hc : ∀ Q', Q.IsChild χ Q' → Q'.IsTaut)
    (hs : ∀ Q', Q.IsChild χ Q' → (∃ y ∈ Q'.edge, Q'.sign y < 0) ∧ ∃ y ∈ Q'.edge, 0 < Q'.sign y)
    (hQ' : Q.IsChildOfWidth χ ε Q') :
    IsGermOnto Q'.height Q'.sign ∧ (Q'.classRank ∅ < Q.classRank ∅ ∨
      Q'.classRank ∅ = Q.classRank ∅ ∧ Q'.classRank Q'.sutures < Q.classRank Q.sutures) := by
  have hsheet := sheet_eq_image h hno
  have hrim : Q.rim χ = ι '' P.rim φ := by
    rw [h.rim_eq, sep_eq_self_iff_mem_true.2 fun y _ => hno y]
  have hsign : ∀ a ∈ P.rim φ, (0 < P.sign a ↔ 0 < Q.sign (ι a)) ∧
      (P.sign a = 0 ↔ Q.sign (ι a) = 0) := fun a ha => h.sign_rim ha (hno a)
  obtain ⟨U, -, hPU, hιo, -⟩ := h.isFilling.exists_nhds
  have hSU : P.sheet φ ⊆ U := fun y hy => hPU hy.1
  have hk : IsEmbedding fun y : P.sheet φ => ι y := hιo.isEmbedding.comp (.inclusion hSU)
  let e : Q.sheet χ ≃ₜ P.sheet φ :=
    ((hk.toHomeomorph).trans (Homeomorph.setCongr (by rw [hsheet, image_eq_range]))).symm
  have hconn (hS : IsConnected (P.sheet φ)) : IsConnected (Q.sheet χ) := hsheet ▸ hS.image ι
    ((continuousOn_iff_continuous_domRestrict.2 hιo.continuous).mono hSU)
  rcases hp.2 with ⟨-, hcn, hn, ⟨a⟩, hd, ⟨p, hp, hpp⟩, ⟨q, hq, hqm⟩, -⟩ | ⟨-, hcn, hn, ⟨a⟩, hcard⟩
  · have hann : IsProductAnnulus Q χ := isProductAnnulus_of_isGermOnto hM hQ hG h.isSheet
      (hconn hcn) (fun h' => hn (isNullSheet_of_isCappedSheet h h')) ⟨e.trans a⟩
      (disjoint_left.2 fun y hy hys => by
        obtain ⟨b, hb, rfl⟩ := hrim.le hy
        exact disjoint_left.1 hd hb ⟨hb.1, (hsign b hb).2.2 hys.2⟩)
      ⟨ι p, hrim.ge (mem_image_of_mem ι hp), (hrim.ge (mem_image_of_mem ι hp)).1, ?_⟩
      ⟨ι q, hrim.ge (mem_image_of_mem ι hq), (hrim.ge (mem_image_of_mem ι hq)).1, ?_⟩
    · exact ⟨isGermOnto_of_isChild_of_isProductAnnulus hM hQ hann h.isFilling.filled hG hc hs
          ⟨ε, hQ'⟩,
        IsProductSheet.classRank_child
          ⟨hasNormalRim_of_isProductAnnulus hann h.isFilling.filled, .inl hann⟩ hQ'⟩
    · rcases hpp.2.eq_or_lt with h0 | h0
      · exact ((hsign p hp).2.1 h0.symm).ge
      · exact ((hsign p hp).1.1 h0).le
    · exact not_lt.1 fun h0 => hqm.2.not_gt ((hsign q hq).1.2 h0)
  · have hcard' : (Q.rim χ ∩ Q.sutures).ncard = 2 := by
      rw [← hcard, ← InjOn.ncard_image (s := P.rim φ ∩ P.sutures)
        ((injOn_iff_injective.2 hιo.injective).mono fun y hy => hPU hy.1.1.ge)]
      congr 1
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        obtain ⟨b, hb, rfl⟩ := hrim.le hy
        exact ⟨b, ⟨hb, hb.1, (hsign b hb).2.2 hys.2⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hbs⟩, rfl⟩
        have hb' := hrim.ge (mem_image_of_mem ι hb)
        exact ⟨hb', hb'.1, (hsign b hb).2.1 hbs.2⟩
    exact ⟨isGermOnto_of_isChild_of_disc hM h.isSheet ⟨e.trans a⟩ hcard' hG hc hs ⟨ε, hQ'⟩,
      .inl (hQ'.classRank_lt_of_disc h.isSheet (hconn hcn)
        (fun h' => hn (isNullSheet_of_isCappedSheet h h')) ⟨e.trans a⟩)⟩

end Cap

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M}
  {P₀ P : Piece SphereThree} {ι : SphereThree → M} {Q : Piece M} {φ : SphereThree → ℂ}

/-- **Stages with a sheet of necks.**  A stage with one filled suture and a sheet of necks with a
class that is not zero has onto germs if a filling has, provided that this holds of the stages with
fillings of lower ranks. -/
theorem isGermOnto_of_necks (oM : ManifoldOrientation (𝓡 3) M)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge)
    (hclaim : ∀ P, IsStage P₀ P → Claim γ P) (hP : IsStage P₀ P) (hf : IsConnected P.filled)
    (hQ : IsFilling ι γ P Q) (hI : Q.HasClassOutside) (hG : IsGermOnto Q.height Q.sign)
    (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ)
    (hneck : ∀ x ∈ P.sheet φ, IsNeck P (connectedComponentIn (P.sheet φ) x))
    (ih : ∀ (P' : Piece SphereThree) (ι' : SphereThree → M) (Q' : Piece M), IsStage P₀ P' →
      IsConnected P'.filled → IsFilling ι' γ P' Q' → Q'.HasClassOutside →
      IsGermOnto Q'.height Q'.sign →
      Q'.classRank ∅ < Q.classRank ∅ ∨ Q'.classRank ∅ ≤ Q.classRank ∅ ∧
        Q'.classRank Q'.sutures < Q.classRank Q.sutures → IsGermOnto P'.height P'.sign) :
    IsGermOnto P.height P.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hPt := hP.isTaut h₀
  obtain ⟨ψ, hψ, hb, hno⟩ := exists_productSheet_of_necks hN oM hM hPt hQ hf hG hφ hne hneck
  have hψs := hψ.isSheet
  obtain ⟨hconn, hψn⟩ : IsConnected (P.sheet ψ) ∧ ¬ IsNullSheet P ψ := by
    rcases hψ.2 with h | h
    exacts [⟨h.2.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.1⟩]
  -- the one child is a stage with one filled suture
  obtain ⟨-, -, -, hct, hcs, -⟩ := IsGoodSheet.isCutting hPt (hP.isConnected_edge hE₀)
    (hf.nonempty.mono P.filled_subset) ⟨hψs, hψ.meetsEdge, hψ.1, hb, .inr hψ⟩
  obtain ⟨ε₀, hε₀, hfill⟩ := exists_isConnected_filled hψs hf hno
  obtain ⟨ε, hεε₀, hε⟩ := hψs.exists_isAdmissibleWidth hε₀
  have hchild : ∀ P', P.IsChildOfWidth ψ ε P' → IsStage P₀ P' ∧ IsConnected P'.filled :=
    fun P' hP' => ⟨hP.child hψs hψ.meetsEdge hψ.1 hb hct hcs ⟨ε, hP'⟩,
      hfill ε ⟨hε.1, hεε₀⟩ P' hP' (hP'.side_eq_cut hψs hconn.isPreconnected hψn)⟩
  obtain ⟨P₁, ψ₁, Q₁, χ, ε₁, hmv, hsc, hQQ, hε₁, hfQ, hfP⟩ :=
    exists_cappedSheet hQ hψs hb hconn.isPreconnected hψn hε
  have hcap := hsc.isCappedSheet
  have hI₁ : Q₁.HasClassOutside := by
    have : {x | Q₁.height x ≤ 0} = {x | Q.height x ≤ 0} := Set.ext fun x => by
      simp only [mem_ofPred_eq, ← not_lt, hQQ.height_pos_iff]
    intro y hy
    rw [this]
    exact hI y (this.le hy)
  have hout : ∀ Q', Q₁.IsChild χ Q' → Q'.HasClassOutside := fun Q' h =>
    hcap.hasClassOutside_child (hmv.meetsEdge hψ.meetsEdge) hI₁ h
  -- the children of the filling fill it
  have hQ' : ∀ Q', Q₁.IsChild χ Q' → Q'.IsTaut ∧
      (∃ y ∈ Q'.edge, Q'.sign y < 0) ∧ ∃ y ∈ Q'.edge, 0 < Q'.sign y := fun Q' h => by
    obtain ⟨d, R, hR, hd⟩ := (Piece.IsMovedSheet.of_path (.refl Q₁) (.const hcap.isSheet) (F := 0)
      continuousOn_const fun y _ => by simp).exists_child Q' h ε₁ hε₁
    obtain ⟨P', ι', hP', hfR⟩ := hfQ R hR
    obtain ⟨hst, hfc⟩ := hchild P' hP'
    have ht := (hd.symm.isTaut (hclaim P' hst ι' R hfR (hout R ⟨ε₁, hR⟩))).comap d.symm
    rw [Piece.comap_comap_symm] at ht
    obtain ⟨⟨y, hy, hys⟩, z, hz, hzs⟩ := exists_sign_of_isFilling hfR hfc.nonempty
    have hy' := hd.edge_eq.le hy
    have hz' := hd.edge_eq.le hz
    exact ⟨ht, ⟨d y, hy', (hd.sign_neg_iff hy').1 hys⟩, d z, hz', (hd.sign_pos_iff hz').1 hzs⟩
  refine isGermOnto_of_isGroupoidEquiv_children hψ hε fun P' hP' => ?_
  obtain ⟨hst, hfc⟩ := hchild P' hP'
  obtain ⟨Q', ι', hQ₁, hfQ⟩ := hfP P' hP'
  obtain ⟨hG', hr⟩ := isGermOnto_and_classRank_child
    (isOrientableManifold_of_manifoldOrientation oM) hcap (hmv.isProductSheet hψ)
    (not_isParallelToFilled_of_isMovedSheet hmv hno) (hQQ.isTaut (hclaim P hP ι Q hQ hI))
    (isGermOnto_of_hasSameSets hQQ hG) (fun Q' h => (hQ' Q' h).1) (fun Q' h => (hQ' Q' h).2) hQ₁
  have hrank : ∀ S, Q₁.classRank S = Q.classRank S := fun S => by
    simp only [Piece.classRank, hQQ.side_eq]
  rw [hrank, hrank, hQQ.sutures_eq] at hr
  have hg := ih P' ι' Q' hst hfc hfQ (hout Q' ⟨ε₁, hQ₁⟩) hG' (hr.imp_right (And.imp_left Eq.le))
  -- its germs do not depend on what is filled
  let R : Piece SphereThree := { P' with
    filled := ∅
    filled_subset := empty_subset _
    filled_components := fun _ h => h.elim }
  have hR : IsDemotion P' R := ⟨rfl, rfl, empty_ssubset.2 hfc.nonempty⟩
  exact eventually_isGroupoidEquiv_sideGerms (P := R) hN (hR.isTaut (hct P' ⟨ε, hP'⟩))
    (hcs P' ⟨ε, hP'⟩) rfl hg

end FurtherTheorems.ZeroSurgery

end
