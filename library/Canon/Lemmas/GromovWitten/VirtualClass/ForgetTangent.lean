/-
Forgetting a marked point on the tangent lines at the other marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.Forget.NearLimit
import Canon.Lemmas.GromovWitten.Hodge.SmoothLimit
import Canon.Lemmas.GromovWitten.Orbibundle.Extension
import Canon.Lemmas.GromovWitten.Tangent.DiscLimit

/-!
# Forgetting a marked point on tangent lines

When the last mark of a stable curve is forgotten, tangent vectors at the other marks are tangent
vectors of the stabilised curve, and zero if their mark is on a contracted component.  This is a
continuous map of total spaces.

## Main definitions

* `GromovWitten.IsForgotten`: tangent vectors of a curve and of its stabilisation.

## Main results

* `GromovWitten.exists_continuous_forgetTangent`.
-/

open Function Set Metric Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

section Model

variable {g n : ℕ} {C₁ : StableNodalCurve g n} {F : CoverDiscs C₁}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}

/-- **Compact sets off the disc round a mark** stay off it when the curves of a model family
converge. -/
theorem IsModelLimit.eventually_disjoint (H : IsModelLimit F hN a p h) (i : Fin n)
    {S : Set (F.curveFamily hN a).carrier} (hS : IsCompact S)
    (hSd : Disjoint S ((F.curveFamily hN a).branchSet ∪ range (F.curveFamily hN a).mark)) {R : ℝ}
    (hR : R ≤ 1 / 8) (hSR : Disjoint S (familyPatch F hN i a '' closedBall 0 R)) :
    ∀ᶠ k in atTop, Disjoint (h k '' S) (familyPatch F hN i (p k) '' closedBall 0 R) := by
  have := (F.curveFamily hN a).compactSpace
  obtain ⟨z, hz, hev⟩ := H.isNearlyWithinBy
  obtain ⟨hc, hi, ho⟩ := disc_spec (p := familyPatch F hN i a)
    (isOpenEmbedding_familyPatch le_rfl)
  have hzi := hz.1 (.inr i)
  have hzm : (z (.inr i)).symm 0 = (F.curveFamily hN a).mark i :=
    hzi.2.2.1 ▸ (z (.inr i)).left_inv hzi.2.1
  -- discs of both kinds within each other
  obtain ⟨r, hr, hSr, hrp⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, S ⊆ core z r ∧
      (z (.inr i)).symm '' closedBall 0 r ⊆ familyPatch F hN i a '' ball 0 (1 / 8) := by
    have hm : familyPatch F hN i a '' ball 0 (1 / 8) ∈ 𝓝 ((z (.inr i)).symm 0) :=
      (ho _ (ball_subset_ball (by norm_num)) isOpen_ball).mem_nhds
        ⟨0, mem_ball_self (by norm_num), by rw [familyPatch_zero, hzm]⟩
    obtain ⟨t, ht, htm⟩ := nhds_basis_closedBall.eventually_iff.1
      (((z (.inr i)).continuousAt_symm (hzi.2.2.2 (by simp))).eventually_mem hm)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((((hz.eventually_subset_core hS
      (by rwa [range_specialPoint])).and (ge_mem_nhds ht)).filter_mono nhdsWithin_le_nhds).and
        (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨r, h3, h1, image_subset_iff.2 fun w hw => htm (closedBall_subset_closedBall h2 hw)⟩
  obtain ⟨ρ, hρ, hρ8, hρr⟩ : ∃ ρ > 0, ρ ≤ 1 / 8 ∧
      familyPatch F hN i a '' ball 0 ρ ⊆ (z (.inr i)).symm '' ball 0 r := by
    have hm : (z (.inr i)).symm '' ball 0 r ∈ 𝓝 (familyPatch F hN i a 0) :=
      (hz.isOpen_disc hr.2 (.inr i)).mem_nhds
        ⟨0, mem_ball_self hr.1, by rw [familyPatch_zero, hzm]⟩
    obtain ⟨t, ht, htm⟩ := nhds_basis_ball.eventually_iff.1
      ((hc.continuousAt (ball_mem_nhds 0 one_pos)).eventually_mem hm)
    exact ⟨min t (1 / 8), by positivity, min_le_right _ _, image_subset_iff.2 fun w hw =>
      htm (ball_subset_ball (min_le_left _ _) hw)⟩
  have hball : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball (hR.trans_lt (by norm_num))
  have hA : IsCompact (familyPatch F hN i a '' (closedBall 0 R \ ball 0 ρ)) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (hc.mono (sdiff_subset.trans hball))
  have hAd : Disjoint (S ∪ familyPatch F hN i a '' (closedBall 0 R \ ball 0 ρ))
      (range (specialPoint (F.curveFamily hN a))) := by
    rw [range_specialPoint, disjoint_union_left]
    refine ⟨hSd, disjoint_left.2 ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact familyPatch_notMem_special (mem_ball_zero_iff.1 (hball hw.1)) fun h0 =>
      hw.2 (h0 ▸ mem_ball_self hρ)
  filter_upwards [hev r hr 1 one_pos, H.apply_familyPatch,
    H.isNearLimit.isCurveLimit.eventually_injOn _ (hS.union hA) hAd] with k hk hpk hinj
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj', -, hsp, hneck, hcap, hpair, huniv⟩ := hk
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, hwx⟩
  by_cases hwρ : w ∈ ball (0 : ℂ) ρ
  swap
  · have h1 : h k x = h k (familyPatch F hN i a w) := by
      rw [hpk i w ((mem_closedBall_zero_iff.1 hw).trans hR), hwx]
    exact disjoint_left.1 hSR hx ⟨w, hw, (hinj.1 (.inl hx) (.inr ⟨w, ⟨hw, hwρ⟩, rfl⟩) h1).symm⟩
  -- the inner disc is in the cap
  obtain ⟨hc', hi', -⟩ := disc_spec (p := familyPatch F hN i (p k))
    (isOpenEmbedding_familyPatch le_rfl)
  have hρ1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (hρ8.trans (by norm_num))
  have hrim : ∀ v ∈ ball (0 : ℂ) ρ, familyPatch F hN i (p k) v ∉ h k '' rim (z (.inr i)) r := by
    rintro v hv ⟨_, ⟨u, hu, rfl⟩, huv⟩
    obtain ⟨v', hv', hvu⟩ := hrp ⟨u, sphere_subset_closedBall hu, rfl⟩
    rw [← hvu, hpk i v' (mem_ball_zero_iff.1 hv').le] at huv
    obtain rfl := hi' (ball_subset_ball (by norm_num) hv') (hρ1 hv) huv
    obtain ⟨u', hu', huu⟩ := hρr ⟨v', hv, hvu⟩
    have := (z (.inr i)).symm.injOn (hzi.2.2.2 (ball_subset_closedBall (ball_subset_ball hr.2 hu')))
      (hzi.2.2.2 (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2) hu)) huu
    rw [this, mem_ball_zero_iff] at hu'
    exact hu'.ne (mem_sphere_zero_iff_norm.1 hu)
  set O := (h k '' core z r ∪ (⋃ j, neck j) ∪ ⋃ j ≠ i, cap j)ᶜ with hOdef
  have hO : IsOpen O := by
    refine (((((hz.isClosed_core hr.2).isCompact).image_of_continuousOn
      (hh.continuousOn.mono hKU)).isClosed.union ?_).union ?_).isOpen_compl
    · exact isClosed_iUnion_of_finite fun j => (hneck j).1.isCompact.isClosed
    · exact isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (hcap j).1.isCompact.isClosed
  have hcapO : ∀ P ∈ cap i, P ∉ h k '' rim (z (.inr i)) r → P ∈ O := fun P hP hPr => by
    simp only [hOdef, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    refine ⟨⟨fun hPh => hPr ((hcap i).2.subset ⟨hP, hPh⟩), fun j hj => ?_⟩, fun j hji hj => ?_⟩
    · exact disjoint_left.1 (hpair (i := .inl j) (j := .inr i) (by simp)) hj hP
    · exact disjoint_left.1 (hpair (i := .inr j) (j := .inr i) (by simpa using hji)) hj hP
  have hsub : familyPatch F hN i (p k) '' ball 0 ρ ⊆ O := by
    refine IsPreconnected.subset_left_of_subset_union hO
      (hcap i).1.isCompact.isClosed.isOpen_compl ?_ ?_ ?_
      ((convex_ball (0 : ℂ) ρ).isPreconnected.image _ (hc'.mono hρ1))
    · refine disjoint_left.2 fun P hP hPi => ?_
      obtain hPu | hPu := huniv.superset (mem_univ P)
      · exact hP (.inl hPu)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hPu
        exact hP (.inr (mem_iUnion₂.2 ⟨j, fun hji => hPi (hji ▸ hj), hj⟩))
    · rintro _ ⟨v, hv, rfl⟩
      by_cases hvc : familyPatch F hN i (p k) v ∈ cap i
      exacts [.inl (hcapO _ hvc (hrim v hv)), .inr hvc]
    · refine ⟨_, ⟨0, mem_ball_self hρ, rfl⟩, hcapO _ ?_ (hrim 0 (mem_ball_self hρ))⟩
      obtain ⟨-, -, -, -, -, hN'⟩ := (hcap i).1
      rw [familyPatch_zero]
      exact (hN'.superset rfl).1
  exact hsub ⟨w, hwρ, hwx⟩ (.inl (.inl ⟨x, hSr hx, rfl⟩))

end Model

section Limit

variable {g n : ℕ} {C₁ : StableNodalCurve g (n + 1)} {F : CoverDiscs C₁}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h' h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
  {γ : Biholomorph (F.curveFamily hN a).carrier (F.curveFamily hN a).carrier}
  {C : StableNodalCurve g n} {i : C.carrier → (F.curveFamily hN a).carrier} {j : Fin n}

/-- **The disc round a mark on the contracted component** misses in the end every compact set of the
stabilised curve off its special points. -/
theorem eventually_disjoint_forget (hg : 2 < 2 * g + n) (H' : IsModelLimit F hN a p h')
    (hi : IsStabilisationMap (F.curveFamily hN a) C i)
    (hj : i (C.mark j) ≠ (F.curveFamily hN a).mark j.castSucc) (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun _ => id) γ.toEquiv) {S : Set C.carrier} (hS : IsCompact S)
    (hSd : Disjoint S (C.branchSet ∪ range C.mark)) :
    ∀ᶠ k in atTop, Disjoint (h k ∘ i '' S)
      (familyPatch F hN j.castSucc (p k) '' closedBall 0 (1 / 8)) := by
  have := (F.curveFamily hN a).compactSpace
  obtain ⟨hr, hjP⟩ : range i = (connectedComponent ((F.curveFamily hN a).mark (Fin.last n)))ᶜ ∧
      (F.curveFamily hN a).mark j.castSucc ∈
        connectedComponent ((F.curveFamily hN a).mark (Fin.last n)) := by
    obtain ⟨-, -, ⟨-, -, hm⟩ | ⟨P, rfl, -, -, hr, -, hm⟩⟩ := hi
    exacts [absurd (hm j).symm hj, ⟨hr, ((hm j).resolve_left fun h => hj h.2).1⟩]
  have hdisc : familyPatch F hN j.castSucc a '' closedBall 0 (1 / 8) ⊆
      connectedComponent ((F.curveFamily hN a).mark (Fin.last n)) := by
    rw [connectedComponent_eq hjP]
    refine ((convex_closedBall (0 : ℂ) (1 / 8)).isPreconnected.image _ ((disc_spec
      (isOpenEmbedding_familyPatch le_rfl)).1.mono (closedBall_subset_ball
        (by norm_num)))).subset_connectedComponent ⟨0, mem_closedBall_self (by norm_num), ?_⟩
    rw [familyPatch_zero]
  refine hS.induction_on (p := fun S => ∀ᶠ k in atTop, Disjoint (h k ∘ i '' S)
    (familyPatch F hN j.castSucc (p k) '' closedBall 0 (1 / 8))) (by simp)
    (fun s t hst ht => ht.mono fun k hk => hk.mono_left (image_mono hst))
    (fun s t hs ht => (hs.and ht).mono fun k hk => by
      rw [image_union]
      exact hk.1.union_left hk.2) fun x hx => ?_
  have hxP : i x ∉ connectedComponent ((F.curveFamily hN a).mark (Fin.last n)) :=
    hr.subset (mem_range_self x)
  have hxs : i x ∉ (F.curveFamily hN a).branchSet ∪ range (F.curveFamily hN a).mark := fun h =>
    disjoint_left.1 hSd hx (mem_special_of_apply_mem hg hi h fun h' =>
      hxP (h' ▸ mem_connectedComponent))
  have hγP : γ.toEquiv '' connectedComponent ((F.curveFamily hN a).mark (Fin.last n)) =
      connectedComponent ((F.curveFamily hN a).mark (Fin.last n)) := by
    conv_rhs => rw [hγ.2]
    exact image_connectedComponent_eq (biholHomeomorph γ).isOpenEmbedding
      (biholHomeomorph γ).isClosedEmbedding.isClosed_range _
  have hopen := (((finite_branchSet _).union
    (finite_range (F.curveFamily hN a).mark)).isClosed.union
      (isClosed_connectedComponent (x := (F.curveFamily hN a).mark (Fin.last n)))).isOpen_compl
  obtain ⟨W, hW, hxW, hWs⟩ := exists_compact_subset (x := γ.toEquiv (i x)) hopen <| by
    rw [← hγP, ← hγ.image_special, ← image_union, mem_compl_iff,
      γ.toEquiv.injective.mem_set_image]
    exact fun h => h.elim hxs hxP
  obtain ⟨N, hN', hev⟩ := hl _ hxs W (mem_interior_iff_mem_nhds.1 hxW)
  refine ⟨i ⁻¹' N, mem_nhdsWithin_of_mem_nhds (hi.2.1.continuous.continuousAt hN'), ?_⟩
  filter_upwards [hev, H'.eventually_disjoint j.castSucc hW (disjoint_left.2 fun y hy hys =>
    hWs hy (.inl hys)) le_rfl (disjoint_left.2 fun y hy hyd => hWs hy (.inr (hdisc hyd)))]
    with k hk hk'
  refine hk'.mono_left ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hk hy

variable {D : ℕ → StableNodalCurve g n}
  {d : ∀ k, Biholomorph (D k).carrier (F.curveFamily hN (p k)).carrier} {e : ℕ}
  {c : OrbifoldChart e (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {r : ∀ k, ChartLift K (D k)} {s : ChartLift K C}
  {H : ∀ k, (K.curve s.point).carrier → (K.curve (r k).point).carrier} {y : ℕ → ℂ} {y₀ : ℂ}

/-- **Tangent vectors at one mark** of converging curves converge without the last mark. -/
theorem exists_tendsto_frame_forget (hg : 2 < 2 * g + n) (H' : IsModelLimit F hN a p h')
    (hi : IsStabilisationMap (F.curveFamily hN a) C i)
    (hdm : ∀ k j, (F.curveFamily hN (p k)).mark (Fin.castSucc j) = (d k).toEquiv ((D k).mark j))
    (hD : IsNearLimit C D fun k => (d k).toEquiv.symm ∘ h k ∘ i) (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h' h (fun _ => id) γ.toEquiv)
    (hl' : TendsToIsoBy h h' (fun _ => id) γ.toEquiv.symm)
    (hr : TendsToLift (fun k => (d k).toEquiv.symm ∘ h k ∘ i) r s H) (j : Fin n)
    (hy : Tendsto y atTop (𝓝 y₀)) :
    ∃ v₀ : ℂ, (i (C.mark j) = (F.curveFamily hN a).mark j.castSucc → curveDeriv i (C.mark j) v₀ =
        markDeriv j.castSucc γ (curveDeriv (familyPatch F hN j.castSucc a) 0 y₀)) ∧
      (i (C.mark j) ≠ (F.curveFamily hN a).mark j.castSucc → v₀ = 0) ∧
      Tendsto (fun k => (r k).frame j (curveDeriv
        (fun z => (d k).toEquiv.symm (familyPatch F hN j.castSucc (p k) z)) 0 (y k))) atTop
        (𝓝 (s.frame j v₀)) := by
  have hp : ∀ k, IsMarkDisc (D k) j (1 / 8)
      fun z => (d k).toEquiv.symm (familyPatch F hN j.castSucc (p k) z) := fun k => {
    mdifferentiableAt z hz := ((d k).mdifferentiable_invFun _).comp z
      (mdifferentiableAt_familyPatch (hz.trans (by norm_num)))
    isOpenEmbedding := (biholHomeomorph (biholSymm (d k))).isOpenEmbedding.comp
      (isOpenEmbedding_familyPatch (by norm_num))
    apply_zero := by rw [familyPatch_zero, hdm, Equiv.symm_apply_apply] }
  by_cases hj : i (C.mark j) = (F.curveFamily hN a).mark j.castSucc
  swap
  · refine ⟨0, fun h => absurd h hj, fun _ => rfl, ?_⟩
    rw [map_zero]
    refine hr.tendsto_frame_zero hD (by norm_num) hp (fun S hS hSd => ?_) hy
    filter_upwards [eventually_disjoint_forget hg H' hi hj hγ.symm hl' hS hSd] with k hk
    have := (disjoint_image_iff (d k).toEquiv.symm.injective).2
      (hk.mono_right (image_mono ball_subset_closedBall))
    rwa [← image_comp, ← image_comp] at this
  -- the disc round the mark of the stabilised curve
  have := nonempty_carrier C
  set p₀ : ℂ → C.carrier := fun z => invFun i (γ.toEquiv (familyPatch F hN j.castSucc a z))
  have hγ0 : γ.toEquiv (familyPatch F hN j.castSucc a 0) = i (C.mark j) := by
    rw [familyPatch_zero, ← hγ.2, hj]
  obtain ⟨R, hR, hR8, hRi⟩ : ∃ R > 0, R ≤ 1 / 8 ∧
      ∀ z, ‖z‖ < R → γ.toEquiv (familyPatch F hN j.castSucc a z) ∈ range i := by
    have hc : ContinuousAt (fun z => γ.toEquiv (familyPatch F hN j.castSucc a z)) 0 :=
      γ.mdifferentiable_toFun.continuous.continuousAt.comp
        (mdifferentiableAt_familyPatch (by simp)).continuousAt
    obtain ⟨t, ht, ht'⟩ := nhds_basis_ball.eventually_iff.1
      (hc.eventually_mem (hi.2.1.isOpen_range.mem_nhds ⟨_, hγ0.symm⟩))
    exact ⟨min t (1 / 8), by positivity, min_le_right _ _, fun z hz =>
      ht' (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  have hip : ∀ z, ‖z‖ < R → i (p₀ z) = γ.toEquiv (familyPatch F hN j.castSucc a z) :=
    fun z hz => invFun_eq (hRi z hz)
  have h1 : ∀ z : ℂ, ‖z‖ < R → ‖z‖ < 1 := fun z hz => (hz.trans_le hR8).trans (by norm_num)
  have hp₀ : IsMarkDisc C j R p₀ := {
    mdifferentiableAt z hz := ((mdifferentiableOn_invFun hi.1 hi.2.1 _ (hRi z hz)).mdifferentiableAt
      (hi.2.1.isOpen_range.mem_nhds (hRi z hz))).comp z
        ((γ.mdifferentiable_toFun _).comp z (mdifferentiableAt_familyPatch (h1 z hz)))
    isOpenEmbedding := .of_comp _ hi.2.1 <| by
      have h2 : i ∘ (ball 0 R).domRestrict p₀ = γ.toEquiv ∘
          (ball 0 R).domRestrict (familyPatch F hN j.castSucc a) :=
        funext fun z => hip z (mem_ball_zero_iff.1 z.2)
      rw [h2]
      exact (biholHomeomorph γ).isOpenEmbedding.comp (isOpenEmbedding_familyPatch
        (hR8.trans (by norm_num)))
    apply_zero := hi.2.1.injective (by rw [hip 0 (by simpa), hγ0]) }
  have hlim : TendsToDisc (fun k => (d k).toEquiv.symm ∘ h k ∘ i) R
      (fun k z => (d k).toEquiv.symm (familyPatch F hN j.castSucc (p k) z)) p₀ := by
    intro z hz0 hz V hV
    obtain ⟨N, hN', hev⟩ := hl _ (familyPatch_notMem_special (h1 z hz) hz0) (i '' V) <| by
      rw [← hip z hz]
      exact hi.2.1.isOpenMap.image_mem_nhds hV
    refine ⟨familyPatch F hN j.castSucc a ⁻¹' N ∩ ball 0 (1 / 8), inter_mem
      ((mdifferentiableAt_familyPatch (h1 z hz)).continuousAt.preimage_mem_nhds hN')
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz.trans_le hR8))), ?_⟩
    filter_upwards [hev, H'.apply_familyPatch] with k hk hk' v hv
    obtain ⟨_, ⟨x, hx, rfl⟩, hxv⟩ := hk hv.1
    exact ⟨x, hx, congrArg (d k).toEquiv.symm
      (hxv.trans (hk' _ v (mem_ball_zero_iff.1 hv.2).le))⟩
  refine ⟨curveDeriv p₀ 0 y₀, fun _ => ?_, fun h => absurd hj h,
    hr.tendsto_frame_curveDeriv hR (fun k => (hp k).mono hR8) hp₀ hlim hy⟩
  have hev : i ∘ p₀ =ᶠ[𝓝 0] γ.toEquiv ∘ familyPatch F hN j.castSucc a := by
    filter_upwards [ball_mem_nhds 0 hR] with z hz using hip z (mem_ball_zero_iff.1 hz)
  rw [← hp₀.apply_zero, ← curveDeriv_comp_at (hi.1 _) (hp₀.mdifferentiableAt 0 (by simpa)),
    curveDeriv, hev.mfderiv_eq]
  refine (curveDeriv_comp_at (γ.mdifferentiable_toFun _)
    (mdifferentiableAt_familyPatch (by simp)) y₀).trans ?_
  rw [familyPatch_zero]
  rfl

end Limit

/-- The total space of a curve bundle is a regular space. -/
theorem CurveBundle.regularSpace_total {g n : ℕ} (hg : 2 < 2 * g + n) {ι : Type} [Finite ι]
    {w : ι → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) : RegularSpace V.Total := by
  have := t2Space g n
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : T2Space (V.reindex e.symm).Total :=
    ((V.reindex e.symm).orbibundle (fun _ => hw _) hg).t2Space
  have : LocallyCompactSpace (V.reindex e.symm).Total :=
    ((V.reindex e.symm).orbibundle (fun _ => hw _) hg).locallyCompactSpace
  exact (V.reindexHomeomorph e.symm).isInducing.regularSpace

variable {g n : ℕ} {κ : Type} {σ : κ → Fin n} {C' : StableNodalCurve g (n + 1)}
  {C : StableNodalCurve g n} {i : C.carrier → C'.carrier}

/-- The tangent vectors `v` at marks of the stabilised curve **come from the tangent vectors** `v'`:
they are mapped to them, and zero where the mark is on a contracted component. -/
def IsForgotten (σ : κ → Fin n) (i : C.carrier → C'.carrier) (v' v : κ → ℂ) : Prop :=
  (∀ j, i (C.mark (σ j)) = C'.mark (σ j).castSucc → curveDeriv i (C.mark (σ j)) (v j) = v' j) ∧
    ∀ j, i (C.mark (σ j)) ≠ C'.mark (σ j).castSucc → v j = 0

/-- The derivative of a stabilisation is injective. -/
theorem injective_curveDeriv_stabilisation (hi : IsStabilisationMap C' C i) (x : C.carrier) :
    Injective (curveDeriv i x) := by
  have := nonempty_carrier C
  refine LeftInverse.injective (g := curveDeriv (invFun i) (i x)) fun v => ?_
  rw [← curveDeriv_comp_at ((mdifferentiableOn_invFun hi.1 hi.2.1 _ (mem_range_self x))
    |>.mdifferentiableAt (hi.2.1.isOpen_range.mem_nhds (mem_range_self x))) (hi.1 x),
    invFun_comp hi.2.1.injective]
  exact DFunLike.congr_fun (curveDeriv_id x) v

/-- All tangent vectors can be forgotten. -/
theorem exists_isForgotten (hi : IsStabilisationMap C' C i) (v' : κ → ℂ) :
    ∃ v, IsForgotten σ i v' v := by
  classical
  choose u hu using fun j => (LinearMap.injective_iff_surjective
    (f := (curveDeriv i (C.mark (σ j)) : ℂ →ₗ[ℂ] ℂ))).1
      (injective_curveDeriv_stabilisation hi _) (v' j)
  exact ⟨fun j => if i (C.mark (σ j)) = C'.mark (σ j).castSucc then u j else 0,
    fun j hj => (congrArg (curveDeriv i _) (if_pos hj)).trans (hu j), fun j hj => if_neg hj⟩

/-- **Forgetting is respected by isomorphisms.** -/
theorem IsForgotten.mk_eq {D' : StableNodalCurve g (n + 1)} {D : StableNodalCurve g n}
    {k : D.carrier → D'.carrier} (hi : IsStabilisationMap C' C i) (hk : IsStabilisationMap D' D k)
    [Finite κ] {v' v w' w : κ → ℂ} (hv : IsForgotten σ i v' v) (hw : IsForgotten σ k w' w)
    (h : CurveBundle.Total.mk (V := .pi fun j => tangentBundle (σ j).castSucc) (C := C') v' =
      CurveBundle.Total.mk (V := .pi fun j => tangentBundle (σ j).castSucc) (C := D') w') :
    CurveBundle.Total.mk (V := .pi fun j => tangentBundle (σ j)) (C := C) v =
      CurveBundle.Total.mk (V := .pi fun j => tangentBundle (σ j)) (C := D) w := by
  obtain ⟨f, hf, hfv⟩ := CurveBundle.Total.mk_eq_mk_iff.1 h
  obtain ⟨e, he, hef⟩ := hi.exists_isNodalIso hk hf
  refine CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he, funext fun j => ?_⟩
  have hkf : k (D.mark (σ j)) = f.toEquiv (i (C.mark (σ j))) := by rw [he.2, hef]
  by_cases hj : i (C.mark (σ j)) = C'.mark (σ j).castSucc
  · refine injective_curveDeriv_stabilisation hk (D.mark (σ j)) ?_
    rw [hw.1 j (by rw [hkf, hj, hf.2]), ← congrFun hfv j]
    have h1 := curveDeriv_comp_at (hk.1 (e.toEquiv (C.mark (σ j))))
      (e.mdifferentiable_toFun (C.mark (σ j))) (v j)
    have h2 := curveDeriv_comp_at (f' := f.toEquiv) (f.mdifferentiable_toFun _)
      (hi.1 (C.mark (σ j))) (v j)
    rw [show k ∘ e.toEquiv = f.toEquiv ∘ i from funext hef, h2, hv.1 j hj, hj, ← he.2] at h1
    exact h1.symm
  · have hj' : k (D.mark (σ j)) ≠ D'.mark (σ j).castSucc := fun h => hj <|
      f.toEquiv.injective (by rw [← hkf, h, hf.2])
    rw [hw.2 j hj']
    exact (congrArg (markDeriv (σ j) e) (hv.2 j hj)).trans (map_zero _)

/-- **Forgetting the last mark is continuous on tangent vectors** at other marks. -/
theorem exists_continuous_forgetTangent (hg : 2 < 2 * g + n) {κ : Type} [Finite κ]
    (σ : κ → Fin n) :
    ∃ Φ : (CurveBundle.pi fun j => tangentBundle (g := g) (σ j).castSucc).Total →
        (CurveBundle.pi fun j => tangentBundle (g := g) (σ j)).Total, Continuous Φ ∧
      ∀ {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} {i : C.carrier → C'.carrier},
        IsStabilisationMap C' C i → ∀ v' v : κ → ℂ, IsForgotten σ i v' v →
          Φ (.mk (V := .pi fun j => tangentBundle (σ j).castSucc) (C := C') v') =
            .mk (V := .pi fun j => tangentBundle (σ j)) (C := C) v := by
  -- the map
  have key : ∀ x : (CurveBundle.pi fun j => tangentBundle (g := g) (σ j).castSucc).Total,
      ∃ y : (CurveBundle.pi fun j => tangentBundle (g := g) (σ j)).Total,
        ∀ (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n) (i : C.carrier → C'.carrier),
          IsStabilisationMap C' C i → ∀ v' v : κ → ℂ, IsForgotten σ i v' v →
            .mk (V := .pi fun j => tangentBundle (σ j).castSucc) (C := C') v' = x →
              .mk (V := .pi fun j => tangentBundle (σ j)) (C := C) v = y := by
    intro x
    obtain ⟨C', v', rfl⟩ := CurveBundle.Total.exists_mk x
    obtain ⟨C, i, hi⟩ := exists_isStabilisation hg C'
    obtain ⟨v, hv⟩ := exists_isForgotten (σ := σ) hi v'
    exact ⟨.mk v, fun D' D k hk w' w hw h => hw.mk_eq hk hi hv h⟩
  choose Φ hΦ using key
  refine ⟨Φ, ?_, fun {C' C i} hi v' v hv => (hΦ _ C' C i hi v' v hv rfl).symm⟩
  have := CurveBundle.regularSpace_total hg (.pi fun j => tangentBundle (g := g) (σ j))
    fun _ => one_pos
  refine CurveBundle.continuous_of_smooth _ fun {C₁} F hN q q₀ hq₀ hq hs => ?_
  obtain ⟨h', H'⟩ := exists_isModelLimit hN hq₀.2 hq.fst_nhds
  obtain ⟨C, i, hi⟩ := exists_isStabilisation hg (F.curveFamily hN q₀.1)
  choose D d hd0 hdm _ using fun k => exists_forget_smooth hg (hs k)
  let e : ∀ k, Biholomorph (D k).carrier (F.curveFamily hN (q k).1).carrier := fun k =>
    biholSymm (d k)
  have he : ∀ k, Sym2.map (e k).toEquiv '' (D k).nodePairs =
      (F.curveFamily hN (q k).1).nodePairs := fun k => by
    rw [nodePairs_eq_empty (hd0 k), nodePairs_eq_empty (hs k), image_empty]
  have hem : ∀ k j, (F.curveFamily hN (q k).1).mark (Fin.castSucc j) =
      (e k).toEquiv ((D k).mark j) := fun k j =>
    (((d k).toEquiv.symm_apply_eq).2 (hdm k j)).symm
  have hst : ∀ k, IsStabilisationMap (F.curveFamily hN (q k).1) (D k) (e k).toEquiv := fun k =>
    ⟨(e k).mdifferentiable_toFun, (biholHomeomorph (e k)).isOpenEmbedding,
      .inl ⟨(e k).toEquiv.surjective, (he k).symm, hem k⟩⟩
  obtain ⟨φ, hφ, h, H₁, H₂, -⟩ := exists_isNearLimit_forget hg hi e he hem H'.isNearLimit.tendsto_mk
  -- the given maps and the new ones differ by an automorphism, along a subsequence
  have hrefl := fun k => isNodalIso_refl (F.curveFamily hN (q k).1)
  obtain ⟨ψ, hψ, γ, hγ, hl⟩ := (H'.isNearLimit.comp hφ).exists_subseq H₁ _ fun k => hrefl (φ k)
  obtain ⟨χ, hχ, hl'⟩ := ((H'.isNearLimit.comp hφ).comp hψ).exists_subseq_symm (H₁.comp hψ)
    (fun k => hrefl (φ (ψ k))) hγ hl
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  obtain ⟨τ, hτ, r, s, H, hr⟩ := exists_tendsToLift ((H₂.comp hψ).comp hχ)
    (ChartLift.nonempty_iff.2 (hc ▸ c.center_mem_target) : Nonempty (ChartLift X C)).some
  have hm : StrictMono fun k => φ (ψ (χ (τ k))) := hφ.comp (hψ.comp (hχ.comp hτ))
  have hy := fun j => (tendsto_pi_nhds.1 hq.snd_nhds ⟨j, ()⟩).comp hm.tendsto_atTop
  choose v₀ hv₁ hv₂ hlim using fun j => exists_tendsto_frame_forget hg (H'.comp hm) hi
    (fun k => hem _) (((H₂.comp hψ).comp hχ).comp hτ) hγ
    ((hl.comp_strictMono hχ).comp_strictMono hτ) (hl'.comp_strictMono hτ) hr (σ j) (hy j)
  have h0 : CurveBundle.Total.mk v₀ = Φ (CurveBundle.Total.ofFrame _ F hN q₀) :=
    hΦ _ _ C i hi _ v₀ ⟨hv₁, hv₂⟩ (CurveBundle.Total.mk_eq_mk_iff.2 ⟨γ, hγ, rfl⟩).symm
  rw [← h0]
  have hX : X.param s.point ∈ ⋂ j, (tangentBundle (σ j)).domain X.discs X.normalises :=
    mem_iInter.2 fun _ => X.norm_param_lt _ s.mem_source
  have h1 : Tendsto (fun k => CurveBundle.Total.mk (V := .pi fun j => tangentBundle (σ j))
      (C := D (φ (ψ (χ (τ k))))) fun j => curveDeriv (fun z => (e (φ (ψ (χ (τ k))))).toEquiv.symm
        (familyPatch F hN (σ j).castSucc (q (φ (ψ (χ (τ k))))).1 z)) 0
          ((q (φ (ψ (χ (τ k))))).2 ⟨j, ()⟩)) atTop (𝓝 (.mk v₀)) :=
    CurveBundle.tendsto_total_mk _ X ⟨s.mem_source, hX⟩
      hr.tendsto_point (fun k => (r k).isNodalIso) s.isNodalIso
      (tendsto_pi_nhds.2 fun j => hlim j.1)
  refine ⟨_, h1.congr fun k => hΦ _ _ _ _ (hst _) _ _
    ⟨fun j _ => ?_, fun j hj => absurd (hem _ (σ j)).symm hj⟩ rfl⟩
  set m := φ (ψ (χ (τ k)))
  have h2 := curveDeriv_comp_at (x := (0 : ℂ)) (f' := (e m).toEquiv)
    (f := fun z => (e m).toEquiv.symm (familyPatch F hN (σ j).castSucc (q m).1 z))
    ((e m).mdifferentiable_toFun _) (((e m).mdifferentiable_invFun _).comp 0
      (mdifferentiableAt_familyPatch (by simp))) ((q m).2 ⟨j, ()⟩)
  rw [familyPatch_zero, hem, Equiv.symm_apply_apply] at h2
  refine h2.symm.trans ?_
  exact congrArg (fun f => curveDeriv f 0 ((q m).2 ⟨j, ()⟩))
    (funext fun z => (e m).toEquiv.apply_symm_apply (familyPatch F hN (σ j).castSucc (q m).1 z))

end GromovWitten
