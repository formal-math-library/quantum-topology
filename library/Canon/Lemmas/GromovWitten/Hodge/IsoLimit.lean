/-
Limits of regular differentials under converging isomorphisms.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Limits
import Canon.Lemmas.GromovWitten.Hodge.Limit
import Canon.Lemmas.GromovWitten.Hodge.Map

/-!
# Converging isomorphisms

When isomorphisms between converging curves and their inverses converge, coordinates which follow a
coordinate are carried to such coordinates, so converging differentials are carried to converging
differentials.

## Main results

* `GromovWitten.TendsToIsoBy.tendsToForm_regularMap`.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open RiemannSurface

variable {g n : ℕ} {C C' : StableNodalCurve g n} {D D' : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier} {h' : ∀ k, C'.carrier → (D' k).carrier}
  {e : ∀ k, Biholomorph (D k).carrier (D' k).carrier} {γ : Biholomorph C.carrier C'.carrier}

/-- Limits of maps are unique off the special points. -/
theorem TendsToIsoBy.eq_of_notMem {e : ∀ k, (D k).carrier → (D' k).carrier}
    {γ γ' : C.carrier → C'.carrier} (H : TendsToIsoBy h h' e γ) (H' : TendsToIsoBy h h' e γ')
    (hinj : ∀ K, IsCompact K → Disjoint K (C'.branchSet ∪ range C'.mark) →
      ∀ᶠ k in atTop, InjOn (h' k) K) {x : C.carrier} (hx : x ∉ C.branchSet ∪ range C.mark)
    (hγ : γ x ∉ C'.branchSet ∪ range C'.mark) (hγ' : γ' x ∉ C'.branchSet ∪ range C'.mark) :
    γ x = γ' x := by
  by_contra hne
  have : LocallyCompactSpace C'.carrier := ChartedSpace.locallyCompactSpace ℂ C'.carrier
  have hS : IsOpen (C'.branchSet ∪ range C'.mark)ᶜ := by
    rw [← range_specialPoint]
    exact (finite_range _).isClosed.isOpen_compl
  obtain ⟨U, U', hU, hU', hxU, hxU', hd⟩ := t2_separation hne
  obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds ((hU.inter hS).mem_nhds ⟨hxU, hγ⟩)
  obtain ⟨V', hV', hVU', hVc'⟩ := local_compact_nhds ((hU'.inter hS).mem_nhds ⟨hxU', hγ'⟩)
  obtain ⟨N, hN, h1⟩ := H x hx V hV
  obtain ⟨N', hN', h2⟩ := H' x hx V' hV'
  obtain ⟨k, h1, h2, h3⟩ := (h1.and (h2.and (hinj (V ∪ V') (hVc.union hVc')
    (disjoint_union_left.2 ⟨disjoint_left.2 fun y hy => (hVU hy).2,
      disjoint_left.2 fun y hy => (hVU' hy).2⟩)))).exists
  obtain ⟨v, hv, hve⟩ := h1 (mem_of_mem_nhds hN)
  obtain ⟨v', hv', hve'⟩ := h2 (mem_of_mem_nhds hN')
  obtain rfl := h3 (Or.inl hv) (Or.inr hv') (hve.trans hve'.symm)
  exact disjoint_left.1 hd (hVU hv).1 (hVU' hv').1

/-- Following coordinates are carried to following coordinates: near the image of a point the
converging isomorphisms are close to their limit in the coordinates. -/
theorem TendsToIsoBy.eventually_dist (H : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv)
    (hγ : IsNodalIso C C' γ) {z : OpenPartialHomeomorph C'.carrier ℂ} {c : ℂ} {r : ℝ}
    {φ : ∀ k, OpenPartialHomeomorph (D' k).carrier ℂ} (hz : IsCoordinateLimit atTop h' z c r φ)
    (hsp : ∀ v ∈ ball c r, z.symm v ∉ C'.branchSet ∪ range C'.mark) {ρ : ℝ} (hρ : ρ < r) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ v ∈ closedBall c ρ,
      (e k).toEquiv (h k (γ.toEquiv.symm (z.symm v))) ∈ (φ k).source ∧
        dist (φ k ((e k).toEquiv (h k (γ.toEquiv.symm (z.symm v))))) v < ε := by
  refine (isCompact_closedBall c ρ).induction_on (p := fun s => ∀ᶠ k in atTop, ∀ v ∈ s,
      (e k).toEquiv (h k (γ.toEquiv.symm (z.symm v))) ∈ (φ k).source ∧
        dist (φ k ((e k).toEquiv (h k (γ.toEquiv.symm (z.symm v))))) v < ε)
    (Eventually.of_forall fun k v hv => hv.elim) (fun s t hst ht => ht.mono fun k hk v hv =>
      hk v (hst hv)) (fun s t hs ht => (hs.and ht).mono fun k hk v hv => hv.elim (hk.1 v) (hk.2 v))
    fun v₀ hv₀ => ?_
  have hv₀r : v₀ ∈ ball c r := closedBall_subset_ball hρ hv₀
  have htgt : v₀ ∈ z.target := hz.subset_target (ball_subset_closedBall hv₀r)
  obtain ⟨δ, hδ, hδr⟩ := Metric.isOpen_iff.1 isOpen_ball v₀ hv₀r
  have hη : 0 < min δ (ε / 3) := lt_min hδ (by linarith)
  have hx : γ.toEquiv.symm (z.symm v₀) ∉ C.branchSet ∪ range C.mark := fun hx => hsp v₀ hv₀r (by
    rw [← hγ.image_special]
    exact ⟨_, hx, γ.toEquiv.apply_symm_apply _⟩)
  have hsub : ball v₀ (min δ (ε / 3)) ⊆ ball c r := (ball_subset_ball (min_le_left _ _)).trans hδr
  obtain ⟨N, hN, hev⟩ := H _ hx (z.symm '' ball v₀ (min δ (ε / 3))) (by
    rw [γ.toEquiv.apply_symm_apply]
    exact (z.isOpen_image_symm_of_subset_target isOpen_ball (hsub.trans
      (ball_subset_closedBall.trans hz.subset_target))).mem_nhds ⟨v₀, mem_ball_self hη, rfl⟩)
  have hcont : ContinuousAt (fun v => γ.toEquiv.symm (z.symm v)) v₀ :=
    ContinuousAt.comp (g := γ.toEquiv.symm)
      γ.mdifferentiable_invFun.continuous.continuousAt (z.continuousAt_symm htgt)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (hcont.preimage_mem_nhds hN)
    (ball_mem_nhds v₀ hη)), ?_⟩
  filter_upwards [hev, hz.eventually_chart,
    Metric.tendstoUniformlyOn_iff.1 hz.tendsto (ε / 3) (by linarith)] with k hk hchart hu v hv
  obtain ⟨_, ⟨v', hv', rfl⟩, hvk⟩ := hk hv.1
  rw [show (e k).toEquiv (h k (γ.toEquiv.symm (z.symm v))) = h' k (z.symm v') from hvk.symm]
  refine ⟨hchart.2.1 (hsub hv'), ?_⟩
  have h1 := hu v' (hsub hv')
  rw [id, dist_comm] at h1
  have h2 : dist v' v₀ < ε / 3 := lt_of_lt_of_le hv' (min_le_right _ _)
  have h3 : dist v v₀ < ε / 3 := lt_of_lt_of_le hv.2 (min_le_right _ _)
  rw [dist_comm] at h3
  linarith [dist_triangle (φ k (h' k (z.symm v'))) v' v, dist_triangle v' v₀ v]

/-- The inverses come from small neighbourhoods. -/
theorem TendsToIsoBy.eventually_mem_image
    (H : TendsToIsoBy h' h (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm) {K : Set C'.carrier}
    (hK : IsCompact K) (hKd : Disjoint K (C'.branchSet ∪ range C'.mark)) {W : Set C.carrier}
    (hW : IsOpen W) (hKW : MapsTo γ.toEquiv.symm K W) :
    ∀ᶠ k in atTop, ∀ y ∈ K, (e k).toEquiv.symm (h' k y) ∈ h k '' W := by
  refine hK.induction_on (p := fun s => ∀ᶠ k in atTop, ∀ y ∈ s,
      (e k).toEquiv.symm (h' k y) ∈ h k '' W)
    (Eventually.of_forall fun k v hv => hv.elim) (fun s t hst ht => ht.mono fun k hk v hv =>
      hk v (hst hv)) (fun s t hs ht => (hs.and ht).mono fun k hk v hv => hv.elim (hk.1 v) (hk.2 v))
    fun y hy => ?_
  obtain ⟨N, hN, hev⟩ := H y (disjoint_left.1 hKd hy) W (hW.mem_nhds (hKW hy))
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hev.mono fun k hk v hv => hk hv⟩

/-- **Following coordinates are carried to following coordinates** by converging isomorphisms. -/
theorem TendsToIsoBy.exists_isCoordinateLimit
    (H : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv)
    (H' : TendsToIsoBy h' h (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm)
    (hγ : IsNodalIso C C' γ) {z : OpenPartialHomeomorph C'.carrier ℂ} {c : ℂ} {r : ℝ}
    {φ : ∀ k, OpenPartialHomeomorph (D' k).carrier ℂ} (hz : IsCoordinateLimit atTop h' z c r φ)
    (hsp : ∀ v ∈ ball c r, z.symm v ∉ C'.branchSet ∪ range C'.mark) :
    ∃ r', IsCoordinateLimit atTop h (comapCoordinate γ z) c r'
      fun k => comapCoordinate (e k) (φ k) := by
  have hr := hz.pos
  have h4 : r / 4 < r := by linarith
  refine ⟨r / 4, comapCoordinate_mem γ hz.mem_atlas, by linarith,
    (closedBall_subset_closedBall h4.le).trans hz.subset_target, ?_,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · have hK : closedBall c (r / 6) ⊆ ball c r := closedBall_subset_ball (by linarith)
    filter_upwards [hz.eventually_chart, H.eventually_dist hγ hz hsp h4 one_pos,
      H'.eventually_mem_image (K := z.symm '' closedBall c (r / 6))
        ((isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono
          (hK.trans (ball_subset_closedBall.trans hz.subset_target))))
        (disjoint_left.2 (by rintro _ ⟨v, hv, rfl⟩; exact hsp v (hK hv)))
        ((comapCoordinate γ z).isOpen_image_symm_of_subset_target isOpen_ball
          ((ball_subset_ball h4.le).trans (ball_subset_closedBall.trans hz.subset_target)))
        (by
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨v, closedBall_subset_ball (by linarith) hv, rfl⟩),
      Metric.tendstoUniformlyOn_iff.1 hz.tendsto (r / 24) (by linarith)] with k hchart hd hW hu
    refine ⟨comapCoordinate_mem (e k) hchart.1, fun v hv => (hd v (ball_subset_closedBall hv)).1,
      (ball_subset_ball (by linarith)).trans hchart.2.2.1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := hchart.2.2.2
      (mem_image_of_mem _ (ball_subset_ball (by linarith) hw))
    have h1 := hu v hv
    rw [id, hvw, (φ k).right_inv (hchart.2.2.1 (ball_subset_ball (by linarith) hw))] at h1
    have hv' : v ∈ closedBall c (r / 6) := by
      rw [mem_closedBall]
      linarith [dist_triangle v w c, mem_ball.1 hw]
    have h2 := hW _ (mem_image_of_mem _ hv')
    rw [hvw] at h2
    exact h2
  · filter_upwards [H.eventually_dist hγ hz hsp h4 hε] with k hk v hv
    rw [dist_comm]
    exact (hk v (ball_subset_closedBall hv)).2

/-- **Converging isomorphisms carry converging differentials to converging differentials.** -/
theorem TendsToIsoBy.tendsToForm_regularMap
    (H : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv)
    (H' : TendsToIsoBy h' h (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm)
    (he : ∀ k, IsNodalIso (D k) (D' k) (e k)) (hγ : IsNodalIso C C' γ)
    (hfree : ∀ K, IsCompact K → Disjoint K (C'.branchSet ∪ range C'.mark) →
      ∀ᶠ k in atTop, Disjoint (h' k '' K) (branches (D' k).node))
    {θ : ∀ k, regularOneForms (D k).node} {θ₀ : regularOneForms C.node}
    (hθ : TendsToForm atTop h (C.branchSet ∪ range C.mark)
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀) :
    TendsToForm atTop h' (C'.branchSet ∪ range C'.mark)
      (fun k => (regularMap (e k) (he k) (θ k) : atlas ℂ (D' k).carrier → ℂ → ℂ))
      (regularMap γ hγ θ₀ : atlas ℂ C'.carrier → ℂ → ℂ) := by
  intro x hx z r φ hxz hz y hy
  have hS : IsOpen (C'.branchSet ∪ range C'.mark)ᶜ := by
    rw [← range_specialPoint]
    exact (finite_range _).isClosed.isOpen_compl
  have hzx := z.map_source hxz
  -- a smaller disc off the special points
  obtain ⟨ρ, hρ, hρS⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((z.continuousAt_symm hzx).preimage_mem_nhds (by rw [z.left_inv hxz]; exact hS.mem_nhds hx))
  have hz₁ := hz.mono (lt_min hz.pos hρ) (min_le_left r ρ)
  have hsp : ∀ v ∈ closedBall (z x) (min r ρ), z.symm v ∉ C'.branchSet ∪ range C'.mark :=
    fun v hv => hρS (closedBall_subset_closedBall (min_le_right _ _) hv)
  obtain ⟨r', hcl⟩ := H.exists_isCoordinateLimit H' hγ hz₁ fun v hv =>
    hsp v (ball_subset_closedBall hv)
  have hx₀ : γ.toEquiv.symm x ∉ C.branchSet ∪ range C.mark := fun h => hx (by
    rw [← hγ.image_special]
    exact ⟨_, h, γ.toEquiv.apply_symm_apply _⟩)
  have hcx : comapCoordinate γ z (γ.toEquiv.symm x) = z x :=
    congrArg z (γ.toEquiv.apply_symm_apply x)
  have h1 := hθ _ hx₀ (comapCoordinate γ z) r' _
    (show γ.toEquiv (γ.toEquiv.symm x) ∈ z.source by rwa [γ.toEquiv.apply_symm_apply])
    (by rw [hcx]; exact hcl) (fun k => (e k).toEquiv.symm (y k)) fun V hV => by
      obtain ⟨N, hN, hev⟩ := H' x hx V hV
      filter_upwards [hev, hy N hN] with k hk hyk
      obtain ⟨v, hv, hvy⟩ := hyk
      exact hvy ▸ hk hv
  have hb : x ∉ branches C'.node := fun h => hx (Or.inl h)
  rw [coefficient_regularMap hγ θ₀ hz.mem_atlas hxz hb]
  refine h1.congr' ?_
  have hK : IsCompact (z.symm '' closedBall (z x) (min r ρ)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono hz₁.subset_target)
  filter_upwards [hz₁.eventually_chart, hfree _ hK (disjoint_left.2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact hsp v hv)),
    hy _ ((z.isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans hz₁.subset_target)).mem_nhds
        ⟨z x, mem_ball_self hz₁.pos, z.left_inv hxz⟩)] with k hchart hfr hyk
  obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := hyk
  refine (coefficient_regularMap (he k) (θ k) hchart.1 (hvy ▸ hchart.2.1 hv) ?_).symm
  exact disjoint_left.1 hfr ⟨_, mem_image_of_mem _ (ball_subset_closedBall hv), hvy⟩

end GromovWitten
