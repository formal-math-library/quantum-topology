/-
Points of converging stable curves which tend to a mark.
-/
import Canon.Lemmas.GromovWitten.Forget.NearLimit
import Canon.Lemmas.GromovWitten.Tangent.MarkConvergence
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Cut

/-!
# Points which tend to a mark

Let stable curves converge by maps.  Points on them tend to a mark when no compact set off the
special points of the limit separates them from it.  Read in the discs of a model family they then
tend to the centre of the disc.  When the sphere of the last mark is contracted in the limit and
has the mark `i` on it, the last marks tend to the mark `i`.

## Main definitions

* `GromovWitten.TendsToMark`: points tending to a mark.
* `GromovWitten.TendsToPoint`: points tending to a mark or to a point that is not special.

## Main results

* `GromovWitten.TendsToPoint.eventually_mem`: convergence in the disc round the mark.
* `GromovWitten.tendsToMark_forget`: last marks tending to another mark.
-/

open Set Metric Filter Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier} {y : ∀ k, (D k).carrier} {i : Fin n}

/-- The points `y k` of converging curves tend to the mark `i`: in the end no compact set off the
special points of the limit separates them from it. -/
def TendsToMark (i : Fin n) (h : ∀ k, C.carrier → (D k).carrier) (y : ∀ k, (D k).carrier) : Prop :=
  ∀ K : Set C.carrier, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
    ∀ᶠ k in atTop, y k ∈ connectedComponentIn (h k '' K)ᶜ ((D k).mark i)

/-- A subsequence tends to the mark too. -/
theorem TendsToMark.comp (H : TendsToMark i h y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendsToMark i (fun k => h (φ k)) fun k => y (φ k) := fun K hK hKd =>
  hφ.tendsto_atTop.eventually (H K hK hKd)

variable {C₁ : StableNodalCurve g n} {F : CoverDiscs C₁} {hN : ∃ f P r, F.Normalises f P r}
  {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {H : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
  {e : ∀ k, Biholomorph (D k).carrier (F.curveFamily hN (p k)).carrier}
  {γ : Biholomorph C.carrier (F.curveFamily hN a).carrier}

/-- Converging isomorphisms carry compact sets off the special points into compact sets off the
special points. -/
theorem TendsToIsoBy.exists_isCompact {C C' : StableNodalCurve g n}
    {D D' : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
    {h' : ∀ k, C'.carrier → (D' k).carrier}
    {e : ∀ k, (D k).carrier → (D' k).carrier} {γ : Biholomorph C.carrier C'.carrier}
    (hγ : IsNodalIso C C' γ) (hl : TendsToIsoBy h h' e γ.toEquiv) {S : Set C.carrier}
    (hS : IsCompact S) (hSd : Disjoint S (C.branchSet ∪ range C.mark)) :
    ∃ K, IsCompact K ∧ Disjoint K (C'.branchSet ∪ range C'.mark) ∧
      ∀ᶠ k in atTop, ∀ x ∈ S, e k (h k x) ∈ h' k '' K := by
  have := C'.compactSpace
  refine hS.induction_on (p := fun S => ∃ K, IsCompact K ∧
      Disjoint K (C'.branchSet ∪ range C'.mark) ∧ ∀ᶠ k in atTop, ∀ x ∈ S, e k (h k x) ∈ h' k '' K)
    ⟨∅, isCompact_empty, empty_disjoint _, by simp⟩
    (fun s t hst ⟨K, hK, hKd, hev⟩ => ⟨K, hK, hKd, hev.mono fun k hk x hx => hk x (hst hx)⟩)
    (fun s t ⟨K, hK, hKd, hev⟩ ⟨K', hK', hKd', hev'⟩ => ⟨K ∪ K', hK.union hK', hKd.union_left hKd',
      (hev.and hev').mono fun k hk x hx => image_union .. ▸ hx.imp (hk.1 x) (hk.2 x)⟩)
    fun x hx => ?_
  have hγx : γ.toEquiv x ∈ (C'.branchSet ∪ range C'.mark)ᶜ := by
    rw [← hγ.image_special, mem_compl_iff, γ.toEquiv.injective.mem_set_image]
    exact disjoint_left.1 hSd hx
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset
    ((finite_branchSet C').union (finite_range _)).isClosed.isOpen_compl hγx
  obtain ⟨N, hN, hev⟩ := hl x (disjoint_left.1 hSd hx) K (mem_interior_iff_mem_nhds.1 hxK)
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, K, hK, disjoint_left.2 fun _ hz => hKs hz,
    hev.mono fun k hk z hz => hk hz⟩

/-- **Points tending to a mark tend to the centre of its disc**, when the inverse isomorphisms
converge too. -/
theorem TendsToMark.eventually_mem_of_symm (hy : TendsToMark i h y) (HF : IsModelLimit F hN a p H)
    (he : ∀ k, IsNodalIso _ _ (e k)) (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy H h (fun k => ⇑(e k).toEquiv.symm) ⇑(biholSymm γ).toEquiv) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, (e k).toEquiv (y k) ∈ familyPatch F hN i (p k) '' ball 0 ε := by
  set δ := min ε (1 / 8)
  have hδ : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ1 : δ < 1 := hδ8.trans_lt (by norm_num)
  have hsb : sphere (0 : ℂ) δ ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hδ1)
  have hS : IsCompact (familyPatch F hN i a '' sphere 0 δ) :=
    (isCompact_sphere _ _).image_of_continuousOn
      ((disc_spec (isOpenEmbedding_familyPatch le_rfl)).1.mono hsb)
  obtain ⟨K, hK, hKd, hev⟩ := hl.exists_isCompact hγ.symm hS (disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact familyPatch_notMem_special (hz.trans_lt hδ1) (norm_pos_iff.1 (hz ▸ hδ))))
  filter_upwards [hev, hy K hK hKd, HF.apply_familyPatch] with k h₁ h₂ h₃
  obtain ⟨hc, hi, ho⟩ := disc_spec (p := familyPatch F hN i (p k))
    (isOpenEmbedding_familyPatch le_rfl)
  have hm : (D k).mark i ∈ (h k '' K)ᶜ := by
    by_contra hm
    rw [connectedComponentIn_eq_empty hm] at h₂
    exact h₂
  refine image_mono (ball_subset_ball (min_le_left _ _)) (IsPreconnected.subset_left_of_subset_union
    (s := (e k).toEquiv '' connectedComponentIn (h k '' K)ᶜ ((D k).mark i))
    (ho _ (ball_subset_ball hδ1.le) isOpen_ball)
    ((isCompact_closedBall _ _).image_of_continuousOn (hc.mono
      (closedBall_subset_ball hδ1))).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
    ⟨_, mem_image_of_mem _ (mem_connectedComponentIn hm), 0, mem_ball_self hδ, ?_⟩
    (isPreconnected_connectedComponentIn.image _
      (e k).mdifferentiable_toFun.continuous.continuousOn) (mem_image_of_mem _ h₂))
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    rw [mem_union, not_or, mem_compl_iff, not_not] at hn
    obtain ⟨z, hz, hzx⟩ := hn.2
    have hzδ : ‖z‖ = δ := le_antisymm (mem_closedBall_zero_iff.1 hz) <| not_lt.1 fun hlt =>
      hn.1 ⟨z, mem_ball_zero_iff.2 hlt, hzx⟩
    have := h₁ _ ⟨z, mem_sphere_zero_iff_norm.2 hzδ, rfl⟩
    rw [h₃ i z (hzδ.le.trans hδ8), hzx, Equiv.symm_apply_apply] at this
    exact connectedComponentIn_subset _ _ hx this
  · rw [familyPatch_zero, (he k).2]

/-- **Points tending to a mark tend to the centre of its disc.** -/
theorem TendsToMark.eventually_mem_image_familyPatch (hy : TendsToMark i h y)
    (hD : IsNearLimit C D h) (HF : IsModelLimit F hN a p H) (he : ∀ k, IsNodalIso _ _ (e k))
    (hγ : IsNodalIso _ _ γ) (hl : TendsToIsoBy h H (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, (e k).toEquiv (y k) ∈ familyPatch F hN i (p k) '' ball 0 ε := by
  by_contra hn
  obtain ⟨φ, hφ, hφn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨ψ, hψ, hl'⟩ := (hD.comp hφ).exists_subseq_symm (HF.comp hφ).isNearlyWithinBy
    (fun k => he (φ k)) hγ (hl.comp_strictMono hφ)
  obtain ⟨k, hk⟩ := ((hy.comp (hφ.comp hψ)).eventually_mem_of_symm (HF.comp (hφ.comp hψ))
    (fun k => he _) hγ hl' hε).exists
  exact hφn _ hk

/-- The points `y k` of converging curves tend to the point `x` of the limit, which is not special
or the mark `i`: in the end they are images of points near `x`, if `x` is not special. -/
def TendsToPoint (i : Fin n) (h : ∀ k, C.carrier → (D k).carrier) (y : ∀ k, (D k).carrier)
    (x : C.carrier) : Prop :=
  x ∉ C.branchSet ∪ range C.mark ∧ (∀ U ∈ 𝓝 x, ∀ᶠ k in atTop, y k ∈ h k '' U) ∨
    x = C.mark i ∧ TendsToMark i h y

/-- A subsequence tends to the point too. -/
theorem TendsToPoint.comp {x : C.carrier} (H : TendsToPoint i h y x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : TendsToPoint i (fun k => h (φ k)) (fun k => y (φ k)) x :=
  H.imp (And.imp_right fun h U hU => hφ.tendsto_atTop.eventually (h U hU))
    (And.imp_right fun h => h.comp hφ)

/-- **Converging points of the discs at a mark** have converging coordinates. -/
theorem TendsToPoint.eventually_mem {x : C.carrier} (hy : TendsToPoint i h y x)
    (hD : IsNearLimit C D h) (HF : IsModelLimit F hN a p H) (he : ∀ k, IsNodalIso _ _ (e k))
    (hγ : IsNodalIso _ _ γ) (hl : TendsToIsoBy h H (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) {z : ℂ}
    (hz : ‖z‖ < 1 / 8) (hzx : familyPatch F hN i a z = γ.toEquiv x) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∀ᶠ k in atTop, (e k).toEquiv (y k) ∈ familyPatch F hN i (p k) '' V := by
  obtain ⟨hx, hy⟩ | ⟨rfl, hy⟩ := hy
  · obtain ⟨-, -, ho⟩ := disc_spec (p := familyPatch F hN i a) (isOpenEmbedding_familyPatch le_rfl)
    obtain ⟨W, hWV, hW, hzW⟩ := _root_.mem_nhds_iff.1
      (inter_mem hV (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)))
    obtain ⟨N, hN', hev⟩ := hl x hx (familyPatch F hN i a '' W) (hzx ▸ (ho W (fun v hv =>
      ball_subset_ball (by norm_num) (hWV hv).2) hW).mem_nhds ⟨z, hzW, rfl⟩)
    filter_upwards [hev, HF.apply_familyPatch, hy N hN'] with k h₁ h₂ ⟨w, hw, hwy⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := h₁ hw
    rw [h₂ i v (mem_ball_zero_iff.1 (hWV hv).2).le] at hvx
    exact ⟨v, (hWV hv).1, hvx.trans (congrArg _ hwy)⟩
  · have h0 : z = 0 := (disc_spec (p := familyPatch F hN i a)
      (isOpenEmbedding_familyPatch le_rfl)).2.1 (mem_ball_zero_iff.2 (hz.trans (by norm_num)))
      (mem_ball_self one_pos) (by rw [hzx, familyPatch_zero, hγ.2])
    subst h0
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    exact (hy.eventually_mem_image_familyPatch hD HF he hγ hl hε).mono fun k hk =>
      image_mono hεV hk

/-! ### The contracted sphere -/

/-- Special points in the range of the stabilisation are special there, apart from the last mark. -/
theorem mem_special_of_apply_mem {C' : StableNodalCurve g (n + 1)} {i₀ : C.carrier → C'.carrier}
    (hg : 2 < 2 * g + n) (H : IsStabilisationMap C' C i₀) {x : C.carrier}
    (hx : i₀ x ∈ C'.branchSet ∪ range C'.mark) (hl : i₀ x ≠ C'.mark (Fin.last n)) :
    x ∈ C.branchSet ∪ range C.mark := by
  obtain ⟨-, hi₀, H⟩ := H
  have hbr : ∀ z ∈ Sym2.map i₀ '' C.nodePairs, i₀ x ∈ z → x ∈ C.branchSet := by
    rintro _ ⟨z, hz, rfl⟩ hxz
    obtain ⟨x', hx', he⟩ := Sym2.mem_map.1 hxz
    exact mem_branchSet_iff.2 ⟨z, hz, hi₀.injective he ▸ hx'⟩
  obtain ⟨-, hn, hm⟩ | ⟨P, rfl, hgen, hc, hr, hn, hm⟩ := H
  · obtain hx | ⟨j, hj⟩ := hx
    · obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
      exact .inl (hbr z (hn ▸ hz) hxz)
    · induction j using Fin.lastCases with
      | last => exact absurd hj.symm hl
      | cast j => exact .inr ⟨j, hi₀.injective ((hm j).symm.trans hj)⟩
  have hxP : i₀ x ∉ connectedComponent (C'.mark (Fin.last n)) := hr.subset (mem_range_self x)
  obtain hx | ⟨j, hj⟩ := hx
  swap
  · induction j using Fin.lastCases with
    | last => exact absurd hj.symm hl
    | cast j =>
      obtain ⟨-, he⟩ | ⟨hP, -⟩ := hm j
      exacts [.inr ⟨j, hi₀.injective (he.trans hj)⟩, absurd (hj ▸ hP) hxP]
  rw [ncard_special_eq] at hc
  obtain ⟨a, r, hr', hrb, har, haP, q, hqr, hS, hq⟩ := exists_pair_data hg hgen (by omega)
  obtain ⟨p, hp⟩ := exists_partner hx
  rw [Sym2.eq_swap] at hp
  by_cases hpP : p ∉ connectedComponent (C'.mark (Fin.last n))
  · refine .inl (hbr _ (hn.superset (.inl ⟨hp, fun w hw => ?_⟩)) (Sym2.mem_mk_left _ _))
    obtain rfl | rfl := Sym2.mem_iff.1 hw
    exacts [hxP, hpP]
  have hpb : p ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_right _ _⟩
  have hpS : ∀ p ∈ connectedComponent (C'.mark (Fin.last n)), p ∈ C'.branchSet → p = r ∨ p = q :=
    fun p hpP hpb => hS.subset (show p ∈ otherSpecial C' from ⟨.inr hpb, hpP⟩)
  have hqP : q ∈ connectedComponent (C'.mark (Fin.last n)) :=
    (hS.superset (mem_insert_of_mem _ rfl) : q ∈ otherSpecial C').2
  obtain ⟨j, rfl⟩ | ⟨hqb, b, hb, hba, hbP⟩ := hq
  · have honly : ∀ p ∈ connectedComponent (C'.mark (Fin.last n)), p ∈ C'.branchSet → p = r :=
      fun p hpP hpb => (hpS p hpP hpb).resolve_right fun h => mark_notMem_branchSet C' _ (h ▸ hpb)
    obtain ⟨hj, -⟩ | ⟨-, p', hp', he⟩ := hm j
    · exact absurd hqP hj
    · obtain rfl := honly p (not_not.1 hpP) hpb
      obtain rfl := honly p' hp' (mem_branchSet_iff.2 ⟨_, he, Sym2.mem_mk_right _ _⟩)
      exact .inr ⟨j, hi₀.injective (eq_of_pairs he hp)⟩
  · refine .inl (hbr s(a, b) (hn.superset (.inr ⟨a, b, r, q, hr'.2, hqP, hqr.symm, haP, hbP, har,
      hb, rfl⟩)) (Sym2.mem_iff.2 ?_))
    obtain rfl | rfl := hpS p (not_not.1 hpP) hpb
    exacts [.inl (eq_of_pairs hp har), .inr (eq_of_pairs hp hb)]

/-- **Last marks on a contracted sphere.**  When in the limit the last mark lies on a contracted
sphere with the mark `i`, the last marks tend to the mark `i` of the stabilised curves. -/
theorem tendsToMark_forget {C' : StableNodalCurve g (n + 1)} {i₀ : C.carrier → C'.carrier}
    (hg : 2 < 2 * g + n) (H : IsStabilisationMap C' C i₀)
    (hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n)))
    (hlast : C'.mark (Fin.last n) ∉ range i₀) {D' : ℕ → StableNodalCurve g (n + 1)}
    (d : ∀ k, Biholomorph (D k).carrier (D' k).carrier)
    (hdm : ∀ k j, (D' k).mark (Fin.castSucc j) = (d k).toEquiv ((D k).mark j))
    {h' : ∀ k, C'.carrier → (D' k).carrier} (hD : IsNearLimit C' D' h') :
    TendsToMark i (fun k => (d k).toEquiv.symm ∘ h' k ∘ i₀)
      fun k => (d k).toEquiv.symm ((D' k).mark (Fin.last n)) := by
  intro K hK hKd
  obtain ⟨z, hz, hev⟩ := hD
  have hr : range i₀ = (connectedComponent (C'.mark (Fin.last n)))ᶜ := by
    obtain ⟨-, -, ⟨hs, -⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := H
    exacts [absurd (hs _) hlast, hr]
  have hout : ∀ x, i₀ x ∉ connectedComponent (C'.mark (Fin.last n)) := fun x =>
    hr.subset (mem_range_self x)
  have hK' : Disjoint (i₀ '' K) (range (specialPoint C')) := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ hxs
    rw [range_specialPoint] at hxs
    exact disjoint_left.1 hKd hx (mem_special_of_apply_mem hg H hxs fun h => hlast ⟨x, h⟩))
  obtain ⟨r, hr0, hKr⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, i₀ '' K ⊆ core z r :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hz.eventually_subset_core
      (hK.image H.2.1.continuous) hK')).and (Ioc_mem_nhdsGT one_pos)).exists.imp
        fun r hr => ⟨hr.2, hr.1⟩
  filter_upwards [hev r hr0 1 one_pos] with k hk
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, -, -, -, hcap, -⟩ := hk
  set c := ConnectedComponents.mk (C'.mark (Fin.last n)) with hc
  have hrim : ∀ j, C'.mark j ∈ connectedComponent (C'.mark (Fin.last n)) →
      rim (z (.inr j)) r ⊆ cell z r c := fun j hj => by
    have := hz.rim_subset_cell hr0.1.le hr0.2 (.inr j)
    rwa [show ConnectedComponents.mk (specialPoint C' (.inr j)) = c from
      ConnectedComponents.coe_eq_coe'.2 hj] at this
  have hne : ∀ j, (rim (z (.inr j)) r).Nonempty := fun j =>
    (NormedSpace.sphere_nonempty.2 hr0.1.le).image _
  -- the sphere less its discs, with the discs round the two marks
  have hQ : ∀ j, C'.mark j ∈ connectedComponent (C'.mark (Fin.last n)) →
      IsPreconnected (h' k '' cell z r c ∪ cap j) := fun j hj => by
    obtain ⟨x, hx⟩ := hne j
    exact ((hz.isPreconnected_cell hr0.1 hr0.2 c).image _ (hh.continuousOn.mono
      (inter_subset_left.trans hKU))).union (h' k x) ⟨x, hrim j hj hx, rfl⟩
      ((hcap j).2.superset ⟨x, hx, rfl⟩).1 (hcap j).1.isPreconnected
  have hdisj : ∀ j, C'.mark j ∈ connectedComponent (C'.mark (Fin.last n)) →
      ∀ x ∈ K, h' k (i₀ x) ∉ h' k '' cell z r c ∪ cap j := fun j hj x hx hxQ => by
    have hxc : h' k (i₀ x) ∈ h' k '' cell z r c := hxQ.elim id fun hxc => image_mono (hrim j hj)
      ((hcap j).2.subset ⟨hxc, _, hKr ⟨x, hx, rfl⟩, rfl⟩)
    obtain ⟨w, hw, he⟩ := hxc
    obtain rfl := hinj (hKU hw.1) (hKU (hKr ⟨x, hx, rfl⟩)) he
    exact hout x (ConnectedComponents.coe_eq_coe'.1 hw.2)
  have hmem : ∀ j, (D' k).mark j ∈ cap j := fun j => by
    obtain ⟨-, -, -, -, -, hN⟩ := (hcap j).1
    exact (hN.superset rfl).1
  have hl := mem_connectedComponent (x := C'.mark (Fin.last n))
  obtain ⟨x, hx⟩ := hne (Fin.last n)
  have hx' : h' k x ∈ h' k '' cell z r c := mem_image_of_mem _ (hrim _ hl hx)
  refine (((hQ _ hi).union (h' k x) (.inl hx') (.inl hx') (hQ _ hl)).image (d k).toEquiv.symm
    (d k).mdifferentiable_invFun.continuous.continuousOn).subset_connectedComponentIn
    ⟨_, .inl (.inr (hmem _)), by rw [hdm, Equiv.symm_apply_apply]⟩ ?_
    ⟨_, .inr (.inr (hmem _)), rfl⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, he⟩
  obtain rfl := (d k).toEquiv.symm.injective he
  exact hw.elim (hdisj _ hi x hx) (hdisj _ hl x hx)

end GromovWitten
