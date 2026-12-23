/-
Discs cut off by arcs from a planar surface.
-/
import Canon.Lemmas.Jordan.Access
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Discs cut off from a planar surface

A surface is drawn in the plane with finitely many holes and retracts onto a compact part `K`.  Then
each hole lies in a bounded component of the complement of `K`: on a small circle round the hole
`p` the function `z - p` has no logarithm, so it has none on `K`.

Let the part `0 ≤ ρ` of the surface be compact with the smooth curves `ρ = 0` as its rim.  An arc
in it between two points of the rim, off `K`, has both ends on one rim curve and cuts off a disc
without holes.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsPlanarRim`: the drawing with the rim curves.
* `FurtherTheorems.GraphLikeBasis.IsCutOff`: the disc cut off by an arc.

## Main results

* `Jordan.notMem_outside_of_isDeformationRetract`: the components with holes.
* `FurtherTheorems.GraphLikeBasis.IsPlanarRim.exists_isCutOff`: the disc cut off.
-/

open Set Metric Topology ContinuousLog Jordan Filter

namespace Jordan

/-- **Retracts surround the holes.**  Let a subspace of the plane retract by deformation onto a
compact subset.  A point off the space with a circle round it in the space does not lie outside the
subset. -/
theorem notMem_outside_of_isDeformationRetract {X : Type*} [TopologicalSpace X] {e : X → ℂ}
    (he : IsEmbedding e) {K : Set X} (hK : IsCompact K) (hr : IsDeformationRetract K) {p : ℂ}
    {r : ℝ} (h0 : 0 < r) (hs : sphere p r ⊆ range e) (hp : p ∉ range e) :
    p ∉ outside (e '' K) := by
  classical
  intro hout
  have hec := he.continuous
  have hK' : IsCompact (e '' K) := hK.image hec
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall p
  obtain ⟨b, hb⟩ := nonempty_compl_closedBall p R
  have h1 : HasLogOn (fun z => z - p) (e '' K) := by
    have h2 : b ∈ connectedComponentIn (e '' K)ᶜ p :=
      outside_eq_connectedComponentIn hK' hout ▸ compl_closedBall_subset_outside hR hb
    have h3 : HasLogOn (fun z : ℂ => z - b) (e '' K) :=
      (hasLogOn_of_isCompact_convex (isCompact_closedBall p R) (convex_closedBall p R)
        (by fun_prop) fun z hz h => hb (by rwa [← sub_eq_zero.1 h])).mono hR
    refine ((hasLogOn_div_of_mem_connectedComponentIn hK'.isClosed h2).mul h3).congr
      fun z hz => ?_
    rw [div_mul_cancel₀ _ (h3.ne_zero hz)]
  obtain ⟨ρ, hρ, ⟨H⟩⟩ := hr
  let g := he.toHomeomorph
  let j : sphere p r → X := fun z => g.symm ⟨z, hs z.2⟩
  have hj : Continuous j := by fun_prop
  have hej : ∀ z, e (j z) = z := fun z => congrArg Subtype.val (g.apply_symm_apply ⟨z, hs z.2⟩)
  have h4 : HasLogOn (fun z : sphere p r => (z : ℂ) - p) univ := by
    refine (HasLogOn.of_homotopy isCompact_univ (fun q : sphere p r × ℝ =>
      e (H (unitInterval.symm (projIcc 0 1 zero_le_one q.2), j q.1)) - p)
      (by fun_prop) (fun q _ h => hp ⟨_, sub_eq_zero.1 h⟩) ?_).congr fun z _ => by simp [hej]
    exact (h1.comp (g := fun z => e (ρ (j z))) (by fun_prop) fun z _ => ⟨_, hρ _, rfl⟩).congr
      fun z _ => by simp
  have h6 : HasLogOn (fun z => (z - p) ^ (1 : ℤ)) (sphere p r) := by
    obtain ⟨φ, hφ, hφe⟩ := h4
    refine ⟨fun z => if hz : z ∈ sphere p r then φ ⟨z, hz⟩ else 0, ?_, fun z hz => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuousOn_univ.1 hφ).congr fun z => ?_
      simp only [domRestrict_apply, dif_pos z.2]
    · simp only [zpow_one, dif_pos hz]
      exact hφe ⟨z, hz⟩ (mem_univ _)
  exact one_ne_zero (eq_zero_of_hasLogOn_zpow_sphere h0 h6)

/-- The ends of an arc are limits of its inner points. -/
theorem IsArc.subset_closure {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X}
    (hA : IsArc A p q) : IsPreconnected (A \ {p, q}) ∧ A ⊆ closure (A \ {p, q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have heq : γ '' Icc 0 1 \ {γ 0, γ 1} = γ '' Ioo 0 1 := by
    rw [← Icc_sdiff_both, hinj.image_sdiff_subset (by simp [insert_subset_iff]), image_pair]
  rw [heq]
  refine ⟨isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self), ?_⟩
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ ⊢
  exact hγ.image_closure

/-- Of two disjoint Jordan curves at most one lies inside the other. -/
theorem IsJordanCurve.notMem_inside {J J' : Set ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (h : J' ⊆ inside J) {z : ℂ} (hz : z ∈ J) :
    z ∉ inside J' := fun h' => by
  have hc : IsPreconnected (closure (outside J)) := hJ.isConnected_outside.isPreconnected.closure
  rw [hJ.closure_outside] at hc
  have hd : Disjoint (outside J ∪ J) J' := disjoint_left.2 fun w hw hw' =>
    hw.elim (disjoint_left.1 (disjoint_inside_outside J) (h hw')) (h hw').1
  exact not_isBounded_outside hJ.isCompact ((isBounded_inside hJ'.isCompact).subset
    (subset_union_left.trans (subset_inside_of_isPreconnected hc hd (Or.inr hz) h')))

/-- A connected set off a compact set which contains the outside of a curve lies outside the compact
set. -/
theorem IsJordanCurve.subset_outside_of_outside_subset {J K S : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsCompact K) (hS : IsPreconnected S) (hSK : Disjoint S K) (hSJ : outside J ⊆ S) :
    S ⊆ outside K := by
  obtain ⟨R, hR⟩ := (hK.union hJ.isCompact).isBounded.subset_closedBall 0
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall 0 R
  exact subset_outside_of_isPreconnected hS hSK
    (hSJ (compl_closedBall_subset_outside (subset_union_right.trans hR) ha))
    (compl_closedBall_subset_outside (subset_union_left.trans hR) ha)

end Jordan

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {ρ : F → ℝ} {e : F → ℂ} {𝒞 : Set (Set ℂ)}

/-- The map `e` draws the surface `F` in the plane, where finitely many points are left out, and
the rim `ρ = 0` becomes the union of the finitely many disjoint Jordan curves in `𝒞`.  Where `ρ`
is not positive it has no local minimum. -/
structure IsPlanarRim (ρ : F → ℝ) (e : F → ℂ) (𝒞 : Set (Set ℂ)) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- Finitely many points are left out. -/
  finite_compl : (range e)ᶜ.Finite
  /-- The function is continuous. -/
  continuous : Continuous ρ
  /-- It has no local minimum beyond the rim. -/
  not_isLocalMin : ∀ x, ρ x ≤ 0 → ¬ IsLocalMin ρ x
  /-- The curves are finitely many. -/
  finite : 𝒞.Finite
  /-- They make up the rim. -/
  sUnion : ⋃₀ 𝒞 = e '' {x | ρ x = 0}
  /-- They are disjoint. -/
  disjoint : 𝒞.PairwiseDisjoint id
  /-- They are Jordan curves. -/
  isJordanCurve : ∀ J ∈ 𝒞, IsJordanCurve J

/-- The closed disc `B` is **cut off** from the surface `0 ≤ ρ` by the arc `A` between the points
`p` and `q` of the rim `ρ = 0`. -/
structure IsCutOff (ρ : F → ℝ) (A : Set F) (p q : F) (B : Set F) : Prop where
  /-- The set is a closed disc. -/
  homeomorph : Nonempty (B ≃ₜ closedBall (0 : ℂ) 1)
  /-- It lies in the surface. -/
  nonneg : ∀ x ∈ B, 0 ≤ ρ x
  /-- It contains the arc. -/
  subset : A ⊆ B
  /-- It meets the rim in an arc with the same ends. -/
  isArc : IsArc (B ∩ {x | ρ x = 0}) p q
  /-- Without the arc it is open in the surface. -/
  mem_nhdsWithin : ∀ x ∈ B \ A, B \ A ∈ 𝓝[{x | 0 ≤ ρ x}] x
  /-- The arc is in the closure of the rest. -/
  subset_closure : A ⊆ closure (B \ A)

namespace IsPlanarRim

variable (h : IsPlanarRim ρ e 𝒞) {J : Set ℂ}

include h

/-- A point of a curve is on the rim. -/
theorem eq_zero (hJ : J ∈ 𝒞) {x : F} (hx : e x ∈ J) : ρ x = 0 := by
  obtain ⟨y, hy, hyx⟩ : e x ∈ e '' {x | ρ x = 0} := h.sUnion ▸ mem_sUnion_of_mem hx hJ
  exact h.isOpenEmbedding.injective hyx ▸ hy

/-- A curve lies in the surface. -/
theorem subset_range (hJ : J ∈ 𝒞) : J ⊆ range e := fun z hz => by
  obtain ⟨y, -, rfl⟩ : z ∈ e '' {x | ρ x = 0} := h.sUnion ▸ mem_sUnion_of_mem hz hJ
  exact mem_range_self y

/-- The function is positive inside a Jordan curve without holes inside on which it is not
negative. -/
theorem pos_of_mem_inside (hJ : IsJordanCurve J) (hsub : cell J ⊆ range e)
    (hpos : ∀ x, e x ∈ J → 0 ≤ ρ x) {x : F} (hx : e x ∈ inside J) : 0 < ρ x := by
  have hc : IsCompact (e ⁻¹' cell J) :=
    h.isOpenEmbedding.isEmbedding.isCompact_preimage' hJ.isCompact_cell hsub
  by_contra! h0
  have key : ∀ y, e y ∈ inside J → ρ y ≤ 0 → ¬ ∀ z, e z ∈ cell J → ρ y ≤ ρ z := fun y hy hy0 hm =>
    h.not_isLocalMin y hy0 <| by
      filter_upwards [h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
        (hJ.isOpen_inside.mem_nhds hy)] with z hz using hm z (inside_subset_cell J hz)
  obtain ⟨y, hy, hym⟩ := hc.exists_isMinOn ⟨x, inside_subset_cell J hx⟩ h.continuous.continuousOn
  have hyx : ρ y ≤ ρ x := hym (inside_subset_cell J hx)
  rcases hy with hy | hy
  · exact key y hy (hyx.trans h0) fun z hz => hym hz
  · exact key x hx h0 fun z hz => (h0.trans (hpos y hy)).trans (hym hz)

/-- Near a point of a curve there are no other points of the rim. -/
theorem exists_ball (hJ : J ∈ 𝒞) {z : ℂ} (hz : z ∈ J) :
    ∃ ε > 0, ball z ε ⊆ range e ∧ ∀ x, e x ∈ ball z ε → ρ x = 0 → e x ∈ J := by
  have hcl : IsClosed (⋃₀ (𝒞 \ {J})) := by
    rw [sUnion_eq_biUnion]
    exact h.finite.sdiff.isClosed_biUnion fun C hC => (h.isJordanCurve C hC.1).isCompact.isClosed
  have hz' : z ∈ range e ∩ (⋃₀ (𝒞 \ {J}))ᶜ := ⟨h.subset_range hJ hz, fun ⟨C, hC, hzC⟩ =>
    (h.disjoint hJ hC.1 (Ne.symm hC.2)).le_bot ⟨hz, hzC⟩⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
    (h.isOpenEmbedding.isOpen_range.inter hcl.isOpen_compl) z hz'
  refine ⟨ε, hε, fun w hw => (hb hw).1, fun x hx h0 => ?_⟩
  obtain ⟨C, hC, hxC⟩ : e x ∈ ⋃₀ 𝒞 := h.sUnion ▸ mem_image_of_mem e h0
  by_contra hxJ
  exact (hb hx).2 ⟨C, ⟨hC, fun h' => hxJ (h' ▸ hxC)⟩, hxC⟩

/-- On a connected set off the rim the function has one sign. -/
theorem pos_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S) (hSe : S ⊆ range e)
    (h0 : ∀ x, e x ∈ S → ρ x ≠ 0) {x y : F} (hx : e x ∈ S) (hy : e y ∈ S) (hxp : 0 < ρ x) :
    0 < ρ y := by
  have hS' : IsPreconnected (e ⁻¹' S) :=
    hS.preimage_of_isOpenMap h.isOpenEmbedding.injective h.isOpenEmbedding.isOpenMap hSe
  by_contra! hy0
  obtain ⟨w, hw, hw0⟩ := hS'.intermediate_value hy hx h.continuous.continuousOn ⟨hy0, hxp.le⟩
  exact h0 w hw hw0

/-- If the function is positive on a set on one side of a curve which comes near to a point of it,
then it is positive on this side near the point. -/
theorem exists_pos_of_mem_closure (hJ : J ∈ 𝒞) {U : Set ℂ} (hU : U = inside J ∨ U = outside J)
    {S : Set ℂ} (hS : S ⊆ U) (hSρ : ∀ x, e x ∈ S → 0 < ρ x) {z : ℂ} (hz : z ∈ J)
    (hzS : z ∈ closure S) : ∃ ε > 0, ∀ x, e x ∈ U ∩ ball z ε → 0 < ρ x := by
  obtain ⟨ε, hε, hb, hbJ⟩ := h.exists_ball hJ hz
  have hUJ : Disjoint U J := by
    rcases hU with rfl | rfl
    exacts [disjoint_inside J, disjoint_outside J]
  obtain ⟨δ, hδ, hc⟩ : ∃ δ > 0, ∀ x ∈ U ∩ ball z δ, ∀ y ∈ U ∩ ball z δ,
      y ∈ connectedComponentIn (U ∩ ball z ε) x := by
    obtain ⟨γ, hγ, hinj, rfl⟩ := h.isJordanCurve J hJ
    rcases hU with rfl | rfl
    exacts [exists_forall_mem_connectedComponentIn_inside_inter_ball hγ hinj hz hε,
      exists_forall_mem_connectedComponentIn_outside_inter_ball hγ hinj hz hε]
  obtain ⟨s, hs, hsS⟩ := mem_closure_iff.1 hzS _ isOpen_ball (mem_ball_self (lt_min hε hδ))
  have hsδ : s ∈ ball z δ := ball_subset_ball (min_le_right _ _) hs
  obtain ⟨y, rfl⟩ := hb (ball_subset_ball (min_le_left _ _) hs)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hsub : connectedComponentIn (U ∩ ball z ε) (e y) ⊆ U ∩ ball z ε :=
    connectedComponentIn_subset _ _
  exact h.pos_of_isPreconnected isPreconnected_connectedComponentIn
    (hsub.trans (inter_subset_right.trans hb))
    (fun w hw hw0 => hUJ.le_bot ⟨(hsub hw).1, hbJ w (hsub hw).2 hw0⟩)
    (hc _ ⟨hS hsS, hsδ⟩ _ ⟨hS hsS, hsδ⟩) (hc _ ⟨hS hsS, hsδ⟩ _ hx) (hSρ y hsS)

/-- The function is not positive on both sides of a curve. -/
theorem not_forall_pos (hJ : J ∈ 𝒞) {x : F} (hx : e x ∈ J) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ y, e y ∈ inside J ∩ ball (e x) ε → 0 < ρ y)
    (hout : ∀ y, e y ∈ outside J ∩ ball (e x) ε → 0 < ρ y) : False := by
  refine h.not_isLocalMin x (h.eq_zero hJ hx).le ?_
  filter_upwards [h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds _ hε)] with y hy
  rw [h.eq_zero hJ hx]
  by_cases hyJ : e y ∈ J
  · exact (h.eq_zero hJ hyJ).ge
  · rcases mem_inside_or_mem_outside hyJ with h' | h'
    exacts [(hin y ⟨h', hy⟩).le, (hout y ⟨h', hy⟩).le]

/-- If the surface lies outside a curve, then there is a hole inside. -/
theorem exists_notMem_range (hJ : J ∈ 𝒞) {S : Set ℂ} (hS : S ⊆ outside J)
    (hSρ : ∀ x, e x ∈ S → 0 < ρ x) {x : F} (hx : e x ∈ J) (hxS : e x ∈ closure S) :
    ∃ p ∈ inside J, p ∉ range e := by
  by_contra! hsub
  obtain ⟨ε, hε, hout⟩ := h.exists_pos_of_mem_closure hJ (Or.inr rfl) hS hSρ hx hxS
  exact h.not_forall_pos hJ hx hε (fun y hy => h.pos_of_mem_inside (h.isJordanCurve J hJ)
    (union_subset hsub (h.subset_range hJ)) (fun z hz => (h.eq_zero hJ hz).ge) hy.1) hout

/-- A hole is not outside a compact set onto which the surface retracts. -/
theorem notMem_outside {K : Set F} (hK : IsCompact K) (hr : IsDeformationRetract K) {p : ℂ}
    (hp : p ∉ range e) : p ∉ outside (e '' K) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
    (h.finite_compl.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl p
    (fun h' => h'.2 rfl)
  refine notMem_outside_of_isDeformationRetract h.isOpenEmbedding.isEmbedding hK hr
    (half_pos hε) (fun z hz => ?_) hp
  by_contra hz'
  refine hb (mem_ball.2 ((mem_sphere.1 hz).trans_lt (half_lt_self hε))) ⟨hz', fun h' => ?_⟩
  rw [mem_singleton_iff.1 h', mem_sphere, dist_self] at hz
  linarith

/-- The surface is connected, and so is a retract of it. -/
theorem isPreconnected {K : Set F} (hr : IsDeformationRetract K) : IsPreconnected K := by
  have h1 : IsPreconnected (range e) := by
    have := h.finite_compl.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    rw [compl_compl] at this
    exact this.isConnected.isPreconnected
  have h2 : IsPreconnected (univ : Set F) := by
    have := h1.preimage_of_isOpenMap h.isOpenEmbedding.injective h.isOpenEmbedding.isOpenMap
      Subset.rfl
    rwa [preimage_range] at this
  obtain ⟨r, hr, ⟨H⟩⟩ := hr
  have h3 := h2.image r r.continuous.continuousOn
  rwa [image_univ, show range r = K from Subset.antisymm (range_subset_iff.2 hr) fun x hx =>
    ⟨x, (H.eq_snd 0 hx).symm.trans (by simp)⟩] at h3

/-- A connected part of the surface off the rim lies on one side of each curve. -/
theorem subset_inside_or_subset_outside (hJ : J ∈ 𝒞) {M : Set F} (hM : IsPreconnected M)
    (hMρ : ∀ x ∈ M, 0 < ρ x) : e '' M ⊆ inside J ∨ e '' M ⊆ outside J := by
  have hc : IsPreconnected (e '' M) := hM.image e h.isOpenEmbedding.continuous.continuousOn
  have hd : Disjoint (e '' M) J := disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ hxJ
    exact (hMρ x hx).ne' (h.eq_zero hJ hxJ)
  rcases M.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (mem_inside_or_mem_outside (disjoint_left.1 hd (mem_image_of_mem e hx))).imp
      (subset_inside_of_isPreconnected hc hd (mem_image_of_mem e hx))
      (subset_outside_of_isPreconnected hc hd (mem_image_of_mem e hx))

/-- **Crosscuts of the surface.**  An arc between two points of the rim in a connected part of the
surface inside a rim curve has both ends on this curve, and one of the two sides has neither a hole
nor a point of a given retract. -/
theorem exists_isCut {K A M : Set F} {p q : F} (hK : IsCompact K) (hr : IsDeformationRetract K)
    (hA : IsArc A p q) (hp : ρ p = 0) (hq : ρ q = 0) (hAK : Disjoint A K) (hM : IsPreconnected M)
    (hMρ : ∀ x ∈ M, 0 < ρ x) (hKM : K ⊆ M) (hAM : A \ {p, q} ⊆ M) (hJ : J ∈ 𝒞) (hpJ : e p ∈ J)
    (hMJ : e '' M ⊆ inside J) :
    ∃ J₁ J₂, IsCut J J₁ J₂ (e '' A) (e p) (e q) ∧ cell (J₁ ∪ e '' A) ⊆ range e ∧
      e '' K ⊆ inside (J₂ ∪ e '' A) := by
  have hec := h.isOpenEmbedding.continuous
  have hJc := h.isJordanCurve J hJ
  have hK' : IsCompact (e '' K) := hK.image hec
  have hKJ : e '' K ⊆ inside J := (image_mono hKM).trans hMJ
  have hpos : ∀ x ∈ K, ρ x ≠ 0 := fun x hx => (hMρ x (hKM hx)).ne'
  have hcl : ∀ x ∈ A, e x ∈ closure (e '' M) := fun x hx =>
    image_closure_subset_closure_image hec
      (mem_image_of_mem e (closure_mono hAM (hA.subset_closure.2 hx)))
  -- the other end
  have hqJ : e q ∈ J := by
    obtain ⟨J', hJ', hqJ'⟩ : e q ∈ ⋃₀ 𝒞 := h.sUnion ▸ mem_image_of_mem e hq
    by_contra hqJ
    have hdJ : Disjoint J' J := h.disjoint hJ' hJ fun h' => hqJ (h' ▸ hqJ')
    have hJ'c := h.isJordanCurve J' hJ'
    have hJ'p : IsPreconnected J' := by
      obtain ⟨γ, hγ, -, rfl⟩ := hJ'c
      exact isPreconnected_range hγ
    have hqin : e q ∈ inside J := by
      have := closure_mono hMJ (hcl q hA.right_mem)
      rw [hJc.closure_inside] at this
      exact this.resolve_right hqJ
    have hJ'in : J' ⊆ inside J := subset_inside_of_isPreconnected hJ'p hdJ hqJ' hqin
    have hout : e '' M ⊆ outside J' := by
      refine (h.subset_inside_or_subset_outside hJ' hM hMρ).resolve_left fun hin => ?_
      have := closure_mono hin (hcl p hA.left_mem)
      rw [hJ'c.closure_inside] at this
      exact this.elim (hJc.notMem_inside hJ'c hJ'in hpJ) fun h' => hdJ.le_bot ⟨h', hpJ⟩
    obtain ⟨w, hw, hwe⟩ := h.exists_notMem_range hJ' hout (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      exact h.isOpenEmbedding.injective hyx ▸ hMρ y hy) hqJ' (hcl q hA.right_mem)
    refine h.notMem_outside hK hr hwe (hJc.subset_outside_of_outside_subset hK'
      (S := insert (e q) (inside J') ∪ e '' A ∪ insert (e p) (outside J)) ?_ ?_
      (subset_union_of_subset_right (subset_insert _ _) _) (Or.inl (Or.inl (Or.inr hw))))
    · refine IsPreconnected.union (e p) (Or.inr (mem_image_of_mem e hA.left_mem))
        (mem_insert _ _) (IsPreconnected.union (e q) (mem_insert _ _)
          (mem_image_of_mem e hA.right_mem) ?_ (hA.isPreconnected.image e hec.continuousOn)) ?_
      · refine hJ'c.isConnected_inside.isPreconnected.subset_closure (subset_insert _ _)
          (insert_subset ?_ subset_closure)
        rw [hJ'c.closure_inside]
        exact Or.inr hqJ'
      · refine hJc.isConnected_outside.isPreconnected.subset_closure (subset_insert _ _)
          (insert_subset ?_ subset_closure)
        rw [hJc.closure_outside]
        exact Or.inr hpJ
    · refine disjoint_right.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ((hx' | hx') | hx')
      · rcases hx' with hx' | hx'
        · exact hpos x hx (h.isOpenEmbedding.injective hx' ▸ hq)
        · exact disjoint_left.1 (disjoint_inside_outside J') hx'
            (hout (mem_image_of_mem e (hKM hx)))
      · exact disjoint_left.1 hAK (h.isOpenEmbedding.injective.mem_set_image.1 hx') hx
      · rcases hx' with hx' | hx'
        · exact hpos x hx (h.isOpenEmbedding.injective hx' ▸ hp)
        · exact disjoint_left.1 (disjoint_inside_outside J) (hKJ (mem_image_of_mem e hx)) hx'
  -- the two sides
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJc.exists_arcs hpJ hqJ
    (h.isOpenEmbedding.injective.ne hA.ne)
  have hcut : IsCut J J₁ J₂ (e '' A) (e p) (e q) :=
    ⟨hJc, h₁, h₂, hun, hint, hA.image hec.continuousOn h.isOpenEmbedding.injective.injOn, by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hx' : x ∈ ({p, q} : Set F)
      · exact Or.inr (by rw [← image_pair]; exact mem_image_of_mem e hx')
      · exact Or.inl (hMJ (mem_image_of_mem e (hAM ⟨hx, hx'⟩)))⟩
  have hKd : Disjoint (e '' K) (J ∪ e '' A) := disjoint_union_right.2
    ⟨(disjoint_inside J).mono_left hKJ, disjoint_image_of_injective h.isOpenEmbedding.injective
      hAK.symm⟩
  have key : ∀ {J₁ J₂ : Set ℂ}, IsCut J J₁ J₂ (e '' A) (e p) (e q) →
      e '' K ⊆ inside (J₂ ∪ e '' A) → cell (J₁ ∪ e '' A) ⊆ range e := fun {J₁ J₂} hcut hK₂ => by
    refine union_subset (fun w hw => ?_) (union_subset (hcut.left_subset.trans
      (h.subset_range hJ)) (image_subset_range e A))
    by_contra hwe
    obtain ⟨x, hx, hxp, hxq⟩ := hcut.left.exists_mem_ne
    have hx₁ : x ∈ closure (inside (J₁ ∪ e '' A)) := by
      rw [hcut.isJordanCurve_left.closure_inside]
      exact Or.inr (Or.inl hx)
    refine h.notMem_outside hK hr hwe (hJc.subset_outside_of_outside_subset hK'
      (S := insert x (inside (J₁ ∪ e '' A)) ∪ insert x (outside J)) ?_ ?_
      (subset_union_of_subset_right (subset_insert _ _) _) (Or.inl (Or.inr hw)))
    · refine IsPreconnected.union x (mem_insert _ _) (mem_insert _ _) ?_ ?_
      · exact hcut.isJordanCurve_left.isConnected_inside.isPreconnected.subset_closure
          (subset_insert _ _) (insert_subset hx₁ subset_closure)
      · refine hJc.isConnected_outside.isPreconnected.subset_closure (subset_insert _ _)
          (insert_subset ?_ subset_closure)
        rw [hJc.closure_outside]
        exact Or.inr (hcut.left_subset hx)
    · refine disjoint_right.2 fun y hy hy' => ?_
      rcases hy' with (rfl | hy') | (rfl | hy')
      · exact disjoint_left.1 hKd hy (Or.inl (hcut.left_subset hx))
      · exact disjoint_left.1 hcut.disjoint_inside hy' (hK₂ hy)
      · exact disjoint_left.1 hKd hy (Or.inl (hcut.left_subset hx))
      · exact disjoint_left.1 (disjoint_inside_outside J) (hKJ hy) hy'
  have hKc : IsPreconnected (e '' K) := (h.isPreconnected hr).image e hec.continuousOn
  obtain ⟨r, hr', -⟩ := hr
  have hx := mem_image_of_mem e (hr' p)
  have hx' := hKJ hx
  rw [hcut.inside_eq] at hx'
  rcases hx' with (hx' | hx') | hx'
  · have h' := subset_inside_of_isPreconnected hKc
      (hKd.mono_right (union_subset_union_left _ hcut.left_subset)) hx hx'
    exact ⟨J₂, J₁, hcut.symm, key hcut.symm h', h'⟩
  · have h' := subset_inside_of_isPreconnected hKc
      (hKd.mono_right (union_subset_union_left _ hcut.symm.left_subset)) hx hx'
    exact ⟨J₁, J₂, hcut, key hcut h', h'⟩
  · exact (disjoint_left.1 hKd hx (Or.inr hx'.1)).elim

/-- The points of the surface near an inner point of the piece of the rim cut off are cut off. -/
theorem eventually_mem_inside {J₁ J₂ L : Set ℂ} {p q : ℂ} (hJ : J ∈ 𝒞) (hc : IsCut J J₁ J₂ L p q)
    (hin : ∀ x, e x ∈ inside (J₁ ∪ L) → 0 < ρ x) {x : F} (hx : e x ∈ J₁) (hxp : e x ≠ p)
    (hxq : e x ≠ q) : ∀ᶠ y in 𝓝 x, 0 ≤ ρ y → e y ∈ cell (J₁ ∪ L) \ L := by
  have hec := h.isOpenEmbedding.continuous.continuousAt (x := x)
  have hxJ := hc.left_subset hx
  have hx₁ : e x ∈ closure (inside (J₁ ∪ L)) := by
    rw [hc.isJordanCurve_left.closure_inside]
    exact Or.inr (Or.inl hx)
  obtain ⟨ε, hε, hpos⟩ := h.exists_pos_of_mem_closure hJ (Or.inl rfl) hc.inside_left_subset hin
    hxJ hx₁
  obtain ⟨ε', hε', -, hbJ⟩ := h.exists_ball hJ hxJ
  have hx₂ : e x ∉ cell (J₂ ∪ L) := by
    rintro (h' | h' | h')
    · exact (hc.inside_right_subset h').1 hxJ
    · exact (hc.inter_eq.subset ⟨hx, h'⟩).elim hxp hxq
    · exact (hc.subset h').elim (fun h' => h'.1 hxJ) fun h' => h'.elim hxp hxq
  have hout : e x ∉ closure {z | z ∈ outside J ∧ ∀ y, e y = z → 0 < ρ y} := fun hcl => by
    obtain ⟨ε', hε', hpos'⟩ := h.exists_pos_of_mem_closure hJ (Or.inr rfl)
      (S := {z | z ∈ outside J ∧ ∀ y, e y = z → 0 < ρ y}) (fun z hz => hz.1)
      (fun y hy => hy.2 y rfl) hxJ hcl
    exact h.not_forall_pos hJ hxJ (lt_min hε hε')
      (fun y hy => hpos y ⟨hy.1, ball_subset_ball (min_le_left _ _) hy.2⟩)
      fun y hy => hpos' y ⟨hy.1, ball_subset_ball (min_le_right _ _) hy.2⟩
  filter_upwards [hec.preimage_mem_nhds (ball_mem_nhds _ hε'), hec.preimage_mem_nhds
      (hc.isJordanCurve_right.isCompact_cell.isClosed.isOpen_compl.mem_nhds hx₂),
    hec.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hout)] with y hy hy₂ hy' hy0
  have hyL : e y ∉ L := fun h' => hy₂ (Or.inr (Or.inr h'))
  have hyc : e y ∈ cell J := by
    by_contra hyc
    have hyJ : e y ∉ J := fun h' => hyc (Or.inr h')
    have hyo : e y ∈ outside J := (mem_inside_or_mem_outside hyJ).resolve_left
      fun h' => hyc (Or.inl h')
    exact hy' (subset_closure ⟨hyo, fun y' he => h.isOpenEmbedding.injective he ▸
      lt_of_le_of_ne hy0 fun h0 => hyJ (hbJ y hy h0.symm)⟩)
  rw [← hc.cell_union] at hyc
  exact ⟨hyc.resolve_right hy₂, hyL⟩

omit h in
/-- The preimage of an arc under an embedding is an arc. -/
theorem _root_.Jordan.IsArc.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {A : Set Y} {p q : X} (hA : IsArc A (f p) (f q))
    (hr : A ⊆ range f) : IsArc (f ⁻¹' A) p q := by
  obtain ⟨γ, hγ, hinj, rfl, h0, h1⟩ := hA
  have : Nonempty X := ⟨p⟩
  choose! g hg using fun t (ht : t ∈ Icc (0 : ℝ) 1) => hr (mem_image_of_mem γ ht)
  refine ⟨g, hf.isInducing.continuousOn_iff.2 (hγ.congr hg), fun t ht t' ht' h => hinj ht ht' ?_,
    Subset.antisymm ?_ ?_, hf.injective ((hg 0 (by simp)).trans h0),
    hf.injective ((hg 1 (by simp)).trans h1)⟩
  · rw [← hg t ht, ← hg t' ht', h]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hg t ht).symm⟩
  · rintro x ⟨t, ht, htx⟩
    exact ⟨t, ht, hf.injective ((hg t ht).trans htx)⟩

/-- **The disc cut off.** -/
theorem exists_isCutOff_of_isCut {J₁ J₂ : Set ℂ} {A : Set F} {p q : F} (hJ : J ∈ 𝒞)
    (hAρ : ∀ x ∈ A, x ≠ p → x ≠ q → 0 < ρ x) (hc : IsCut J J₁ J₂ (e '' A) (e p) (e q))
    (hr : cell (J₁ ∪ e '' A) ⊆ range e) :
    IsCutOff ρ A p q (e ⁻¹' cell (J₁ ∪ e '' A)) ∧
      e ⁻¹' cell (J₁ ∪ e '' A) ∩ {x | ρ x = 0} = e ⁻¹' J₁ := by
  have hinj := h.isOpenEmbedding.injective
  have hJ₁ := hc.isJordanCurve_left
  have hAmem : ∀ x, e x ∈ e '' A ↔ x ∈ A := fun x => hinj.mem_set_image
  have hA0 : ∀ x ∈ A, 0 < ρ x ∨ x = p ∨ x = q := fun x hx => by
    by_contra! hx'
    exact hx'.1.not_gt (hAρ x hx hx'.2.1 hx'.2.2)
  have hpq : ∀ x, x = p ∨ x = q → e x ∈ J₁ := fun x hx => by
    rcases hx with rfl | rfl
    exacts [hc.left.left_mem, hc.left.right_mem]
  have h0 : ∀ x, e x ∈ J₁ → ρ x = 0 := fun x hx => h.eq_zero hJ (hc.left_subset hx)
  have hAnn : ∀ x ∈ A, 0 ≤ ρ x := fun x hx =>
    (hA0 x hx).elim le_of_lt fun h' => (h0 x (hpq x h')).ge
  have hin : ∀ x, e x ∈ inside (J₁ ∪ e '' A) → 0 < ρ x := fun x hx =>
    h.pos_of_mem_inside hJ₁ hr (fun y hy => hy.elim (fun hy => (h0 y hy).ge)
      fun hy => hAnn y ((hAmem y).1 hy)) hx
  have hrim : e ⁻¹' cell (J₁ ∪ e '' A) ∩ {x | ρ x = 0} = e ⁻¹' J₁ := by
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inr (Or.inl hx), h0 x hx⟩
    rintro x ⟨hx | hx | hx, hx0⟩
    · exact ((hin x hx).ne' hx0).elim
    · exact hx
    · exact hpq x ((hA0 x ((hAmem x).1 hx)).resolve_left fun h' => h'.ne' hx0)
  refine ⟨⟨?_, ?_, fun x hx => Or.inr (Or.inr (mem_image_of_mem e hx)), ?_, ?_, ?_⟩, hrim⟩
  · obtain ⟨γ, hγ, hγi, hγJ⟩ := hJ₁
    obtain ⟨f, hf, -, hfr⟩ := exists_isEmbedding_closedBall hγ hγi
    rw [hγJ] at hfr
    have hB : range (e ∘ (Subtype.val : e ⁻¹' cell (J₁ ∪ e '' A) → F)) = range f := by
      rw [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hr, hfr]
    exact ⟨((h.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr hB)).trans hf.toHomeomorph.symm⟩
  · rintro x (hx | hx | hx)
    exacts [(hin x hx).le, (h0 x hx).ge, hAnn x ((hAmem x).1 hx)]
  · rw [hrim]
    exact hc.left.preimage h.isOpenEmbedding.isEmbedding
      ((subset_union_left.trans (subset_cell _)).trans hr)
  · rintro x ⟨hx | hx | hx, hxA⟩
    · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
        (h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
          (hJ₁.isOpen_inside.mem_nhds hx)) fun y hy => ⟨Or.inl hy, fun hyA => ?_⟩)
      exact disjoint_left.1 (disjoint_inside _) hy (Or.inr (mem_image_of_mem e hyA))
    · rw [mem_nhdsWithin_iff_eventually]
      filter_upwards [h.eventually_mem_inside hJ hc hin hx
        (fun h' => hxA ((hAmem x).1 (h' ▸ hc.arc.left_mem)))
        fun h' => hxA ((hAmem x).1 (h' ▸ hc.arc.right_mem))] with y hy hy0
      exact ⟨(hy hy0).1, fun hyA => (hy hy0).2 (mem_image_of_mem e hyA)⟩
    · exact (hxA ((hAmem x).1 hx)).elim
  · intro x hx
    have h1 : x ∈ e ⁻¹' closure (inside (J₁ ∪ e '' A)) := by
      rw [hJ₁.closure_inside]
      exact Or.inr (Or.inr (mem_image_of_mem e hx))
    have hsub : e ⁻¹' inside (J₁ ∪ e '' A) ⊆ e ⁻¹' cell (J₁ ∪ e '' A) \ A := fun y hy =>
      ⟨Or.inl hy, fun hyA => disjoint_left.1 (disjoint_inside _) hy
        (Or.inr (mem_image_of_mem e hyA))⟩
    exact closure_mono hsub
      (h.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage h1)

/-- The inversion of the plane at a hole. -/
theorem inversion {p : ℂ} (hp : p ∉ range e) :
    IsPlanarRim ρ (PlaneCurve.inversion p ∘ e) (image (PlaneCurve.inversion p) '' 𝒞) := by
  have hinv := PlaneCurve.inversion_involutive p
  refine ⟨.of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, h.continuous, h.not_isLocalMin,
    h.finite.image _, ?_, ?_, ?_⟩
  · exact (PlaneCurve.continuousOn_inversion p).comp_continuous h.isOpenEmbedding.continuous
      fun x hx => hp ⟨x, hx⟩
  · exact hinv.injective.comp h.isOpenEmbedding.injective
  · intro U hU
    rw [image_comp]
    exact PlaneCurve.isOpen_image_inversion (h.isOpenEmbedding.isOpenMap U hU)
      fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩
  · rw [range_comp, ← image_compl_eq hinv.bijective]
    exact h.finite_compl.image _
  · rw [image_comp, ← h.sUnion, sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ hne
    exact (disjoint_image_iff hinv.injective).2 (h.disjoint hC hC' fun h' => hne (h' ▸ rfl))
  · rintro _ ⟨C, hC, rfl⟩
    have hpC : p ∉ C := fun h' => hp (h.subset_range hC h')
    obtain ⟨γ, hγ, hγi, rfl⟩ := h.isJordanCurve C hC
    exact ⟨PlaneCurve.inversion p ∘ γ, (PlaneCurve.continuousOn_inversion p).comp_continuous hγ
      fun x hx => hpC ⟨x, hx⟩, hinv.injective.comp hγi, range_comp _ _⟩

/-- The disc cut off by a crosscut inside a curve. -/
theorem exists_isCutOff_of_subset_inside {K A M : Set F} {p q : F} (hK : IsCompact K)
    (hr : IsDeformationRetract K) (hA : IsArc A p q) (hp : ρ p = 0) (hq : ρ q = 0)
    (hAK : Disjoint A K) (hM : IsPreconnected M) (hMρ : ∀ x ∈ M, 0 < ρ x) (hKM : K ⊆ M)
    (hAM : A \ {p, q} ⊆ M) (hJ : J ∈ 𝒞) (hpJ : e p ∈ J) (hMJ : e '' M ⊆ inside J) :
    ∃ B, IsCutOff ρ A p q B ∧ Disjoint B K ∧ e '' (B ∩ {x | ρ x = 0}) ⊆ J := by
  obtain ⟨J₁, J₂, hc, hsub, hK₂⟩ :=
    h.exists_isCut hK hr hA hp hq hAK hM hMρ hKM hAM hJ hpJ hMJ
  obtain ⟨h1, h2⟩ := h.exists_isCutOff_of_isCut hJ
    (fun x hx hxp hxq => hMρ x (hAM ⟨hx, fun h' => h'.elim hxp hxq⟩)) hc hsub
  refine ⟨_, h1, disjoint_left.2 fun x hx hxK =>
    disjoint_left.1 hc.symm.disjoint_inside_cell (hK₂ (mem_image_of_mem e hxK)) hx, ?_⟩
  rw [h2]
  exact (image_preimage_subset e J₁).trans hc.left_subset

/-- **Discs cut off from a surface.**  Let `K` be a compact retract of the surface off the rim, and
let `A` be an arc between two points of the rim which does not meet `K`.  Then `A` cuts off a disc
that does not meet `K`. -/
theorem exists_isCutOff {K A M : Set F} {p q : F} (hK : IsCompact K)
    (hr : IsDeformationRetract K) (hA : IsArc A p q) (hp : ρ p = 0) (hq : ρ q = 0)
    (hAK : Disjoint A K) (hM : IsPreconnected M) (hMρ : ∀ x ∈ M, 0 < ρ x) (hKM : K ⊆ M)
    (hAM : A \ {p, q} ⊆ M) :
    ∃ B, IsCutOff ρ A p q B ∧ Disjoint B K ∧ ∃ J ∈ 𝒞, e '' (B ∩ {x | ρ x = 0}) ⊆ J := by
  obtain ⟨J, hJ, hpJ⟩ : e p ∈ ⋃₀ 𝒞 := h.sUnion ▸ mem_image_of_mem e hp
  rcases h.subset_inside_or_subset_outside hJ hM hMρ with hin | hout
  · obtain ⟨B, h1, h2, h3⟩ :=
      h.exists_isCutOff_of_subset_inside hK hr hA hp hq hAK hM hMρ hKM hAM hJ hpJ hin
    exact ⟨B, h1, h2, J, hJ, h3⟩
  · obtain ⟨w, hw, hwe⟩ := h.exists_notMem_range hJ hout
      (fun x hx => hMρ x (h.isOpenEmbedding.injective.mem_set_image.1 hx)) hpJ
      (image_closure_subset_closure_image h.isOpenEmbedding.continuous
        (mem_image_of_mem e (closure_mono hAM (hA.subset_closure.2 hA.left_mem))))
    have hin : (PlaneCurve.inversion w ∘ e) '' M ⊆ inside (PlaneCurve.inversion w '' J) := by
      obtain ⟨γ, hγ, hγi, rfl⟩ := h.isJordanCurve J hJ
      rw [PlaneCurve.inside_inversion hγ hγi hw, image_comp]
      exact (image_mono hout).trans (subset_insert _ _)
    obtain ⟨B, h1, h2, h3⟩ := (h.inversion hwe).exists_isCutOff_of_subset_inside hK hr hA hp hq hAK
      hM hMρ hKM hAM (mem_image_of_mem _ hJ) (mem_image_of_mem _ hpJ) hin
    rw [image_comp] at h3
    exact ⟨B, h1, h2, J, hJ, (image_subset_image_iff
      (PlaneCurve.inversion_involutive w).injective).1 h3⟩

end IsPlanarRim

end FurtherTheorems.GraphLikeBasis
