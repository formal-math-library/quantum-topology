/-
Lemmas only: the exterior of a link less a sheet that meets the edge is connected.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceTaut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetComplement

/-!
# The exterior of a link cut along its sheet stays connected

In the tube of a component the open exterior less the sheet is a collar less one ray, which is
connected. So where the two sides of the sheet lie in different parts, the sheet stays away from
the edge; but every component of the sheet meets it. Hence nothing is cut off, and the cuts of
small width are connected.

## Main results

* `FloerLinks.Detection.IsLinkExterior.isConnected_interior_sdiff_sheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FloerLinks.Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- In a tube the open exterior less the sheet is the collar less the ray. -/
theorem tube_mem_interior_sdiff_sheet_iff (hX : IsLinkExterior L τ E φ) {i : Fin n}
    {z : Circle} {w : ℂ} (hw : ‖w‖ < 2) :
    τ i (z, w) ∈ {x | 0 < E.height x} \ E.sheet φ ↔ 1 < ‖w‖ ∧ w ≠ (‖w‖ : ℂ) := by
  have hpos : 0 < E.height (τ i (z, w)) ↔ 1 < ‖w‖ := by
    rw [hX.height_tube i z w hw]
    constructor <;> intro <;> nlinarith [norm_nonneg w]
  constructor
  · rintro ⟨h0, hs⟩
    have h1 := hpos.1 h0
    refine ⟨h1, fun he => hs ⟨le_of_lt h0, ?_⟩⟩
    rw [hX.angle_tube i z w (by linarith) hw, ← he, div_self (norm_pos_iff.1 (by linarith))]
  · rintro ⟨h1, he⟩
    refine ⟨hpos.2 h1, fun hs => he ?_⟩
    have h : φ (τ i (z, w)) = 1 := hs.2
    rw [hX.angle_tube i z w (by linarith) hw] at h
    exact (div_eq_one_iff_eq (by
      exact_mod_cast (zero_lt_one.trans h1).ne')).1 h

/-- In every tube the open exterior less the sheet is connected, and every point of the exterior
in the tube adheres to it. -/
theorem isPreconnected_collar_sdiff_sheet (hX : IsLinkExterior L τ E φ) (i : Fin n) :
    IsPreconnected (τ i '' (univ ×ˢ ball 0 2) ∩ ({x | 0 < E.height x} \ E.sheet φ)) ∧
      ∀ z, ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ < 2 →
        τ i (z, w) ∈ closure ({x | 0 < E.height x} \ E.sheet φ) := by
  set f : Circle × ℝ × ℝ → SphereThree :=
    fun q => τ i (q.1, (q.2.1 : ℂ) * (Circle.exp q.2.2 : ℂ))
  set D : Set (Circle × ℝ × ℝ) := univ ×ˢ (Ioo 1 2 ×ˢ Ioo 0 (2 * π))
  have hf : Continuous f := (hX.isOpenEmbedding i).continuous.comp (by fun_prop)
  have hn : ∀ r : ℝ, 0 ≤ r → ∀ θ, ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ = r := fun r hr θ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have hpol : ∀ w : ℂ,
      w = (‖w‖ : ℂ) * (Circle.exp (Complex.arg (-w) + π) : ℂ) := fun w => by
    have h := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      ← mul_assoc, h]
    ring
  have himage : f '' D =
      τ i '' (univ ×ˢ ball 0 2) ∩ ({x | 0 < E.height x} \ E.sheet φ) := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨z, r, θ⟩, ⟨-, hr, hθ⟩, rfl⟩
      have hw : ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ < 2 := by
        rw [hn r (by linarith [hr.1]) θ]
        exact hr.2
      refine ⟨⟨_, ⟨trivial, mem_ball_zero_iff.2 hw⟩, rfl⟩,
        (hX.tube_mem_interior_sdiff_sheet_iff hw).2 ⟨?_, fun he => ?_⟩⟩
      · rw [hn r (by linarith [hr.1]) θ]
        exact hr.1
      · rw [hn r (by linarith [hr.1]) θ] at he
        have h1 : (Circle.exp θ : ℂ) = 1 := by
          simpa [mul_eq_left₀, (show r ≠ 0 by linarith [hr.1])] using he
        obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (Circle.ext h1)
        rw [hk] at hθ
        have hk1 : (0 : ℝ) < k := by nlinarith [hθ.1, Real.pi_pos]
        have hk2 : (k : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk1
        have : k < 1 := by exact_mod_cast hk2
        omega
    · rintro ⟨⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩, hO⟩
      rw [mem_ball_zero_iff] at hw
      obtain ⟨h1, he⟩ := (hX.tube_mem_interior_sdiff_sheet_iff hw).1 hO
      refine ⟨(z, ‖w‖, Complex.arg (-w) + π), ⟨trivial, ⟨h1, hw⟩, ?_, ?_⟩,
        congrArg (fun v => τ i (z, v)) (hpol w).symm⟩
      · linarith [Complex.neg_pi_lt_arg (-w)]
      · refine (show Complex.arg (-w) + π ≤ 2 * π by linarith [Complex.arg_le_pi (-w)]).lt_of_ne
          fun h => he ?_
        have h' := hpol w
        rwa [h, Circle.exp_two_pi, Circle.coe_one, mul_one] at h'
  refine ⟨himage ▸ (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_Ioo)).image f
    hf.continuousOn, fun z w h1 hw => ?_⟩
  have hmem : (z, ‖w‖, Complex.arg (-w) + π) ∈ closure D := by
    rw [closure_prod_eq, closure_prod_eq, closure_univ, closure_Ioo (by norm_num),
      closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨trivial, ⟨h1, hw.le⟩, by linarith [Complex.neg_pi_lt_arg (-w)],
      by linarith [Complex.arg_le_pi (-w)]⟩
  have h := image_closure_subset_closure_image hf (mem_image_of_mem f hmem)
  rw [himage] at h
  rw [show τ i (z, w) = f (z, ‖w‖, Complex.arg (-w) + π) from
    congrArg (fun v => τ i (z, v)) (hpol w)]
  exact closure_mono inter_subset_right h

/-- Near an interior point of the sheet each side of it is connected and adheres to the sheet. -/
private theorem exists_side (hφ : E.IsSheet φ) {s : SphereThree} (hs : s ∈ E.sheet φ)
    (h0 : 0 < E.height s) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ U, IsOpen U ∧ s ∈ U ∧ U ⊆ {y | 0 < E.height y} ∧
      IsPreconnected {y | y ∈ U ∧ 0 < σ * (φ y).im} ∧
      ∀ t ∈ E.sheet φ, t ∈ U → t ∈ closure {y | y ∈ U ∧ 0 < σ * (φ y).im} := by
  have hconv : Convex ℝ {t : ℝ | 0 < σ * t} := convex_halfSpace_gt (LinearMap.mul ℝ ℝ σ).isLinear 0
  have hcl : (0 : ℝ) ∈ closure {t : ℝ | 0 < σ * t} := by
    refine mem_closure_of_tendsto (f := fun t : ℝ => σ * t) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · simpa using ((continuous_const_mul σ).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 < σ * (σ * t)
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hσ) ht
  have hloc : ∀ t ∈ E.sheet φ, 0 < E.height t → ∀ W ∈ 𝓝 t, ∃ U, IsOpen U ∧ t ∈ U ∧ U ⊆ W ∧
      {y | y ∈ U ∧ 0 < σ * (φ y).im}.Nonempty ∧
      IsPreconnected {y | y ∈ U ∧ 0 < σ * (φ y).im} := by
    intro t ht ht0 W hW
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) t v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hφ.regular t ht.1 ht.2 (ContinuousLinearMap.ext hall)
    obtain ⟨ψ, htψ, -, hψG, -, -⟩ := Chartwise.exists_levelCoordinates
      isOpen_univ hφ.contMDiff_im.contMDiffOn (mem_univ t) hv
    exact (ψ.transHomeomorph
      (Homeomorph.prodComm ℂ ℝ)).exists_nhds_isPreconnected_fst (by simpa using htψ)
      (G := fun y => (φ y).im) (fun y hy => by simpa using hψG y (by simpa using hy)) hW hconv
      (by simpa [ht.2] using hcl)
  obtain ⟨U, hU, hsU, hUW, -, hc⟩ := hloc s hs h0 _
    ((isOpen_lt continuous_const E.continuous_height).mem_nhds h0)
  refine ⟨U, hU, hsU, hUW, hc, fun t ht htU => mem_closure_iff.2 fun V hV htV => ?_⟩
  obtain ⟨U', -, -, hU', ⟨y, hy⟩, -⟩ := hloc t ht (hUW htU) _ ((hV.inter hU).mem_nhds ⟨htV, htU⟩)
  exact ⟨y, (hU' hy.1).1, (hU' hy.1).2, hy.2⟩

/-- **The open exterior less a sheet that meets the edge is connected.** -/
theorem isConnected_interior_sdiff_sheet (hX : IsLinkExterior L τ E φ) (hn : 0 < n)
    (hm : E.MeetsEdge φ) : IsConnected ({x | 0 < E.height x} \ E.sheet φ) := by
  have hφ := hX.isSheet
  set O := {x | 0 < E.height x} \ E.sheet φ
  have hSc : IsClosed (E.sheet φ) := (isClosed_le continuous_const E.continuous_height).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hOo : IsOpen O := (isOpen_lt continuous_const E.continuous_height).sdiff hSc
  have hedge : ∀ x ∈ E.edge, ∃ i z w, ‖w‖ = 1 ∧ τ i (z, w) = x := fun x hx => by
    rw [hX.edge_eq] at hx
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, z, w, mem_sphere_zero_iff_norm.1 hw, rfl⟩
  refine ⟨⟨τ ⟨0, hn⟩ (1, ((-(3 / 2) : ℝ) : ℂ)), (hX.tube_mem_interior_sdiff_sheet_iff
    (by simp; norm_num)).2 ⟨by simp; norm_num, fun h => ?_⟩⟩, ?_⟩
  · have h' := congrArg Complex.re h
    simp at h'
    norm_num at h'
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov huv
  have hone : ∀ {T : Set SphereThree}, IsPreconnected T → T ⊆ O → T ⊆ u ∨ T ⊆ v :=
    fun {T} hT hTO => (isPreconnected_iff_subset_of_disjoint.1 hT) u v hu hv (hTO.trans hcov)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hTO))
  have hnot : ∀ {x : SphereThree}, x ∈ O → x ∈ u → x ∉ v := fun hO hu' hv' =>
    (eq_empty_iff_forall_notMem.1 huv) _ ⟨hO, hu', hv'⟩
  -- the bad set: adherent to both parts
  set B := closure (O ∩ u) ∩ closure (O ∩ v) ∩ E.side
  have hBc : IsClosed B := (isClosed_closure.inter isClosed_closure).inter
    (isClosed_le continuous_const E.continuous_height)
  have hgood : ∀ {V : Set SphereThree} {x : SphereThree}, IsOpen V → x ∈ V →
      (V ∩ O ⊆ u ∨ V ∩ O ⊆ v) → x ∉ B := by
    intro V x hV hxV hside hxB
    rcases hside with h | h
    · obtain ⟨y, hyV, hyO, hyv⟩ := mem_closure_iff.1 hxB.1.2 V hV hxV
      exact hnot hyO (h ⟨hyV, hyO⟩) hyv
    · obtain ⟨y, hyV, hyO, hyu⟩ := mem_closure_iff.1 hxB.1.1 V hV hxV
      exact hnot hyO hyu (h ⟨hyV, hyO⟩)
  have hBedge : ∀ x ∈ E.edge, x ∉ B := fun x hx => by
    obtain ⟨i, z, w, hw, rfl⟩ := hedge x hx
    exact hgood ((hX.isOpenEmbedding i).isOpenMap _ (isOpen_univ.prod isOpen_ball))
      ⟨(z, w), ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
      (hone (hX.isPreconnected_collar_sdiff_sheet i).1 inter_subset_right)
  have hBS : ∀ x ∈ B, x ∈ E.sheet φ ∧ 0 < E.height x := fun x hx => by
    have h0 : 0 < E.height x := lt_of_le_of_ne hx.2 fun h => hBedge x h.symm hx
    refine ⟨by_contra fun hS => ?_, h0⟩
    rcases hcov ⟨h0, hS⟩ with h | h
    · exact hgood (hOo.inter hu) ⟨⟨h0, hS⟩, h⟩ (.inl fun y hy => hy.1.2) hx
    · exact hgood (hOo.inter hv) ⟨⟨h0, hS⟩, h⟩ (.inr fun y hy => hy.1.2) hx
  -- round an interior point of the sheet
  have hlocal : ∀ s ∈ E.sheet φ, 0 < E.height s → ∃ V, IsOpen V ∧ s ∈ V ∧
      ((V ∩ O ⊆ u ∨ V ∩ O ⊆ v) ∨ V ∩ E.sheet φ ⊆ B) ∧ V ∩ E.sheet φ ⊆ closure O := by
    intro s hs h0
    obtain ⟨P, hP, hsP, hP0, hPc, hPcl⟩ := exists_side hφ hs h0 one_ne_zero
    obtain ⟨M, hM, hsM, hM0, hMc, hMcl⟩ := exists_side hφ hs h0 (σ := -1) (by norm_num)
    have hsub : ∀ {U : Set SphereThree} {σ : ℝ}, U ⊆ {y | 0 < E.height y} →
        {y | y ∈ U ∧ 0 < σ * (φ y).im} ⊆ O :=
      fun hU y hy => ⟨hU hy.1, fun hyS => by simpa [hyS.2] using hy.2⟩
    set R := {y | 0 < (φ y).re}
    refine ⟨P ∩ M ∩ R, (hP.inter hM).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)), ⟨⟨hsP, hsM⟩, ?_⟩, ?_,
      fun t ht => closure_mono (hsub hP0) (hPcl t ht.2 ht.1.1.1)⟩
    · show 0 < (φ s).re
      simp [hs.2]
    have hsplit : ∀ y ∈ P ∩ M ∩ R ∩ O,
        y ∈ {y | y ∈ P ∧ 0 < (1 : ℝ) * (φ y).im} ∨
          y ∈ {y | y ∈ M ∧ 0 < (-1 : ℝ) * (φ y).im} := by
      rintro y ⟨⟨⟨hyP, hyM⟩, hyR⟩, hyO⟩
      rcases lt_trichotomy (φ y).im 0 with h | h | h
      · exact Or.inr ⟨hyM, by linarith⟩
      · exact absurd ⟨le_of_lt (show 0 < E.height y from hyO.1),
          hφ.eq_one_of_im_eq_zero (le_of_lt (show 0 < E.height y from hyO.1)) h
            (le_of_lt (show 0 < (φ y).re from hyR))⟩ hyO.2
      · exact Or.inl ⟨hyP, by linarith⟩
    have hboth : ∀ {a b : Set SphereThree}, {y | y ∈ P ∧ 0 < (1 : ℝ) * (φ y).im} ⊆ a →
        {y | y ∈ M ∧ 0 < (-1 : ℝ) * (φ y).im} ⊆ b → ∀ t ∈ P ∩ M ∩ R ∩ E.sheet φ,
          t ∈ closure (O ∩ a) ∧ t ∈ closure (O ∩ b) := fun ha hb t ht =>
      ⟨closure_mono (subset_inter (hsub hP0) ha) (hPcl t ht.2 ht.1.1.1),
        closure_mono (subset_inter (hsub hM0) hb) (hMcl t ht.2 ht.1.1.2)⟩
    rcases hone hPc (hsub hP0) with hp | hp <;> rcases hone hMc (hsub hM0) with hm' | hm'
    · exact .inl (.inl fun y hy => (hsplit y hy).elim (fun h => hp h) fun h => hm' h)
    · exact .inr fun t ht => ⟨hboth hp hm' t ht, ht.2.1⟩
    · exact .inr fun t ht => ⟨(hboth hp hm' t ht).symm, ht.2.1⟩
    · exact .inl (.inr fun y hy => (hsplit y hy).elim (fun h => hp h) fun h => hm' h)
  -- a component of the sheet through a bad point would miss the edge
  have hempty : B = ∅ := eq_empty_of_forall_notMem fun x hx => by
    set W := ⋃₀ {V | IsOpen V ∧ V ∩ E.sheet φ ⊆ B}
    have hBW : B ⊆ W := fun y hy => by
      obtain ⟨hyS, hy0⟩ := hBS y hy
      obtain ⟨V, hV, hyV, hd, -⟩ := hlocal y hyS hy0
      exact ⟨V, ⟨hV, hd.resolve_left fun h => hgood hV hyV h hy⟩, hyV⟩
    have hxS := (hBS x hx).1
    obtain ⟨e, heC, he⟩ := hm x hxS
    obtain ⟨y, hyC, hyW, hyB⟩ := isPreconnected_connectedComponentIn W Bᶜ
      (isOpen_sUnion fun V hV => hV.1) hBc.isOpen_compl
      (fun y _ => (em (y ∈ B)).imp (fun h => hBW h) id)
      ⟨x, mem_connectedComponentIn hxS, hBW hx⟩ ⟨e, heC, hBedge e he⟩
    obtain ⟨V, ⟨-, hV⟩, hyV⟩ := hyW
    exact hyB (hV ⟨hyV, connectedComponentIn_subset _ _ hyC⟩)
  -- so the exterior is in the closure of one part
  have hdense : E.side ⊆ closure (O ∩ u) ∪ closure (O ∩ v) := fun x hx => by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hcov]
    rcases lt_or_eq_of_le (show 0 ≤ E.height x from hx) with h | h
    · by_cases hS : x ∈ E.sheet φ
      · obtain ⟨V, -, hxV, -, hcl⟩ := hlocal x hS h
        exact hcl ⟨hxV, hS⟩
      · exact subset_closure ⟨h, hS⟩
    · obtain ⟨i, z, w, hw, rfl⟩ := hedge x h.symm
      exact (hX.isPreconnected_collar_sdiff_sheet i).2 z w hw.ge (by linarith)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 E.isConnected.isPreconnected) _ _
    isClosed_closure isClosed_closure hdense
    (eq_empty_iff_forall_notMem.2 fun x hx => (eq_empty_iff_forall_notMem.1 hempty) x
      ⟨hx.2, hx.1⟩) with h | h
  · refine .inl fun y hy => (hcov hy).resolve_right fun hyv => ?_
    exact (eq_empty_iff_forall_notMem.1 hempty) y
      ⟨⟨h (le_of_lt (show 0 < E.height y from hy.1)), subset_closure ⟨hy, hyv⟩⟩,
        le_of_lt (show 0 < E.height y from hy.1)⟩
  · refine .inr fun y hy => (hcov hy).resolve_left fun hyu => ?_
    exact (eq_empty_iff_forall_notMem.1 hempty) y
      ⟨⟨subset_closure ⟨hy, hyu⟩, h (le_of_lt (show 0 < E.height y from hy.1))⟩,
        le_of_lt (show 0 < E.height y from hy.1)⟩

end FloerLinks.Detection.IsLinkExterior

end
