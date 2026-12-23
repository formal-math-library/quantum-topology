/-
Homeomorphisms of surfaces made smooth along a curve relative to marked points.
-/
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoundaryGerm
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.MovePoints
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Homeomorphisms of surfaces made smooth along a closed set

A homeomorphism of compact surfaces is isotopic to one that is a local diffeomorphism at all points
of a closed set, such as a curve, and the isotopy can be chosen to fix finitely many points, if the
closed set meets the boundary in these points only.

## Main results

* `Published2.Links.SmoothPoints.exists_isotopic_isLocalDiffeomorphAt_union`.
* `Published2.Links.SmoothPoints.exists_isotopic_forall_isLocalDiffeomorphAt_of_isClosed`.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.SmoothPoints

open Canon (IsIsotopicToIdRel)

/-- **The Alexander trick with the centre at rest.**  A homeomorphism which fixes the centre of a
disc and all points outside the disc is isotopic to the identity with these points fixed. -/
theorem isIsotopicToIdRel_of_chart {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) {r : ℝ} (hr : closedBall 0 r ⊆ e.target) {u : X ≃ₜ X}
    (hu : ∀ x, x ∉ e.symm '' ball 0 r → u x = x) (h0 : (0 : ℂ) ∈ e.target)
    (hu0 : u (e.symm 0) = e.symm 0) :
    IsIsotopicToIdRel (insert (e.symm 0) (e.symm '' closedBall 0 r)ᶜ) u := by
  have hKs : e.symm '' closedBall 0 r ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hr hz)
  have huK : ∀ x, x ∉ e.symm '' closedBall 0 r → u x = x := fun x hx =>
    hu x fun h => hx (image_mono ball_subset_closedBall h)
  obtain ⟨g, hg, hge⟩ := MarkedSurface.exists_homeomorph_implant_of_chart e.symm
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (e.continuousOn_symm.mono hr)) hKs u huK
  have hgb : ∀ z : ℂ, r ≤ ‖z‖ → g z = z := fun z hz => by
    by_cases hzt : z ∈ e.target
    · obtain ⟨hgt, h⟩ := hge z hzt
      rw [hu _ fun ⟨w, hw, hwz⟩ => (mem_ball_zero_iff.1 hw).not_ge
        (e.symm.injOn (hr (ball_subset_closedBall hw)) hzt hwz ▸ hz)] at h
      exact e.symm.injOn hgt hzt h
    · refine hg z ?_
      rintro ⟨x, hx, rfl⟩
      exact hzt (e.map_source (hKs hx))
  have hg0 : g 0 = 0 := by
    obtain ⟨hgt, h⟩ := hge 0 h0
    exact e.symm.injOn hgt h0 (h.trans hu0)
  obtain ⟨F, hF, hF0, hF1, hFr, hFc⟩ := BordismPresentation.Markings.exists_planeFamily g hgb
  obtain ⟨h, hh, hh0, hfix, hform⟩ := MarkedSurface.exists_isotopy_of_chart e
    (isCompact_closedBall (0 : ℂ) r) hr (fun t => F t) (fun t => (F t).symm) hF
    (fun t => (F t).symm.continuous) (fun t => (F t).symm_apply_apply)
    (fun t => (F t).apply_symm_apply)
    (fun t z hz => hFr t z (le_of_lt (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)))) hF0
  refine .of_bijective (fun t => h t) hh (fun t => (h t).bijective) (fun x => by rw [hh0]; rfl)
    (fun x => ?_) fun t x hx => ?_
  · by_cases hx : x ∈ e.symm '' closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hform 1 _ (e.map_target (hr hz)), e.right_inv (hr hz), hF1, ← (hge z (hr hz)).2]
    · rw [hfix 1 x hx, huK x hx]
  · rcases hx with rfl | hx
    · rw [hform t _ (e.map_target h0), e.right_inv h0, hFc 0 (fun s _ => by simp [hg0])]
    · exact hfix t x hx

variable {W W' : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [TopologicalSpace W'] [T2Space W']
  [CompactSpace W'] [ChartedSpace (EuclideanHalfSpace 2) W'] [IsManifold (𝓡∂ 2) ∞ W']

omit [CompactSpace W'] in
/-- **One interior point.**  A homeomorphism of surfaces becomes a local diffeomorphism at a given
interior point after an isotopy which fixes the point and all points off a given neighbourhood. -/
theorem exists_isotopic_isLocalDiffeomorphAt_interior (b : W ≃ₜ W') {p : W}
    (hp : (𝓡∂ 2).IsInteriorPoint p) {U : Set W} (hU : U ∈ 𝓝 p) :
    ∃ e : W ≃ₜ W, IsIsotopicToIdRel (insert p Uᶜ) e ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) p := by
  obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph hp
  let χ : OpenPartialHomeomorph W ℂ :=
    Φ.toOpenPartialHomeomorph.transHomeomorph (Homeomorph.addRight (-Φ p))
  have hχp : p ∈ χ.source := hΦ
  have hχ0 : χ p = 0 := add_neg_cancel (Φ p)
  have h0t : (0 : ℂ) ∈ χ.target := hχ0 ▸ χ.map_source hχp
  have hχs : χ.symm 0 = p := hχ0 ▸ χ.left_inv hχp
  obtain ⟨r', hr', hr't⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds h0t)
    ((χ.symm.continuousAt h0t).preimage_mem_nhds (hχs.symm ▸ hU : U ∈ 𝓝 (χ.symm 0))))
  obtain ⟨r, hr, hrr'⟩ := exists_between hr'
  have hrt : closedBall 0 r ⊆ χ.target := fun z hz =>
    (hr't (closedBall_subset_ball hrr' hz)).1
  set O : Set W := χ.symm '' ball 0 r
  have hO : IsOpen O := χ.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hrt)
  have hpO : p ∈ O := ⟨0, mem_ball_self hr, hχs⟩
  have hOint : ∀ x ∈ O, (𝓡∂ 2).IsInteriorPoint x := by
    rintro _ ⟨z, hz, rfl⟩
    have hb : ball 0 r ⊆ χ.target := ball_subset_closedBall.trans hrt
    exact Manifold.isInteriorPoint_of_chart (by simp) isOpen_ball (χ.continuousOn_symm.mono hb)
      (χ.symm.injOn.mono hb) (fun V hV hVo => χ.symm.isOpen_image_of_subset_source hVo
        (hV.trans hb)) hz
  obtain ⟨T, hT, hTb, -, hTO, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) b
    (K := ∅) (C := {p}) (U := O) isClosed_empty (fun x hx => absurd hx (notMem_empty x))
    isCompact_singleton (by
      rintro x rfl
      let e := Φ.toOpenPartialHomeomorph.restr O
      refine ⟨{ toPartialEquiv := e.toPartialEquiv
                open_source := e.open_source
                open_target := e.open_target
                contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hΦ, ?_⟩, fun y hy => interior_subset hy.2⟩
      rwa [hO.interior_eq])
    (by
      rintro x rfl
      exact Canon.exists_planeDiffeomorph
        ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding _).2 hp))
  let T₁ : W ≃ₜ W := (show Continuous (T 1) from hT.comp (by fun_prop : Continuous fun x : W =>
    ((1 : I), x))).homeoOfEquivCompactToT2 (f := .ofBijective _ (hTb 1))
  have hT₁ : ∀ x, T₁ x = T 1 x := fun x => rfl
  have hq : T 1 p ∈ O := by
    by_contra h
    exact h (by rwa [(hTb 1).injective (hTO 1 _ h)])
  have hbO : ∀ y ∈ b '' O, (𝓡∂ 2).IsInteriorPoint y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding _).2 (hOint x hx)
  have hOc : IsPreconnected (b '' O) := ((convex_ball (0 : ℂ) r).isPreconnected.image _
    (χ.continuousOn_symm.mono (ball_subset_closedBall.trans hrt))).image b b.continuous.continuousOn
  obtain ⟨g, hg, hgO, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (b.isOpenMap O hO) hOc hbO (mem_image_of_mem b hq) (mem_image_of_mem b hpO)
  let u : W ≃ₜ W := T₁.trans (b.trans (g.toHomeomorph.trans b.symm))
  have hu : ∀ x, u x = b.symm (g (b (T 1 x))) := fun x => rfl
  have huO : ∀ x, x ∉ O → u x = x := fun x hx => by
    rw [hu, hTO 1 x hx, hgO _ fun ⟨y, hy, hyx⟩ => hx (b.injective hyx ▸ hy), b.symm_apply_apply]
  refine ⟨u, (isIsotopicToIdRel_of_chart χ hrt huO h0t
    (by rw [hχs, hu, hg, b.symm_apply_apply])).mono ?_, ?_⟩
  · rw [hχs]
    refine insert_subset_insert (compl_subset_compl.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (hr't (closedBall_subset_ball hrr' hz)).2
  · refine (IsLocalDiffeomorphAt.comp (n := ∞) _ _ (hTd p (.inr rfl))
      (g.isLocalDiffeomorph _)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    exact b.apply_symm_apply _

omit [CompactSpace W'] in
/-- **The rest.**  A homeomorphism of compact surfaces which is a local diffeomorphism at all points
of a closed set becomes one at the points of a second closed set too, after an isotopy which fixes a
neighbourhood of the first, if the second meets the boundary only in points of the first. -/
theorem exists_isotopic_isLocalDiffeomorphAt_union (b : W ≃ₜ W') {A K : Set W} (hA : IsClosed A)
    (hK : IsClosed K) (hKA : ∀ x ∈ K, x ∈ (𝓡∂ 2).boundary W → x ∈ A)
    (hb : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ b x) :
    ∃ (e : W ≃ₜ W) (V : Set W), IsOpen V ∧ A ⊆ V ∧ IsIsotopicToIdRel V e ∧
      ∀ x ∈ A ∪ K, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) x := by
  obtain ⟨V₁, hV₁, hAV₁, hV₁R⟩ :=
    normal_exists_closure_subset hA Canon.isOpen_setOf_localDiffeomorphAt hb
  obtain ⟨V₂, hV₂, hAV₂, hV₂V₁⟩ := normal_exists_closure_subset hA hV₁ hAV₁
  have hint : ∀ x ∈ K \ V₁, (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx.2 (hAV₁ (hKA x hx.1 h))
  obtain ⟨T, hT, hTb, hT0, hTV, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) b
    (C := K \ V₁) (U := (closure V₂)ᶜ) isClosed_closure hV₁R (hK.sdiff hV₁).isCompact
    (fun x hx => by
      obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (hint x hx)
      let e := Φ.toOpenPartialHomeomorph.restr (closure V₂)ᶜ
      refine ⟨{ toPartialEquiv := e.toPartialEquiv
                open_source := e.open_source
                open_target := e.open_target
                contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hΦ, ?_⟩, fun y hy => interior_subset hy.2⟩
      rw [isClosed_closure.isOpen_compl.interior_eq]
      exact fun h => hx.2 (hV₂V₁ h))
    (fun x hx => Canon.exists_planeDiffeomorph
      ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding _).2 (hint x hx)))
  let T₁ : W ≃ₜ W := (show Continuous (T 1) from hT.comp (by fun_prop : Continuous fun x : W =>
    ((1 : I), x))).homeoOfEquivCompactToT2 (f := .ofBijective _ (hTb 1))
  refine ⟨T₁, V₂, hV₂, hAV₂, .of_bijective T hT hTb hT0 (fun x => rfl)
    fun t x hx => hTV t x fun h => h (subset_closure hx), fun x hx => hTd x ?_⟩
  by_cases hxV : x ∈ V₁
  · exact .inl (subset_closure hxV)
  · exact .inr ⟨hx.resolve_left fun h => hxV (hAV₁ h), hxV⟩

/-- **A closed set.**  A homeomorphism of compact surfaces becomes a local diffeomorphism at all
points of a given closed set after an isotopy which fixes a given finite set, if the closed set
meets the boundary only in points of the finite set. -/
theorem exists_isotopic_forall_isLocalDiffeomorphAt_of_isClosed (b : W ≃ₜ W') {P K : Set W}
    (hP : P.Finite) (hK : IsClosed K) (hKP : ∀ x ∈ K, x ∈ (𝓡∂ 2).boundary W → x ∈ P) :
    ∃ e : W ≃ₜ W, IsIsotopicToIdRel P e ∧
      ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) x := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_isotopic_isLocalDiffeomorphAt_boundary b hP
  set P' : Set W := {x ∈ P | (𝓡∂ 2).IsInteriorPoint x}
  have hP' : P'.Finite := hP.subset (sep_subset _ _)
  obtain ⟨V, hV, hPV, hVP⟩ := normal_exists_closure_subset (hP.sdiff (t := P')).isClosed
    hP'.isClosed.isOpen_compl fun x hx => hx.2
  obtain ⟨e₂, he₂, h₂⟩ := exists_isotopic_forall_isLocalDiffeomorphAt (J := 𝓡∂ 2) (J' := 𝓡∂ 2) hP'
    isClosed_closure (disjoint_left.2 fun x hx hxV => hVP hxV hx)
    (fun b p hp U hU => exists_isotopic_isLocalDiffeomorphAt_interior b hp.2 hU) (e₁.trans b)
  have he₂P : IsIsotopicToIdRel P (e₂.trans e₁) := (he₂.mono fun x hx => by
    by_cases hx' : x ∈ P'
    · exact .inl hx'
    · exact .inr (subset_closure (hPV ⟨hx, hx'⟩))).trans he₁
  set b₂ : W ≃ₜ W' := (e₂.trans e₁).trans b
  have hb₂ : ∀ p ∈ P, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ b₂ p := fun p hp => by
    by_cases hp' : p ∈ P'
    · exact h₂ p hp'
    · refine (h₁ p hp ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p |>.resolve_left
        fun h => hp' ⟨hp, h⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds (hPV ⟨hp, hp'⟩)] with x hx
      exact congrArg (b ∘ e₁) (apply_eq_of_isIsotopicToIdRel he₂ (.inr (subset_closure hx)))
  obtain ⟨e₃, V, -, hPV, he₃, h₃⟩ :=
    exists_isotopic_isLocalDiffeomorphAt_union b₂ hP.isClosed hK hKP hb₂
  exact ⟨e₃.trans (e₂.trans e₁), (he₃.mono hPV).trans he₂P, fun x hx => h₃ x (.inr hx)⟩

end Published2.Links.SmoothPoints
