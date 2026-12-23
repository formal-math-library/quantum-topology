/-
Systems of α-curves from diffeomorphisms of the capped surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Chain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Clearing
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Sutured.Slides.CappingBasic

/-!
# Arcs moved in a capped surface

A diffeomorphism of the capped surface which is still near the puncture and keeps the arcs off
the centres of the discs carries them to the arcs of a further system with the same circles.  A
family of such diffeomorphisms which keeps every centre joins the systems of its two ends by an
isotopy of the surface which fixes the circles.

## Main results

* `FloerTheory.BorderedUniqueness.exists_alphaSystem_of_capped`: the moved system.
* `FloerTheory.BorderedUniqueness.exists_isotopy_of_capped`: an isotopy read in the surface.
* `FloerTheory.BorderedUniqueness.isTurnIsotopic_of_capped`: systems joined by a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric TopologicalSpace BorderedFloer FloerAnalysis FloerTheory.BorderedMoves
  Sutured.Slides HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Back

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  [Nonempty X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)

/-- The point of the surface under a point of the capped surface. -/
def capBack : C.Surface → X :=
  invFunOn C.incl (⋃ i, range (γ i))ᶜ

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] in
/-- A point off the centres comes from one off the circles. -/
theorem capBack_spec {z : C.Surface} (hz : z ∉ range C.centre) :
    capBack C z ∉ (⋃ i, range (γ i)) ∧ C.incl (capBack C z) = z := by
  have h : z ∈ C.incl '' (⋃ i, range (γ i))ᶜ := by rw [C.image_incl]; exact hz
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [Nonempty X] in
/-- A point off the circles lies off the centres. -/
theorem incl_notMem_centres {x : X} (hx : x ∉ ⋃ i, range (γ i)) : C.incl x ∉ range C.centre :=
  C.image_incl.subset (mem_image_of_mem C.incl hx)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] in
/-- The point under the image of a point. -/
theorem capBack_incl {x : X} (hx : x ∉ ⋃ i, range (γ i)) : capBack C (C.incl x) = x :=
  C.injOn_incl.leftInvOn_invFunOn hx

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [Nonempty X] in
/-- The map into the capped surface has bijective differentials off the circles. -/
theorem bijective_mfderiv_incl {x : X} (hx : x ∉ ⋃ i, range (γ i)) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl x) :=
  ⟨C.injective_mfderiv_incl x hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl x).toLinearMap) rfl).1
    (C.injective_mfderiv_incl x hx)⟩

/-- The way back is smooth off the centres. -/
theorem contMDiffAt_capBack {z : C.Surface} (hz : z ∉ range C.centre) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (capBack C) z := by
  obtain ⟨hx, hxz⟩ := capBack_spec C hz
  set x := capBack C z
  have ho : IsOpen (⋃ i, range (γ i))ᶜ := C.isClosed_circles.isOpen_compl
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (I := 𝓘(ℝ, ℂ))
    (J := 𝓘(ℝ, ℂ)) (f := C.incl) (x := x) (by simp) BoundarylessManifold.isInteriorPoint
    ((eventually_mem_nhds_iff.2 (ho.mem_nhds hx)).mono fun _ hy =>
      C.contMDiffOn_incl.contMDiffAt hy)
    (bijective_mfderiv_incl C hx)
  rw [← hxz]
  exact (Manifold.isLocalDiffeomorphAt_invFunOn ho C.injOn_incl hx hloc).contMDiffAt

/-- The way back has bijective differentials off the centres. -/
theorem bijective_mfderiv_capBack {z : C.Surface} (hz : z ∉ range C.centre) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (capBack C) z) := by
  obtain ⟨hx, hxz⟩ := capBack_spec C hz
  have h1 : (C.incl ∘ capBack C) =ᶠ[𝓝 z] id := by
    filter_upwards [((finite_range C.centre).isClosed.isOpen_compl).mem_nhds hz] with y hy
    exact (capBack_spec C hy).2
  have h2 := mfderiv_comp z
    (((C.contMDiffOn_incl.contMDiffAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hx))).mdifferentiableAt (by simp))
    ((contMDiffAt_capBack C hz).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (capBack C) z
  have hinj : Injective L := fun v w h => by
    have hv := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h2
    have hw := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h2
    exact hv.trans ((congrArg _ h).trans hw.symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).1 hinj⟩

/-- **Isotopies read in the surface.**  An isotopy of the capped surface whose support is compact
and off the centres is read in the surface as an isotopy which fixes the circles. -/
theorem exists_isotopy_of_capped {P : Set C.Surface} (B : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P)
    {L : Set C.Surface} (hL : IsCompact L) (hLQ : Disjoint L (range C.centre)) (hLP : Lᶜ ⊆ P) :
    ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) ((⋃ i, range (γ i)) ∪ C.incl ⁻¹' P),
      ∀ t x, x ∉ (⋃ i, range (γ i)) →
        A.map t x ∉ (⋃ i, range (γ i)) ∧ C.incl (A.map t x) = B.map t (C.incl x) := by
  classical
  let U : Opens C.Surface := ⟨(range C.centre)ᶜ, (finite_range C.centre).isClosed.isOpen_compl⟩
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ⟨Isotopy.AmbientIsotopy.refl, fun t x hx =>
      (hU.false ⟨_, incl_notMem_centres C hx⟩).elim⟩
  have hfix : ∀ t, ∀ q ∈ range C.centre, B.map t q = q := fun t q hq =>
    B.map_eq_self t q (hLP fun h => disjoint_left.1 hLQ h hq)
  have hmem : ∀ t (z : U), B.map t z ∈ U := fun t z h =>
    z.2 (((B.map t).injective (hfix t _ h)).symm ▸ h)
  let g : ℝ → U → U := fun t z => ⟨B.map t z, hmem t z⟩
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × U => g q.1 q.2 := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff U _ p).1
      ((B.contMDiff_map _).comp (f := fun p : ℝ × U => (p.1, (p.2 : C.Surface))) p
        (contMDiffAt_fst.prodMk ((contMDiff_subtype_val _).comp p contMDiffAt_snd)))
  have hgb : ∀ t, Bijective (g t) := fun t =>
    ⟨fun a b h => Subtype.ext ((B.map t).injective (congrArg Subtype.val h)), fun z =>
      ⟨⟨(B.map t).symm z, fun h => z.2 (by
        rw [← (B.map t).apply_symm_apply (z : C.Surface), hfix t _ h]; exact h)⟩,
        Subtype.ext ((B.map t).apply_symm_apply _)⟩⟩
  have hval : ∀ z : U, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → C.Surface) z :=
    fun z => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hgd : ∀ t (z : U), Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g t) z) := fun t z => by
    have h : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B.map t ∘ Subtype.val) z) := by
      rw [mfderiv_comp z ((B.map t).contMDiff.mdifferentiableAt (by simp)) (hval z),
        Manifold.mfderiv_opens_subtype_val]
      exact (((B.map t).isLocalDiffeomorph (z : C.Surface)).mfderivToContinuousLinearEquiv
        (by simp)).bijective
    have hgt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g t) :=
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    rw [show B.map t ∘ Subtype.val = Subtype.val ∘ g t from rfl,
      mfderiv_comp z (hval _) (hgt.mdifferentiableAt (by simp)),
      Manifold.mfderiv_opens_subtype_val] at h
    exact h
  set ψ : U → X := fun z => capBack C z with hψdef
  have hψs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ := fun z =>
    (contMDiffAt_capBack C z.2).comp z (contMDiff_subtype_val z)
  have hψd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) := fun z => by
    rw [hψdef, show (fun z : U => capBack C z) = capBack C ∘ Subtype.val from rfl,
      mfderiv_comp z ((contMDiffAt_capBack C z.2).mdifferentiableAt (by simp)) (hval z),
      Manifold.mfderiv_opens_subtype_val]
    exact bijective_mfderiv_capBack C z.2
  have hψi : Injective ψ := fun a b h => Subtype.ext (by
    rw [← (capBack_spec C a.2).2, ← (capBack_spec C b.2).2]
    exact congrArg C.incl h)
  have hψo : Topology.IsOpenEmbedding ψ := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hψs.continuous hψi (Manifold.isOpenMap_of_bijective_mfderiv (hψs.of_le (by simp)) hψd)
  obtain ⟨A, hA, hAψ, hAid, hAC⟩ := Manifold.exists_diffeomorph_family_extend hψo hψs hψd hg hgb
    hgd (C := Subtype.val ⁻¹' L) (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, disjoint_left.1 hLQ hz⟩, rfl⟩]))
    fun t z hz => Subtype.ext (B.map_eq_self t _ (hLP hz))
  have hψincl : ∀ x (hx : x ∉ ⋃ i, range (γ i)), x = ψ ⟨C.incl x, incl_notMem_centres C hx⟩ :=
    fun x hx => (capBack_incl C hx).symm
  refine ⟨⟨A, hA, fun p => Manifold.contMDiffAt_symm_family hA BoundarylessManifold.isInteriorPoint,
    fun x => hAid 0 (funext fun z => Subtype.ext (B.map_zero z)) x, fun t x hx => ?_⟩,
    fun t x hx => ?_⟩
  · by_cases hxγ : x ∈ ⋃ i, range (γ i)
    · exact hAC t x fun ⟨z, _, hzx⟩ => (capBack_spec C z.2).1 ((hzx.symm ▸ hxγ :) : ψ z ∈ _)
    · rw [hψincl x hxγ, hAψ]
      exact congrArg ψ (Subtype.ext (B.map_eq_self t _ (hx.resolve_left hxγ)))
  · show A t x ∉ _ ∧ C.incl (A t x) = _
    rw [hψincl x hx, hAψ, ← hψincl x hx]
    exact capBack_spec C (hmem t ⟨C.incl x, incl_notMem_centres C hx⟩)

end Back

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The puncture lies off the circles of a system. -/
theorem AlphaSystem.puncture_notMem_circles (A : AlphaSystem H) :
    H.puncture ∉ ⋃ i, range (A.2.alpha i) := fun h => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (A.2.circle_spec.1 i).2 hi (puncture_mem_endDisc A.1.2.1)

/-- The arcs of a system lie off its circles. -/
theorem AlphaSystem.arc_notMem_circles (A : AlphaSystem H) (i : Fin (2 * k)) (s : Circle) :
    A.2.arc i s ∉ ⋃ l, range (A.2.alpha l) := fun h => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  exact disjoint_left.1 ((A.2.arc_spec.1 i).2.2.2 l) (mem_range_self s) hl

/-- The capped surface without the arcs and the puncture is connected, however the diffeomorphism
moves them, as long as it fixes the puncture. -/
theorem isConnected_capped_compl (A : AlphaSystem H) (C : Capping A.2.alpha)
    (Φ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface)
    (hp : Φ (C.incl H.puncture) = C.incl H.puncture) :
    IsConnected (({C.incl H.puncture} ∪ ⋃ i, Φ '' (C.incl '' range (A.2.arc i)))ᶜ \
      range C.centre) := by
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  set T : Set C.Surface := {C.incl H.puncture} ∪ ⋃ i, C.incl '' range (A.2.arc i) with hT
  have hTc : IsClosed T := isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
    ((isCompact_range (A.2.arc_spec.1 i).1.continuous).image_of_continuousOn
      (C.contMDiffOn_incl.continuousOn.mono fun x ⟨s, hs⟩ => hs ▸ A.arc_notMem_circles i s)).isClosed)
  have hsub : A.2.pointsᶜ ⊆ (⋃ i, range (A.2.alpha i))ᶜ := fun x hx h => hx (Or.inl (Or.inr h))
  have hD : C.incl '' A.2.pointsᶜ = Tᶜ \ range C.centre := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, incl_notMem_centres C (hsub hx)⟩
      rintro (h | h)
      · exact hx (Or.inl (Or.inl (C.injOn_incl (hsub hx) A.puncture_notMem_circles h)))
      · obtain ⟨i, y, ⟨s, rfl⟩, hy⟩ := mem_iUnion.1 h
        exact hx (Or.inr (mem_iUnion.2 ⟨i, s, C.injOn_incl (A.arc_notMem_circles i s) (hsub hx) hy⟩))
    · rintro z ⟨hz, hzQ⟩
      obtain ⟨x, hx, rfl⟩ : z ∈ C.incl '' (⋃ i, range (A.2.alpha i))ᶜ := by
        rw [C.image_incl]; exact hzQ
      refine ⟨x, ?_, rfl⟩
      rintro ((h | h) | h)
      · exact hz (Or.inl (congrArg C.incl (mem_singleton_iff.1 h)))
      · exact hx h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hz (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hi⟩))
  have hDc : IsConnected (C.incl '' A.2.pointsᶜ) :=
    A.2.connected.image _ (C.contMDiffOn_incl.continuousOn.mono hsub)
  have hopen : IsOpen (Tᶜ) := hTc.isOpen_compl
  have hTconn : IsPreconnected Tᶜ := by
    refine hDc.isPreconnected.subset_closure (hD ▸ sdiff_subset) ?_
    rw [hD, sdiff_eq]
    exact (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_range C.centre)).open_subset_closure_inter
      hopen
  have himg : ({C.incl H.puncture} ∪ ⋃ i, Φ '' (C.incl '' range (A.2.arc i))) = Φ '' T := by
    rw [hT, image_union, image_singleton, hp, image_iUnion]
  rw [himg, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := hDc.nonempty
    have hne : (Φ '' Tᶜ).Nonempty := ⟨_, mem_image_of_mem Φ (hD.subset hz).1⟩
    exact ((Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_range C.centre)).inter_open_nonempty _
      (Φ.toHomeomorph.isOpenMap _ hopen) hne).mono fun w hw => ⟨hw.1, hw.2⟩
  · exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
      (Φ.toHomeomorph.isOpenMap _ hopen) (hTconn.image _ Φ.continuous.continuousOn)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range C.centre)

/-- **The moved system.**  A diffeomorphism of the capped surface which is still near the puncture
and keeps the arcs off the centres carries them to the arcs of a system with the same circles. -/
theorem exists_alphaSystem_of_capped (A : AlphaSystem H) (C : Capping A.2.alpha)
    {N : Set C.Surface} (hN : N ∈ 𝓝 (C.incl H.puncture))
    (Φ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface) (hΦN : ∀ z ∈ N, Φ z = z)
    (hΦ : ∀ i, Disjoint (Φ '' (C.incl '' range (A.2.arc i))) (range C.centre)) :
    ∃ A' : AlphaSystem H, A'.2.alpha = A.2.alpha ∧
      ∀ i s, C.incl (A'.2.arc i s) = Φ (C.incl (A.2.arc i s)) := by
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : Nonempty H.Surface := ⟨H.puncture⟩
  set f : H.Surface → H.Surface := fun x => capBack C (Φ (C.incl x))
  have hq : ∀ i s, Φ (C.incl (A.2.arc i s)) ∉ range C.centre := fun i s =>
    disjoint_left.1 (hΦ i) (mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self s)))
  have hp : H.puncture ∉ ⋃ l, range (A.2.alpha l) := A.puncture_notMem_circles
  have hpre : C.incl ⁻¹' N ∩ (⋃ l, range (A.2.alpha l))ᶜ ∈ 𝓝 H.puncture :=
    inter_mem (((C.contMDiffOn_incl.continuousOn.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hp))).preimage_mem_nhds hN)
      (C.isClosed_circles.isOpen_compl.mem_nhds hp)
  obtain ⟨hps, hp0, htgt, -, -⟩ := H.endChart_spec
  have hnhds : H.endChart.symm ⁻¹' (C.incl ⁻¹' N ∩ (⋃ l, range (A.2.alpha l))ᶜ) ∈ 𝓝 (0 : ℂ) := by
    refine (H.endChart.continuousAt_symm (by simp [htgt])).preimage_mem_nhds ?_
    rwa [← hp0, H.endChart.left_inv hps]
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hnhds
  set r : ℝ := min ε A.1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε A.1.2.1, (min_le_right _ _).trans A.1.2.2⟩
  set A₀ := A.2.shrink hr.1 (min_le_right _ _)
  have hfD : ∀ x ∈ endDisc H r, f x = x := by
    rintro _ ⟨z, hz, rfl⟩
    have hzN := hεN (ball_subset_ball (min_le_left _ _) hz)
    show capBack C (Φ (C.incl _)) = _
    rw [hΦN _ hzN.1, capBack_incl C hzN.2]
  have hfinj : ∀ x y, x ∉ (⋃ l, range (A.2.alpha l)) → y ∉ (⋃ l, range (A.2.alpha l)) →
      Φ (C.incl x) ∉ range C.centre → Φ (C.incl y) ∉ range C.centre → f x = f y → x = y :=
    fun x y hx hy hx' hy' h => C.injOn_incl hx hy (Φ.injective
      ((capBack_spec C hx').2.symm.trans ((congrArg C.incl h).trans (capBack_spec C hy').2)))
  have hfp : f H.puncture = H.puncture := hfD _ (puncture_mem_endDisc hr.1)
  have hcont : ∀ i, Continuous fun s => f (A.2.arc i s) := fun i =>
    continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := capBack C) (f := fun s => Φ (C.incl (A.2.arc i s)))
        (contMDiffAt_capBack C (hq i s)).continuousAt
        (ContinuousAt.comp (g := Φ) (f := fun s => C.incl (A.2.arc i s)) Φ.continuous.continuousAt
          (ContinuousAt.comp (g := C.incl) (C.contMDiffOn_incl.continuousOn.continuousAt
            (C.isClosed_circles.isOpen_compl.mem_nhds (A.arc_notMem_circles i s)))
            (A.2.arc_spec.1 i).1.continuous.continuousAt))
  have hincl : ∀ i, C.incl '' range (fun s => f (A.2.arc i s)) =
      Φ '' (C.incl '' range (A.2.arc i)) := fun i => by
    simp only [← range_comp]
    exact congrArg range (funext fun s => (capBack_spec C (hq i s)).2)
  have hoff : ∀ i s, f (A.2.arc i s) ∉ ⋃ l, range (A.2.alpha l) := fun i s => (capBack_spec C (hq i s)).1
  let A' : AlphaCurves H r :=
    { alpha := A.2.alpha
      arc := fun i s => f (A.2.arc i s)
      circle_spec := A₀.circle_spec
      arc_spec := by
        refine ⟨fun i => ⟨?_, ?_, fun s hs => ?_, fun l => ?_⟩, fun i i' hii' => ?_⟩
        · refine ((hcont i).isClosedEmbedding fun s t h => ?_).isEmbedding
          exact (A.2.arc_spec.1 i).1.injective (hfinj _ _ (A.arc_notMem_circles i s)
            (A.arc_notMem_circles i t) (hq i s) (hq i t) h)
        · show f (A.2.arc i 1) = _
          rw [(A.2.arc_spec.1 i).2.1, hfp]
        · obtain ⟨hcs, hcv⟩ := (A.2.arc_spec.1 i).2.2.1 s hs
          have hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (A.2.arc i s) :=
            ContMDiffAt.comp (g := capBack C) (f := Φ ∘ C.incl) (A.2.arc i s)
              (contMDiffAt_capBack C (hq i s)) (ContMDiffAt.comp (g := Φ) (A.2.arc i s)
                (Φ.contMDiff _) (C.contMDiffOn_incl.contMDiffAt
                  (C.isClosed_circles.isOpen_compl.mem_nhds (A.arc_notMem_circles i s))))
          refine ⟨hf.comp s hcs, ?_⟩
          have hang : ∀ {c : Circle → H.Surface}, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s →
              MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 := fun hc => by
            refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
            refine ContMDiffAt.comp (g := _) 0 (by rw [Circle.exp_zero, mul_one]; exact hc) ?_
            exact (contMDiff_const.mul contMDiff_circleExp) 0
          rw [show (fun s => f (A.2.arc i s)) = f ∘ A.2.arc i from rfl,
            MOV.velocity_eq_mfderiv (hang (hf.comp s hcs))]
          have hz : (s * Circle.exp 0) = s := by rw [Circle.exp_zero, mul_one]
          have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (0 : ℝ) (g := f)
            (f := fun θ => A.2.arc i (s * Circle.exp θ))
            (by simp only [hz]; exact hf.mdifferentiableAt (by simp)) (hang hcs)
          rw [MOV.velocity_eq_mfderiv (hang hcs)] at hcv
          intro h0
          refine hcv (?_ : _ = (0 : ℂ))
          have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (A.2.arc i (s * Circle.exp 0))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => A.2.arc i (s * Circle.exp θ)) 0 (1 : ℝ)) =
              (0 : ℂ) := (congrArg (fun L => L (1 : ℝ)) h1).symm.trans h0
          have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (A.2.arc i (s * Circle.exp 0))) := by
            rw [hz]
            have hi := A.arc_notMem_circles i s
            have hci : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl (A.2.arc i s) :=
              (C.contMDiffOn_incl.contMDiffAt
                (C.isClosed_circles.isOpen_compl.mem_nhds hi)).mdifferentiableAt (by simp)
            have hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (C.incl (A.2.arc i s)) :=
              Φ.mdifferentiable (by simp) _
            rw [show f = capBack C ∘ (Φ ∘ C.incl) from rfl,
              mfderiv_comp (g := capBack C) (f := Φ ∘ C.incl) (A.2.arc i s)
                ((contMDiffAt_capBack C (hq i s)).mdifferentiableAt (by simp))
                (MDifferentiableAt.comp (g := Φ) (f := C.incl) (A.2.arc i s) hΦd hci),
              mfderiv_comp (g := Φ) (f := C.incl) (A.2.arc i s) hΦd hci]
            exact (bijective_mfderiv_capBack C (hq i s)).1.comp
              ((MOV.injective_mfderiv Φ _).comp (C.injective_mfderiv_incl _ hi))
          exact hinj (h2.trans (map_zero _).symm)
        · refine disjoint_left.2 ?_
          rintro _ ⟨s, rfl⟩ h
          exact hoff i s (mem_iUnion.2 ⟨l, h⟩)
        · refine Subset.antisymm ?_ ?_
          · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
            have h := hfinj _ _ (A.arc_notMem_circles i' t) (A.arc_notMem_circles i s)
              (hq i' t) (hq i s) ht
            have hmem := (A.2.arc_spec.2 i i' hii').subset
              ⟨⟨s, rfl⟩, ⟨t, h⟩⟩
            show f (A.2.arc i s) ∈ _
            rw [mem_singleton_iff.1 hmem, hfp]
            exact mem_singleton _
          · rintro _ rfl
            exact ⟨⟨1, by show f (A.2.arc i 1) = _; rw [(A.2.arc_spec.1 i).2.1, hfp]⟩,
              ⟨1, by show f (A.2.arc i' 1) = _; rw [(A.2.arc_spec.1 i').2.1, hfp]⟩⟩
      arc_rays := fun i z hz => by
        rw [← A₀.arc_rays i z hz]
        have hzd : H.endChart.symm ((r : ℂ) * z) ∈ endDisc H r := by
          refine mem_image_of_mem _ ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hz)
        constructor
        · rintro ⟨s, hs⟩
          refine ⟨s, ?_⟩
          have hy : H.endChart.symm ((r : ℂ) * z) ∉ ⋃ l, range (A.2.alpha l) := hs ▸ hoff i s
          refine hfinj _ _ (A.arc_notMem_circles i s) hy (hq i s) ?_ (hs.trans (hfD _ hzd).symm)
          obtain ⟨w, hw, hwe⟩ := hzd
          rw [← hwe, hΦN _ (hεN (ball_subset_ball (min_le_left _ _) hw)).1]
          exact incl_notMem_centres C (hwe ▸ hy)
        · rintro ⟨s, hs⟩
          exact ⟨s, by show f (A.2.arc i s) = _; rw [show A.2.arc i s = _ from hs, hfD _ hzd]⟩
      connected := by
        have hpΦ : Φ (C.incl H.puncture) = C.incl H.puncture := hΦN _ (mem_of_mem_nhds hN)
        have hc := (isConnected_capped_compl A C Φ hpΦ).image (capBack C) fun z hz =>
          (contMDiffAt_capBack C hz.2).continuousAt.continuousWithinAt
        convert hc using 1
        ext x
        constructor
        · intro hx
          have hxγ : x ∉ ⋃ l, range (A.2.alpha l) := fun h => hx (Or.inl (Or.inr h))
          refine ⟨C.incl x, ⟨?_, incl_notMem_centres C hxγ⟩, capBack_incl C hxγ⟩
          rintro (h | h)
          · exact hx (Or.inl (Or.inl (C.injOn_incl hxγ hp h)))
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h
            obtain ⟨_, ⟨s, rfl⟩, hsx⟩ := (hincl i).symm.subset hi
            exact hx (Or.inr (mem_iUnion.2 ⟨i, s, C.injOn_incl (hoff i s) hxγ hsx⟩))
        · rintro ⟨w, ⟨hw, hwQ⟩, rfl⟩ ((h | h) | h)
          · exact hw (Or.inl (by
              rw [← (capBack_spec C hwQ).2, mem_singleton_iff.1 h]; exact mem_singleton _))
          · exact (capBack_spec C hwQ).1 h
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h
            refine hw (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
            rw [← hincl i, ← (capBack_spec C hwQ).2]
            exact mem_image_of_mem _ hi }
  exact ⟨AlphaSystem.mk' hr A', rfl, fun i s => (capBack_spec C (hq i s)).2⟩

/-- **A family joins systems.**  A family from the identity which keeps every centre, is still
near the puncture and carries the arcs of the one system to those of the other in the capped
surface makes the systems isotopic. -/
theorem isTurnIsotopic_of_capped {A B : AlphaSystem H} {n : ℕ} {γ : Fin n → Circle → H.Surface}
    (C : Capping γ) (hγ : (⋃ i, range (A.2.alpha i)) = ⋃ i, range (γ i))
    (hσ : ∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
      ∀ i, range (A.2.alpha i) = range (B.2.alpha (σ i)))
    {G : ℝ → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × C.Surface => G p.1 p.2)
    (hG0 : ∀ z, G 0 z = z) (hGQ : ∀ t, ∀ q ∈ range C.centre, G t q = q)
    {N : Set C.Surface} (hN : N ∈ 𝓝 (C.incl H.puncture)) (hGN : ∀ t, ∀ z ∈ N, G t z = z)
    (hG1 : ∀ i, G 1 '' (C.incl '' range (A.2.arc i)) = C.incl '' range (B.2.arc i)) :
    IsTurnIsotopic A B := by
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : Nonempty H.Surface := ⟨H.puncture⟩
  have hA : ∀ i s, A.2.arc i s ∉ ⋃ l, range (γ l) := fun i s => hγ ▸ A.arc_notMem_circles i s
  obtain ⟨σ, hσ⟩ := hσ
  have hγ' : (⋃ i, range (B.2.alpha i)) = ⋃ i, range (γ i) := by
    rw [← hγ, iUnion_congr hσ]
    exact (σ.surjective.iUnion_comp fun i => range (B.2.alpha i)).symm
  have hp : H.puncture ∉ ⋃ l, range (γ l) := hγ ▸ A.puncture_notMem_circles
  have hcont : ContinuousOn C.incl (⋃ l, range (γ l))ᶜ := C.contMDiffOn_incl.continuousOn
  obtain ⟨L, hL, hLQ, B₀, hB₀⟩ := exists_isotopy_off_finite hG hG0 (finite_range C.centre) hGQ
    (K := ⋃ i, C.incl '' range (A.2.arc i))
    (isCompact_iUnion fun i => (isCompact_range (A.2.arc_spec.1 i).1.continuous).image_of_continuousOn
      (hcont.mono fun x ⟨s, hs⟩ => hs ▸ hA i s))
    (disjoint_left.2 fun z hz => by
      obtain ⟨i, x, ⟨s, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      exact incl_notMem_centres C (hA i s))
    (O := N) hGN
  obtain ⟨Ψ, hΨ⟩ := exists_isotopy_of_capped C B₀ hL hLQ subset_union_right
  intro V _
  refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞, ⟨(SurfaceMatch.refl H).positive,
    Eventually.of_forall fun _ => rfl, fun _ _ => rfl⟩, _, ?_, Ψ, fun i => ?_, σ, fun i => ?_⟩
  · refine mem_of_superset (inter_mem ((hcont.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hp)).preimage_mem_nhds
      hN) (C.isClosed_circles.isOpen_compl.mem_nhds hp)) fun x hx => Or.inr (Or.inl hx.1)
  · rw [Diffeomorph.coe_refl, image_id]
    have hinj : ∀ S : Set H.Surface, S ⊆ (⋃ l, range (γ l))ᶜ → capBack C '' (C.incl '' S) = S :=
      fun S hS => by
        rw [image_image]
        exact (image_congr fun x hx => capBack_incl C (hS hx)).trans (image_id _)
    rw [← hinj (Ψ.map 1 '' range (A.2.arc i)) (by
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact (hΨ 1 _ (hA i s)).1),
      ← hinj (range (B.2.arc i)) (by
        rintro _ ⟨s, rfl⟩; exact hγ' ▸ B.arc_notMem_circles i s), ← hG1 i]
    simp only [image_image]
    refine image_congr ?_
    rintro _ ⟨s, rfl⟩
    rw [(hΨ 1 _ (hA i s)).2]
    refine congrArg (capBack C) ?_
    exact hB₀ _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_range_self s)⟩)
  · rw [Diffeomorph.coe_refl, image_id, ← hσ i]
    refine (image_congr fun x hx => Ψ.map_eq_self 1 x (Or.inl ?_)).trans (image_id _)
    exact hγ ▸ mem_iUnion.2 ⟨i, hx⟩

end FloerTheory.BorderedUniqueness

end
