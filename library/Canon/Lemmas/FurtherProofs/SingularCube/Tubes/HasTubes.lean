/-
Tubes to a component act on the groups of links.
-/
import Canon.Lemmas.Knot.CircleComponent
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.ChartEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.Action
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.BandPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.CircleBundle
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StrandNeck

/-!
# Tubes to a component of a link

The links contain the boundary of a meridian disk, and the bundle belongs to an arc in this disk.
Then tubes to the component through the centre of the disk act on the groups of the links.  Round
the component and a band there is a neck with two generators, and the surface of the tube moves
inside of it only.

## Main result

* `FurtherProofs.Orbifold.Ground.hasTubes_linkGroups`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold.Ground

open SingularCube SkeinTriangle OrbifoldSpace LinkSlice

/-- Links have equations which fit to the second strand of a band. -/
private theorem exists_coneStructure_of_isBand {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} {U O M : Set Y} {β : ℂ × ℝ → Y} (hβ : IsBand U M β)
    (hM : ∀ y, IsSubmanifoldAt (𝓡 3) M y) (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    (hOU : O ⊆ U) (hMO : ∀ y ∈ O, y ∈ M ↔ y ∈ G.link.zeros) :
    ∃ C : ConeStructure (𝓡 3) Y, C.zeros = M ∧ closure G.region ⊆ G.link.agreeSet C ∧
      ∀ k, ∀ y : ℝ, |y| ≤ 7 / 2 → β (⟨1, y⟩, 0) ∈ C.source k → IsConformalAt 𝓘(ℝ, ℂ × ℝ)
        (C.equation k ∘ β) (fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) (⟨1, y⟩, 0) := by
  let L : ℂ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM ∘L Complex.reCLM ∘L .fst ℝ ℂ ℝ +
    Complex.I • Complex.ofRealCLM ∘L .snd ℝ ℂ ℝ
  have hL (p : ℂ × ℝ) : (⟨p.1.re - 1, p.2⟩ : ℂ) = L p - 1 := by
    apply Complex.ext <;> simp [L]
  have hL' (p : ℂ × ℝ) : HasFDerivAt (fun p : ℂ × ℝ => (⟨p.1.re - 1, p.2⟩ : ℂ)) L p := by
    simp_rw [hL]
    exact L.hasFDerivAt.sub_const 1
  have hs : Surjective L := fun w => ⟨(w.re, w.im), by apply Complex.ext <;> simp [L]⟩
  obtain ⟨C, hC, hGC, h⟩ := G.exists_coneStructure_of_chart (φ := β)
    (U := (Ioo (1 / 2) (3 / 2) ×ℂ Ioo (-4) 4) ×ˢ Ioo (-1 / 2) (1 / 2))
    (A := ({1} ×ℂ Icc (-7 / 2) (7 / 2)) ×ˢ {0})
    (f := fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) hM hO hGO hMO hβ.isLocalDiffeomorph
    ((isOpen_Ioo.reProdIm isOpen_Ioo).prod isOpen_Ioo) hβ.injective.injOn (by
      simp_rw [hL]
      exact (L.contDiff.sub contDiff_const).contMDiff.contMDiffOn)
    (fun p hp => by
      rw [hβ.mem_iff ⟨⟨by linarith [hp.1.1.1], hp.1.1.2⟩, hp.1.2⟩ (abs_lt.2 ⟨by linarith [hp.2.1],
        hp.2.2⟩), or_iff_right (by linarith [hp.1.1.1]), Complex.ext_iff]
      exact and_congr_left' sub_eq_zero.symm)
    (fun p _ _ => by
      rw [(hL' p).hasMFDerivAt.mfderiv]
      exact hs)
    ((isCompact_singleton.reProdIm isCompact_Icc).prod isCompact_singleton)
    (by
      rintro ⟨z, h⟩ ⟨⟨h1 : z.re = 1, h2, h3⟩, h4 : h = 0⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith)
    fun x _ hx => disjoint_left.1 hβ.disjoint (mem_range_self x) (hOU (hGO hx))
  exact ⟨C, hC, hGC, fun k y hy =>
    h k _ ⟨⟨rfl, by linarith [(abs_le.1 hy).1], (abs_le.1 hy).2⟩, rfl⟩⟩

/-- **Slices on a ground are hosts**, if the bundle of the link is known round a component. -/
private theorem isHost {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} {C : ConeStructure (𝓡 3) Y} {N : SliceDatum (𝓡 3)} {q : N.Slice ≃ₜ Y} {ε m : ℝ}
    {Ψ : Circle × ℂ → Y} {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle S}
    (hF : G.IsLink F)
    (hN : ∀ x, N.frame.AgreesAt S q x ∧ N.bundle.AgreesAt F.toMetricBundle q x)
    (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (ho : ∃ o : Manifold.Orientation (𝓡 3) Y, G.base.IsOriented o ∧
      (Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p))
    (hΨC : ∀ x ∈ place ε m, Ψ x ∈ C.zeros → x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m)
    (hΨG : ∀ p, ‖p‖ ≤ m → Ψ (tonguePoint ε p) ∉ G.core)
    {j : OpenPartialHomeomorph (Circle × ℂ) (ConeManifold C)} (hj : ∀ x, ‖x.2‖ ≤ 1 → x ∈ j.source)
    (hjΨ : ∀ x ∈ j.source, j x = Ψ x)
    (hjF : ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      (Orientation.euclidean 3).Preserves o (tonguePoint 1) →
        F.IsHopfAlong o (fun x => (x.2, x.1)) j) :
    IsHost N.bundle G.base C q ε m Ψ := by
  let G₁ : Ground Y :=
    { base := G.base
      link := C
      Space := ConeManifold C
      topologicalSpace := inferInstance
      orbifoldSpace := inferInstance
      point := Homeomorph.refl Y
      isLocalDiffeomorphAt := fun x => ⟨.refl _, _, isLift_refl x, .rfl⟩
      frame := S
      det_pos := fun {y} => hF.isPositiveOver y
      bundle := F
      core := G.core
      isClosed_core := G.isClosed_core
      region := univ
      isOpen_region := isOpen_univ
      core_subset := subset_univ _
      agreesAlong := .of_forall fun x hx => hF.agreesAlong.agreesAt (x := x) hx.2 }
  exact IsSlice.isHost (G := G₁) ⟨S, F, ⟨hF.isPositiveOver,
    .of_forall fun x _ =>
      F.toMetricBundle.isIdentification_refl.toIsIdentification.agreesAt (x := x) trivial,
    .of_forall fun x _ => (MetricBundle.AgreesAlong.refl _).agreesAt (x := x) trivial,
    hF.agreesAlong⟩, hN⟩ hΨ hΨi ho hΨC hΨG (j := j)
    (Filter.mem_of_superset (j.open_source.mem_nhdsSet.2 hj) fun x hx => ⟨hx, hjΨ x hx⟩)
    (fun _ _ => mem_univ _) hjF

/-- At early and late times the surface of a tube is the line times the link. -/
private theorem mem_tubeSurface_iff_of_two_lt {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {U M : Set Y} {β : ℂ × ℝ → Y} (h : IsBand U M β)
    {t : ℝ} (ht : 2 < |t|) (y : Y) : (t, y) ∈ tubeSurface β M ↔ y ∈ M := by
  by_cases hy : y ∈ β '' (bandCore ×ˢ {0})
  · obtain ⟨⟨z, _⟩, ⟨hz, rfl⟩, rfl⟩ := hy
    have hz' : z ∈ bandRegion :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
    rw [h.mem_tubeSurface_iff hz' h0, h.mem_iff hz' h0,
      Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])]
    have h1 : (1 + z.im ^ 2) ≠ 0 := by positivity
    simp [bandEquation, h1, sub_eq_zero]
  · exact h.mem_tubeSurface_iff_of_notMem hy t

/-- The place of the changes lies in a solid torus. -/
private theorem norm_snd_lt_of_mem_place {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) {x : Circle × ℂ}
    (hx : x ∈ place ε m) : ‖x.2‖ < Real.exp (1 + ε * m) := by
  have h0 := mul_nonneg hε.le hm
  obtain hx | ⟨p, hp, rfl⟩ := hx
  · exact (show ‖x.2‖ ≤ 1 from hx).trans_lt (Real.one_lt_exp_iff.2 (by linarith))
  · rw [← tonguePoint_smul, norm_tonguePoint, Real.exp_lt_exp]
    have h1 : p 1 ≤ m := hp.elim (fun h => (le_abs_self _).trans ((PiLp.norm_apply_le p 1).trans h))
      fun h => h.1.trans hm
    have h2 : (ε • p) 1 = ε * p 1 := rfl
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]

/-- **Tubes to a component act on the groups of links**, if the boundary of a meridian disk of this
component belongs to the links, and an arc in this disk to the bundle. -/
theorem hasTubes_linkGroups {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {O U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {σ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → G.LinkSlice FloerSlice}
    (hO : IsOpen O) (hGO : closure G.region ⊆ O) (hOU : O ⊆ U)
    (hL₀ : ∀ y ∈ O, y ∈ L₀ ↔ y ∈ G.link.zeros)
    (hσ : ∀ L, SingularCube.IsLink U L₀ L → (σ L).link.zeros = L)
    {δ : ∀ L, (σ L).slice.Generator → ZMod 4}
    (hδ : ∀ L, (σ L).slice.datum.IsIndexDegree (δ L)) {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
    (hU : IsOpen U) (hDU : D '' closedBall 0 1 ⊆ U)
    (hD : ∀ y ∈ U, y ∈ L₀ ↔ y ∈ D.arcLink.link.carrier) (hb : G.base = sphereFrame)
    (hG : ∀ {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      ∀ {m : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Form},
      IsSingularModel Γ A → C.zeros = Γ.link.carrier →
      Γ.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 → F.IsModelledBy Γ A) :
    (linkGroups hO hGO hOU hL₀ σ hσ).HasTubes (fun L => (σ L).slice.part (δ L)) (range (K i)) := by
  intro M P β hM hN hcM hP hcP hβP hβ hc
  -- the meridian disk of the link `M`
  obtain ⟨n', K', i', t', v', D', hD', hDD'⟩ := exists_meridianDisk_of_isSubmanifoldAt D hU hDU
    hM.isSubmanifoldAt fun x hx => (hM.mem_iff hx).trans (hD x hx)
  have hK : range (K.toCircle i) = range (K i) := K.range_toCircle i
  have hKc := (K.isSmoothEmbedding_toCircle i).isEmbedding
  have hc' : range (K' i') = range (K i) := by
    obtain ⟨j, hj⟩ := K'.exists_range_eq hKc.continuous hKc.injective (by
      rw [hK]
      intro x hx
      have h1 := (hcM hx : x ∈ M)
      rw [← hD', carrier_arcLink] at h1
      refine h1.resolve_right ?_
      rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs⟩ := hx
      rw [mem_sphere_zero_iff_norm] at hz
      exact one_ne_zero (hz.symm.trans (norm_eq_zero.2 (D.eq_zero_of_apply_eq hz.le
        ((hDD' z).symm.trans hs.symm)))))
    rw [hK] at hj
    have h0 : D 0 ∈ range (K' j) := hj ▸ D.apply_zero ▸ mem_range_self t
    have h1 : D 0 ∈ range (K' i') := hDD' 0 ▸ D'.apply_zero ▸ mem_range_self t'
    obtain rfl : j = i' := by
      by_contra hne
      exact disjoint_left.1 (K'.pairwise_disjoint_range hne) h0 h1
    exact hj
  obtain ⟨k, hk⟩ := D'.arcLink.link.exists_range_eq hKc.continuous hKc.injective
    (hK.subset.trans (hcM.trans hD'.superset))
  rw [hK] at hk
  -- equations of `M` which fit to the band
  obtain ⟨C, hC, hGC, hCβ⟩ := exists_coneStructure_of_isBand hβ hM.isSubmanifoldAt hO hGO hOU
    fun y hy => (hM.mem_iff (hOU hy)).trans (hL₀ y hy)
  obtain ⟨A', hA'⟩ := SingularModel.exists_isSingularModel D'
  have harc : D'.arcLink.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 :=
    image_congr fun s _ => hDD' s
  have hC' := hC.trans hD'.symm
  obtain ⟨K₀, rfl⟩ := exists_linkSlice_of_isModelled hGC fun {S F} hF =>
    (hG hF hA' hC' harc).isModelled hA'
  obtain ⟨ζ, hζ, hCζ⟩ := K₀.link.exists_isDefiningFunction hC'
  -- the solid torus
  obtain ⟨S, F, hF, hF'⟩ := K₀.isSlice
  obtain ⟨O₁, hO₁, hcO₁, hhopf⟩ := exists_isHopfAlong_of_isModelledBy D'
    (F := F) fun hA => hG hF hA hC' harc
  obtain ⟨m, hm, hneck⟩ := exists_isInnerNeck_of_strand
  obtain ⟨ε₀, hε₀, hneck⟩ := hneck m le_rfl
  obtain ⟨ε₁, hε₁, hplace⟩ := exists_bandPlace (K := D'.arcLink.link) (i := k) (m := m)
    (sphereOrientation 3) (hD'.symm ▸ hβ) (by rw [hk]; exact hc) (isEquation_definingFunction hζ)
    (fun y hy => by
      obtain ⟨l, hl⟩ := K₀.link.exists_mem_source (β (⟨1, y⟩, 0))
      exact ((hCζ l _ hl).symm.comp hβ.isLocalDiffeomorph.contMDiff).trans (hCβ l y hy hl))
    hP (hk.symm ▸ hcP) hβP hO₁ (hk.symm ▸ hc' ▸ hcO₁) hm
  have hε := lt_min hε₀ hε₁
  obtain ⟨Ψ, hΨ, hΨi, hΨo, hΨP, hΨc, hΨO, hΨf, hΨM, hΨβ, hβΨ⟩ := hplace _ hε (min_le_right _ _)
  set ε := min ε₀ ε₁
  obtain ⟨j, hj, hjΨ, hjF⟩ := hhopf hΨ hΨi hΨO (hΨc.trans (hk.trans hc'.symm)) fun a l hl =>
    ((hCζ l _ hl).comp hΨ.contMDiff).trans (hΨf a)
  have hhost : IsHost K₀.slice.bundle G.base K₀.link K₀.point ε m Ψ := by
    refine isHost hF hF' hΨ hΨi ⟨sphereOrientation 3, ?_, hΨo⟩ (hC'.symm ▸ hΨM) (fun p hp h => ?_)
      hj hjΨ fun o ho => hjF o fun x => ?_
    · rw [hb]
      exact ⟨finrank_euclideanSpace_fin, frameSign_quatFrame _⟩
    · exact disjoint_left.1 hβ.disjoint (hΨβ p hp).1 (hOU (hGO (subset_closure (G.core_subset h))))
    · exact ((ho 0).of_comp_right (hΨo 0) (hΨ.contMDiff.mdifferentiable (by simp) _)
        (contMDiff_tonguePoint.mdifferentiable (by simp) 0))
          |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
            (fun x _ => hΨ x) (mem_univ _) (mem_univ x)
  -- the region
  let r := Real.exp (1 + ε * m)
  have hQ : IsCompact (Ψ '' (univ ×ˢ closedBall 0 r)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image hΨ.contMDiff.continuous
  obtain ⟨W, hW, hQW, hWP⟩ := normal_exists_closure_subset hQ.isClosed hP
    ((image_subset_range _ _).trans hΨP)
  have hWP' : closure (W ∪ G.region) ⊆ O ∪ P := closure_union.subset.trans
    (union_subset (hWP.trans subset_union_right) (hGO.trans subset_union_left))
  obtain ⟨J, c, ν, f, δ', hJ, hJe, ⟨θ₀, θ₁, hθ, hd⟩, hfQ, hfi⟩ :=
    hneck ε hε (min_le_left _ _) hhost (fun p hp => hC'.symm ▸ (hΨβ p hp).2)
      (O := {x | ‖x.2‖ < r}) (isOpen_lt (by fun_prop) continuous_const)
      (fun x => norm_snd_lt_of_mem_place hε (by linarith)) two_pos (β := 3) (by norm_num)
  refine exists_isTubeAction hO hGO hOU hL₀ hσ hδ hM hN hP hβP hβ hC (hW.union G.isOpen_region)
    (G.core_subset.trans subset_union_right) subset_union_right hWP' (fun L hL hLM => ?_) hJ le_rfl
    hJe (A := K₀.point ⁻¹' (Ψ '' (univ ×ˢ closedBall 0 r))) (K₀.point.isCompact_preimage.2 hQ)
    (preimage_mono (hQW.trans subset_union_left)) (fun t z hz => hfQ t z fun h => hz ?_)
    (fun t _ y hy => ?_) hθ hd
  · refine Ground.exists_linkSlice D (fun {_ _ _} hF {_ _ _} hA hC ha =>
      (hG (isLink_of_ground hF subset_union_right) hA hC ha).isModelled hA) hU hDU (hO.union hP)
      hWP' hL.isSubmanifoldAt (fun x hx => (hL.mem_iff hx).trans (hD x hx)) fun x hx => ?_
    exact (hx.elim (fun h => (hL.mem_iff (hOU h)).trans (hM.mem_iff (hOU h)).symm)
      (hLM x)).trans (hC.symm ▸ Iff.rfl)
  · refine image_mono (fun x hx => ?_) h
    exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩
  · by_cases h : K₀.point y ∈ β '' (bandCore ×ˢ {0})
    · refine mem_tubeSurface_iff_of_two_lt hβ (lt_of_not_ge fun ht => ?_) _
      obtain ⟨⟨z, _⟩, ⟨hz, rfl⟩, hzy⟩ := h
      obtain ⟨x, hx, hxz⟩ := hβΨ ⟨z, hz, rfl⟩
      have h1 := hfi x hx t ht
      rw [hxz.trans hzy, K₀.point.symm_apply_apply] at h1
      exact hy.not_ge h1
    · exact hβ.mem_tubeSurface_iff_of_notMem h t

end FurtherProofs.Orbifold.Ground
