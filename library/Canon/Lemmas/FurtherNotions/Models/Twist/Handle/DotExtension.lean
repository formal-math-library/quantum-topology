/-
Diagrams with the points of a dotted diagram.
-/
import Canon.Models.StatementNotions.DotSlide.Frames
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotHomotopy
import Canon.Lemmas.Lasagna.Twist.Shells.Collar

/-!
# Diagrams with the points of a dotted diagram

A diagram which has the balls and the points of a diagram dotted on `C`, and the framing of `C` on
the old boundary, is isotopic rel boundary to a diagram dotted on one with the points of `C`: its
framing is carried by the dot ball across the disc and smoothed there.

## Main results

* `Lasagna.Diagram.exists_dotted_of_points`: the two diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- The vectors of the framing of the round unknot carried by a ball. -/
private theorem exists_rim_point (b : Ball (Manifold.Orientation.euclidean 4))
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ roundUnknot.framing) :
    ∃ z ∈ flatDisc, z ∈ sphere (0 : E4) 1 ∧ tangentMap (𝓡 3) (𝓡 4) b.sphereMap v =
      ⟨b.toFun z, fderiv ℝ b.toFun z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ := by
  obtain ⟨t, rfl⟩ := hv
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have e : FlatDisc.plane !₂[Real.cos t, Real.sin t] = DotSlide.circlePoint t := by
    rw [FlatDisc.plane_apply]
    simp [DotSlide.circlePoint]
  obtain ⟨hs, hp⟩ := DotSlide.circlePoint_mem t
  refine ⟨DotSlide.circlePoint t,
    DotSlide.mem_flatDisc_iff.2 ⟨sphere_subset_closedBall hs, hp⟩, hs, ?_⟩
  have htm : ∀ w : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 3) (𝓡 4) b.sphereMap w = tangentMap (𝓡 4) (𝓡 4) b.toFun
        (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) w) := fun w =>
    tangentMap_comp_at w (b.mdifferentiableAt_toFun (sphere_subset_closedBall w.proj.2))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
  rw [htm, FlatDisc.tangentMap_coe_coreField, DotSlide.tangentMap_space, e]
  rfl

/-- **Diagrams with the points of a dotted diagram.**  If every component of the surface of `C`
has boundary points, a diagram `D` with the balls and the points of a diagram dotted on `C` and
with its framing on the boundary of `C` is isotopic rel boundary to a diagram dotted on one with
the balls, the points and the positive bases of `C`. -/
theorem Diagram.exists_dotted_of_points (C : Diagram L T)
    (D : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
    (hb : ∀ i, EqOn (D.ball (some i)).toFun (C.ball i).toFun (closedBall 0 1))
    (hinter : (D.ball none).toFun '' closedBall 0 1 ∩ C.surface.carrier =
      (D.ball none).toFun '' flatDisc)
    (hcar : D.surface.carrier = C.surface.carrier \ (D.ball none).toFun '' Metric.ball 0 1)
    (hcomp : ∀ x ∈ C.surface.carrier,
      (connectedComponentIn C.surface.carrier x ∩ C.surface.boundary).Nonempty)
    {O : Set E4} (hO : IsOpen O) (hbO : C.surface.boundary ⊆ O) {u : E4 → E4}
    (hu : ContDiffOn ℝ ∞ u O)
    (hub : ∀ x ∈ C.surface.boundary, (⟨x, u x⟩ : TangentBundle (𝓡 4) E4) ∈ C.surface.normal ∧
      (⟨x, u x⟩ : TangentBundle (𝓡 4) E4) ∈ D.surface.normal) :
    ∃ (C' : Diagram L T) (F : Diagram (fun b : Option ι => b.elim roundUnknot L) T),
      C'.ball = C.ball ∧ C'.surface.carrier = C.surface.carrier ∧
      C'.surface.boundary = C.surface.boundary ∧ C'.surface.frames = C.surface.frames ∧
      C'.IsDottedOn F ∧ F.ball none = D.ball none ∧ F.IsIsotopicRel D := by
  classical
  set b := D.ball none
  have hfr := Diagram.frames_eq_of_components hb hinter hcar hcomp
  have hfree : b.image ⊆ DotSlide.freeRegion C := DotSlide.dot_image_subset_freeRegion hb
  obtain ⟨n, hnc, hn, hnt⟩ := D.surface.exists_framingField
  obtain ⟨V, g, hV, hbV, hgs, hg⟩ := b.exists_pushedField
  have hmem := fun {x : E4} (hx : x ∈ closedBall (0 : E4) 1) => DotSlide.dot_mem_iff hinter hx
  -- on the rim the field is the pushed one
  have hrim : ∀ x ∈ D.surface.carrier, x ∈ b.image → n x = g x ∧ x ∈ b.toFun '' flatDisc := by
    intro x hx hxb
    obtain ⟨q, hq, rfl⟩ := (D.inter_image' none).subset ⟨hx, hxb⟩
    obtain ⟨v, hv, rfl⟩ := roundUnknot.exists_mem_framing hq
    obtain ⟨z, hz, hzs, e⟩ := exists_rim_point b hv
    have hm := (D.crosses' none).2.2 (mem_image_of_mem _ hv)
    rw [e, hn] at hm
    obtain ⟨y, -, hy⟩ := hm
    obtain rfl : y = b.toFun z := congrArg Bundle.TotalSpace.proj hy
    have hp : b.sphereMap v.proj = b.toFun z :=
      congrArg Bundle.TotalSpace.proj e
    show n (b.sphereMap v.proj) = g (b.sphereMap v.proj) ∧ _
    rw [hp, hg z (sphere_subset_closedBall hzs)]
    exact ⟨eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hy).2, mem_image_of_mem _ hz⟩
  let w₀ : E4 → E4 := fun x => if x ∈ b.image then g x else n x
  have hw₀D : ∀ x ∈ D.surface.carrier, w₀ x = n x := fun x hx => by
    simp only [w₀]
    split_ifs with h
    · exact (hrim x hx h).1.symm
    · rfl
  have hcont : ContinuousOn b.toFun (closedBall 0 1) := fun x hx =>
    (b.mdifferentiableAt_toFun hx).continuousAt.continuousWithinAt
  have hflat : IsCompact (flatDisc : Set E4) := by
    rw [show (flatDisc : Set E4) = closedBall 0 1 ∩ (DotSlide.flatPlane : Set E4) from
      Set.ext fun z => DotSlide.mem_flatDisc_iff]
    exact (isCompact_closedBall 0 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hflatb : flatDisc ⊆ closedBall (0 : E4) 1 := fun z hz => (DotSlide.mem_flatDisc_iff.1 hz).1
  have hΔ : IsClosed (b.toFun '' flatDisc) :=
    (hflat.image_of_continuousOn (hcont.mono hflatb)).isClosed
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hDc, -, -, -⟩ :=
    D.surface.exists_parametrization'
  have hDcl : IsClosed D.surface.carrier := hDc ▸ (isCompact_range hi.continuous).isClosed
  have hsplit : C.surface.carrier = D.surface.carrier ∪ b.toFun '' flatDisc := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases h : x ∈ b.toFun '' Metric.ball 0 1
      · exact Or.inr (hinter.subset ⟨image_mono ball_subset_closedBall h, hx⟩)
      · exact Or.inl (hcar.superset ⟨hx, h⟩)
    · rintro (h | h)
      exacts [(hcar.subset h).1, (hinter.superset h).2]
  have hw₀c : ContinuousOn w₀ C.surface.carrier := by
    rw [hsplit]
    exact (hnc.congr hw₀D).union_of_isClosed ((hgs.continuousOn.mono
      ((image_mono hflatb).trans hbV)).congr fun x hx => if_pos (image_mono hflatb hx)) hDcl hΔ
  -- it is transverse
  have hw₀t : ∀ q ∈ C.surface.frames,
      w₀ q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro q hq
    have hx := (C.surface.proj_mem_carrier_of_mem_frames hq).1
    by_cases hxb : q.1.proj ∈ b.toFun '' Metric.ball 0 1
    swap
    · rw [hw₀D _ (hcar.superset ⟨hx, hxb⟩)]
      exact hnt q (hfr.superset ⟨hq, hxb⟩)
    obtain ⟨z, hz, hzq⟩ := hxb
    have hzc := ball_subset_closedBall hz
    have hzP : z ∈ DotSlide.flatPlane := (hmem hzc).1 (hzq.symm ▸ hx)
    have hval : w₀ q.1.proj = fderiv ℝ b.toFun z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
      have hzi : b.toFun z ∈ b.image := mem_image_of_mem b.toFun hzc
      simp only [w₀, ← hzq, if_pos hzi, hg z hzc]
    have hd : DifferentiableAt ℝ b.toFun z :=
      mdifferentiableAt_iff_differentiableAt.1 (b.mdifferentiableAt_toFun hzc)
    have hmoves : ∀ a ∈ DotSlide.flatPlane,
        fderiv ℝ b.toFun z a ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
      intro a ha
      have hline : HasDerivAt (fun s : ℝ => z + s • a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
      have hev : ∀ᶠ s : ℝ in 𝓝 0, z + s • a ∈ Metric.ball (0 : E4) 1 :=
        hline.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using hz))
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hval' : HasFDerivAt b.toFun (fderiv ℝ b.toFun z) (z + (0 : ℝ) • a) := by
        simpa using hd.hasFDerivAt
      refine C.surface.mem_span_frames_of_hasDerivWithinAt (T := Metric.ball (0 : ℝ) δ)
        (isOpen_ball.uniqueDiffWithinAt (mem_ball_self hδ)) (mem_ball_self hδ)
        ((hval'.comp_hasDerivAt (0 : ℝ) hline).hasDerivWithinAt) (fun s hs => ?_) hq
        (by simp [hzq])
      exact (hmem (ball_subset_closedBall (hsub s hs))).2
        (DotSlide.flatPlane.add_mem hzP (DotSlide.flatPlane.smul_mem s ha))
    intro hc
    rw [hval] at hc
    obtain ⟨U, -, hUb, -, -, hpres, -⟩ := b.exists_open'
    have hdet : LinearMap.det (fderiv ℝ b.toFun z : E4 →ₗ[ℝ] E4) ≠ 0 :=
      (Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres z (hUb hzc))).ne'
    set e := LinearMap.equivOfDetNeZero (fderiv ℝ b.toFun z : E4 →ₗ[ℝ] E4) hdet
    let s : Fin 3 → E4 := fun j => e ((EuclideanSpace.basisFun (Fin 4) ℝ) (Fin.castSucc j))
    have hli : LinearIndependent ℝ s :=
      (((EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.linearIndependent).comp _
        (Fin.castSucc_injective 3)).map' e.toLinearMap e.ker
    have hall : Submodule.span ℝ (range s) ≤ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      match j with
      | 0 => exact hmoves _ (by simp [DotSlide.mem_flatPlane, EuclideanSpace.basisFun_apply])
      | 1 => exact hmoves _ (by simp [DotSlide.mem_flatPlane, EuclideanSpace.basisFun_apply])
      | 2 => simpa [s, e, EuclideanSpace.basisFun_apply] using hc
    have h3 := Submodule.finrank_mono hall
    rw [finrank_span_eq_card hli, Fintype.card_fin] at h3
    have h2 : Module.finrank ℝ (Submodule.span ℝ (({(show E4 from q.1.snd),
        (show E4 from q.2.snd)} : Finset E4) : Set E4)) ≤ 2 :=
      (finrank_span_finset_le_card _).trans Finset.card_le_two
    rw [Finset.coe_pair] at h2
    exact absurd (h3.trans h2) (by norm_num)
  obtain ⟨m, hms, hm⟩ := C.surface.exists_partner hw₀c hw₀t
  -- prescribed values on the boundary and on the disc
  obtain ⟨Y, _, _, _, _, _, oY, j, μ, hj, -, -, -, -, -, hCc, hCb, -⟩ :=
    C.surface.exists_parametrization'
  have hbsub : C.surface.boundary ⊆ C.surface.carrier :=
    hCb.trans_subset ((image_subset_range _ _).trans hCc.symm.subset)
  have hbcl : IsClosed C.surface.boundary := by
    rw [hCb]
    exact ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := Y) (n := ∞)
      (by simp)).isCompact.image hj.continuous).isClosed
  have hoff : ∀ x ∈ C.surface.boundary, x ∉ b.image := fun x hx hxb =>
    DotSlide.notMem_boundary (hfree hxb) hx
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hW⟩ := normal_separation hbcl
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn hcont).isClosed
    (disjoint_left.2 hoff)
  let w : E4 → E4 := fun x => if x ∈ W₂ then g x else u x
  have hw : ContDiffOn ℝ ∞ w ((O ∩ W₁) ∪ (V ∩ W₂)) := by
    rintro x (hx | hx)
    · refine ((hu.contDiffAt (hO.mem_nhds hx.1)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hW₁.mem_nhds hx.2] with y hy
      exact if_neg (disjoint_left.1 hW hy)
    · refine ((hgs.contDiffAt (hV.mem_nhds hx.1)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hW₂.mem_nhds hx.2] with y hy using if_pos hy
  have hwA : ∀ x ∈ C.surface.boundary ∪ b.toFun '' flatDisc, w x = w₀ x := by
    rintro x (hx | hx)
    · have hxD : x ∈ D.surface.carrier :=
        hcar.superset ⟨hbsub hx, fun h => hoff x hx (image_mono ball_subset_closedBall h)⟩
      have hm' := (hub x hx).2
      rw [hn] at hm'
      obtain ⟨y, -, hy⟩ := hm'
      obtain rfl : y = x := congrArg Bundle.TotalSpace.proj hy
      simp only [w, if_neg (disjoint_left.1 hW (hsub₁ hx)), hw₀D _ hxD]
      exact (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hy).2).symm
    · have hxi : x ∈ b.image := image_mono hflatb hx
      simp only [w, w₀, if_pos (hsub₂ hxi), if_pos hxi]
  obtain ⟨P, hP, hPA, hPt⟩ := hm.exists_smoothed hms.continuous.continuousOn (hbcl.union hΔ)
    ((hO.inter hW₁).union (hV.inter hW₂))
    (union_subset (fun x hx => Or.inl ⟨hbO hx, hsub₁ hx⟩)
      fun x hx => Or.inr ⟨hbV (image_mono hflatb hx), hsub₂ (image_mono hflatb hx)⟩)
    hw fun q hq hqA => by rw [hwA _ hqA]; exact hm q hq
  have hP₀ : ∀ x ∈ C.surface.boundary ∪ b.toFun '' flatDisc, P x = w₀ x := fun x hx =>
    (hPA hx).trans (hwA x hx)
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := C.surface.exists_field hP fun q hq => by
    have h := hPt 1 ⟨zero_le_one, le_rfl⟩ q hq
    rw [sub_self, zero_smul, zero_add, one_smul] at h
    exact h
  obtain ⟨nC, -, hnC, -⟩ := C.surface.exists_framingField
  obtain ⟨C', hC'b, rfl⟩ := C.exists_withSurface S hSc hSb hSf fun v hv hvb => by
    rw [hnC] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hu' := (hub x hvb).1
    rw [hnC] at hu'
    obtain ⟨y, -, hy⟩ := hu'
    obtain rfl : y = x := congrArg Bundle.TotalSpace.proj hy
    rw [hSn]
    refine ⟨y, hx, congrArg (fun z : E4 => (⟨y, z⟩ : TangentBundle (𝓡 4) E4)) ?_⟩
    rw [hPA (Or.inl hvb)]
    simp only [w, if_neg (disjoint_left.1 hW (hsub₁ hvb))]
    exact (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hy).2).symm
  have hcross : C'.surface.Crosses b roundUnknot := by
    obtain ⟨h1, h2, h3⟩ := D.crosses' none
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · refine Eq.trans ?_ h1
      rw [hSc, hcar]
      ext y
      exact ⟨fun ⟨hy, q, hq⟩ => ⟨⟨hy, hq ▸ b.sphereMap_notMem_image_ball q⟩, q, hq⟩,
        fun hy => ⟨hy.1.1, hy.2⟩⟩
    · obtain ⟨a, ha, hq⟩ := h2 v hv
      exact ⟨a, ha, hSf.symm ▸ (hfr.subset hq).1⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hm' := h3 (mem_image_of_mem _ hv)
      rw [hn] at hm'
      obtain ⟨y, hy, e⟩ := hm'
      rw [hSn, ← e]
      have hyb : y ∈ b.image := by
        rw [show y = b.sphereMap v.proj from congrArg Bundle.TotalSpace.proj e]
        exact mem_image_of_mem _ (sphere_subset_closedBall v.proj.2)
      refine ⟨y, (hcar.subset hy).1, congrArg (fun z : E4 => (⟨y, z⟩ : TangentBundle (𝓡 4) E4)) ?_⟩
      rw [hP₀ y (Or.inr (hrim y hy hyb).2), hw₀D y hy]
  obtain ⟨F, hF, hFd, hFs⟩ := C'.exists_isDottedOn_of_crosses b
    (by simpa only [DotSlide.freeRegion, hC'b] using hfree) (by rw [hSc]; exact hinter) hcross
  have hFc : F.surface.carrier = D.surface.carrier := by rw [hF.carrier, hSc, hFd, hcar]
  have hFf : F.surface.frames = D.surface.frames := by rw [hF.frames, hSf, hFd, hfr]
  refine ⟨C', F, hC'b, hSc, hSb, hSf, hF, hFd, F.isIsotopicRel_of_homotopy D ?_ hFc hFf
    (fun t x => t • n x + (1 - t) • P x) ?_ (fun t ht q hq => ?_) (fun t ht x hx => ?_) ?_ ?_⟩
  · rintro (_ | i) y hy
    · rw [hFd]
    · rw [hFs, hC'b]
      exact (hb i hy).symm
  · rw [hFc]
    exact (continuous_fst.continuousOn.smul (hnc.comp continuous_snd.continuousOn
      fun z hz => hz.2)).add ((continuous_const.sub continuous_fst).continuousOn.smul
        (hP.continuous.comp continuous_snd).continuousOn)
  · have hqC : q ∈ C.surface.frames := hSf ▸ (hF.frames.subset hq).1
    have hx : q.1.proj ∈ D.surface.carrier :=
      hFc ▸ (F.surface.proj_mem_carrier_of_mem_frames hq).1
    have h := hPt (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ q hqC
    rw [sub_sub_cancel, hw₀D _ hx] at h
    exact h
  · have hxc : x ∈ F.surface.carrier := by
      obtain ⟨Z, _, _, _, _, _, oZ, k, η, -, -, -, -, -, -, hc', hb', -⟩ :=
        F.surface.exists_parametrization'
      rw [hb'] at hx
      exact hc' ▸ image_subset_range _ _ hx
    have hxD : x ∈ D.surface.carrier := hFc ▸ hxc
    have hxA : x ∈ C.surface.boundary ∪ b.toFun '' flatDisc := by
      rcases hF.mem_boundary hx with h | h
      · exact Or.inl (hSb ▸ h)
      · exact Or.inr (hrim x hxD (hFd ▸ h)).2
    simp only [hP₀ x hxA, hw₀D x hxD]
    module
  · rw [(hF.normal_eq (hSn.trans (congrArg _ hSc.symm))).trans (congrArg _ hFc), hFc]
    exact image_congr fun x _ => by simp
  · rw [hn, hFc]
    exact image_congr fun x _ => by simp

end Lasagna

end
