/-
Diagrams that meet the middle plane only inside an embedded cube.
-/
import Canon.Lemmas.Kirby.DiskValue.PlaneMotion
import Canon.Lemmas.FurtherNotions.CubeReplace.AllCubes
import Canon.Lemmas.FurtherNotions.KirbyValue.LocalMotion
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.LevelSlab

/-!
# Cutting ribbon diagrams along the middle plane

Ribbon diagrams agree outside an embedded cube, which keeps the middle plane, and they meet this
plane only inside the cube.  Then their values are composites of the values of their parts in the
cube with common morphisms below and above.  So the values of two diagrams are related in the same
way as those of their parts when this relation is natural.

## Main results

* `Kirby.DiskValue.exists_presentedVal_eq_comp`: the values.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open RibbonGraphB FurtherNotions.CubeReplace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace Kirby.DiskValue

variable {C : Type u} [Category.{v} C]

/-- What a figure is in a cube is carried along by an injective map of space. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.map {T E : Figure C} {Φ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : MeetsIn T Φ E) (hΦ : Differentiable ℝ Φ) (hΘ : Differentiable ℝ Θ)
    (hinj : Function.Injective Θ) :
    MeetsIn (T.map Θ) (Θ ∘ Φ) E := by
  rw [MeetsIn, ← Figure.map_map hΦ hΘ, image_comp]
  constructor
  · show _ = _ '' (E.map Φ).1
    rw [← h.1]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
      exact ⟨z, ⟨hz, hinj.mem_set_image.1 hz'⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_image_of_mem _ hz'⟩
  · show _ = _ '' (E.map Φ).2
    rw [← h.2]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hq⟩
      exact ⟨w, ⟨hw, _, ⟨q, rfl⟩, hinj.mem_set_image.1 hq⟩, rfl⟩
    · rintro ⟨w, ⟨hw, _, ⟨q, rfl⟩, hq⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, mem_image_of_mem _ hq⟩

/-- The part of a figure outside a set is carried along by a map that is injective on the figure and
the set. -/
theorem outside_map {T : Figure C} {K S : Set (ℝ × ℝ × ℝ)} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn Θ S) (hK : K ⊆ S) (hT : (∀ z ∈ T.1, z.1 ∈ S) ∧ ∀ w ∈ T.2, ∀ q, w.1 q ∈ S) :
    outside (Θ '' K) (T.map Θ) = (outside K T).map Θ := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
    exact ⟨z, ⟨hz, fun h => hz' (mem_image_of_mem _ h)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h => hz' ((hinj.mem_image_iff hK (hT.1 z hz)).1 h)⟩
  · rintro ⟨⟨w, hw, rfl⟩, hw'⟩
    refine ⟨w, ⟨hw, disjoint_left.2 ?_⟩, rfl⟩
    rintro _ ⟨q, rfl⟩ h
    exact disjoint_left.1 hw' ⟨q, rfl⟩ (mem_image_of_mem _ h)
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨q, rfl⟩ h
    exact disjoint_left.1 hw' ⟨q, rfl⟩ ((hinj.mem_image_iff hK (hT.2 w hw q)).1 h)

variable [MonoidalCategory C] [RightRigidCategory C] {A B X Y : Boundary C} {n : ℕ}

/-- Diagrams that agree outside an embedded cube and consist in it of parts are pictured in it. -/
theorem isCubePicture {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    (hcube : IsSurfaceCube openSquareOpens (surfacePt ∘ Φ)) {T : Fin n → Diagram A B}
    {E : Fin n → Diagram X Y} (hin : ∀ i, MeetsIn (T i).figure Φ (E i).figure)
    (hout : ∀ i j, outside (Φ '' Icc 0 1) (T i).figure = outside (Φ '' Icc 0 1) (T j).figure) :
    SurfaceDiagram.IsCubePicture (surfacePt ∘ Φ) (fun i => (E i).figure) fun i =>
      (T i).toSurface := by
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ Φ) x w = fderiv ℝ Φ x w := fun x w =>
    spaceDeriv_plane (hΦ x) w
  refine ⟨hcube, fun i => ?_, fun i j => ?_⟩
  · have e : (E i).figure.push (M := ℝ × ℝ) (surfacePt ∘ Φ) =
        ((E i).figure.map Φ).toSurface := by
      refine Prod.ext ?_ ?_
      · simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hd]
        rfl
      · simp only [Figure.push, Figure.toSurface, Figure.map, image_image]
        rfl
    rw [e, Diagram.figure_toSurface, image_comp]
    refine Prod.ext ?_ ?_
    · simp only [SurfaceFigure.inside, Figure.toSurface, ← (hin i).1]
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hK⟩
        exact ⟨z, ⟨hz, surfacePt_injective.mem_set_image.1 hK⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, mem_image_of_mem _ hK⟩
    · simp only [SurfaceFigure.inside, Figure.toSurface, ← (hin i).2]
      ext w
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hK⟩
        exact ⟨w, ⟨hw, _, ⟨q, rfl⟩, surfacePt_injective.mem_set_image.1 hK⟩, rfl⟩
      · rintro ⟨w, ⟨hw, _, ⟨q, rfl⟩, hK⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, mem_image_of_mem _ hK⟩
  · have hdis : ∀ w : unitSquare → ℝ × ℝ × ℝ, Disjoint (range (surfacePt ∘ w))
        (surfacePt '' (Φ '' Icc 0 1)) ↔ Disjoint (range w) (Φ '' Icc 0 1) := fun w => by
      rw [range_comp]
      exact disjoint_image_iff surfacePt_injective
    have key : ∀ a, ((T a).toSurface.figure.outside ((surfacePt ∘ Φ) '' Icc 0 1)) =
        (outside (Φ '' Icc 0 1) (T a).figure).toSurface := fun a => by
      rw [Diagram.figure_toSurface, image_comp]
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
      · rintro ⟨⟨z, hz, rfl⟩, hK⟩
        exact ⟨z, ⟨hz, fun h => hK (mem_image_of_mem _ h)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => hK (surfacePt_injective.mem_set_image.1 h)⟩
      · rintro ⟨⟨w, hw, rfl⟩, hK⟩
        exact ⟨w, ⟨hw, (hdis w.1).1 hK⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hK⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, (hdis w.1).2 hK⟩
    rw [key, key, hout i j]



variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Cutting along the middle plane.** Diagrams that agree outside an embedded cube, which keeps
the middle plane, and meet this plane only inside it have as values the composites of the values of
their parts in the cube with two common morphisms. -/
theorem exists_presentedVal_eq_comp (hθ : TensorCat.IsRibbon θ) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2)
    (hup : 0 < (fderiv ℝ Φ middle (0, 0, 1)).2.2) {A B X Y : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred) {n : ℕ} (i₀ : Fin n)
    (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    (hin : ∀ i, MeetsIn (T i).figure Φ (E i).figure)
    (hout : ∀ i j, outside (Φ '' Icc 0 1) (T i).figure = outside (Φ '' Icc 0 1) (T j).figure)
    (hnone : ∀ i, ∀ w ∈ (T i).figure.2, (range w.1 ∩ Φ '' Icc 0 1).Nonempty)
    (hoff : ∀ i, ∀ z ∈ (T i).figure.1, z.1.2.2 = 1 / 2 → z.1 ∈ Φ '' openCube) :
    ∃ (a : A.evalObj ⟶ X.evalObj) (b : Y.evalObj ⟶ B.evalObj), ∀ i,
      (T i).presentedVal hθ hA hB = a ≫ (E i).presentedVal hθ hX hY ≫ b := by
  obtain ⟨Θ, hΘ, hk, r, ⟨hr0, hr1⟩, hbox⟩ := exists_motion_to_box hΦ hinj hmem hdet hplane hup
  obtain ⟨-, -, -, K, hKc, hK, hid⟩ := id hΘ
  set box : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (1 / 2 + 2 * r * (x.1 - 1 / 2), 1 / 2 + r * (x.2.1 - 1 / 2), 1 / 2 + r * (x.2.2 - 1 / 2)) with
      hboxd
  have hΘ1 : ContDiff ℝ ∞ (Θ 1) := hΘ.1.comp (contDiff_const.prodMk contDiff_id)
  have hΘi : Function.Injective (Θ 1) := (hΘ.bijective 1).1
  have hboxs : ContDiff ℝ ∞ box := by
    simp only [hboxd]
    fun_prop
  -- the moved diagrams
  have hplq : ∀ i c, ∃ c', ∀ q ∈ unitSquare, (T i).plaque c q = Φ ((E i).plaque c' q) :=
    fun i c => by
    have h : _ ∈ {w | w ∈ (T i).figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} :=
      ⟨⟨c, rfl⟩, hnone i _ ⟨c, rfl⟩⟩
    rw [(hin i).2] at h
    obtain ⟨_, ⟨c', rfl⟩, h⟩ := h
    exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst h) ⟨q, hq⟩).symm⟩
  have hmove : ∀ i, ∃ T₁ : Diagram A B, (T i).IsDeformableTo T₁ ∧ T₁.figure =
    (T i).figure.map (Θ 1) :=
    fun i => (T i).exists_isDeformableTo_of_motion (G := Θ) hΘ.1 hKc hK hΘ.2.1 hid
      (fun t => (hΘ.bijective t).1) (fun t x => by rw [det3_eq_det]; exact hΘ.det_fderiv_pos t x)
      fun c q hq => by
        obtain ⟨c', hc'⟩ := hplq i c
        have hU : UniqueDiffWithinAt ℝ unitSquare q :=
          (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
        have h0 : ∀ q ∈ unitSquare, Θ 1 ((T i).plaque c q) = box ((E i).plaque c' q) :=
          fun q hq => by
          rw [hc' q hq]
          exact (eventually_nhdsSet_iff_forall.1 hbox _
            (openCube_subset_Icc ((E i).plaque_mem_openCube c' q hq))).self_of_nhds
        have h1 := hΘ1.differentiable (by simp) ((T i).plaque c q)
        have h2 := ((T i).plaque_contDiff c).differentiable (by simp) q
        have h1' := hboxs.differentiable (by simp) ((E i).plaque c' q)
        have h2' := ((E i).plaque_contDiff c').differentiable (by simp) q
        have h3 := fderivWithin_congr (𝕜 := ℝ) (f₁ := Θ 1 ∘ (T i).plaque c)
          (f := box ∘ (E i).plaque c')
          (fun y hy => h0 y hy) (h0 q hq)
        rw [(h1.comp q h2).fderivWithin hU, (h1'.comp q h2').fderivWithin hU, fderiv_comp q h1 h2]
          at h3
        have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => (L (0, 1)).2.2) h3
        refine lt_of_lt_of_eq ?_ h4.symm
        have h5 : HasFDerivAt (fun q => (box ((E i).plaque c' q)).2.2)
            (r • height.comp (fderiv ℝ ((E i).plaque c') q)) q :=
          (((height.hasFDerivAt.comp q h2'.hasFDerivAt).sub_const _).const_smul r).const_add _
        have h6 : HasFDerivAt (fun q => (box ((E i).plaque c' q)).2.2)
            (height.comp (fderiv ℝ (box ∘ (E i).plaque c') q)) q :=
          height.hasFDerivAt.comp q (h1'.comp q h2').hasFDerivAt
        have h7 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (h5.unique h6)
        exact lt_of_lt_of_eq (mul_pos hr0 ((E i).plaque_upward c' q hq)) h7
  choose T₁ hT₁ hfig using hmove
  -- their picture in the box
  have hbe : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Θ 1 ∘ Φ =ᶠ[𝓝 x] box :=
    eventually_nhdsSet_iff_forall.1 hbox
  have himage : ∀ S ⊆ Icc (0 : ℝ × ℝ × ℝ) 1, Θ 1 '' (Φ '' S) = box '' S := fun S hS => by
    rw [← image_comp]
    exact image_congr fun x hx => (hbe x (hS hx)).self_of_nhds
  have hin₁ : ∀ i, MeetsIn (T₁ i).figure box (E i).figure := fun i => by
    have h := (hin i).map (hΦ.differentiable (by simp)) (hΘ1.differentiable (by simp)) hΘi
    rw [MeetsIn, image_comp, himage _ Subset.rfl, ← hfig i, Figure.map_congr (f := Θ 1 ∘ Φ)
      (g := box)
      (fun z hz => hbe _ ((E i).mem_Icc_of_mem_figure.1 z hz)) fun w hw q => (hbe _
        (openCube_subset_Icc ((E i).range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩))).self_of_nhds]
          at h
    exact h
  have hout₁ : ∀ i j, outside (box '' Icc 0 1) (T₁ i).figure = outside (box '' Icc 0 1)
    (T₁ j).figure :=
    fun i j => by
      have hS : ∀ i, (∀ z ∈ (T i).figure.1, z.1 ∈ univ) ∧ ∀ w ∈ (T i).figure.2, ∀ q, w.1 q ∈ univ :=
        fun i => ⟨fun _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
      rw [← himage _ Subset.rfl, hfig, hfig, outside_map hΘi.injOn (subset_univ _) (hS i),
        outside_map hΘi.injOn (subset_univ _) (hS j), hout i j]
  have hcube : IsSurfaceCube openSquareOpens (affineBox ((1 / 2, 1 / 2), 1 / 2) r) := by
    refine ⟨(contDiff_affineBox _ r).fst.contMDiff, (contDiff_affineBox _ r).snd,
      (affineBox_injective hr0).injOn, fun x hx => ?_⟩
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    iterate 6 simp only [affineBox]; nlinarith
    simp only [spaceDeriv_affineBox, det3]
    nlinarith [mul_pos (mul_pos hr0 hr0) hr0]
  have hpic : SurfaceDiagram.IsCubePicture (affineBox ((1 / 2, 1 / 2), 1 / 2) r)
      (fun i => (E i).figure) fun i => (T₁ i).toSurface :=
    isCubePicture (hboxs.differentiable (by simp)) hcube hin₁ hout₁
  -- the level
  have hlevel : ∀ i, ∀ z ∈ (T₁ i).figure.1, z.1.2.2 = 1 / 2 → z.1 ∈ box '' openCube :=
    fun i z hz h => by
    rw [hfig] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    rw [← himage _ openCube_subset_Icc]
    refine mem_image_of_mem _ (hoff i z hz ?_)
    have h1 := hk 1 z.1
    rw [height_apply, height_apply, show (Θ 1 z.1).2.2 = 1 / 2 from h, sub_self, sign_zero] at h1
    exact sub_eq_zero.1 (sign_eq_zero_iff.1 h1.symm)
  obtain ⟨e, he, her, hpts⟩ : ∃ e > 0, e ≤ r / 4 ∧
      ∀ i, ∀ z ∈ (T₁ i).figure.1, |z.1.2.2 - 1 / 2| ≤ e →
      z.1 ∈ box '' openCube := by
    have hbo : IsOpen (box '' openCube) := by
      have h2 : (2 * r) ≠ 0 := by positivity
      rw [image_eq_preimage_of_inverse (g := fun p => ((p.1 - 1 / 2) / (2 * r) + 1 / 2,
        (p.2.1 - 1 / 2) / r + 1 / 2, (p.2.2 - 1 / 2) / r + 1 / 2))
        (fun x => by simp [hboxd, h2, hr0.ne']) fun x =>
          by simp [hboxd, mul_div_cancel₀, h2, hr0.ne']]
      exact isOpen_openCube'.preimage (by fun_prop)
    have h1 : ∀ i, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ z ∈ (T₁ i).figure.1, |z.1.2.2 - 1 / 2| ≤ e →
        z.1 ∈ box '' openCube := fun i => by
      have hc : IsCompact ((⋃ r, (T₁ i).strand r '' Icc 0 1) \ box '' openCube) :=
        (isCompact_iUnion fun r =>
          isCompact_Icc.image ((T₁ i).strand_contDiff r).continuous).diff hbo
      obtain ⟨m, hm, hml⟩ := hc.exists_forall_le' (f := fun p => |p.2.2 - 1 / 2|) (a := 0)
        (by fun_prop) (by
          rintro _ ⟨hp, hp'⟩
          obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
          refine abs_pos.2 (sub_ne_zero.2 fun h => hp' ?_)
          exact hlevel i _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ h)
      filter_upwards [(gt_mem_nhds hm).filter_mono nhdsWithin_le_nhds] with e he z hz hze
      by_contra hn
      obtain ⟨r, s, hs, _, _, _, _, _, hz⟩ := hz
      exact absurd (hml z.1 ⟨mem_iUnion.2 ⟨r, s, hs, (congrArg Prod.fst hz).symm⟩, hn⟩)
        (not_le.2 (hze.trans_lt he))
    obtain ⟨e, ⟨he, her⟩, he0⟩ := (((eventually_all.2 h1).and ((eventually_le_nhds
      (show (0 : ℝ) < r / 4 by positivity)).filter_mono nhdsWithin_le_nhds)).and
        self_mem_nhdsWithin).exists
    exact ⟨e, he0, her, he⟩
  obtain ⟨σ, ⟨hσ0, hσ1⟩, A', B', p, q, S, hA', hB', hS, T₂, hT₂, hTS⟩ :=
    hpic.exists_slab_of_level ℤ T₁ E
    i₀ hr0 he her (by
      intro i z hz hze
      rw [Diagram.figure_toSurface] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨x, hx, hxz⟩ := hpts i z hz hze
      exact ⟨x, hx, congrArg surfacePt hxz⟩)
    (by
      intro i w hw q
      rw [Diagram.figure_toSurface] at hw
      obtain ⟨⟨w, hw, rfl⟩, hw'⟩ := hw
      rw [hfig] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hnone i w hw
      refine absurd ?_ (disjoint_left.1 hw' (mem_range_self q))
      obtain ⟨x, hx, hxw⟩ := (himage _ Subset.rfl).le (mem_image_of_mem (Θ 1) hq)
      exact ⟨x, hx, congrArg surfacePt hxw⟩)
  have hm : (Block.rect (1 / 2 - σ) (2 * σ) (1 / 2 - σ / 2) σ).IsRect :=
    Block.isRect_rect (by positivity) hσ0 (by linarith) (by linarith) (by linarith) (by linarith)
  have hmove : ∀ z : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool, ((1 / 2 + 2 * σ * (z.1.1 - 1 / 2),
      1 / 2 + σ * (z.1.2 - 1 / 2)), (2 * σ * z.2.1.1, σ * z.2.1.2), z.2.2) =
        Boundary.movePt (Block.rect (1 / 2 - σ) (2 * σ) (1 / 2 - σ / 2) σ) z := fun z => by
    rw [Boundary.movePt, Block.app_rect, Block.lin_rect]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> ring
  obtain ⟨a, b, hab⟩ := exists_conj_of_isRect ℤ hm (hA'.trans (image_congr fun z _ => hmove z))
    (hB'.trans (image_congr fun z _ => hmove z)) E S fun i => (hS i).trans (congrArg
      (fun f => (E i).figure.map f) (funext fun x => by
        rw [Block.tube, Block.app_rect]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring))
  have hev := isCentredEvaluation_presentedVal hθ
  refine ⟨hev.evalHom ℤ hA hX (RibbonCat.stackHom ℤ p a),
    hev.evalHom ℤ hY hB (RibbonCat.stackHom ℤ b q),
    fun i => ?_⟩
  have h₂ : (T₂ i).toHom ℤ = RibbonCat.stackHom ℤ (RibbonCat.stackHom ℤ p a)
      (RibbonCat.stackHom ℤ ((E i).toHom ℤ) (RibbonCat.stackHom ℤ b q)) := by
    rw [hTS i, hab i]
    simp only [RibbonCat.stackHom_assoc]
  rw [(hT₁ i).presentedVal_eq hθ hA hB, (hT₂ i).presentedVal_eq hθ hA hB,
    ← hev.evalHom_toHom ℤ hA hB (T₂ i),
    h₂, hev.evalHom_stackHom ℤ hA hX hB, hev.evalHom_stackHom ℤ hX hY hB, hev.evalHom_toHom]

end Kirby.DiskValue

end
