/-
A graph with a straight strand in a box is the picture of a vertical ribbon.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertPicture
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.OutsideNormal
import Canon.Bridge.Proofs.Skein.Ribbon.PictureNormals
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# Pictures with a vertical ribbon

The box of a modification holds one straight strand.  A diffeomorphism that is the identity off the
box swings the axis of the cube onto this strand, and the graph is a picture of the image of a
ribbon graph that is one vertical ribbon in the cube.

## Main results

* `Published3.Links.exists_isPictureOf_of_normal_eq`: a picture with given normals in a compact set.
* `Published3.Links.exists_vertical`: the ribbon graph with a vertical ribbon.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter CGP.ModelBox
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge
open RibbonGraphB (det3)
open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame differential)

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}

/-- **A picture with given normals in a compact set.**  If in a compact set the first coordinate
vector of a chart is on the positive side of the bands of a closed graph, then some picture of the
graph has this vector as its normal there. -/
theorem exists_isPictureOf_of_normal_eq {θ : SpaceChart o} (hθ : IsUprightIn θ S)
    (φ : SpaceChart o) {K : Set M} (hK : IsCompact K) (hKφ : K ⊆ φ.image)
    (hpos : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ K →
      IsPositiveFrame (o.toFun (S.1.curve e t)) (frame3 (x := S.1.curve e t) (S.1.velocity e t)
        (S.1.band e t).2 (φ.push (φ.inv (S.1.curve e t)) (1, 0, 0)))) :
    ∃ T : RibbonGraphB.InManifold C o, IsPictureOf S T ∧ ∀ z, z.1 ∈ K → (z ∈ T.strands ↔
      ∃ e, ∃ t ∈ S.1.domain e, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨S.1.curve e t, a • S.1.velocity e t,
          b • φ.push (φ.inv (S.1.curve e t)) (1, 0, 0) + c • S.1.velocity e t,
          S.1.strandColour e⟩) := by
  have hi := hθ.subset_image
  obtain ⟨χ, hχ, hχI, hχ1, hχ0, hχpos⟩ := exists_cutoff φ hi hK hKφ hpos
  set N : S.1.Strand → ℝ → E3 := fun e t =>
    outsideNormal χ φ θ (S.1.curve e t) (S.1.velocity e t) (S.1.band e t).2 with hN
  have hpos' : ∀ e, ∀ t ∈ S.1.domain e, IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (S.1.band e t).2 (N e t)) := fun e t ht =>
    isPositiveFrame_outsideNormal χ φ θ hi e ht (hχI _) (hχpos e t ht)
  have hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1 := fun i t => by
    have hv := velocity_periodic hi i t
    have hb : S.1.band (Sum.inl i) (t + 1) = S.1.band (Sum.inl i) t :=
      S.1.isFramedLinkBand.periodic i t
    have hc : S.1.curve (Sum.inl i) (t + 1) = S.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj hb
    have key : ∀ b b' : TangentBundle (𝓡 3) M, b = b' → (b.2 : E3) = b'.2 := fun b b' h => by
      rw [h]
    show outsideNormal χ φ θ _ _ _ = outsideNormal χ φ θ _ _ _
    rw [hc, key _ _ hb]
    exact congrArg (fun v => outsideNormal χ φ θ _ v _) hv
  have hsm : ∀ e, ContDiffOn ℝ ∞ (readNormal θ S N e) (S.1.domain e) := fun e t ht =>
    contDiffWithinAt_readNormal_of_combination hi N hpos' e ht _
      (contDiffWithinAt_outsideNormal hχ hi e ht (hi (curve_mem_image e ht)) (hχ0 _))
      (Eventually.of_forall fun s => ⟨1, one_pos, 0, by rw [one_smul, zero_smul, add_zero]⟩)
  obtain ⟨T, hpic, hstr⟩ := exists_isPictureOf_of_normals hθ N hpos' hper hsm
  have hNK : ∀ e t, S.1.curve e t ∈ K → N e t = φ.push (φ.inv (S.1.curve e t)) (1, 0, 0) :=
    fun e t hx => by
      have h1 : χ (S.1.curve e t) = 1 := (hχ1 _ hx).self_of_nhds
      simp only [hN, outsideNormal, h1, one_smul, sub_self, zero_smul, add_zero]
  refine ⟨T, hpic, fun z hz => (hstr z).trans ?_⟩
  constructor
  · rintro ⟨e, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨e, t, ht, a, ha, b, hb, c, by rw [hNK e t hz]⟩
  · rintro ⟨e, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨e, t, ht, a, ha, b, hb, c, by rw [hNK e t hz]⟩

/-- **A graph with a straight strand in a box is the picture of a vertical ribbon.** -/
theorem exists_vertical (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε) (hmem : ∀ p, map ε p ∈ ψ.nhd)
    (hcube : cube ⊆ ψ.nhd) {P : C}
    (hin : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand (spaceMap (boxChart ψ hε hmem)) ''
        {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])})
    (hdisj : ∀ c, Disjoint (S.1.coupon c '' Icc 0 1)
      (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox)) :
    ∃ (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hH : o.Preserves o H) (T : RibbonGraphB.InManifold C o),
      (∀ x, x ∉ ψ.chart '' cube → H x = x) ∧ IsPictureOf S (T.mapDiffeomorph H hH) ∧
      RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube) =
        RibbonGraphB.Figure.image (𝓡 3) ψ.chart
          (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure := by
  obtain ⟨H, hH, hid, hstr⟩ := exists_straightening ψ hε hmem
  set φ := spaceMap (boxChart ψ hε hmem)
  have hB : φ '' Canon.ColouredTriple.modificationBox = ψ.chart '' cube :=
    image_boxMap ψ hε hmem
  rw [hB] at hin hdisj
  set B := ψ.chart '' cube with hBdef
  have : Nonempty M := ⟨ψ.chart 0⟩
  obtain ⟨θ, hθ⟩ := exists_isUprightIn o S
  have hid' : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
    rw [differential, mfderiv_id]
    rfl
  -- the cube moved by the diffeomorphism
  let ψ' : SpaceChart o :=
    { nhd := ψ.nhd
      chart := H ∘ ψ.chart
      isOpen_nhd := ψ.isOpen_nhd
      contMDiffOn := H.contMDiff.comp_contMDiffOn ψ.contMDiffOn
      injOn := H.injective.comp_injOn ψ.injOn
      preservesAt := fun p hp => (hH _).comp (ψ.preservesAt p hp)
        (H.mdifferentiable (by simp) _) (ψ.mdifferentiableAt_chart hp) }
  have hpush : ∀ p ∈ ψ.nhd, ∀ v, (ψ'.push p v : E3) =
      mfderiv (𝓡 3) (𝓡 3) H (ψ.chart p) (ψ.push p v) := fun p hp v =>
    DFunLike.congr_fun (mfderiv_comp (I'' := 𝓡 3) p (H.mdifferentiable (by simp) _)
      (ψ.mdifferentiableAt_chart hp)) v
  have hHB : H '' B = B := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_contra h
      exact h (Eq.mp (congrArg (· ∈ B) (H.injective (hid _ h)).symm) hx)
    · refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
      by_contra h
      exact h (Eq.mp (congrArg (· ∈ B) ((H.apply_symm_apply x).symm.trans (hid _ h))) hx)
  have hB' : ψ'.chart '' cube = B := by
    rw [show ψ'.chart = H ∘ ψ.chart from rfl, image_comp, hHB]
  have hnhd : ∀ s ∈ Icc (0 : ℝ) 1, ((1 / 2, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ ψ.nhd := fun s hs =>
    hcube (cube_eq ▸ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hs⟩)
  -- the strand in the box
  have hone : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ B → ∃ s ∈ Icc (0 : ℝ) 1,
      S.1.strandColour e = P ∧ S.1.curve e t = ψ'.chart (1 / 2, 1 / 2, s) ∧
      (∃ ρ > (0 : ℝ), (S.1.velocity e t : E3) = ψ'.push (1 / 2, 1 / 2, s) (0, 0, ρ)) ∧
      ∃ β > (0 : ℝ), ((S.1.band e t).2 : E3) = ψ'.push (1 / 2, 1 / 2, s) (0, -β, 0) := by
    intro e t ht hx
    obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := hin.subset ⟨e, t, ht, hx, rfl⟩
    have hs : z / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨h1, h2, β, hβ, h3⟩ := hstr (z / 2) hs
    rw [show 2 * (z / 2) = z by ring] at h1 h2 h3
    obtain ⟨ρ, hρ, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq).symm
    refine ⟨z / 2, hs, (congrArg Prod.fst hq).symm, ?_, ⟨ρ / 2, by positivity, ?_⟩, β, hβ, ?_⟩
    · exact (congrArg (fun q => q.2.1.proj) hq :).symm.trans h1.symm
    · rw [show ((0 : ℝ), (0 : ℝ), ρ / 2) = (ρ / 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
        map_smul, hpush _ (hnhd _ hs), h2]
      refine (hid' _ _).symm.trans (hvel.trans (Eq.symm ?_))
      refine (smul_smul (ρ / 2) (2 : ℝ) (_ : E3)).trans ?_
      rw [div_mul_cancel₀ ρ (two_ne_zero' ℝ)]
      rfl
    · rw [hpush _ (hnhd _ hs), h3]
      exact ((congrArg (fun q : C × TangentBundle (𝓡 3) M × Set E3 => (q.2.1.2 : E3)) hq :).trans
        (hid' _ _)).symm
  have hfr : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ B →
      IsPositiveFrame (o.toFun (S.1.curve e t)) (frame3 (x := S.1.curve e t) (S.1.velocity e t)
        (S.1.band e t).2 (ψ'.push (ψ'.inv (S.1.curve e t)) (1, 0, 0))) := by
    intro e t ht hx
    obtain ⟨s, hs, -, hc, ⟨ρ, hρ, hv⟩, β, hβ, hb⟩ := hone e t ht hx
    have h : IsPositiveFrame (o.toFun (ψ'.chart (1 / 2, 1 / 2, s)))
        (frame3 (x := ψ'.chart (1 / 2, 1 / 2, s)) (S.1.velocity e t) (S.1.band e t).2
          (ψ'.push (1 / 2, 1 / 2, s) (1, 0, 0))) := by
      rw [hv, hb]
      refine (ψ'.isPositiveFrame_push_iff (hnhd s hs) _ _ _).2 ?_
      simp [det3]
      positivity
    rw [← hc] at h
    rwa [hc, ψ'.inv_chart (hnhd s hs), ← hc]
  have hBc : IsCompact B := IsCompact.image_of_continuousOn
    (cube_eq ▸ isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (ψ.contMDiffOn.continuousOn.mono hcube)
  obtain ⟨T₁, hpic, hT₁⟩ := exists_isPictureOf_of_normal_eq hθ ψ' hBc
    (hB' ▸ image_mono hcube) hfr
  have hpart : RibbonGraphB.ManifoldFigure.part T₁.figure B = RibbonGraphB.Figure.image (𝓡 3)
      ψ'.chart (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure := by
    have hfig : (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure =
        ({z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ((1 / 2, 1 / 2, s), (0, 0, x), (b, 0, c), P)}, ∅) := by
      rw [figure_id_of_true]
      simp [legRibbons]
    rw [hfig]
    refine Prod.ext (Subset.antisymm ?_ ?_) ?_
    · rintro z ⟨hz, hzB⟩
      obtain ⟨e, t, ht, a, ha, b, hb, c, rfl⟩ := (hT₁ z hzB).1 hz
      obtain ⟨s, hs, hcol, hc, ⟨ρ, hρ, hv⟩, -⟩ := hone e t ht hzB
      refine ⟨_, ⟨s, hs, a * ρ, mul_pos ha hρ, b, hb, c * ρ, rfl⟩, ?_⟩
      have hn : (ψ'.push (ψ'.inv (S.1.curve e t)) (1, 0, 0) : E3) =
          ψ'.push (1 / 2, 1 / 2, s) (1, 0, 0) := by
        rw [hc, ψ'.inv_chart (hnhd s hs)]
      refine RibbonGraphB.sigma_tangent_ext hc.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
      · exact (congrArg (ψ'.push (1 / 2, 1 / 2, s)) (by simp)).trans
          ((map_smul (ψ'.push _) a ((0 : ℝ), (0 : ℝ), ρ)).trans (congrArg (a • ·) hv.symm))
      · refine (congrArg (ψ'.push (1 / 2, 1 / 2, s)) (show (b, (0 : ℝ), c * ρ) =
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), ρ) by simp)).trans
          ((map_add (ψ'.push _) _ _).trans (congrArg₂ (· + ·) ?_ ?_))
        · exact (map_smul (ψ'.push _) b _).trans (congrArg (b • ·) hn.symm)
        · exact (map_smul (ψ'.push _) c _).trans (congrArg (c • ·) hv.symm)
    · rintro _ ⟨_, ⟨s, hs, x, hx, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨e, t, ht, hxB, hq⟩ := hin.superset
        ⟨_, ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, rfl⟩
      obtain ⟨s', hs', hcol, hc, ⟨ρ, hρ, hv⟩, -⟩ := hone e t ht hxB
      obtain rfl : s' = s := by
        have h := ψ'.injOn (hnhd s' hs') (hnhd s hs) (hc.symm.trans
          ((congrArg (fun q => q.2.1.proj) hq :).symm.trans (hstr s hs).1.symm))
        exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h :)
      have hn : (ψ'.push (ψ'.inv (S.1.curve e t)) (1, 0, 0) : E3) =
          ψ'.push (1 / 2, 1 / 2, s') (1, 0, 0) := by
        rw [hc, ψ'.inv_chart (hnhd s' hs)]
      have hxB' : ψ'.chart (1 / 2, 1 / 2, s') ∈ B := Eq.mp (congrArg (· ∈ B) hc) hxB
      refine ⟨(hT₁ _ hxB').2 ⟨e, t, ht, x / ρ, div_pos hx hρ, b, hb, c / ρ, ?_⟩, hxB'⟩
      refine RibbonGraphB.sigma_tangent_ext hc.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
      · refine (congrArg (ψ'.push (1 / 2, 1 / 2, s')) ?_).trans
          ((map_smul (ψ'.push _) (x / ρ) ((0 : ℝ), (0 : ℝ), ρ)).trans
            (congrArg ((x / ρ) • ·) hv.symm))
        simp [hρ.ne']
      · refine (congrArg (ψ'.push (1 / 2, 1 / 2, s')) (show (b, (0 : ℝ), c) =
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c / ρ) • ((0 : ℝ), (0 : ℝ), ρ) by
            simp [hρ.ne'])).trans ((map_add (ψ'.push _) _ _).trans (congrArg₂ (· + ·) ?_ ?_))
        · exact (map_smul (ψ'.push _) b _).trans (congrArg (b • ·) hn.symm)
        · exact (map_smul (ψ'.push _) (c / ρ) _).trans (congrArg ((c / ρ) • ·) hv.symm)
    · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
      · rintro w ⟨hw, x, hxw, hxB⟩
        obtain ⟨c, -, hsame⟩ := hpic.coupons_eq.subset hw
        obtain ⟨q, rfl⟩ := (hsame.range_eq.subset hxw :)
        exact disjoint_left.1 (hdisj c) ⟨q, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2, rfl⟩ hxB
      · rintro w ⟨w₀, hw₀, -⟩
        exact hw₀
  refine ⟨H, hH, T₁.mapDiffeomorph H.symm hH.diffeomorph_symm, hid, ?_, ?_⟩
  · rwa [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_mapDiffeomorph_symm]
  · have hBs : H.symm '' B = B := by
      rw [← hHB, image_image, hHB]
      simp
    have h := RibbonGraphB.ManifoldFigure.part_map (I' := 𝓡 3) (ψ := H.symm)
      (show Function.Injective H.symm from H.symm.injective) T₁.figure B
    rw [hBs, hpart] at h
    refine h.trans ((RibbonGraphB.Figure.image_diffeomorph_comp ψ'.chart H.symm _).symm.trans ?_)
    rw [show H.symm ∘ ψ'.chart = ψ.chart from funext fun p => H.symm_apply_apply _]

end Published3.Links

end
