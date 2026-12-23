/-
A graph with one straight strand in the box of a modification, drawn straight in a cube.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.BigonLegs
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertPicture
import Canon.Bridge.Proofs.CGP.State.ValueModification.Straighten
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.Links2.Proofs.CGP.PrescribedNormal

/-!
# The straight strand of a box as the axis of a cube

A local modification of the proofs starts from a graph that is one straight strand in the box
`[0, 3] × [-1, 1] × [0, 2]` of a chart of space. The official one starts from a ribbon graph that is
the vertical ribbon through the middle of a coordinate cube. Here a graph of the first kind is the
image of one of the second kind under a diffeomorphism that moves only points of the cube.

## Main results

* `Published2.Links.ColouredTriple.exists_straightPicture`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart IsPictureOf exists_isUprightIn)
open RibbonGraphB (det3 ManifoldFigure Figure)
open Canon (ClosedEmbeddedRibbonGraph CouponColour differential)
open CGP CGP.ModelBox

universe v u

noncomputable section

namespace Published2.Links.ColouredTriple

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A chart of space followed by a diffeomorphism which preserves the orientation. -/
def mapChart (ψ : SpaceChart o) (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hH : o.Preserves o H) : SpaceChart o where
  nhd := ψ.nhd
  chart := H ∘ ψ.chart
  isOpen_nhd := ψ.isOpen_nhd
  contMDiffOn := H.contMDiff.comp_contMDiffOn ψ.contMDiffOn
  injOn := H.injective.comp_injOn ψ.injOn
  preservesAt p hp := (hH (ψ.chart p)).comp (ψ.preservesAt p hp) (H.mdifferentiable (by simp) _)
    (ψ.mdifferentiableAt_chart hp)

/-- The differential of a chart followed by a diffeomorphism. -/
theorem push_mapChart (ψ : SpaceChart o) (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hH : o.Preserves o H)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ ψ.nhd) (v : ℝ × ℝ × ℝ) :
    (mapChart ψ H hH).push p v = mfderiv (𝓡 3) (𝓡 3) H (ψ.chart p) (ψ.push p v) :=
  DFunLike.congr_fun (mfderiv_comp p (H.mdifferentiable (by simp) _)
    (ψ.mdifferentiableAt_chart hp)) v

variable [T2Space M] [CompactSpace M] (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε)
  (hmem : ∀ p, map ε p ∈ ψ.nhd) {P : C} {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}

/-- **The straight strand of a box is the axis of the cube, moved.** -/
theorem exists_straightPicture
    (hcoup : ∀ c, Disjoint (S.1.coupon c '' Icc 0 1)
      (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox))
    (hin : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand (spaceMap (boxChart ψ hε hmem)) ''
        {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])}) :
    ∃ (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hH : o.Preserves o H) (T : RibbonGraphB.InManifold C o),
      (∀ x, x ∉ ψ.chart '' cube → H x = x) ∧ IsPictureOf S (T.mapDiffeomorph H hH) ∧
      ManifoldFigure.part T.figure (ψ.chart '' cube) = Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure := by
  have : Nonempty M := ⟨ψ.chart 0⟩
  obtain ⟨H, hH, hid, hline⟩ := exists_straightening ψ hε hmem
  have hB : spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox =
    ψ.chart '' cube := image_boxMap ψ hε hmem
  set φ := spaceMap (boxChart ψ hε hmem)
  rw [hB] at hin
  simp only [hB] at hcoup
  have hcube : cube ⊆ ψ.nhd := fun q hq => by
    rw [cube_eq, ← image_modificationBox hε] at hq
    obtain ⟨x, -, rfl⟩ := hq
    exact hmem x
  set B := ψ.chart '' cube with hBdef
  have hBc : IsClosed B := by
    have hcc : IsCompact cube := cube_eq ▸ isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    exact (hcc.image_of_continuousOn (ψ.contMDiffOn.continuousOn.mono hcube)).isClosed
  have hHB : H.symm '' B = B := by
    have hsub : ∀ x, x ∈ B ↔ H x ∈ B := fun x => by
      constructor
      · intro hx
        by_contra h
        exact h ((congrArg (· ∈ B) (H.injective (hid _ h))).mpr hx)
      · intro hx
        by_contra h
        exact h (hid x h ▸ hx)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hsub _).2 ((H.apply_symm_apply y).symm ▸ hy)
    · exact fun hx => ⟨H x, (hsub x).1 hx, H.symm_apply_apply x⟩
  set ψ' := mapChart ψ H hH
  have hBψ : B ⊆ ψ'.image := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hHB.subset ⟨x, hx, rfl⟩
    exact ⟨p, hcube hp, (congrArg H hpx).trans (H.apply_symm_apply x)⟩
  have hnhd : ∀ z ∈ Icc (0 : ℝ) 1, ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ ψ.nhd := fun z hz =>
    hcube (cube_eq ▸ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hz⟩)
  have hid' : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
    rw [differential, mfderiv_id]
    rfl
  -- the points of the strand
  have hpoint : ∀ e t, ∀ z ∈ Icc (0 : ℝ) 1,
      Canon.placeStrand φ (P, !₂[1, 0, 2 * z], !₂[0, 0, 1]) =
        (S.1.strandColour e, ⟨id (S.1.curve e t),
            differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.band e t).2⟩,
          (fun c : ℝ ↦ c • differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.velocity e t)) ''
            Ioi 0) →
      S.1.curve e t = ψ'.chart (1 / 2, 1 / 2, z) ∧ S.1.strandColour e = P ∧
        (∃ a > (0 : ℝ), (S.1.velocity e t : E3) = a • ψ'.push (1 / 2, 1 / 2, z) (0, 0, 1)) ∧
        ∃ b > (0 : ℝ), ((S.1.band e t).2 : E3) = ψ'.push (1 / 2, 1 / 2, z) (0, -b, 0) := by
    intro e t z hz hq
    obtain ⟨h1, h2, b, hb, h3⟩ := hline z hz
    obtain ⟨r, hr, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq).symm
    refine ⟨((congrArg (fun q => q.2.1.proj) hq :).symm.trans h1.symm :),
      (congrArg Prod.fst hq).symm, ⟨r / 2, by positivity, ?_⟩, b, hb, ?_⟩
    · have key : ∀ v : E3, r • v = (r / 2) • (2 : ℝ) • v := fun v => by
        rw [smul_smul, div_mul_cancel₀ r two_ne_zero]
      exact ((hid' _ _).symm.trans hvel).trans ((key _).trans (congrArg ((r / 2) • ·)
        (h2.symm.trans (push_mapChart ψ H hH (hnhd z hz) _).symm)))
    · rw [push_mapChart ψ H hH (hnhd z hz), h3]
      exact (hid' _ _).symm.trans
        (congrArg (fun q : C × TangentBundle (𝓡 3) M × Set E3 => (q.2.1.2 : E3)) hq :).symm
  obtain ⟨χ, hχ⟩ := exists_isUprightIn o S
  have hz' : ∀ z ∈ Icc (0 : ℝ) 2, z / 2 ∈ Icc (0 : ℝ) 1 ∧ 2 * (z / 2) = z := fun z hz =>
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
  obtain ⟨U, hU, hstr⟩ := exists_isPictureOf_of_chart ψ' hχ hBc hBψ fun e t ht hx => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := hin.subset ⟨e, t, ht, hx, rfl⟩
    obtain ⟨hz1, hz2⟩ := hz' z hz
    rw [← hz2] at hq
    obtain ⟨hc, -, ⟨a, ha, hv⟩, b, hb, hbd⟩ := hpoint e t (z / 2) hz1 hq
    have h := fun v => ψ'.pull_push (hnhd _ hz1) v
    rw [← hc] at h
    have hva : ψ'.pull (S.1.curve e t) (S.1.velocity e t) = a • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
      (congrArg (ψ'.pull (S.1.curve e t)) hv).trans
        ((map_smul _ _ _).trans (congrArg (a • ·) (h _)))
    have hba : ψ'.pull (S.1.curve e t) (S.1.band e t).2 = ((0 : ℝ), -b, (0 : ℝ)) :=
      (congrArg (ψ'.pull (S.1.curve e t)) hbd).trans (h _)
    rw [frameDet, hva, hba]
    simp only [det3, Prod.smul_mk, smul_eq_mul]
    ring_nf
    positivity
  have hsymm : o.Preserves o H.symm := Manifold.Orientation.Preserves.diffeomorph_symm hH
  refine ⟨H, hH, U.mapDiffeomorph H.symm hsymm, hid, ?_, ?_⟩
  · rwa [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_mapDiffeomorph_symm]
  have hlegs : legRibbons P 0 (Icc 0 1) = {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ),
      ∃ c : ℝ, z = (((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ), x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)), P)} := by
    simp only [legRibbons, zero_mul, add_zero]
  have hpart : RibbonGraphB.ManifoldFigure.part U.figure B =
      Figure.image (𝓡 3) ψ'.chart (legRibbons P 0 (Icc 0 1), ∅) := by
    rw [hlegs]
    refine Prod.ext ?_ (Eq.trans (b := ∅) (eq_empty_of_forall_notMem ?_)
      (eq_empty_of_forall_notMem ?_).symm)
    · have key : ∀ e, ∀ t ∈ S.1.domain e, ∀ z ∈ Icc (0 : ℝ) 1,
          Canon.placeStrand φ (P, !₂[1, 0, 2 * z], !₂[0, 0, 1]) =
            (S.1.strandColour e, ⟨id (S.1.curve e t),
                differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.band e t).2⟩,
              (fun c : ℝ ↦ c • differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.velocity e t)) ''
                Ioi 0) → ∃ a > (0 : ℝ), ∀ x b c : ℝ,
          (⟨ψ'.chart (1 / 2, 1 / 2, z), ψ'.push (1 / 2, 1 / 2, z) ((x * a) • (0, 0, 1)),
            ψ'.push (1 / 2, 1 / 2, z) (b • (1, 0, 0) + (c * a) • (0, 0, 1)), P⟩ :
              Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
          ⟨S.1.curve e t, x • S.1.velocity e t, b • ψ'.push (ψ'.inv (S.1.curve e t)) (1, 0, 0) +
            c • S.1.velocity e t, S.1.strandColour e⟩ := by
        intro e t ht z hz hq
        obtain ⟨hc, hcol, ⟨a, ha, hv⟩, -⟩ := hpoint e t z hz hq
        refine ⟨a, ha, fun x b c => RibbonGraphB.sigma_tangent_ext hc.symm ?_⟩
        have hi : ψ'.inv (S.1.curve e t) = (1 / 2, 1 / 2, z) := hc ▸ ψ'.inv_chart (hnhd z hz)
        have hs : ∀ x : ℝ, (ψ'.push (1 / 2, 1 / 2, z) ((x * a) • (0, 0, 1)) : E3) =
            x • S.1.velocity e t := fun x => (map_smul _ _ _).trans
          ((smul_smul x a _).symm.trans (congrArg (x • ·) hv.symm))
        rw [hi]
        exact Prod.ext (hs x) (Prod.ext ((map_add _ _ _).trans
          (congrArg₂ (· + ·) (map_smul _ _ _) (hs c))) hcol.symm)
      ext z
      constructor
      · rintro ⟨hz, hx⟩
        obtain ⟨e, t, ht, a, ha, b, hb, c, rfl⟩ := (hstr z hx).1 hz
        obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := hin.subset ⟨e, t, ht, hx, rfl⟩
        obtain ⟨hz1, hz2⟩ := hz' z hz
        rw [← hz2] at hq
        obtain ⟨a', ha', h⟩ := key e t ht (z / 2) hz1 hq
        exact ⟨_, ⟨z / 2, hz1, a * a', mul_pos ha ha', b, hb, c * a', rfl⟩, h a b c⟩
      · rintro ⟨_, ⟨z, hz, x, hx, b, hb, c, rfl⟩, rfl⟩
        obtain ⟨e, t, ht, hB', hq⟩ := hin.superset ⟨_, ⟨2 * z, ⟨by linarith [hz.1],
          by linarith [hz.2]⟩, rfl⟩, rfl⟩
        obtain ⟨a, ha, h⟩ := key e t ht z hz hq
        have h' := h (x / a) b (c / a)
        rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne'] at h'
        exact (congrArg (· ∈ (RibbonGraphB.ManifoldFigure.part U.figure B).1) h').mpr
          ⟨(hstr _ hB').2 ⟨e, t, ht, x / a, div_pos hx ha, b, hb, c / a, rfl⟩, hB'⟩
    · rintro w ⟨hw, y, ⟨q, rfl⟩, hy⟩
      obtain ⟨c, -, ρ, hρ, -⟩ := hU.coupons_eq.subset hw
      exact disjoint_left.1 (hcoup c)
        ⟨ρ q, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset (ρ q).2, (hρ q).symm⟩ hy
    · rintro w ⟨w₀, hw₀, -⟩
      exact hw₀
  have h1 : RibbonGraphB.ManifoldFigure.part (ManifoldFigure.map (𝓡 3) H.symm U.figure)
        (H.symm '' B) =
      ManifoldFigure.map (𝓡 3) H.symm (RibbonGraphB.ManifoldFigure.part U.figure B) :=
    ManifoldFigure.part_map H.symm.injective _ _
  rw [figure_id_of_true]
  refine (congrArg (RibbonGraphB.ManifoldFigure.part _) hHB.symm).trans (h1.trans
    ((congrArg (ManifoldFigure.map (𝓡 3) H.symm) hpart).trans ?_))
  exact (Figure.image_diffeomorph_comp ψ'.chart H.symm _).symm.trans
    (congrArg (fun f => Figure.image (𝓡 3) f _) (funext fun p => H.symm_apply_apply (ψ.chart p)))

end Published2.Links.ColouredTriple

end
