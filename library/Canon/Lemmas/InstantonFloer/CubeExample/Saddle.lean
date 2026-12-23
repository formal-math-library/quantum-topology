/-
The three links and the collared saddles of the example.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Links
import Canon.Lemmas.Knot.SaddleCobordism.SaddleModel
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Parametrisation
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The links and the saddles of the example

The three links form a cube of resolutions in `ℝ³` attached to the unit ball, and the surface
`exampleSurface j` over the times `[0, 1]` is an edge cobordism from the link `j` to the link
`j - 1`.  Only the notions of knots are used here.

## Main definitions and results

* `InstantonFloer.CubeExample.exampleTube`: the completed surface with the Euclidean norm.
* `InstantonFloer.CubeExample.exampleSlab`, `examplePiece`: the surface and its part in the ball.
* `InstantonFloer.CubeExample.isEdgeCobordism_exampleSlab`: the surface is an edge cobordism.
-/

open Set Filter Topology Metric WithLp
open scoped ContDiff Manifold

noncomputable section

namespace InstantonFloer.CubeExample

open Manifold.ConeTube (IsRegularZeroSet)

/-! ### Surfaces in a slab from regular zero sets -/

/-- Time first with the Euclidean norm, seen with the height last. -/
def slabCoords :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The coordinates. -/
theorem slabCoords_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    slabCoords z = (z.snd, z.fst) := rfl

/-- A regular zero set in space-time that is a product near the two ends gives a smooth surface
in the slab. -/
theorem isSlabSurface_of_isRegularZeroSet {S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))}
    (hS : IsRegularZeroSet S) (hend : ∀ z ∈ S, z.fst = 0 ∨ z.fst = 1 →
      ∀ᶠ r in 𝓝 (0 : ℝ), z + r • toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) ∈ S) :
    Knot.IsSlabSurface (𝓡 3) (slabCoords '' S ∩ univ ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨inter_subset_right, ?_⟩
  rintro _ ⟨⟨p, hp, rfl⟩, -⟩
  have hk : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) = 2 + 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).finrank_eq]
    simp
  obtain ⟨W, σ, L, U, hW, hW0, hσ0, hσ, hU, hpU, hWU, hUW⟩ := hS.exists_parametrisation hk hp
  let ι : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => slabCoords (σ (ι q))
  have hWo : IsOpen (ι ⁻¹' W) := hW.preimage ι.continuous
  have hψ : ContDiffOn ℝ ∞ ψ (ι ⁻¹' W) :=
    slabCoords.contDiff.comp_contDiffOn (hσ.comp ι.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hd : ∀ q ∈ ι ⁻¹' W, DifferentiableAt ℝ ψ q := fun q hq =>
    (hψ.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
  have hleft : ∀ q ∈ ι ⁻¹' W, ι.symm (L (slabCoords.symm (ψ q) - p)) = q := fun q hq => by
    simp [ψ, (hWU _ hq).2]
  refine ⟨ι ⁻¹' W, ψ, hWo, ⟨0, by simpa using hW0, by simp [ψ, hσ0]⟩, fun a ha b hb e => ?_,
    ?_, fun q hq => ?_, fun q hq hends hzero => ?_, fun W' hW' hW'o => ?_⟩
  · rw [← hleft a ha, e, hleft b hb]
  · exact (contMDiffOn_iff_contDiffOn.2 (contDiff_fst.comp_contDiffOn hψ)).prodMk
      (contMDiffOn_iff_contDiffOn.2 (contDiff_snd.comp_contDiffOn hψ))
  · refine Knot.injective_mfderiv_prod_of_fderiv (f := fun q => (ψ q).1) (g := fun q => (ψ q).2)
      (hd q hq).fst (hd q hq).snd fun v h1 h2 => ?_
    rw [fderiv.fst (hd q hq)] at h1
    rw [fderiv.snd (hd q hq)] at h2
    have h0 : fderiv ℝ ψ q v = 0 := Prod.ext (by simpa using h1) (by simpa using h2)
    have hc : HasFDerivAt (fun q => ι.symm (L (slabCoords.symm (ψ q) - p)))
        ((ι.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp (L.comp
          ((slabCoords.symm : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] _).comp (fderiv ℝ ψ q)))) q :=
      ι.symm.hasFDerivAt.comp q
        (L.hasFDerivAt.comp q
          ((slabCoords.symm.hasFDerivAt.comp q (hd q hq).hasFDerivAt).sub_const p))
    have hid := hc.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
      (by filter_upwards [hWo.mem_nhds hq] with x hx using hleft x hx))
    simpa [h0] using (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) hid).symm
  · set e₀ := toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
    obtain ⟨hzU, hLz⟩ := hWU _ hq
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ),
        ψ (q + r • ι.symm (L e₀)) = slabCoords (σ (ι q)) + r • slabCoords e₀ := by
      have hU' : ∀ᶠ r in 𝓝 (0 : ℝ), σ (ι q) + r • e₀ ∈ U :=
        (show Continuous fun r : ℝ => σ (ι q) + r • e₀ by fun_prop).continuousAt.eventually_mem
          (hU.mem_nhds (by simpa using hzU.1))
      filter_upwards [hU', hend _ hzU.2 hends] with r h1 h2
      have e := (hUW _ ⟨h1, h2⟩).2
      rw [show σ (ι q) + r • e₀ - p = (σ (ι q) - p) + r • e₀ by abel, map_add, map_smul, hLz] at e
      simp [ψ, e]
    have h1 : HasDerivAt (fun r : ℝ => ψ (q + r • ι.symm (L e₀)))
        (fderiv ℝ ψ q (ι.symm (L e₀))) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const (ι.symm (L e₀)) |>.const_add q
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hd q hq).hasFDerivAt this (by simp)
    have h2 : HasDerivAt (fun r : ℝ => slabCoords (σ (ι q)) + r • slabCoords e₀)
        (slabCoords e₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slabCoords e₀)).const_add
        (slabCoords (σ (ι q)))
    have he := (h1.congr_of_eventuallyEq (EventuallyEq.symm hev)).unique h2
    rw [fderiv.snd (hd q hq)] at hzero
    have hv := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (ι.symm (L e₀))) hzero
    simp [he, slabCoords_apply, e₀] at hv
  · refine ⟨slabCoords '' (U ∩ (fun x => ι.symm (L (x - p))) ⁻¹' W'),
      slabCoords.toHomeomorph.isOpenMap _ (hU.inter (hW'o.preimage (by fun_prop))), ?_⟩
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hI⟩
      obtain ⟨hz, hL⟩ := hWU _ (hW' hq)
      exact ⟨⟨⟨_, hz.2, rfl⟩, hI⟩, _, ⟨hz.1, by
        simp only [mem_preimage, hL, ι.symm_apply_apply, hq]⟩, rfl⟩
    · rintro ⟨⟨⟨z, hz, rfl⟩, hI⟩, w, ⟨hwU, hwW⟩, hw⟩
      obtain rfl := slabCoords.injective hw
      refine ⟨⟨_, hwW, ?_⟩, hI⟩
      show slabCoords (σ (ι (ι.symm (L (w - p))))) = _
      rw [ι.apply_symm_apply, (hUW _ ⟨hwU, hz⟩).2]

/-! ### The surface of an edge -/

/-- The completed surface with the Euclidean norm on space-time. -/
def exampleTube (j : ZMod 3) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :=
  ofLp ⁻¹' exampleSurface j

/-- The completed surface is a regular zero set. -/
theorem isRegularZeroSet_exampleTube (j : ZMod 3) : IsRegularZeroSet (exampleTube j) := by
  intro z hz
  obtain ⟨U, F, hU, hzU, hF, hiff, hs⟩ := exists_equation_exampleSurface j hz
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨e ⁻¹' U, F ∘ e, hU.preimage e.continuous, hzU,
    hF.comp e.contDiff.contDiffOn (mapsTo_preimage _ _), fun x hx => hiff _ hx, ?_⟩
  rw [e.comp_right_fderiv]
  exact hs.comp e.surjective

/-- The surface from the link `j` to the link `j - 1` over the times `[0, 1]`, height last. -/
def exampleSlab (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ (x.2, x.1) ∈ exampleSurface j}

/-- The surface over `[0, 1]` is a smooth surface in the slab. -/
theorem isSlabSurface_exampleSlab (j : ZMod 3) : Knot.IsSlabSurface (𝓡 3) (exampleSlab j) := by
  have e : exampleSlab j = slabCoords '' exampleTube j ∩ univ ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨p, t⟩
    constructor
    · exact fun ⟨ht, hp⟩ => ⟨⟨toLp 2 (t, p), hp, rfl⟩, mem_univ _, ht⟩
    · rintro ⟨⟨z, hz, hzp⟩, -, ht⟩
      rw [slabCoords_apply, Prod.mk.injEq] at hzp
      obtain ⟨rfl, rfl⟩ := hzp
      exact ⟨ht, hz⟩
  rw [e]
  refine isSlabSurface_of_isRegularZeroSet (isRegularZeroSet_exampleTube j) fun z hz hends => ?_
  change (z.fst, z.snd) ∈ exampleSurface j at hz
  have hiff : ∀ r : ℝ, z + r • toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) ∈ exampleTube j ↔
      (z.fst + r, z.snd) ∈ exampleSurface j := fun r => by
    simp [exampleTube, Prod.add_def]
  rcases hends with h | h <;> rw [h] at hz
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)] with r hr
    rw [hiff, mem_exampleSurface_of_le j (by rw [h, zero_add]; exact hr.le)]
    exact (mem_exampleSurface_of_le j (by norm_num) _).1 hz
  · filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 8 : ℝ) < 0)] with r hr
    rw [hiff, mem_exampleSurface_of_ge j (by rw [h]; linarith [show -(1 / 8 : ℝ) < r from hr])]
    exact (mem_exampleSurface_of_ge j (by norm_num) _).1 hz

/-! ### The cube -/

/-- The part of a link in the closed ball. -/
theorem exampleSet_inter_closedBall (j : ZMod 3) :
    exampleSet j ∩ closedBall 0 1 = Knot.saddleTurn j '' innerArcs := by
  ext p
  rw [mem_inter_iff, mem_closedBall_zero_iff, mem_image_innerArcs,
    ← mem_exampleSurface_of_le j (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨hp, (mem_exampleSurface_iff_inner j (by nlinarith [norm_nonneg p])).1 h⟩
  · rintro ⟨hp, h⟩
    exact ⟨Or.inl ⟨hp, h⟩, hp⟩

/-- Outside the closed ball every link is the outer arcs. -/
theorem exampleSet_diff_closedBall (j : ZMod 3) :
    exampleSet j \ closedBall 0 1 = outerArcs \ closedBall 0 1 := by
  ext p
  simp only [exampleSet, Set.mem_sdiff, mem_union, mem_closedBall_zero_iff, mem_image_innerArcs]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact absurd h.1 hp
    · exact ⟨h, hp⟩
  · exact fun h => ⟨Or.inr h.1, h.2⟩

/-- The homeomorphism of the ball at the first time. -/
def collarSlice : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := (collarHomeo (p, 0)).1
  invFun p := (collarHomeo.symm (p, 0)).1
  left_inv p := by
    have e : ((collarHomeo (p, 0)).1, (0 : ℝ)) = collarHomeo (p, 0) :=
      Prod.ext rfl (collarHomeo_snd (p, 0)).symm
    dsimp only
    rw [e, Homeomorph.symm_apply_apply]
  right_inv p := by
    have h : (collarHomeo.symm (p, 0)).2 = 0 := by
      rw [← collarHomeo_snd (collarHomeo.symm (p, 0)), Homeomorph.apply_symm_apply]
    have e : ((collarHomeo.symm (p, 0)).1, (0 : ℝ)) = collarHomeo.symm (p, 0) :=
      Prod.ext rfl h.symm
    dsimp only
    rw [e, Homeomorph.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- At the first time the model saddle is the picture `2`. -/
theorem mem_saddlePicture_two_zero_iff (p : EuclideanSpace ℝ (Fin 3)) :
    (p, (0 : ℝ)) ∈ Knot.saddlePicture 2 ↔ p ∈ Knot.tetraEdgePair := by
  rw [mem_saddlePicture_two_iff]
  constructor
  · rintro ⟨-, hs, hy, hl⟩
    set z := (ballCoords (p, (0 : ℝ))).2.1 with hz
    simp only [circleCoord, planeSq] at hl hs
    have ha : z.1 ^ 2 = 1 := by linarith
    have hb : |z.2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
    have ep : p = Knot.twistedRectangle z.1 z.2 :=
      congrArg Prod.fst (ballCoords.injective (a₁ := (p, (0 : ℝ)))
        (a₂ := (Knot.twistedRectangle z.1 z.2, (0 : ℝ))) (by
          rw [ballCoords_twistedRectangle]
          exact Prod.ext rfl (Prod.ext rfl hy)))
    rw [ep, Knot.tetraEdgePair, segment_eq_image, segment_eq_image]
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    rcases sq_eq_one_iff.1 ha with h1 | h1 <;> rw [h1]
    · refine Or.inl ⟨(1 - z.2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext k
      fin_cases k <;> simp [Knot.twistedRectangle, Knot.tetraVertex] <;> ring
    · refine Or.inr ⟨(1 + z.2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext k
      fin_cases k <;> simp [Knot.twistedRectangle, Knot.tetraVertex] <;> ring
  · intro hp
    obtain ⟨a, b, ha, hb, rfl⟩ := Knot.exists_side_of_mem_tetraEdgePair hp
    rw [ballCoords_twistedRectangle]
    have := (sq_le_one_iff_abs_le_one b).2 hb
    simp only [circleCoord, planeSq]
    exact ⟨⟨le_rfl, zero_le_one⟩, by linarith, rfl, by linarith⟩

/-- Each pair of inner arcs is isotopic in the ball to its picture. -/
theorem isBallIsotopic_innerArcs (j : ZMod 3) :
    Knot.IsBallIsotopic (Knot.skeinPicture j) (Knot.saddleTurn j '' innerArcs) := by
  set R := Knot.saddleTurn j
  refine ⟨R.toHomeomorph.symm.trans (collarSlice.trans R.toHomeomorph), fun p hp => ?_, ?_⟩
  · show R (collarHomeo (R.symm p, 0)).1 = p
    rw [collarHomeo_of_one_le (by simpa using hp), R.apply_symm_apply]
  · have e : collarSlice '' Knot.tetraEdgePair = innerArcs := by
      ext p
      have h := Set.ext_iff.1 image_collarHomeo_saddlePicture (p, 0)
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨-, h1, h2⟩ : collarHomeo (q, 0) ∈
            {x : EuclideanSpace ℝ (Fin 3) × ℝ |
              x.2 ∈ Icc (0 : ℝ) 1 ∧ ‖x.1‖ ≤ 1 ∧ ballEquation (x.2, x.1) = 0} := by
          rw [← image_collarHomeo_saddlePicture]
          exact mem_image_of_mem _ ((mem_saddlePicture_two_zero_iff q).2 hq)
        rw [collarHomeo_snd] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨⟨q, t⟩, hq, e⟩ := h.2 ⟨⟨le_rfl, zero_le_one⟩, h1, h2⟩
        obtain rfl : t = 0 := (collarHomeo_snd (q, t)).symm.trans (congrArg Prod.snd e)
        exact ⟨q, (mem_saddlePicture_two_zero_iff q).1 hq, congrArg Prod.fst e⟩
    rw [Knot.skeinPicture_eq_turn, ← e, image_image, image_image]
    simp [R]

/-- The three sets are carriers of a family of links. -/
theorem exists_links : ∃ (n : (Fin 1 → ZMod 3) → ℕ)
    (K : ∀ w, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n w)),
    ∀ w, (K w).carrier = exampleSet (w 0) := by
  choose n K hK using fun w : Fin 1 → ZMod 3 => exists_link_exampleSet (w 0)
  exact ⟨n, K, hK⟩

/-- The links form a cube of resolutions attached to the unit ball. -/
theorem isCubeOfResolutionsWith_exampleSet {n : (Fin 1 → ZMod 3) → ℕ}
    {K : ∀ w, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n w)}
    (hK : ∀ w, (K w).carrier = exampleSet (w 0)) :
    Knot.IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) K (fun _ : Fin 1 => id) := by
  refine ⟨fun _ => ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, injOn_id _⟩,
    fun i i' h => absurd (Subsingleton.elim i i') h,
    ⟨fun _ j => Knot.saddleTurn j '' innerArcs, fun _ => isBallIsotopic_innerArcs,
      fun w i => ?_⟩, fun w w' => ?_⟩
  · rw [hK, Subsingleton.elim i 0, image_id, image_id, exampleSet_inter_closedBall]
  · simp only [image_id, hK, iUnion_const, exampleSet_diff_closedBall]

/-- The saddle from the picture `j`: the turned collared saddle. -/
def examplePiece (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  Prod.map (Knot.saddleTurn j) id '' (collarHomeo '' Knot.saddlePicture 2)

/-- The saddle is the zero set in the closed ball. -/
theorem mem_examplePiece (j : ZMod 3) (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    x ∈ examplePiece j ↔
      x.2 ∈ Icc (0 : ℝ) 1 ∧ ‖x.1‖ ≤ 1 ∧ turnEquation j (x.2, x.1) = 0 := by
  rw [examplePiece, image_collarHomeo_saddlePicture]
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, id_eq, turnEquation, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.symm_apply_apply]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((Knot.saddleTurn j).symm x.1, x.2), ⟨h1, by simpa using h2, h3⟩, by simp⟩

/-- The saddle in the ball is the model of the saddle, moved by a homeomorphism that keeps the time
and the points outside the open ball. -/
theorem exists_homeomorph_image_saddlePicture (j : ZMod 3) :
    ∃ H : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ),
      (∀ q, (H q).2 = q.2) ∧ (∀ q, 1 ≤ ‖q.1‖ → H q = q) ∧
        H '' Knot.saddlePicture j = examplePiece j := by
  set T := (Knot.saddleTurn j).toHomeomorph.prodCongr (Homeomorph.refl ℝ) with hT
  refine ⟨T.symm.trans (collarHomeo.trans T),
    fun q => collarHomeo_snd ((Knot.saddleTurn j).symm q.1, q.2), fun q hq => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, collarHomeo_of_one_le
      (x := T.symm q) ((hq.trans_eq ((Knot.saddleTurn j).symm.norm_map q.1).symm :)),
      T.apply_symm_apply]
  · rw [Knot.saddlePicture_eq_turn, examplePiece, image_image, image_image]
    simp [T, Prod.map]

/-- The surface of a downward edge is an edge cobordism. -/
theorem isEdgeCobordism_exampleSlab {n : (Fin 1 → ZMod 3) → ℕ}
    {K : ∀ w, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n w)}
    (hK : ∀ w, (K w).carrier = exampleSet (w 0)) {v u : Fin 1 → ZMod 3} (h : v 0 = u 0 + 1) :
    Knot.IsEdgeCobordism (Manifold.Orientation.euclidean 3) K (fun _ : Fin 1 => id) v u
      (exampleSlab (v 0)) := by
  have hset : {i : Fin 1 | v i = u i + 1} = {0} := by
    ext i
    simp [Subsingleton.elim i 0, h]
  refine ⟨isCubeOfResolutionsWith_exampleSet hK,
    fun i => Or.inr (by rw [Subsingleton.elim i 0, h]), ?_, ?_, ?_, fun i _ => ?_,
    isSlabSurface_exampleSlab _⟩
  · ext p
    simp [exampleSlab, hK, mem_exampleSurface_of_le (v 0) (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  · ext p
    simp [exampleSlab, hK,
      mem_exampleSurface_of_ge (u 0 + 1) (by norm_num : (7 / 8 : ℝ) ≤ 1), h]
  · ext ⟨p, t⟩
    simp only [hset, mem_singleton_iff, iUnion_iUnion_eq_left, image_id, Set.mem_sdiff, mem_prod,
      mem_univ, and_true, mem_closedBall_zero_iff, hK, exampleSlab, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht, hx⟩, hn⟩
      exact ⟨⟨Or.inr (hx.resolve_left fun h' => hn h'.1).2, hn⟩, ht⟩
    · rintro ⟨⟨hp, hn⟩, ht⟩
      exact ⟨⟨ht, Or.inr ⟨mem_univ _, ((Set.ext_iff.1 (exampleSet_diff_closedBall _) p).1
        ⟨hp, by rwa [mem_closedBall_zero_iff]⟩).1⟩⟩, hn⟩
  · rw [Subsingleton.elim i 0]
    obtain ⟨H, h1, h2, e⟩ := exists_homeomorph_image_saddlePicture (v 0)
    refine ⟨H, h1, h2, ?_⟩
    rw [e, Prod.map_id, image_id, image_id]
    ext ⟨p, t⟩
    simp only [mem_inter_iff, mem_prod, mem_closedBall_zero_iff, mem_univ, and_true,
      mem_examplePiece, exampleSlab, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht, hx⟩, hn⟩
      exact ⟨ht, hn,
        (mem_exampleSurface_iff_inner _ (by dsimp only; nlinarith [norm_nonneg p])).1 hx⟩
    · rintro ⟨ht, hn, he⟩
      exact ⟨⟨ht, Or.inl ⟨hn, he⟩⟩, hn⟩

end InstantonFloer.CubeExample
