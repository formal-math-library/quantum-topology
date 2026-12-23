/-
A knot with Alexander polynomial one reduced to the search for tubes on a pushed Seifert surface.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressPlanar
import Canon.Lemmas.Knot.AlexanderOne.Proofs.CompressCut
import Canon.Lemmas.Knot.AlexanderOne.PushSeifert
import Canon.Lemmas.Knot.AlexanderOne.SeifertData
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CutCurves
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CutModel
import Canon.Lemmas.Surface.PairedCurves.StandardComplement

/-!
# Compression data of a knot with Alexander polynomial one

A knot with Alexander polynomial one is, after a rotation, a knot of `ℝ³` with a Seifert surface
`F` that is the cut standard surface by a chart carrying the ovals to curves `a i` and the rims
to curves `b i` with linking matrix `W`: zero on the ovals, even on the diagonal of the rims and
with `det (T W₂₁ - W₁₂ᵀ)` a unit.  Pushed into the ball, to a constant depth near these curves,
`F` is a proper surface with infinite cyclic group.  Disjoint tubes of the pushed surface around
the pushed `a i` with null-homotopic meridians give a slice disc of the knot with group `ℤ`.

## Main definitions

* `Knot.AlexanderOne.CutData`: the data.

## Main results

* `Knot.AlexanderOne.exists_cutData`: they exist.
* `Knot.AlexanderOne.CutData.exists_sliceDisc_of_tubes`: tubes give the slice disc.
-/

open scoped Manifold ContDiff Matrix Topology LaurentPolynomial
open Set Metric Function LaurentPolynomial TopManifold
open TopManifold.Compression (Coords IsTube)
open Surface (StandardCut.carrier standardPairs)

noncomputable section

namespace FurtherProofs.UpsilonSplit.Surface

open _root_.Surface

/-- The rims and ovals lie on the cut surface. -/
theorem standardPairs_mem_carrier {g : ℕ} (x : Fin g ⊕ Fin g) (z : Circle) :
    (standardPairs g x z : EuclideanSpace ℝ (Fin 3)) ∈ StandardCut.carrier g :=
  ⟨(standardPairs g x z).2, (standardPairs_zero_lt x z).le.trans (StandardCut.lt_level g).le⟩

/-- The core of the cut surface: the part beside the cap, with all rims and ovals. -/
def cutCore (g : ℕ) : Set (StandardCut.carrier g) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 - 9 * StandardCut.param g ^ 2}

/-- The bands of meridians lie in the core. -/
theorem meridianPoint_mem_cutCore {g : ℕ} (k : Fin g) (t : ℝ) {w : ℝ}
    (hw : |w| ≤ StandardSolid.bandWidth g) :
    (⟨StandardSolid.meridianPoint k t w, StandardSolid.meridianPoint_mem k t hw⟩ :
      StandardCut.carrier g) ∈ cutCore g := by
  show holeCentre g k + w ≤ 1 - 9 * StandardCut.param g ^ 2
  have h : holeCentre g k + holeRadius g < 1 - 9 * StandardCut.param g ^ 2 :=
    StandardCut.centre_add_radius_lt k
  unfold StandardSolid.bandWidth at hw
  linarith [(abs_le.1 hw).2, holeRadius_pos k]

end FurtherProofs.UpsilonSplit.Surface

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The data for compressing the pushed Seifert surface of the knot `K`. -/
structure CutData (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) where
  /-- The knot of Euclidean space. -/
  knot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1
  /-- The rotation that carries `K` to it. -/
  rotation : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)
  /-- The rotated knot is the image of the knot of Euclidean space. -/
  rotate_eq : K.rotate rotation = knot.toSphere
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The Seifert surface. -/
  surface : Set (EuclideanSpace ℝ (Fin 3))
  /-- Its positive unit normal. -/
  normal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- It is a Seifert surface. -/
  isSeifert : IsSeifertSurface knot surface
  /-- Its type. -/
  isOfType : Surface.IsOfType surface genus 1 0
  /-- The normal orients it. -/
  isOriented : IsSeifertMatrix.IsOrientedSurface knot surface normal
  /-- The surface as the cut standard surface. -/
  chart : StandardCut.carrier genus ≃ₜ surface
  /-- The chart carries the cut onto the knot. -/
  chart_mem_knot : ∀ x : StandardCut.carrier genus,
    (chart x : EuclideanSpace ℝ (Fin 3)) ∈ knot.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level genus
  /-- The bands around the ovals, parametrised by angle and width. -/
  band : Fin genus → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The bands are the images of the bands of meridians, smoothly immersed off the knot. -/
  band_spec : ∀ k t w (hw : |w| < Surface.StandardSolid.bandWidth genus),
    band k (t, w) = chart ⟨Surface.StandardSolid.meridianPoint k t w,
      Surface.StandardSolid.meridianPoint_mem k t hw.le⟩ ∧
    ContDiffAt ℝ ∞ (band k) (t, w) ∧ Injective (fderiv ℝ (band k) (t, w)) ∧
    band k (t, w) ∉ knot.carrier
  /-- The duals `inl i` and the curves `inr i` to be compressed. -/
  curve : Fin genus ⊕ Fin genus → C(Circle, EuclideanSpace ℝ (Fin 3))
  /-- They are paired curves. -/
  isPairedCurves : Surface.IsPairedCurves 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) curve
  /-- They lie on the surface off the knot. -/
  curve_mem : ∀ x z, curve x z ∈ surface \ knot.carrier
  /-- The curves to be compressed are the ovals. -/
  curve_inr : ∀ k z, curve (.inr k) z =
    chart ⟨_, Surface.standardPairs_mem_carrier (.inr k) z⟩
  /-- The curves run on the rims and ovals. -/
  range_curve : ∀ x, range (curve x) =
    range fun z => (chart ⟨_, Surface.standardPairs_mem_carrier x z⟩ : EuclideanSpace ℝ (Fin 3))
  /-- The linking matrix. -/
  linking : Matrix (Fin genus ⊕ Fin genus) (Fin genus ⊕ Fin genus) ℤ
  /-- It consists of the linking numbers with push-offs. -/
  linking_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
    curveLinkingNumber (fun t => curve x (Circle.exp t))
      (IsSeifertMatrix.pushOff normal ε fun t => curve y (Circle.exp t)) = linking x y
  /-- Its skew part is standard. -/
  linking_skew : linking - linkingᵀ = Matrix.fromBlocks 0 1 (-1) 0
  /-- It vanishes on the ovals. -/
  linking_inr : linking.toBlocks₂₂ = 0
  /-- It is even on the diagonal of the rims. -/
  linking_even : ∀ i, Even (linking (.inl i) (.inl i))
  /-- The Alexander determinant is a unit. -/
  linking_unit : IsUnit
    ((T 1 : ℤ[T;T⁻¹]) • linking.toBlocks₂₁.map C - linking.toBlocks₁₂ᵀ.map C).det
  /-- The depth of the push. -/
  depth : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ
  /-- The collar of the surface in the sphere. -/
  collar : ↥(stereoInv '' surface \ knot.toSphere.carrier) × ℝ →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The depth near the core. -/
  level : ℝ
  /-- It is positive. -/
  level_pos : 0 < level
  /-- It is less than the radius. -/
  level_lt_one : level < 1
  /-- The depth is a depth. -/
  isPushDepth : IsPushDepth (stereoInv '' surface) knot.toSphere.carrier depth
  /-- The collar is a collar. -/
  isSideCollar : IsSideCollar (stereoInv '' surface) knot.toSphere.carrier collar
  /-- The pushed surface is proper and locally flat. -/
  isProper : IsProperSubmanifold 4 2 (pushedSurface (stereoInv '' surface) depth)
  /-- Near the core the depth is constant. -/
  depth_eq : ∃ O, IsOpen O ∧ Subtype.val '' (chart '' Surface.cutCore genus) ⊆ O ∧
    ∀ x ∈ surface ∩ O, depth (stereoInv x) = level
  /-- The depth is at most the constant. -/
  depth_le : ∀ x ∈ surface, depth (stereoInv x) ≤ level
  /-- The collar runs along the normal. -/
  collar_eq : ∀ (b : ↥(stereoInv '' surface \ knot.toSphere.carrier)) (s : ℝ),
    ∃ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), x ∈ surface \ knot.carrier ∧ stereoInv x = b.1 ∧
      (0 < r ↔ 0 < s) ∧ (r = 0 ↔ s = 0) ∧ collar (b, s) = stereoInv (x + r • normal x)

/-- **Compression data exist** for every knot with Alexander polynomial one. -/
theorem exists_cutData (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹])) :
    Nonempty (CutData K) := by
  obtain ⟨k, A, g, F, ν, S, hrot, -, hF, hg, hor, hon, hS1, hunit⟩ :=
    exists_seifert_data_of_isAlexanderPolynomial_one K hK
  obtain ⟨cs, hm, hsd, hinj, hbd, j, c, W, hj, hje, hjd, hjr, hjb, hinr, hrange, hpair, hoff,
    hlk, hskew, h22, heven, hu⟩ := exists_cutCurves_of_isUnit_det hor hg hon hS1 hunit
  let _ := cs
  have : IsManifold (𝓡∂ 2) ∞ F := hm
  obtain ⟨e, σ, hje', hknot, hσ⟩ := exists_bands_standardCut hsd hinj hbd hj hje hjd hjr hjb
  have hj_eq : ∀ (x : StandardCut.carrier g) (p : F),
      ((e x : F) : EuclideanSpace ℝ (Fin 3)) = p ↔
        (x : EuclideanSpace ℝ (Fin 3)) = j p := fun x p => by
    rw [Subtype.coe_inj, ← hje' x, Subtype.coe_inj, hje.injective.eq_iff]
  obtain ⟨-, -, -, hν, hνu, hνo⟩ := id hor
  have hcompact : IsCompact (Surface.cutCore g) := by
    have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
    have : CompactSpace (StandardCut.carrier g) := e.symm.compactSpace
    exact (isClosed_le (by fun_prop) continuous_const).isCompact
  have hcore : Subtype.val '' (e '' Surface.cutCore g) ⊆ F \ k.carrier := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(e x).2, fun h => ?_⟩
    have : (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 - 9 * Surface.StandardCut.param g ^ 2 := hx
    linarith [(hknot x).1 h, Surface.StandardCut.lt_level g]
  obtain ⟨d, Φ, c₀, hc₀, hc₁, hd, hΦ, hP, hdA, hdle, hΦν⟩ := exists_push_data hF hν hνu
    (fun γ w h1 h2 => (hνo γ w h1 h2).1)
    ((hcompact.image e.continuous).image continuous_subtype_val) hcore
  exact ⟨{
    knot := k
    rotation := A
    rotate_eq := hrot
    genus := g
    surface := F
    normal := ν
    isSeifert := hF
    isOfType := hg
    isOriented := hor
    chart := e
    chart_mem_knot := hknot
    band := σ
    band_spec := hσ
    curve := fun x => (⟨Subtype.val, continuous_subtype_val⟩ :
      C(F, EuclideanSpace ℝ (Fin 3))).comp (c x)
    isPairedCurves := hpair
    curve_mem := fun x z => ⟨(c x z).2, hoff x z⟩
    curve_inr := fun k z => ((hj_eq _ _).2 (congrArg Subtype.val (hinr k z)).symm).symm
    range_curve := fun x => by
      ext q
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := (hrange x).subset (mem_image_of_mem j (mem_range_self z))
        exact ⟨w, (hj_eq _ _).2 (congrArg Subtype.val hw)⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨p, ⟨z, rfl⟩, hp⟩ := (hrange x).superset (mem_range_self w)
        exact ⟨z, ((hj_eq _ _).2 (congrArg Subtype.val hp).symm).symm⟩
    linking := W
    linking_spec := hlk
    linking_skew := hskew
    linking_inr := h22
    linking_even := heven
    linking_unit := hu
    depth := d
    collar := Φ
    level := c₀
    level_pos := hc₀
    level_lt_one := hc₁
    isPushDepth := hd
    isSideCollar := hΦ
    isProper := hP
    depth_eq := hdA
    depth_le := hdle
    collar_eq := hΦν }⟩

namespace CutData

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)

/-- The pushed surface. -/
def pushed : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  pushedSurface (stereoInv '' D.surface) D.depth

/-- The pushed surface as the image of the cut standard surface. -/
def param (x : StandardCut.carrier D.genus) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  pushMap D.isPushDepth ⟨stereoInv (D.chart x), mem_image_of_mem _ (D.chart x).2⟩

/-- The parametrisation is continuous. -/
theorem continuous_param : Continuous D.param :=
  (continuous_pushMap D.isPushDepth).comp
    ((continuous_stereoInv.comp (continuous_subtype_val.comp D.chart.continuous)).subtype_mk _)

/-- The parametrisation is injective. -/
theorem injective_param : Injective D.param := fun _ _ h =>
  D.chart.injective (Subtype.ext (stereoInv_injective
    (congrArg Subtype.val (injective_pushMap D.isPushDepth h))))

/-- The image of a part of the cut standard surface. -/
theorem image_param (S : Set (StandardCut.carrier D.genus)) :
    D.param '' S = pushedSurface (stereoInv '' (Subtype.val '' (D.chart '' S))) D.depth := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hx)), rfl⟩
  · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, hp⟩
    exact ⟨x, hx, Subtype.ext hp.symm⟩

/-- The whole cut standard surface goes onto the pushed surface. -/
theorem range_param : range D.param = D.pushed := by
  rw [← image_univ, D.image_param, image_univ, D.chart.surjective.range_eq, image_univ,
    Subtype.range_coe]
  rfl

/-- The depth on the bands is the constant. -/
theorem depth_band (k : Fin D.genus) (t : ℝ) {w : ℝ}
    (hw : |w| < Surface.StandardSolid.bandWidth D.genus) :
    D.depth (stereoInv (D.band k (t, w))) = D.level := by
  obtain ⟨O, -, hO, hd⟩ := D.depth_eq
  rw [(D.band_spec k t w hw).1]
  exact hd _ ⟨(D.chart _).2, hO (mem_image_of_mem _
    (mem_image_of_mem _ (Surface.meridianPoint_mem_cutCore k t hw.le)))⟩

/-- The depth on the curves is the constant. -/
theorem depth_curve (x : Fin D.genus ⊕ Fin D.genus) (z : Circle) :
    D.depth (stereoInv (D.curve x z)) = D.level := by
  obtain ⟨O, -, hO, hd⟩ := D.depth_eq
  obtain ⟨w, hw⟩ : D.curve x z ∈ range fun z =>
      (D.chart ⟨_, Surface.standardPairs_mem_carrier x z⟩ : EuclideanSpace ℝ (Fin 3)) :=
    D.range_curve x ▸ mem_range_self z
  rw [← hw]
  exact hd _ ⟨(D.chart _).2, hO (mem_image_of_mem _ (mem_image_of_mem _
    (Surface.standardPairs_zero_lt x w).le))⟩

/-- The complement of the pushed surface is path connected. -/
theorem isPathConnected_compl_pushed : IsPathConnected D.pushedᶜ :=
  isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_pushedSurface_compl D.isPushDepth D.isSideCollar)

/-- The complement of the pushed surface has infinite cyclic group. -/
theorem nonempty_mulEquiv_int (x : ↥(D.pushedᶜ)) :
    Nonempty (FundamentalGroup ↥(D.pushedᶜ) x ≃* Multiplicative ℤ) :=
  nonempty_mulEquiv_int_pushedSurface D.isPushDepth D.isSideCollar
    (isCompact_stereoInv_image D.isSeifert) (isPathConnected_stereoInv_image_diff D.isSeifert) x

/-- The pushed surface has the type of the Seifert surface. -/
theorem isOfType_pushed : Surface.IsOfType D.pushed D.genus 1 0 := by
  obtain ⟨e, -⟩ := nonempty_homeomorph_pushedSurface D.isPushDepth
    (isCompact_stereoInv_image D.isSeifert)
  exact D.isOfType.of_homeomorph
    ((isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _).trans e)

/-- The pushed surface meets the sphere in the rotated knot. -/
theorem pushed_inter_boundary :
    D.pushed ∩ TopManifold.boundary 4 (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ (K.rotate D.rotation).carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
  rw [boundary_closedBall, D.rotate_eq, ← setOf_norm_eq_one_pushedSurface D.isPushDepth]
  rfl

/-- **Tubes give the slice disc.**  Disjoint tubes of the pushed surface whose core circles are
the pushed curves `inr i` and whose meridians are null-homotopic away from the surface and the
core discs give a slice disc of the knot with infinite cyclic complement. -/
theorem exists_sliceDisc_of_tubes
    (e : Fin D.genus → OpenPartialHomeomorph Coords (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (he : ∀ i, IsTube (e i) D.pushed)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hcore : ∀ i, e i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
      pushedSurface (stereoInv '' range (D.curve (.inr i))) D.depth)
    (hm : ∀ i, ∃ m : C(Circle,
        ((D.pushed ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))),
      (∀ z : Circle, (m z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        e i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m.Nullhomotopic) :
    ∃ Δ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc Δ {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Δᶜ ∧
        ∀ x : ↥Δᶜ, Nonempty (FundamentalGroup ↥Δᶜ x ≃* Multiplicative ℤ) := by
  have hoval : ∀ i : Fin D.genus, e i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
      D.param '' (Subtype.val ⁻¹' range (Surface.ovalPoint i)) := fun i => by
    rw [hcore, D.image_param, D.range_curve]
    refine congrArg (fun S => pushedSurface (stereoInv '' S) D.depth) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (show (⟨_, Surface.standardPairs_mem_carrier
        (.inr i) z⟩ : StandardCut.carrier D.genus) ∈ _ from ⟨z, rfl⟩))
    · rintro _ ⟨_, ⟨⟨x, hx⟩, ⟨z, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hconn : IsConnected (D.pushed \ ⋃ i, e i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))) := by
    simp_rw [hoval]
    rw [← D.range_param, ← image_univ, ← image_iUnion, ← image_sdiff D.injective_param,
      ← preimage_iUnion, ← compl_eq_univ_sdiff, ← preimage_compl]
    refine (IsPathConnected.image ?_ D.continuous_param).isConnected
    refine Topology.IsInducing.subtypeVal.isPathConnected_iff.2 ?_
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
    exact Surface.isPathConnected_carrier_diff_ovals D.genus
  obtain ⟨Δ, hΔ, hpc, hπ⟩ := Compression.exists_sliceDisc_pi_one_int_of_planar e D.isProper he hd
    D.isPathConnected_compl_pushed D.nonempty_mulEquiv_int hm
    (Compression.isOfType_diff_bands he hd D.isOfType_pushed hconn)
  exact exists_sliceDisc_pi_one_int_of_rotate K D.rotation
    ⟨Δ, D.pushed_inter_boundary ▸ hΔ, hpc, hπ⟩

end CutData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne
