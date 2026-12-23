/-
Lemmas only: vectors for the comparison where the children's height is not positive in the piece.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarShare
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegular
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.MixedPoints
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.CutAlgebra

/-!
# Vectors in the zone between the piece and the children

Near a point let a piece have the height of an old sector, less fifteen sixteenths, and a multiple
of its sign share as suture function, and let the point be inside the piece.  Off the slab the
octants of the old sector form one new sector.  If its indicator is at most fifteen sixteenths,
one vector keeps it, moves the height of the piece against the imaginary part of the sheet, and
raises the suture function of the cut over the gauge and a sign with a large multiple of the
height.  If the old sector is in the slab there is a vector of positive slope that raises the
suture function of the cut.

## Main results

* `FloerLinks.Lattice.Layout.sameSector_split_iff`: the new sectors.
* `FloerLinks.Detection.cutSign_slope_eq`: the suture function of the cut over the gauge.
* `FloerLinks.Lattice.abs_fderiv_signShare_magnified_le`: the share against the indicator.
* `FloerLinks.Lattice.exists_zone_vector`, `FloerLinks.Lattice.exists_slab_vector`.
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- **The suture function of a cut over the gauge**, differentiated: with `φ = c + i Y` on the
circle its derivative times the squared gauge is the gauge times `G dT - Y dH + H (c dY - Y dc)`. -/
theorem cutSign_slope_eq (hφ : P.IsSheet φ) {x : N} (hH : 0 < P.height x)
    (v : TangentSpace (𝓡 3) x) :
    Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x v -
        P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x v =
      Piece.cutGauge φ x * (Piece.cutGauge φ x * mvfderiv (𝓡 3) P.sign x v -
        (φ x).im * mvfderiv (𝓡 3) P.height x v +
        P.height x * ((φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).im) x v -
          (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).re) x v)) := by
  obtain ⟨hcd, hone, hg⟩ := circle_identities hφ hH
  obtain ⟨hcy, hdG⟩ := hcd v
  rw [(cut_deriv hφ 0 x v).2, show P.cutSign φ x =
    Piece.cutGauge φ x * P.sign x - P.height x * (φ x).im from rfl]
  set G := Piece.cutGauge φ x
  set H := P.height x
  set c := (φ x).re
  set Y := (φ x).im
  set dc := mvfderiv (𝓡 3) (fun z => (φ z).re) x v
  set dY := mvfderiv (𝓡 3) (fun z => (φ z).im) x v
  linear_combination (H * Y) * hdG - H * (dY + c * dY - Y * dc) * hg +
    2 * H * dY * hone - 2 * H * Y * hcy

end FloerLinks.Detection

namespace FloerLinks.Lattice

open FloerLinks.Detection

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {K : ℕ} {κ : ℝ}
  {y : Space}

/-- **The new sectors:** the octants of an old sector on one side of the slab's edge. -/
theorem Layout.sameSector_split_iff {v : Vertex} {o a : Octant} (hM : 0 < M)
    (hacute : IsAcuteAt (L.refined M).sheets v)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hstill : L.IsStillAt M slab v) :
    SameSector (L.split M slab above).sheets v o a ↔
      SameSector (L.refined M).sheets v o a ∧ (octantCube v a ∈ slab ↔ octantCube v o ∈ slab) := by
  classical
  rw [(isTameColouring_split hM hacute hunate hstill).sameSector_iff
    (isSplitAt_split L M slab above v)]
  exact and_congr_right fun _ => decide_eq_decide

/-- An axis off the coarse planes, with two others, makes a planar sector. -/
theorem Layout.isPlanarAt_refined {v : Vertex} {o : Octant} {A B C : Plane} (hM : 0 < M)
    (hC : ¬OnCoarse M v C) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    IsPlanarAt (L.refined M).sheets (L.refined M).neg v o A B C where
  ne := hAB
  neA := hAC
  neB := hBC
  free a ha := ((isFlatAlong_refined hM hC) a ha).1
  sign a r ha _ := by
    refine ⟨fun h => ?_, (isFlatAlong_refined hM hC).isNegFace ha⟩
    have := (isFlatAlong_refined hM hC).isNegFace
      (ha.trans (SameSector.flip ((isFlatAlong_refined hM hC) a ha).1)) h
    rwa [Octant.flip_flip] at this

/-- In a sector with old and added faces some axis is off the coarse planes. -/
theorem exists_not_onCoarse_of_lt {v : Vertex} {o : Octant} (hM : 0 < M)
    (hstill : L.IsStillAt M slab v) {p : ℝ × ℝ × ℝ}
    (h₀ : 0 < sectorFun (L.refined M).sheets v o p) (h₁ : sectorFun (L.refined M).sheets v o p < 1)
    (hlt : sectorFun (L.split M slab above).sheets v o p < sectorFun (L.refined M).sheets v o p) :
    ∃ C, ¬OnCoarse M v C := by
  by_contra! hall
  obtain ⟨b, s, hb, hbs, -, -⟩ := exists_weighted_exit h₀ h₁
  refine hlt.not_ge (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => mem_sector.2 ?_)
    fun a _ _ => octantWeight_nonneg v a p)
  have hS := mem_sector.1 ha
  clear ha
  induction hS with
  | refl => exact .refl
  | @tail x z hx hxz ih =>
    obtain ⟨r, hr, rfl⟩ := hxz
    exact ih.trans (SameSector.flip fun he =>
      Layout.not_onCoarse_of_added hM hstill hb hbs hx he hr (hall r))

/-- **The share against the indicator.**  On an axis that the sector reaches or that leaves the
coarse planes, in a sector with an axis off the coarse planes, the magnified sign share is at most
twice as steep as the indicator. -/
theorem abs_fderiv_signShare_magnified_le (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    {v : Vertex} {o : Octant} {C₀ : Plane} (hC₀ : ¬OnCoarse M v C₀) {r : Plane}
    (hr : IsReached (L.refined M).sheets v o r ∨ ¬OnCoarse M v r) {z : Space}
    (hz : ∀ s, s ≠ r → z (axisIndex s) = 0) (c : ℝ) :
    |fderiv ℝ (fun w => c * signShare (L.refined M).sheets (L.refined M).neg v o
        (magnified K κ v w)) y z| ≤
      2 * |c| * |fderiv ℝ (sectorValue K κ (L.refined M).sheets v o) y z| := by
  set S := (L.refined M).sheets
  set p := magnified K κ v y
  have hacr : IsAcuteAt S v := (hac _).refine hM (Layout.mem_refined hM)
  obtain ⟨T, hT, hd⟩ := exists_hasFDerivAt_magnified (N := K) (κ := κ) v y
  have hs := ((contDiff_signShare (sheets := S) (neg := (L.refined M).neg) (v := v)
    (o := o)).differentiable (by simp) p).hasFDerivAt.comp y hd
  have hder : fderiv ℝ (fun w => c * signShare S (L.refined M).neg v o (magnified K κ v w)) y z =
      c * fderiv ℝ (signShare S (L.refined M).neg v o) p (κ⁻¹ • latticeCoords K z) := by
    rw [show fderiv ℝ (fun w => c * signShare S (L.refined M).neg v o (magnified K κ v w)) y = _
      from (hs.const_mul c).fderiv, smul_apply, ContinuousLinearMap.comp_apply, hT, smul_eq_mul]
  rw [hder, fderiv_sectorValue, abs_mul]
  set e := κ⁻¹ • latticeCoords K z
  have he : ∀ s, s ≠ r → pointCoord s e = 0 := fun s hs => by
    rw [show pointCoord s e = κ⁻¹ * pointCoord s (latticeCoords K z) by cases s <;> rfl,
      pointCoord_latticeCoords, hz s hs, zero_mul, mul_zero]
  rw [show 2 * |c| * |fderiv ℝ (sectorFun S v o) p e| =
    |c| * (2 * |fderiv ℝ (sectorFun S v o) p e|) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  obtain ⟨B, hBr, hB⟩ : ∃ B, B ≠ r ∧ (¬OnCoarse M v r ∨ B ≠ C₀) := by
    by_cases h : OnCoarse M v r
    · obtain ⟨B, hB⟩ := exists_plane_ne r C₀
      exact ⟨B, hB.1.symm, .inr hB.2.symm⟩
    · obtain ⟨B, hB⟩ := exists_plane_ne r r
      exact ⟨B, hB.1.symm, .inl h⟩
  by_cases hrC : OnCoarse M v r
  · obtain ⟨a, ha, hex⟩ := hr.resolve_right (not_not.2 hrC)
    exact (Layout.isPlanarAt_refined (o := o) hM hC₀ hBr.symm (fun e => hC₀ (e ▸ hrC))
      (hB.resolve_left (not_not.2 hrC))).abs_fderiv_signShare_le hacr he (.inl ⟨a, ha, hex⟩)
  · -- nothing changes along the axis
    obtain ⟨A, hA⟩ := exists_plane_ne r B
    obtain ⟨m⟩ :=
      (Layout.isPlanarAt_refined (o := o) (L := L) hM hrC hA.2.symm hA.1.symm hBr).exists_planeModel
        hacr
    rw [m.fderiv_signShare, he A hA.1.symm, he B hBr]
    simp

/-- In the zone a small imaginary part makes the gauge small against it. -/
theorem cutGauge_mul_le {c Y G k : ℝ} (hone : c ^ 2 + Y ^ 2 = 1) (hg : G = 2 - 2 * c) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hsmall : 8 * k * |Y| ≤ 1) : G * k ≤ |Y| / 4 := by
  have hG : G ≤ 2 * Y ^ 2 := by nlinarith
  calc G * k ≤ 2 * Y ^ 2 * k := mul_le_mul_of_nonneg_right hG hk
    _ = |Y| * (8 * k * |Y|) / 4 := by rw [← sq_abs Y]; ring
    _ ≤ |Y| * 1 / 4 := by gcongr
    _ = |Y| / 4 := by ring

variable {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The differentials in space of the height and the suture function of a piece given there. -/
theorem deriv_piece_of_eventuallyEq {F T : Space → ℝ} {a : ℝ}
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z => F z - a)
    (hsign : (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] T) (w : Space) :
    mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) (pushForward y w) = fderiv ℝ F y w ∧
      mvfderiv (𝓡 3) P.sign (Canon.toSphereThree y) (pushForward y w) = fderiv ℝ T y w := by
  rw [← fderiv_comp_toSphereThree P.isCompactSide.contMDiff,
    ← fderiv_comp_toSphereThree P.contMDiff_sign, hheight.fderiv_eq, hsign.fderiv_eq,
    fderiv_sub_const]
  exact ⟨rfl, rfl⟩

/-- **The vector where an octant off the slab is below.**  Here `x = toSphereThree y`, `o` is an
octant off the slab and the multiple `lam` has the sign of the imaginary part of the sheet. -/
theorem exists_zone_vector (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y)) (hφ : P.IsSheet φ) {o : Octant} {c lam : ℝ}
    (hH₀ : 0 < P.height (Canon.toSphereThree y)) (hH₁ : P.height (Canon.toSphereThree y) ≤ 1 / 32)
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) o z - 15 / 16)
    (hsign : (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) o
        (magnified K κ (vertexNear K y) z))
    (hu : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o y ≤ 15 / 16)
    (hre : 0 ≤ (φ (Canon.toSphereThree y)).re)
    (him : 16 * |c| * |(φ (Canon.toSphereThree y)).im| ≤ 1)
    (hlam : 2 * |c| < |lam|) (hlamY : 0 < lam * (φ (Canon.toSphereThree y)).im)
    (hmesh : ‖fderiv ℝ (fun z => φ (Canon.toSphereThree z)) y‖ * (κ / K) * 6336 ≤
      |(φ (Canon.toSphereThree y)).im| / 4) :
    ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o) y w = 0 ∧
      let x := Canon.toSphereThree y
      let W := pushForward y w
      0 < mvfderiv (𝓡 3) P.sign x W - lam * mvfderiv (𝓡 3) P.height x W ∧
        0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x W -
          P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x W ∧
        0 < 2 * (φ x).im ^ 2 * mvfderiv (𝓡 3) P.sign x W -
          (φ x).im * mvfderiv (𝓡 3) P.height x W * ((φ x).re + 2) := by
  set x := Canon.toSphereThree y with hx
  set v := vertexNear K y
  set U := sectorValue K κ (L.refined M).sheets v o
  set T : Space → ℝ := fun z =>
    c * signShare (L.refined M).sheets (L.refined M).neg v o (magnified K κ v z)
  set g : Space → ℂ := fun z => φ (Canon.toSphereThree z)
  obtain ⟨-, hone, hg⟩ := circle_identities hφ hH₀
  have hH : P.height x = U y - 15 / 16 := hheight.eq_of_nhds
  have hlt : sectorValue K κ (L.split M slab above).sheets v o y < U y := by linarith
  obtain ⟨C₀, hC₀⟩ := exists_not_onCoarse_of_lt (p := magnified K κ v y) hM hstill
    (show 0 < U y by linarith) (show U y < 1 by linarith) hlt
  have hgd : DifferentiableAt ℝ g y :=
    ((hφ.contMDiff.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
  -- the angle
  set Dθ : Space →L[ℝ] ℝ := (φ x).re • Complex.imCLM.comp (fderiv ℝ g y) -
    (φ x).im • Complex.reCLM.comp (fderiv ℝ g y)
  have hθ : ∀ w, Dθ w = (φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).im) x (pushForward y w) -
      (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).re) x (pushForward y w) := fun w => by
    rw [← fderiv_comp_toSphereThree (f := fun z => (φ z).im)
        (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff),
      ← fderiv_comp_toSphereThree (f := fun z => (φ z).re)
        (Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff)]
    have e₁ : fderiv ℝ (fun z => (φ (Canon.toSphereThree z)).im) y =
        Complex.imCLM.comp (fderiv ℝ g y) :=
      (Complex.imCLM.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv
    have e₂ : fderiv ℝ (fun z => (φ (Canon.toSphereThree z)).re) y =
        Complex.reCLM.comp (fderiv ℝ g y) :=
      (Complex.reCLM.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv
    rw [e₁, e₂]
    rfl
  have hθ' : ∀ w : Space, |Dθ w| ≤ 2 * ‖fderiv ℝ g y‖ * ∑ i, |w i| := fun w => by
    have hn : ‖w‖ ≤ ∑ i, |w i| := by
      calc ‖w‖ = ‖∑ i, w i • EuclideanSpace.single i (1 : ℝ)‖ := by
            congr 1; ext j; fin_cases j <;> simp [Fin.sum_univ_three]
        _ ≤ ∑ i, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ i, |w i| := by simp [norm_smul]
    have hre₁ : |(φ x).re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have him₁ : |(φ x).im| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hD : ‖fderiv ℝ g y w‖ ≤ ‖fderiv ℝ g y‖ * ∑ i, |w i| :=
      ((fderiv ℝ g y).le_opNorm w).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    calc |Dθ w| ≤ |(φ x).re| * |(fderiv ℝ g y w).im| + |(φ x).im| * |(fderiv ℝ g y w).re| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_sub _ _
      _ ≤ 1 * ‖fderiv ℝ g y w‖ + 1 * ‖fderiv ℝ g y w‖ := add_le_add
          (mul_le_mul hre₁ (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one)
          (mul_le_mul him₁ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one)
      _ ≤ _ := by linarith
  have hgauge := cutGauge_mul_le (k := 2 * |c|) hone hg hre (by positivity) (by linarith)
  obtain ⟨w, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆⟩ := exists_same_tangent hM hK hκ hac hac' hstill
    (o := o) (T := T) (C := 2 * |c|) (Dθ := Dθ) (B := 2 * ‖fderiv ℝ g y‖)
    hH hH₀.le hH₁ hu hlt
    (fun r hr z hz => abs_fderiv_signShare_magnified_le hM hac hC₀ hr hz c)
    hlam hlamY (Complex.normSq_nonneg _) hgauge hθ' (by linarith)
  refine ⟨w, hw₁, hw₂, ?_⟩
  intro x W
  obtain ⟨hdH, hdT⟩ := deriv_piece_of_eventuallyEq hheight hsign w
  rw [hdH, hdT]
  have hG : 0 < Piece.cutGauge φ x := by
    rw [hg]
    nlinarith [mul_self_pos.2 (right_ne_zero_of_mul hlamY.ne')]
  refine ⟨hw₅, ?_, ?_⟩
  · rw [cutSign_slope_eq hφ hH₀, hdH, hdT, ← hθ w]
    exact mul_pos hG hw₆
  · have hY := right_ne_zero_of_mul hlamY.ne'
    refine slope_pos hre hY ?_ ?_ hw₄ (fun h => by rw [h, mul_zero] at hw₃; exact lt_irrefl _ hw₃)
    · nlinarith [mul_neg_iff.1 hw₃]
    · nlinarith [abs_nonneg c, abs_nonneg (φ x).im]

/-- **The vector where the old sector is in the slab.**  Let `Z` keep the height and the suture
function of the piece and raise the gauge at a zero of the suture function of the cut. -/
theorem exists_slab_vector (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w) (hK : 0 < K)
    (hκ : 0 < κ) (hφ : P.IsSheet φ) {o : Octant} {c : ℝ} {C₀ : Plane}
    (hC₀ : ¬OnCoarse M (vertexNear K y) C₀)
    (hH₀ : 0 < P.height (Canon.toSphereThree y)) (hH₁ : P.height (Canon.toSphereThree y) < 1 / 16)
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) o z - 15 / 16)
    (hsign : (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) o
        (magnified K κ (vertexNear K y) z))
    (hre : 0 ≤ (φ (Canon.toSphereThree y)).re)
    (him : 2 * |c| * |(φ (Canon.toSphereThree y)).im| < 1)
    (him₀ : (φ (Canon.toSphereThree y)).im ≠ 0)
    (hs : P.cutSign φ (Canon.toSphereThree y) = 0)
    {Z : TangentSpace (𝓡 3) (Canon.toSphereThree y)}
    (hZH : mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) Z = 0)
    (hZT : mvfderiv (𝓡 3) P.sign (Canon.toSphereThree y) Z = 0)
    (hZG : 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) (Canon.toSphereThree y) Z) :
    ∃ W, 0 < mvfderiv (𝓡 3) (P.cutSign φ) (Canon.toSphereThree y) W ∧
      0 < 2 * (φ (Canon.toSphereThree y)).im ^ 2 *
          mvfderiv (𝓡 3) P.sign (Canon.toSphereThree y) W -
        (φ (Canon.toSphereThree y)).im *
          mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) W *
            ((φ (Canon.toSphereThree y)).re + 2) := by
  revert Z
  set x := Canon.toSphereThree y
  intro Z hZH hZT hZG
  set v := vertexNear K y
  set U := sectorValue K κ (L.refined M).sheets v o
  set Y := (φ x).im
  obtain ⟨hcd, hone, hg⟩ := circle_identities hφ hH₀
  have hH : P.height x = U y - 15 / 16 := hheight.eq_of_nhds
  have hacr : IsAcuteAt (L.refined M).sheets v := (hac _).refine hM (Layout.mem_refined hM)
  -- an axis along which the height changes
  obtain ⟨r, hr⟩ : ∃ r, fderiv ℝ U y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 := by
    by_contra! hzero
    obtain ⟨d, hd⟩ := hacr.exists_direction o
    set z : Space := !₂[(d .xz : ℝ), (d .yz : ℝ), (d .xy : ℝ)]
    have hneg := fderiv_sectorValue_neg (y := y) (w := z) hK hκ hd (show 0 < U y by linarith)
      (show U y < 1 by linarith) fun q hq => by
        have h := mul_self_pos.2 (show (d q : ℝ) ≠ 0 by exact_mod_cast hq)
        cases q <;> simpa [z, axisIndex] using h
    rw [show z = (d .xz : ℝ) • EuclideanSpace.single (axisIndex .xz) (1 : ℝ) +
        (d .yz : ℝ) • EuclideanSpace.single (axisIndex .yz) (1 : ℝ) +
          (d .xy : ℝ) • EuclideanSpace.single (axisIndex .xy) (1 : ℝ) by
      ext i; fin_cases i <;> simp [z, axisIndex]] at hneg
    have h : ∀ q, fderiv ℝ (sectorValue K κ (L.refined M).sheets v o) y
        (EuclideanSpace.single (axisIndex q) 1) = 0 := hzero
    simp only [map_add, map_smul, h, smul_zero, add_zero, lt_self_iff_false] at hneg
  set e : Space := EuclideanSpace.single (axisIndex r) (1 : ℝ)
  have he : ∀ s, s ≠ r → e (axisIndex s) = 0 := fun s hs => by
    cases s <;> cases r <;> simp [e, axisIndex] at hs ⊢
  have hreach : IsReached (L.refined M).sheets v o r := by
    by_contra hfree
    refine hr ?_
    rw [fderiv_sectorValue]
    refine fderiv_sectorFun_eq_zero_of_free hacr fun s hs => ?_
    rw [show pointCoord s (κ⁻¹ • latticeCoords K e) = κ⁻¹ * pointCoord s (latticeCoords K e) by
      cases s <;> rfl, pointCoord_latticeCoords, he s fun e => hfree (e ▸ hs), zero_mul, mul_zero]
  set w : Space := (-(Y * fderiv ℝ U y e)) • e
  have hw : ∀ s, s ≠ r → w (axisIndex s) = 0 := fun s hs => by simp [w, he s hs]
  obtain ⟨hdH, hdT⟩ := deriv_piece_of_eventuallyEq hheight hsign w
  have hb : |mvfderiv (𝓡 3) P.sign x (pushForward y w)| ≤
      2 * |c| * |mvfderiv (𝓡 3) P.height x (pushForward y w)| := by
    rw [hdH, hdT]
    exact abs_fderiv_signShare_magnified_le hM hac hC₀ (.inl hreach) hw c
  have ha : Y * mvfderiv (𝓡 3) P.height x (pushForward y w) =
      -((Y * fderiv ℝ U y e) * (Y * fderiv ℝ U y e)) := by
    rw [hdH, map_smul, smul_eq_mul]
    ring
  have hslope := slope_pos (C := 2 * |c|) hre him₀ (ha ▸ neg_nonpos.2 (mul_self_nonneg _))
    (by linarith) hb fun h => by
      rw [h, mul_zero] at ha
      exact (mul_self_pos.2 (mul_ne_zero him₀ hr)).ne' (neg_eq_zero.1 ha.symm)
  clear_value w
  -- the gauge vector corrects the suture function of the cut
  have hC : mvfderiv (𝓡 3) (P.cutSign φ) x Z ≠ 0 := fun hZ => by
    obtain ⟨hcy, hdG⟩ := hcd Z
    have hc1 : (φ x).re < 1 := by nlinarith [mul_self_pos.2 him₀]
    have h := cutSign_slope_eq hφ hH₀ Z
    rw [hZ, hs, hZH, hZT, mul_zero, mul_zero, zero_mul, sub_zero, zero_add] at h
    have hθ : (φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).im) x Z -
        Y * mvfderiv (𝓡 3) (fun z => (φ z).re) x Z = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left
        (by rw [hg]; linarith))).resolve_left hH₀.ne'
    have hdY : mvfderiv (𝓡 3) (fun z => (φ z).im) x Z = 0 := by
      linear_combination (φ x).re * hθ + Y * hcy - mvfderiv (𝓡 3) (fun z => (φ z).im) x Z * hone
    rw [hdY, mul_zero, zero_sub, neg_eq_zero] at hθ
    rw [hdG, (mul_eq_zero.1 hθ).resolve_left him₀, mul_zero] at hZG
    exact lt_irrefl _ hZG
  refine ⟨pushForward y w + ((1 - mvfderiv (𝓡 3) (P.cutSign φ) x (pushForward y w)) /
    mvfderiv (𝓡 3) (P.cutSign φ) x Z) • Z, ?_, ?_⟩
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hC]
    norm_num
  · rw [map_add, map_add, map_smul, map_smul, hZH, hZT, smul_zero, add_zero, add_zero]
    exact hslope

end FloerLinks.Lattice

end
