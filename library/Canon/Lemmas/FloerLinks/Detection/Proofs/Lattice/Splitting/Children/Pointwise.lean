/-
Lemmas only: the pointwise conditions of the children's comparison from facts in space.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignField
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Signs
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Zone

/-!
# The pointwise conditions of the comparison

At a point of space let the piece be given near it by the old indicator and a multiple of the sign
share, let the slab be admissible at the nearest vertex, and let the sheet near the slab have
positive real part and small imaginary part, away from zero with the sign of the side where a cube
is off the slab.  Then the comparison has its vectors where the children's height is not positive
in the piece, and a sign that is the suture function less a large multiple of the height has the
signs of the new faces and grows with the suture function of the cut where it opposes it.

## Main results

* `FloerLinks.Lattice.exists_zone_frame`: the vectors of the zone.
* `FloerLinks.Lattice.exists_same_frame`: the sign grows with the suture function of the cut.
* `FloerLinks.Lattice.sign_of_isPureAt_split`: its signs.
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {K : ℕ} {κ : ℝ}
  {y : Space}

/-- Where a new sector off the slab has lost, its old sector sees the slab. -/
theorem exists_slab_of_lt {v : Vertex} {b : Octant} {p : ℝ × ℝ × ℝ} (hM : 0 < M)
    (hacute : IsAcuteAt (L.refined M).sheets v)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hstill : L.IsStillAt M slab v) (hb : octantCube v b ∉ slab)
    (hlt : sectorFun (L.split M slab above).sheets v b p <
      sectorFun (L.refined M).sheets v b p) :
    ∃ a, SameSector (L.refined M).sheets v b a ∧ octantCube v a ∈ slab := by
  by_contra! hall
  refine hlt.not_ge (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => mem_sector.2 ?_)
    fun a _ _ => octantWeight_nonneg v a p)
  exact (Layout.sameSector_split_iff hM hacute hunate hstill).2
    ⟨mem_sector.1 ha, iff_of_false (hall a (mem_sector.1 ha)) hb⟩

/-- Where all weighted faces of a sector that is not full have one sign, so has its share. -/
theorem signShare_sign_of_isPureAt {L : Layout} {b : Bool}
    (h₀ : 0 < sectorValue K κ L.sheets (vertexNear K y) (octantOf K y) y)
    (h₁ : sectorValue K κ L.sheets (vertexNear K y) (octantOf K y) y < 1)
    (hpure : IsPureAt K κ L y b) :
    let T := signShare L.sheets L.neg (vertexNear K y) (octantOf K y)
      (magnified K κ (vertexNear K y) y)
    if b = true then T < 0 else 0 < T := by
  classical
  set v := vertexNear K y
  set p := magnified K κ v y
  intro T
  have hsign : ∀ f ∈ sectorFaces L.sheets v (octantOf K y),
      faceUnit L.sheets L.neg v f.1 f.2 * faceWeight v f.1 f.2 p =
        (if b = true then -1 else 1) * faceWeight v f.1 f.2 p := fun ⟨a, r⟩ hf => by
    rcases eq_or_ne (faceWeight v a r p) 0 with h | h
    · rw [h, mul_zero, mul_zero]
    · obtain ⟨ha, he⟩ := mem_sectorFaces.1 hf
      obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 h
      have := hpure a r ha he hw hw'
      rw [faceUnit]
      cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true, ↓reduceIte] at this ⊢
      · rw [if_neg this]
      · rw [if_pos this]
  have hnn : ∀ f : Octant × Plane, 0 ≤ faceWeight v f.1 f.2 p := fun f =>
    mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _)
  have hpos : 0 < ∑ f ∈ sectorFaces L.sheets v (octantOf K y), faceWeight v f.1 f.2 p := by
    obtain ⟨a, r, ha, he, hw, hw'⟩ := exists_weighted_exit (p := p) h₀ h₁
    exact Finset.sum_pos' (fun f _ => hnn f) ⟨(a, r), mem_sectorFaces.2 ⟨ha, he⟩,
      (hnn (a, r)).lt_of_ne' (faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩)⟩
  have hT : T = (if b = true then -1 else 1) *
      ∑ f ∈ sectorFaces L.sheets v (octantOf K y), faceWeight v f.1 f.2 p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hsign
  rw [hT]
  cases b <;> simp [hpos]

/-- **A vector off the coarse planes keeps the old indicator and the share**, and so does every
vector where the sector reaches no old sheet. -/
theorem fderiv_eq_zero_of_still (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w) {v : Vertex}
    {o : Octant} {z : Space}
    (hz : ∀ b p, SameSector (L.refined M).sheets v o b → IsExposed (L.refined M).sheets v b p →
      ∀ q, OnCoarse M v q → z (axisIndex q) = 0) (c : ℝ) :
    fderiv ℝ (sectorValue K κ (L.refined M).sheets v o) y z = 0 ∧
      fderiv ℝ (fun w => c * signShare (L.refined M).sheets (L.refined M).neg v o
        (magnified K κ v w)) y z = 0 := by
  set S := (L.refined M).sheets
  have hacr : IsAcuteAt S v := (hac _).refine hM (Layout.mem_refined hM)
  have hU : ∀ e : Space, (∀ r, IsReached S v o r → e (axisIndex r) = 0) →
      fderiv ℝ (sectorValue K κ S v o) y e = 0 := fun e he => by
    rw [fderiv_sectorValue]
    refine fderiv_sectorFun_eq_zero_of_free hacr fun r hr => ?_
    rw [show pointCoord r (κ⁻¹ • latticeCoords K e) = κ⁻¹ * pointCoord r (latticeCoords K e) by
      cases r <;> rfl, pointCoord_latticeCoords, he r hr, zero_mul, mul_zero]
  by_cases hexp : ∃ b p, SameSector S v o b ∧ IsExposed S v b p
  swap
  · refine ⟨hU z fun r ⟨a, ha, he⟩ => absurd ⟨a, r, ha, he⟩ hexp, ?_⟩
    have h : sectorFaces S v o = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨a, r⟩ hf =>
      hexp ⟨a, r, (mem_sectorFaces.1 hf).1, (mem_sectorFaces.1 hf).2⟩
    simp [signShare, h]
  obtain ⟨b, p, hb, hp⟩ := hexp
  have hz' := hz b p hb hp
  refine ⟨hU z fun r ⟨a, ha, he⟩ => hz' r (Layout.onCoarse_of_isExposed hM he), ?_⟩
  by_cases hC : ∃ C, ¬OnCoarse M v C
  swap
  · push Not at hC
    rw [show z = 0 from PiLp.ext fun i => by
      fin_cases i <;> [exact hz' .xz (hC _); exact hz' .yz (hC _); exact hz' .xy (hC _)], map_zero]
  obtain ⟨C₀, hC₀⟩ := hC
  have hzero : ∀ r, fderiv ℝ (fun w => c * signShare S (L.refined M).neg v o (magnified K κ v w)) y
      (z (axisIndex r) • EuclideanSpace.single (axisIndex r) (1 : ℝ)) = 0 := fun r => by
    by_cases hr : OnCoarse M v r
    · rw [hz' r hr, zero_smul, map_zero]
    set e : Space := z (axisIndex r) • EuclideanSpace.single (axisIndex r) (1 : ℝ)
    have he : ∀ s, s ≠ r → e (axisIndex s) = 0 := fun s hs => by
      cases s <;> cases r <;> simp [e, axisIndex] at hs ⊢
    have h := abs_fderiv_signShare_magnified_le (L := L) (o := o) (K := K) (κ := κ) (y := y) hM hac
      hC₀ (.inr hr) he c
    rw [hU e fun s ⟨a, ha, hs⟩ => he s fun e' => hr (e' ▸ Layout.onCoarse_of_isExposed hM hs),
      abs_zero, mul_zero] at h
    exact abs_nonpos_iff.1 h
  rw [show z = z (axisIndex .xz) • EuclideanSpace.single (axisIndex .xz) (1 : ℝ) +
      z (axisIndex .yz) • EuclideanSpace.single (axisIndex .yz) (1 : ℝ) +
        z (axisIndex .xy) • EuclideanSpace.single (axisIndex .xy) (1 : ℝ) by
    ext i; fin_cases i <;> simp [axisIndex], map_add, map_add, hzero, hzero, hzero, add_zero,
    add_zero]

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {u : SphereThree → ℝ} {c : ℝ}

/-- Where the sign of the piece is a bounded multiple of a share, at a zero of the suture function
of the cut and at a point where `T - λ H` opposes it the height is small. -/
theorem height_le_of_cutSign_mul_le {H T Y G k lam : ℝ} (hG₀ : 0 ≤ G)
    (hG : G ≤ 2 * Y ^ 2) (hY : 0 < |Y|) (hT : |T| ≤ 3 * k) (hk : 1024 * k * |Y| ≤ 1)
    (hlam : 128 * k ≤ |lam|) (hlamY : 0 < lam * Y)
    (h : (T - lam * H) * (G * T - H * Y) ≤ 0) : H ≤ 1 / 32 := by
  wlog hpos : 0 < Y generalizing T Y lam with hwlog
  · have hneg : Y < 0 := (abs_pos.1 hY).lt_or_gt.resolve_right hpos
    refine hwlog (T := -T) (Y := -Y) (lam := -lam) (by rwa [neg_sq]) (by rwa [abs_neg])
      (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [neg_mul_neg]) ?_
      (neg_pos.2 hneg)
    nlinarith
  have hl : 0 < lam := (pos_iff_pos_of_mul_pos hlamY).2 hpos
  rw [abs_of_pos hpos] at hk
  rw [abs_of_pos hl] at hlam
  rw [abs_le] at hT
  by_contra! hbig
  have h1 : T - lam * H < 0 := by nlinarith [mul_lt_mul_of_pos_left hbig hl]
  have hGT : G * T ≤ 2 * Y ^ 2 * (3 * k) := (mul_le_mul_of_nonneg_left hT.2 hG₀).trans
    (mul_le_mul_of_nonneg_right hG (by linarith [hT.1, hT.2]))
  have h2 : G * T - H * Y < 0 := by nlinarith [mul_lt_mul_of_pos_right hbig hpos]
  nlinarith [mul_pos_of_neg_of_neg h1 h2]

/-- Next to a sheet with positive real part the gauge is at most twice the squared imaginary
part. -/
theorem cutGauge_le_sq {C Y G : ℝ} (hone : C ^ 2 + Y ^ 2 = 1) (hg : G = 2 - 2 * C) (hC : 0 ≤ C) :
    G ≤ 2 * Y ^ 2 := by nlinarith

/-- **The vectors of the zone** where the children's height is not positive inside the piece:
the hypothesis `hzone` of `exists_width_of_zone`. -/
theorem exists_zone_frame (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (hunate : ∀ o, ∃ Q : Set Vertex, IsUnateAt Q (vertexNear K y) ∧ ∀ a,
      SameSector (L.refined M).sheets (vertexNear K y) o a →
        (octantCube (vertexNear K y) a ∈ slab ↔ octantCube (vertexNear K y) a ∈ Q))
    (hφ : P.IsSheet φ) (hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hH₀ : 0 < P.height (Canon.toSphereThree y))
    (hG : 0 < Piece.cutGauge φ (Canon.toSphereThree y))
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) z - 15 / 16)
    (hsign : (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) (octantOf K y)
        (magnified K κ (vertexNear K y) z))
    (hu : ∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
      octantCube (vertexNear K y) b ∉ slab →
      let U' := sectorValue K κ (L.split M slab above).sheets (vertexNear K y) b
      U' y ≤ 15 / 16 ∧
        (∀ w, fderiv ℝ U' y w = 0 → fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0) ∧
        ∀ w, 0 ≤ fderiv ℝ U' y w → 0 ≤ fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w)
    (hu₀ : (∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
      octantCube (vertexNear K y) b ∈ slab) →
        fderiv ℝ (fun z => u (Canon.toSphereThree z)) y = 0)
    (hnear : ∀ a, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
      octantCube (vertexNear K y) a ∈ slab →
        0 < (φ (Canon.toSphereThree y)).re ∧
          1024 * |c| * |(φ (Canon.toSphereThree y)).im| ≤ 1 ∧
          ∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
            octantCube (vertexNear K y) b ∉ slab →
              ‖fderiv ℝ (fun z => φ (Canon.toSphereThree z)) y‖ * (κ / K) * 6336 ≤
                  |(φ (Canon.toSphereThree y)).im| / 4 ∧
                (above (octantCube (vertexNear K y) b) = true ↔
                  0 < (φ (Canon.toSphereThree y)).im))
    (hraise : ∀ a, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
      octantCube (vertexNear K y) a ∈ slab → ∃ Z : Space,
        0 < fderiv ℝ (fun z => (φ (Canon.toSphereThree z)).im) y Z ∧
        (∀ b p, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
          IsExposed (L.refined M).sheets (vertexNear K y) b p →
            ∀ q, OnCoarse M (vertexNear K y) q → Z (axisIndex q) = 0) ∧
        ∀ b r, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
          ¬IsExposed (L.refined M).sheets (vertexNear K y) b r →
          octantCube (vertexNear K y) b ∉ slab → octantCube (vertexNear K y) (b.flip r) ∈ slab →
            0 ≤ (if above (octantCube (vertexNear K y) b) then 1 else -1) *
              (if b.side r then 1 else -1) * Z (axisIndex r)) :
    let x := Canon.toSphereThree y
    ∃ Z, 0 ≤ mvfderiv (𝓡 3) u x Z ∧ mvfderiv (𝓡 3) P.height x Z = 0 ∧
      mvfderiv (𝓡 3) P.sign x Z = 0 ∧ 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z ∧
      (P.cutSign φ x = 0 → ∃ W, mvfderiv (𝓡 3) u x W = 0 ∧
        0 < mvfderiv (𝓡 3) (P.cutSign φ) x W ∧
        0 < 2 * (φ x).im ^ 2 * mvfderiv (𝓡 3) P.sign x W -
          (φ x).im * mvfderiv (𝓡 3) P.height x W * ((φ x).re + 2)) := by
  intro x
  set v := vertexNear K y
  set o := octantOf K y
  set S := (L.refined M).sheets
  set S' := (L.split M slab above).sheets
  set Y := (φ x).im
  obtain ⟨hcd, hone, hg⟩ := circle_identities hφ hH₀
  have hacr : IsAcuteAt S v := (hac _).refine hM (Layout.mem_refined hM)
  have hH : P.height x = sectorValue K κ S v o y - 15 / 16 := hheight.eq_of_nhds
  have hcongr : ∀ {b}, SameSector S v o b → sectorValue K κ S v b = sectorValue K κ S v o ∧
      signShare S (L.refined M).neg v b = signShare S (L.refined M).neg v o := fun hb =>
    ⟨funext fun z => sectorValue_eq_of_sameSector hb z, funext fun _ => signShare_congr hb⟩
  obtain ⟨a, ha, hsa⟩ : ∃ a, SameSector S v o a ∧ octantCube v a ∈ slab := by
    by_cases ho : octantCube v o ∈ slab
    · exact ⟨o, .refl, ho⟩
    · refine exists_slab_of_lt (p := magnified K κ v y) (above := above) hM hacr hunate hstill ho ?_
      show sectorValue K κ S' v o y < sectorValue K κ S v o y
      linarith [(hu o .refl ho).1]
  obtain ⟨hre, him, hoff⟩ := hnear a ha hsa
  obtain ⟨Z₀, hZ₀, hcoarse, hinward⟩ := hraise a ha hsa
  have hY : Y ≠ 0 := fun h => by
    have hc : (φ x).re = 1 := by
      have : (φ x).re ^ 2 = 1 := by rw [← hone, show (φ x).im = 0 from h]; ring
      exact (sq_eq_one_iff.1 this).resolve_right (by linarith)
    rw [hg, hc] at hG
    norm_num at hG
  -- the gauge vector
  set z : Space := Y • Z₀
  have hz : ∀ b p, SameSector S v o b → IsExposed S v b p → ∀ q, OnCoarse M v q →
      z (axisIndex q) = 0 := fun b p hb hp q hq => by simp [z, hcoarse b p hb hp q hq]
  obtain ⟨hdH, hdT⟩ := deriv_piece_of_eventuallyEq hheight hsign z
  obtain ⟨hzU, hzT⟩ := fderiv_eq_zero_of_still (K := K) (κ := κ) (y := y) hM hac hz c
  have hZG : 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x (pushForward y z) := by
    obtain ⟨hcy, hdG⟩ := hcd (pushForward y z)
    have hdY : mvfderiv (𝓡 3) (fun p => (φ p).im) x (pushForward y z) =
        Y * fderiv ℝ (fun p => (φ (Canon.toSphereThree p)).im) y Z₀ := by
      rw [← fderiv_comp_toSphereThree (f := fun p => (φ p).im)
        (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff), map_smul, smul_eq_mul]
    rw [hdY] at hcy
    refine pos_of_mul_pos_right (a := (φ x).re) ?_ hre.le
    rw [hdG]
    nlinarith [mul_pos (mul_self_pos.2 hY) hZ₀]
  have hZu : 0 ≤ mvfderiv (𝓡 3) u x (pushForward y z) := by
    rw [← fderiv_comp_toSphereThree hus]
    by_cases hall : ∀ b, SameSector S v o b → octantCube v b ∈ slab
    · rw [hu₀ hall, zero_apply]
    push Not at hall
    obtain ⟨b, hb, hbs⟩ := hall
    refine (hu b hb hbs).2.2 z ?_
    obtain ⟨d, hd⟩ := hac'.exists_direction b
    rw [fderiv_sectorValue]
    refine fderiv_sectorFun_nonneg_of_inward hd fun r => ?_
    rw [show pointCoord r (κ⁻¹ • latticeCoords K z) = κ⁻¹ * pointCoord r (latticeCoords K z) by
      cases r <;> rfl, pointCoord_latticeCoords]
    by_cases hr : ∃ e, SameSector S' v b e ∧ IsExposed S' v e r
    swap
    · push Not at hr
      simp [(hd.1 r).2 hr]
    obtain ⟨e, hbe, her⟩ := hr
    obtain ⟨heb, hes⟩ := (Layout.sameSector_split_iff hM hacr hunate hstill).1 hbe
    have hes' : octantCube v e ∉ slab := fun h => hbs (hes.1 h)
    by_cases hne : IsExposed S v e r
    · simp [hz e r (hb.trans heb) hne r (Layout.onCoarse_of_isExposed hM hne)]
    have hflip := (Layout.mem_slab_flip_iff her hne).2 hes'
    have h := hinward e r (hb.trans heb) hne hes' hflip
    have hside := (hoff e (hb.trans heb) hes').2
    rw [hd.2 e r hbe her, show z (axisIndex r) = Y * Z₀ (axisIndex r) by simp [z]]
    have hk : 0 ≤ κ⁻¹ * (K : ℝ) := by positivity
    have hYs : 0 ≤ Y * (if e.side r then 1 else -1) * Z₀ (axisIndex r) := by
      rcases hY.lt_or_gt with hneg | hposY
      · rw [if_neg fun e' => lt_asymm hneg (hside.1 e')] at h
        nlinarith
      · rw [if_pos (hside.2 hposY)] at h
        nlinarith
    cases hup : e.side r <;> rw [hup] at hYs <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hYs ⊢ <;> push_cast <;>
      nlinarith [mul_nonneg hk hYs]
  refine ⟨pushForward y z, hZu, hdH.trans hzU, hdT.trans hzT, hZG, fun hs => ?_⟩
  -- the height is small at a zero of the suture function of the cut
  have hgauge := cutGauge_le_sq hone hg hre.le
  have hTb : |P.sign x| ≤ 3 * |c| := by
    rw [hsign.eq_of_nhds, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right abs_signShare_le (abs_nonneg c)
  have hlamY : 0 < (if 0 < Y then 128 * |c| + 1 else -(128 * |c| + 1)) * Y := by
    rcases hY.lt_or_gt with h | h
    · rw [if_neg (lt_asymm h)]; nlinarith [abs_nonneg c]
    · rw [if_pos h]; nlinarith [abs_nonneg c]
  set lam := if 0 < Y then 128 * |c| + 1 else -(128 * |c| + 1)
  have hlam : 128 * |c| + 1 = |lam| := by
    simp only [lam]
    have h : 0 < 128 * |c| + 1 := by positivity
    split_ifs
    · exact (abs_of_pos h).symm
    · rw [abs_neg, abs_of_pos h]
  have hsmall : P.height x ≤ 1 / 32 := by
    refine height_le_of_cutSign_mul_le (lam := lam) hG.le hgauge (abs_pos.2 hY) hTb him
      (by linarith) hlamY ?_
    rw [show Piece.cutGauge φ x * P.sign x - P.height x * Y = 0 from hs, mul_zero]
  by_cases hall : ∀ b, SameSector S v o b → octantCube v b ∈ slab
  · have hexp : ∃ b p, SameSector S v o b ∧ IsExposed S v b p := by
      obtain ⟨b, p, hb, hp, -, -⟩ := exists_weighted_exit (p := magnified K κ v y)
        (show 0 < sectorValue K κ S v o y by linarith)
        (show sectorValue K κ S v o y < 1 by linarith)
      exact ⟨b, p, hb, hp⟩
    obtain ⟨C₀, hC₀⟩ : ∃ C, ¬OnCoarse M v C := by
      by_contra! hco
      obtain ⟨b, p, hb, hp⟩ := hexp
      rw [show Z₀ = 0 from PiLp.ext fun i => by
        fin_cases i <;> [exact hcoarse b p hb hp .xz (hco _); exact hcoarse b p hb hp .yz (hco _);
          exact hcoarse b p hb hp .xy (hco _)], map_zero] at hZ₀
      exact lt_irrefl _ hZ₀
    obtain ⟨W, hW₁, hW₂⟩ := exists_slab_vector hM hac hK hκ hφ hC₀ hH₀
      (show P.height x < 1 / 16 by linarith) hheight hsign hre.le
      (by nlinarith [abs_nonneg c, abs_nonneg Y]) hY hs (hdH.trans hzU) (hdT.trans hzT) hZG
    refine ⟨W, ?_, hW₁, hW₂⟩
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        pushForward y).toLinearMap)).1 (Canon.mfderiv_toSphereThree_injective y) W
    show mvfderiv (𝓡 3) u x (pushForward y w) = 0
    rw [← fderiv_comp_toSphereThree hus, hu₀ hall, zero_apply]
  · push Not at hall
    obtain ⟨b, hb, hbs⟩ := hall
    obtain ⟨eU, eT⟩ := hcongr hb
    obtain ⟨hu15, hker, -⟩ := hu b hb hbs
    obtain ⟨w, -, hwU, -, hwC, hwS⟩ := exists_zone_vector hM hK hκ hac hac' hstill hφ (o := b)
      (c := c) (lam := lam) hH₀ hsmall (by rw [eU]; exact hheight) (by rw [eT]; exact hsign) hu15
      hre.le (by nlinarith [abs_nonneg c, abs_nonneg Y]) (by linarith [abs_nonneg c]) hlamY
      (hoff b hb hbs).1
    refine ⟨pushForward y w, ?_, ?_, hwS⟩
    · rw [← fderiv_comp_toSphereThree hus]
      exact hker w hwU
    · rw [hs, zero_mul, sub_zero] at hwC
      exact pos_of_mul_pos_right hwC hG.le

/-- **The sign grows with the suture function of the cut** where it opposes it on the edge of the
children inside the piece: the hypothesis `hsame` of `exists_width_of_zone`. -/
theorem exists_same_frame (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (hunate : ∀ o, ∃ Q : Set Vertex, IsUnateAt Q (vertexNear K y) ∧ ∀ a,
      SameSector (L.refined M).sheets (vertexNear K y) o a →
        (octantCube (vertexNear K y) a ∈ slab ↔ octantCube (vertexNear K y) a ∈ Q))
    (hcube : cubeOf K y ∉ slab) (hφ : P.IsSheet φ) (hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hH₀ : 0 < P.height (Canon.toSphereThree y))
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) z - 15 / 16)
    (hsign : (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) (octantOf K y)
        (magnified K κ (vertexNear K y) z))
    (hu15 : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y =
      15 / 16)
    (hker : ∀ w, fderiv ℝ (sectorValue K κ (L.split M slab above).sheets (vertexNear K y)
      (octantOf K y)) y w = 0 → fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0)
    (hnear : ∀ a, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
      octantCube (vertexNear K y) a ∈ slab →
        0 < (φ (Canon.toSphereThree y)).re ∧
          1024 * |c| * |(φ (Canon.toSphereThree y)).im| ≤ 1 ∧
          ∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
            octantCube (vertexNear K y) b ∉ slab →
              ‖fderiv ℝ (fun z => φ (Canon.toSphereThree z)) y‖ * (κ / K) * 6336 ≤
                  |(φ (Canon.toSphereThree y)).im| / 4 ∧
                (above (octantCube (vertexNear K y) b) = true ↔
                  0 < (φ (Canon.toSphereThree y)).im))
    {S : SphereThree → ℝ} (hSs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) {lam : ℝ}
    (hS : S (Canon.toSphereThree y) =
      P.sign (Canon.toSphereThree y) - lam * P.height (Canon.toSphereThree y))
    (hdS : ∀ w, fderiv ℝ (fun z => S (Canon.toSphereThree z)) y w =
      fderiv ℝ (fun z => P.sign (Canon.toSphereThree z)) y w -
        lam * fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y w)
    (hlam : 128 * |c| ≤ |lam|) (hlamY : 0 < lam * (φ (Canon.toSphereThree y)).im)
    (hle : S (Canon.toSphereThree y) * P.cutSign φ (Canon.toSphereThree y) ≤ 0) :
    let x := Canon.toSphereThree y
    ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) S x w ∧
      0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x w -
        P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x w := by
  intro x
  set v := vertexNear K y
  set o := octantOf K y
  set Y := (φ x).im
  obtain ⟨-, hone, hg⟩ := circle_identities hφ hH₀
  have hH : P.height x = sectorValue K κ (L.refined M).sheets v o y - 15 / 16 := hheight.eq_of_nhds
  obtain ⟨a, ha, hsa⟩ := exists_slab_of_lt (p := magnified K κ v y) (above := above) hM
    ((hac _).refine hM (Layout.mem_refined hM)) hunate hstill hcube
    (show sectorValue K κ (L.split M slab above).sheets v o y <
      sectorValue K κ (L.refined M).sheets v o y by linarith)
  obtain ⟨hre, him, hoff⟩ := hnear a ha hsa
  have hsmall : P.height x ≤ 1 / 32 := by
    refine height_le_of_cutSign_mul_le (Complex.normSq_nonneg _)
      (cutGauge_le_sq hone hg hre.le) (abs_pos.2 (right_ne_zero_of_mul hlamY.ne')) ?_ him hlam
      hlamY (show _ * (Piece.cutGauge φ x * P.sign x - P.height x * Y) ≤ 0 from hS ▸ hle)
    rw [hsign.eq_of_nhds, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right abs_signShare_le (abs_nonneg c)
  have hlam' : 2 * |c| < |lam| := by
    rcases (abs_nonneg c).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact abs_pos.2 (left_ne_zero_of_mul hlamY.ne')
    · linarith
  obtain ⟨w, -, hwU, hwS, hwC, -⟩ := exists_zone_vector hM hK hκ hac hac' hstill hφ (c := c)
    (lam := lam) hH₀ hsmall hheight hsign hu15.le hre.le
    (by nlinarith [abs_nonneg c, abs_nonneg Y]) hlam' hlamY (hoff o .refl hcube).1
  refine ⟨pushForward y w, ?_, ?_, hwC⟩
  · rw [← fderiv_comp_toSphereThree hus]
    exact hker w hwU
  · rw [← fderiv_comp_toSphereThree hSs, hdS, fderiv_comp_toSphereThree P.contMDiff_sign,
      fderiv_comp_toSphereThree P.isCompactSide.contMDiff]
    exact hwS

/-- **The sign has the signs of the new faces inside the piece.** -/
theorem sign_of_isPureAt_split (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (hside : ∀ a b c, SameSector (L.refined M).sheets (vertexNear K y) c a →
      SameSector (L.refined M).sheets (vertexNear K y) c b →
        octantCube (vertexNear K y) c ∈ slab → octantCube (vertexNear K y) a ∉ slab →
          octantCube (vertexNear K y) b ∉ slab →
            above (octantCube (vertexNear K y) a) = above (octantCube (vertexNear K y) b))
    (hcube : cubeOf K y ∉ slab) (hc : 0 < c)
    (hu15 : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y =
      15 / 16)
    (hH₀ : 0 < P.height (Canon.toSphereThree y))
    (hheight : P.height (Canon.toSphereThree y) =
      sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) y - 15 / 16)
    (hsign : P.sign (Canon.toSphereThree y) =
      c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) (octantOf K y)
        (magnified K κ (vertexNear K y) y))
    {Y lam : ℝ} (habove : above (cubeOf K y) = true ↔ 0 < Y) (hlamY : 0 < lam * Y) {b : Bool}
    (hpure : IsPureAt K κ (L.split M slab above) y b) :
    if b = true then P.sign (Canon.toSphereThree y) - lam * P.height (Canon.toSphereThree y) < 0
      else 0 < P.sign (Canon.toSphereThree y) - lam * P.height (Canon.toSphereThree y) := by
  refine sub_mul_sign_of_isPureAt hM hac hstill hside hcube hu15 hheight (fun _ => ?_)
    (fun b' h₁ hb' => ?_) (fun h₁ => ?_) hpure
  · split_ifs with h
    · exact (pos_iff_pos_of_mul_pos hlamY).2 (habove.1 h)
    · rcases lt_or_gt_of_ne (left_ne_zero_of_mul hlamY.ne') with hl | hl
      · exact hl
      · exact absurd (habove.2 ((pos_iff_pos_of_mul_pos hlamY).1 hl)) h
  · have h := signShare_sign_of_isPureAt (by linarith) h₁ hb'
    rw [hsign]
    cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exacts [mul_pos hc h, mul_neg_of_pos_of_neg hc h]
  · have h0 := signShare_eq_zero_of_eq_one (neg := (L.refined M).neg)
      ((hac _).refine hM (Layout.mem_refined hM) : IsAcuteAt (L.refined M).sheets (vertexNear K y))
      (p := magnified K κ (vertexNear K y) y) (o := octantOf K y) h₁
    rw [hsign, h0, mul_zero, abs_zero]
    exact mul_pos (abs_pos.2 (left_ne_zero_of_mul hlamY.ne')) hH₀

end FloerLinks.Lattice

end
