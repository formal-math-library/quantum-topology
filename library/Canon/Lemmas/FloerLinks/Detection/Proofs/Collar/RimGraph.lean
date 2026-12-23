/-
Lemmas only: the rim of an extended parallel sheet is a graph next to a straight vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.RimEnds
import Canon.Lemmas.FloerLinks.Detection.Collar.RimLine
import Canon.Lemmas.FloerLinks.Detection.Collar.RimSigns
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.PushedTwin
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Band
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.CubeExtensions

/-!
# The rim next to a straight vertex

Next to a vertex where no sheet of a sector crosses one axis and the signs of the faces do not
change along it, the sign of a model has the signs of the faces on the level of the rounding.  A
parallel sheet of the sign `a` therefore falls, where its imaginary part is small, along the step
into a face of the other sign corrected along the field to a tangent of the level, and this
persists in a band below the level.  So an extension from a level in that band is a graph over
every edge where faces of the two signs meet, next to an endpoint where the edge goes straight on.

## Main results

* `FloerLinks.Lattice.IsModel.hasFaceSigns_of_planar`: the sign of a model across an axis.
* `FloerLinks.Lattice.IsCarriedSheet.rim_falls_of_level`: the sheet on the level.
* `FloerLinks.Lattice.IsCarriedSheet.exists_rimBand`: the same in a band below the level.
* `FloerLinks.Lattice.IsCarriedSheet.exists_rimGraph`: the clause `graph` of an opposite rim.
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection.Collar (part collarSheet ledge lift)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ v : Vertex} {o : Octant} {A B C : Plane}
  {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **The sign of a model has the signs of the faces across a free axis.**  In a sector of the
region with a free axis, in a plane across it away from the vertex, the sign of a model read in
magnified coordinates has the signs of the faces. -/
theorem IsModel.hasFaceSigns_of_planar (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsModel N κ L c₀ P e) (hplane : IsPlanarAt L.sheets L.neg v o A B C)
    (ho : SameRegion L.sheets c₀ (octantCube v o)) {q₀ : ℝ × ℝ × ℝ}
    (hC : 1 / 4 < |pointCoord C q₀ - normalCoord C v|)
    (hC' : κ * |pointCoord C q₀ - normalCoord C v| < 1 / 2) :
    HasFaceSigns L.sheets L.neg v o A B C q₀ (fun q =>
      P.sign (e.symm (Canon.toSphereThree (latticeSpace N (magnifyAt κ⁻¹ v q))))) := by
  have hκ := h.pos
  set T₀ : Space → ℝ := fun z => P.sign (e.symm (Canon.toSphereThree z)) with hT₀
  set ψ : ℝ × ℝ × ℝ → Space := fun q => latticeSpace N (magnifyAt κ⁻¹ v q) with hψ
  have hT₀s : ContDiff ℝ ∞ T₀ :=
    ((P.contMDiff_sign.comp e.symm.contMDiff).comp Canon.contMDiff_toSphereThree).contDiff
  have hGd : ∀ q, DifferentiableAt ℝ (T₀ ∘ ψ) q := fun q =>
    ((hT₀s.comp (contDiff_latticeSpace.comp (contDiff_magnifyAt _ _))).differentiable (by simp)) q
  have hinv : ∀ q, magnified N κ v (ψ q) = q := fun q => by
    rw [show magnified N κ v (ψ q) = magnifyAt κ v (latticeCoords N (ψ q)) from rfl, hψ,
      latticeCoords_latticeSpace hN]
    refine ext_pointCoord fun r => ?_
    simp [magnifyAt, hκ.ne']
  have hinv' : ∀ z, ψ (magnified N κ v z) = z := fun z => by
    rw [hψ, show magnified N κ v z = magnifyAt κ v (latticeCoords N z) from rfl]
    exact (congrArg _ (magnifyAt_inv_magnifyAt hκ.ne' v _)).trans (latticeSpace_latticeCoords hN z)
  -- the points of the level in the plane are on the edge, at the vertex
  have hpt : ∀ q, InSquare v A B C q₀ q → sectorFun L.sheets v o q = 15 / 16 →
      e.symm (Canon.toSphereThree (ψ q)) ∈ P.edge ∧ vertexNear N (ψ q) = v ∧
        SameSector L.sheets v o (octantOf N (ψ q)) := by
    rintro q ⟨hqC, hqA, hqB⟩ hqF
    set y := ψ q with hy
    have hcrd : ∀ r, y (axisIndex r) * N =
        normalCoord r v + κ * (pointCoord r q - normalCoord r v) := fun r => by
      rw [← pointCoord_latticeCoords r y, hy, hψ, latticeCoords_latticeSpace hN, magnifyAt,
        pointCoord_ofCoord, div_inv_eq_mul, mul_comm κ]
    have hvy : vertexNear N y = v := ext_normalCoord fun r => by
      rw [normalCoord_vertexNear, hcrd, Int.floor_eq_iff]
      have hsmall : |κ * (pointCoord r q - normalCoord r v)| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hκ]
        rcases plane_cases hplane.ne hplane.neA hplane.neB r with rfl | rfl | rfl
        · nlinarith [h.le_one, abs_nonneg (pointCoord r q - normalCoord r v)]
        · nlinarith [h.le_one, abs_nonneg (pointCoord r q - normalCoord r v)]
        · rwa [hqC]
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hsmall
      constructor <;> linarith
    have hFy : sectorValue N κ L.sheets v o y = 15 / 16 := by
      rw [sectorValue, hinv, hqF]
    obtain ⟨b, hb, hsb⟩ := exists_sameSector_of_mem_closedCube (o := o) hκ h.le_one
      (show IsNear v (latticeCoords N y) by rw [← hvy]; exact isNear_nearestVertex _)
      (by rw [hFy]; norm_num)
      (mem_closedCube_cubeOf N y)
    have hcube : cubeOf N y = octantCube v (octantOf N y) := by rw [← hvy]; rfl
    obtain rfl : b = octantOf N y := octantCube_injective v (hb.trans hcube)
    refine ⟨?_, hvy, hsb⟩
    have hval : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 := by
      rw [hvy, sectorValue_eq_of_sameSector hsb, hFy]
    have hfr := (toSphereThree_mem_frontier_roundedSide_iff hac hκ h.le_one).2
      ((mem_frontier_roundedPart_iff (c₀ := c₀) hN hac hκ h.le_one).2
        ⟨⟨hcube ▸ ho.trans hsb.sameRegion, hval.ge⟩, hval⟩)
    obtain ⟨x, hx, hxe⟩ := h.edge.ge hfr
    rwa [← hxe, e.symm_apply_apply]
  have hpure : ∀ q b, InSquare v A B C q₀ q → sectorFun L.sheets v o q = 15 / 16 →
      (IsShareOfSign L.sheets L.neg v o q (if b then -1 else 1) ↔ IsPureAt N κ L (ψ q) b) :=
    fun q b hq hF => by
    obtain ⟨-, hvy, hsa⟩ := hpt q hq hF
    rw [← isShareOfSign_iff_isPureAt hvy hsa, hinv]
  refine ⟨fun q _ => hGd q, fun q hq hF hs => ?_, fun q hq hF hs => ?_,
    fun q hq hF hn hp u hu h0 => ?_⟩
  · exact h.sign_neg _ (hpt q hq hF).1 _ (e.apply_symm_apply _).symm ((hpure q true hq hF).1 hs)
  · exact h.sign_pos _ (hpt q hq hF).1 _ (e.apply_symm_apply _).symm ((hpure q false hq hF).1 hs)
  obtain ⟨hedge, hvy, hsa⟩ := hpt q hq hF
  obtain ⟨w, hw, hwF, hwT, -⟩ := h.transverse _ hedge _ (e.apply_symm_apply _).symm
    (fun h' => hn ((hpure q true hq hF).2 h')) fun h' => hp ((hpure q false hq hF).2 h')
  set u' := κ⁻¹ • latticeCoords N w with hu'
  have hGu : fderiv ℝ (T₀ ∘ ψ) q u' = fderiv ℝ T₀ (ψ q) w := by
    have h' := fderiv_comp_magnified (N := N) (κ := κ) (v := v) (y := ψ q) (hGd _) w
    simp only [Function.comp_apply, hinv'] at h'
    rw [h', hinv]
  have hu'C : pointCoord C u' = 0 := by
    have hwC : w (axisIndex C) = 0 := hw C fun hover => by
      rw [IsInOverlap, hvy, hinv, hq.1] at hover
      linarith
    rw [hu', pointCoord_smul_latticeCoords, hwC, zero_mul, mul_zero]
  have hu'F : fderiv ℝ (sectorFun L.sheets v o) q u' = 0 := by
    rw [hvy, fderiv_sectorValue, hinv] at hwF
    rwa [show sectorFun L.sheets v (octantOf N (ψ q)) = sectorFun L.sheets v o from
      funext fun x => by rw [sectorFun, sectorFun, sector_eq_of_sameSector hsa]] at hwF
  -- two tangents of the level in the plane are parallel
  clear_value u'
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  obtain ⟨huC, hu0, huF, -, -⟩ := hu
  have hdC : pointCoord C (directionVec d) = 0 := by
    rw [pointCoord_directionVec, (hd.1 C).2 fun b hb => hplane.free b hb, Int.cast_zero]
  have hlin : ∀ (r : Plane) (s t : ℝ) (x z : ℝ × ℝ × ℝ),
      pointCoord r (s • x + t • z) = s * pointCoord r x + t * pointCoord r z :=
    fun r s t x z => by cases r <;> rfl
  have hsmul : ∀ (r : Plane) (s : ℝ) (x : ℝ × ℝ × ℝ),
      pointCoord r (s • x) = s * pointCoord r x := fun r s x => by cases r <;> rfl
  set D := pointCoord A u * pointCoord B u' - pointCoord B u * pointCoord A u' with hD
  have hvec : D • directionVec d =
      (pointCoord A (directionVec d) * pointCoord B u' -
        pointCoord B (directionVec d) * pointCoord A u') • u +
      (pointCoord A u * pointCoord B (directionVec d) -
        pointCoord B u * pointCoord A (directionVec d)) • u' :=
    ext_axes hplane.ne hplane.neA hplane.neB (by rw [hsmul, hlin, hD]; ring)
      (by rw [hsmul, hlin, hD]; ring) (by rw [hsmul, hlin, hdC, huC, hu'C]; ring)
  have hD0 : D = 0 := by
    have h1 := congrArg (fderiv ℝ (sectorFun L.sheets v o) q) hvec
    simp only [map_smul, map_add, huF, hu'F, smul_eq_mul, mul_zero, add_zero, mul_eq_zero] at h1
    exact h1.resolve_right
      (fderiv_sectorFun_neg hd (by rw [hF]; norm_num) (by rw [hF]; norm_num)).ne
  have hG0 : fderiv ℝ (T₀ ∘ ψ) q u' ≠ 0 := hGu ▸ hwT.ne'
  have h0 : fderiv ℝ (T₀ ∘ ψ) q u = 0 := h0
  have hA : pointCoord A u' • u = pointCoord A u • u' :=
    ext_axes hplane.ne hplane.neA hplane.neB (by rw [hsmul, hsmul]; ring)
      (by rw [hsmul, hsmul]; rw [hD] at hD0; linarith)
      (by rw [hsmul, hsmul, huC, hu'C]; ring)
  have hB : pointCoord B u' • u = pointCoord B u • u' :=
    ext_axes hplane.ne hplane.neA hplane.neB (by rw [hsmul, hsmul]; rw [hD] at hD0; linarith)
      (by rw [hsmul, hsmul]; ring) (by rw [hsmul, hsmul, huC, hu'C]; ring)
  have key : ∀ {s t : ℝ}, s • u = t • u' → t = 0 := fun {s t} hst => by
    have h1 := congrArg (fderiv ℝ (T₀ ∘ ψ) q) hst
    simp only [map_smul, h0, smul_eq_mul, mul_zero, zero_eq_mul] at h1
    exact h1.resolve_right hG0
  exact hu0 (ext_axes hplane.ne hplane.neA hplane.neB (by rw [key hA]; cases A <;> rfl)
    (by rw [key hB]; cases B <;> rfl) (by rw [huC]; cases C <;> rfl))

/-- A linear parametrisation of space by lattice coordinates. -/
theorem exists_latticeSpace_eq (hN : 0 < N) : ∃ T : ℝ × ℝ × ℝ →L[ℝ] Space, ⇑T = latticeSpace N := by
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  refine ⟨(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space), funext fun w => T.injective ?_⟩
  rw [hT, latticeCoords_latticeSpace hN, ← hT]
  exact T.apply_symm_apply w

/-- **The sheet on the level falls into a face of the other sign.**  Next to a vertex with a free
axis `C` let a face of the sector normal to `B` have the sign `-a`.  Where the imaginary part of a
carried parallel sheet is small on the level, the point is in the overlap of `A` and the sheet,
times `a`, falls along the step `u` into that face along `A` corrected along the field to the
level. -/
theorem IsCarriedSheet.rim_falls_of_level (hN : 0 < N) (hreg : L.IsRegular) (hκ₁ : κ ≤ 1 / 16)
    {a η : ℝ} (ha : a = 1 ∨ a = -1) {g : Space → ℂ}
    (hg : IsCarriedSheet N κ L c₀ P (collarSheet P a η) e g)
    (hlev : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), ∀ v o, IsNear v (latticeCoords N y) →
      octantCube v o ∈ cubesAt (latticeCoords N y) →
        (∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
          faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
        a * (g y).im < -(3 / 4 * ‖g y‖))
    (hplane : IsPlanarAt L.sheets L.neg v o A B C) (ho : SameRegion L.sheets c₀ (octantCube v o))
    (he : IsExposed L.sheets v o B) (hunit : faceUnit L.sheets L.neg v o B = -a)
    {d : Plane → ℤ} (hd : IsDirection L.sheets v o d) {u : ℝ × ℝ × ℝ}
    (hu : ∀ r, pointCoord r u = if r = A then sideSgn (o.side A) else 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c})
    (hval : cellValue L.sheets κ p = 15 / 16) (hpA : |pointCoord A p - normalCoord A v| ≤ 3 / 8)
    (hpB : |pointCoord B p - normalCoord B v| ≤ 3 / 8)
    (hpC : |pointCoord C p - normalCoord C v| ∈ Icc (1 / 32 : ℝ) (7 / 32))
    (hsec : p ∈ closedSector L.sheets v o) (him : |(g (latticeSpace N p)).im| ≤ 1 / 2) :
    |pointCoord A p - normalCoord A v| < κ / 4 ∧
      a * fderiv ℝ (fun z => (g (latticeSpace N z)).im) p
        (fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) (-directionVec d) • u -
          fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) u • (-directionVec d)) < 0 := by
  have hac := hreg.acute
  have h := hg.model
  have hκ := h.pos
  have hκ1 : κ ≤ 1 := hκ₁.trans (by norm_num)
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  set y := latticeSpace N p with hy
  set q := magnify κ v p with hq
  have hyp : latticeCoords N y = p := latticeCoords_latticeSpace hN p
  have hnear : IsNear v p := fun r => by
    rcases plane_cases hplane.ne hplane.neA hplane.neB r with rfl | rfl | rfl <;>
      linarith [hpC.2]
  obtain ⟨c, ⟨b, hb, rfl⟩, hbp⟩ := hsec
  have hF : sectorFun L.sheets v o q = 15 / 16 := by
    rw [← hval, cellValue_eq hac hκ hκ1 hp hnear hbp, sectorFun, sectorFun,
      sector_eq_of_sameSector hb, hq]
  have hvy : vertexNear N y = v := ext_normalCoord fun r => by
    have h8 : |pointCoord r p - normalCoord r v| ≤ 3 / 8 := by
      rcases plane_cases hplane.ne hplane.neA hplane.neB r with rfl | rfl | rfl <;>
        linarith [hpC.2]
    obtain ⟨h₁, h₂⟩ := abs_le.1 h8
    rw [normalCoord_vertexNear, ← pointCoord_latticeCoords, hyp, Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) := by
    rw [mem_frontier_roundedPart_iff hN hac hκ hκ1, mem_roundedPart_iff_cellValue hac hκ hκ1, hyp]
    refine ⟨⟨hp, hval.ge⟩, ?_⟩
    rw [← hval, ← hyp]
    rfl
  obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e '' P.edge :=
    h.edge ▸ (toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ1).2 hfr
  have hey : e.symm (Canon.toSphereThree y) = x := by rw [← hxy, e.symm_apply_apply]
  -- the sheet read in the lattice
  set H : ℝ × ℝ × ℝ → ℝ := fun z => P.height (e.symm (Canon.toSphereThree (latticeSpace N z)))
  set S : ℝ × ℝ × ℝ → ℝ := fun z => P.sign (e.symm (Canon.toSphereThree (latticeSpace N z)))
  have hgim : ∀ z,
      (g (latticeSpace N z)).im = -(a * lift (H z / η - ledge (a * S z))) := fun z => by
    rw [hg.eq_sheet _ _ (e.apply_symm_apply _).symm, collarSheet, Detection.Collar.turn_im]
    rfl
  have hH0 : H p = 0 := by
    show P.height (e.symm (Canon.toSphereThree y)) = 0
    rw [hey]
    exact hx
  have hsmall : |lift (ledge (a * S p))| ≤ 1 / 2 := by
    have e₁ := hgim p
    rw [hH0, zero_div, zero_sub] at e₁
    have : |(g y).im| = |lift (ledge (a * S p))| := by
      rw [hy, e₁, abs_neg, abs_mul, show |a| = 1 by rcases ha with rfl | rfl <;> simp, one_mul]
      simp only [lift]
      rw [show 4 * -ledge (a * S p) / (1 + 4 * (-ledge (a * S p)) ^ 2) =
        -(4 * ledge (a * S p) / (1 + 4 * ledge (a * S p) ^ 2)) by ring, abs_neg]
    exact this ▸ him
  have hpart : a * S p ∈ Ioo (-1 : ℝ) 0 := by
    constructor <;> by_contra! hle
    · rw [Detection.Collar.ledge_of_le hle] at hsmall
      norm_num [lift] at hsmall
    · rw [Detection.Collar.ledge_of_nonneg hle] at hsmall
      norm_num [lift] at hsmall
  have hnorm : ‖g y‖ = 1 := by
    rw [hg.eq_sheet x y hxy.symm, collarSheet, Detection.Collar.norm_turn ha2]
  -- both signs are near
  have hmag : magnified N κ v y = q := by
    rw [hq, magnify_eq_magnifyAt, show magnified N κ v y = magnifyAt κ v (latticeCoords N y) from
      rfl, hyp]
  have hsa : SameSector L.sheets v o (octantOf N y) := by
    refine hb.trans (sameSector_of_pairwise hac hp.2 hbp ?_)
    rw [← hvy, ← hyp]
    exact mem_closedCube_cubeOf N y
  have hedge : x ∈ P.edge := hx
  have hno : ¬IsShareOfSign L.sheets L.neg v o q (-a) := fun hs => by
    have := hlev y hfr v b (by rw [hyp]; exact hnear) (by rw [hyp]; exact hbp) fun f hf hfa => by
      obtain ⟨hfs, hfe⟩ := mem_sectorFaces.1 hf
      rw [hyp]
      by_contra hne
      obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
      have := hs f.1 f.2 (hb.trans hfs) hfe hw hw'
      rcases ha with rfl | rfl <;> linarith
    rw [hnorm] at this
    rcases ha with rfl | rfl <;> linarith [(abs_le.1 him).1, (abs_le.1 him).2]
  have hyes : ¬IsShareOfSign L.sheets L.neg v o q a := fun hs => by
    have hiff := isShareOfSign_iff_isPureAt (κ := κ) (L := L) hvy hsa
    have hSp : a * P.sign x < 0 := by
      rw [← hey]; exact hpart.2
    rcases ha with rfl | rfl
    · have := h.sign_pos x hedge y hxy.symm ((hiff false).1 (by simpa [hmag] using hs))
      linarith
    · have := h.sign_neg x hedge y hxy.symm ((hiff true).1 (by simpa [hmag] using hs))
      linarith
  obtain ⟨hneg, hpos⟩ : ¬IsShareOfSign L.sheets L.neg v o q (-1) ∧
      ¬IsShareOfSign L.sheets L.neg v o q 1 := by
    rcases ha with rfl | rfl
    · exact ⟨hno, hyes⟩
    · exact ⟨hyes, by simpa using hno⟩
  have hqA := hplane.abs_lt_of_mixed (hac v) hF hneg hpos
  have hqB := hplane.swap.abs_lt_of_mixed (hac v) hF hneg hpos
  have hpA' : |pointCoord A p - normalCoord A v| < κ / 4 := by
    have := hqA
    rw [hq, pointCoord_magnify, abs_div, abs_of_pos hκ, div_lt_iff₀ hκ] at this
    linarith
  refine ⟨hpA', ?_⟩
  -- the tangent of the level
  have hqC : |pointCoord C q - normalCoord C v| = |pointCoord C p - normalCoord C v| / κ := by
    rw [hq, pointCoord_magnify, abs_div, abs_of_pos hκ]
  have hsigns := h.hasFaceSigns_of_planar hN hac hplane ho (q₀ := q)
    (by rw [hqC, lt_div_iff₀ hκ]; linarith [hpC.1])
    (by rw [hqC, mul_div_cancel₀ _ hκ.ne']; linarith [hpC.2])
  set F' := fderiv ℝ (sectorFun L.sheets v o) q
  have hFd : F' (directionVec d) < 0 :=
    fderiv_sectorFun_neg hd (by rw [hF]; norm_num) (by rw [hF]; norm_num)
  set s := F' u / -F' (directionVec d) with hs
  set W := u + s • directionVec d with hW
  have hFW : F' W = 0 := by
    rw [hW, map_add, map_smul, smul_eq_mul, hs, div_mul_eq_mul_div, div_neg, mul_div_assoc,
      div_self hFd.ne, mul_one, add_neg_cancel]
  have hcW : ∀ r, pointCoord r W = pointCoord r u + s * d r := fun r => by
    rw [← pointCoord_directionVec d r, hW]
    cases r <;> rfl
  have hdC : (d C : ℝ) = 0 := by
    rw [(hd.1 C).2 fun b hb => hplane.free b hb, Int.cast_zero]
  have hfall := hplane.fderiv_rim_neg (hac v) hd .refl he ha hunit hsigns hF hneg hpos hqA hqB
    (W := W) (by rw [hcW, hu, if_neg hplane.neA.symm, hdC, mul_zero, add_zero]) hFW (c := -s)
    (by rw [hcW, hu, if_pos rfl]; ring) (by rw [hcW, hu, if_neg hplane.ne.symm]; ring)
  rw [show F' (-directionVec d) • u - F' u • (-directionVec d) = -F' (directionVec d) • W by
      rw [map_neg, hW, smul_add, smul_smul, hs, mul_div_cancel₀ _ (neg_ne_zero.2 hFd.ne),
        smul_neg, sub_neg_eq_add]]
  rw [map_smul, smul_eq_mul, mul_left_comm]
  refine mul_neg_of_pos_of_neg (neg_pos.2 hFd) ?_
  -- derivatives of the height and of the sign along it
  obtain ⟨T, hT⟩ := exists_latticeSpace_eq (N := N) hN
  have hHs : ContDiff ℝ ∞ fun z => P.height (e.symm (Canon.toSphereThree z)) :=
    (Detection.comp_toSphereThree (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).1
  have hSs : ContDiff ℝ ∞ fun z => P.sign (e.symm (Canon.toSphereThree z)) :=
    (Detection.comp_toSphereThree (P.contMDiff_sign.comp e.symm.contMDiff)).1
  have hdH : HasFDerivAt H
      ((fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y).comp T) p := by
    have := (hHs.differentiable (by simp) (T p)).hasFDerivAt.comp p T.hasFDerivAt
    rw [hT] at this
    exact this
  have hHW : fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y (T W) = 0 := by
    obtain ⟨k, hk⟩ := h.exists_fderiv_height_eq_smul hN hac hedge hxy.symm
    rw [hk, smul_apply, hvy, fderiv_sectorValue, hmag, hT, latticeCoords_latticeSpace hN,
      show sectorFun L.sheets v (octantOf N y) = sectorFun L.sheets v o from funext fun z => by
        rw [sectorFun, sectorFun, sector_eq_of_sameSector hsa], map_smul, hFW, smul_zero,
      smul_zero]
  have hGd := hsigns.differentiable q ⟨rfl, hqA.le, hqB.le⟩
  have hdS : HasFDerivAt S ((fderiv ℝ (fun q => P.sign (e.symm (Canon.toSphereThree
      (latticeSpace N (magnifyAt κ⁻¹ v q))))) q).comp
        (κ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) p := by
    refine (hGd.hasFDerivAt.comp p (hasFDerivAt_magnify κ v p)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp only [S, Function.comp_apply, magnify_eq_magnifyAt, magnifyAt_inv_magnifyAt hκ.ne']
  have hled : HasDerivAt ledge (deriv ledge (a * S p)) (a * S p) :=
    (Detection.Collar.contDiff_ledge.differentiable (by simp) _).hasDerivAt
  have hin := (hdH.mul_const η⁻¹).sub (hled.comp_hasFDerivAt p (hdS.const_mul a))
  have hall := (((Detection.Collar.hasDerivAt_lift (H p * η⁻¹ - (ledge ∘ fun z => a * S z) p)
    ).comp_hasFDerivAt p hin).const_mul a).neg
  have hev : (fun z => (g (latticeSpace N z)).im) =ᶠ[𝓝 p]
      fun z => -(a * (lift ∘ fun z => H z * η⁻¹ - (ledge ∘ fun z => a * S z) z) z) :=
    Eventually.of_forall fun z => by
      simp [hgim, div_eq_mul_inv]
  rw [(hall.congr_of_eventuallyEq hev).fderiv]
  simp only [Function.comp_apply, hH0, zero_mul, zero_sub, ContinuousLinearMap.comp_apply,
    smul_apply, sub_apply, neg_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, hHW,
    mul_zero]
  set ℓ := ledge (a * S p)
  set G' := fderiv ℝ (fun q => P.sign (e.symm (Canon.toSphereThree
    (latticeSpace N (magnifyAt κ⁻¹ v q))))) q W
  have hℓ : ℓ ^ 2 < 1 / 4 := by
    have h₁ := Detection.Collar.strictMonoOn_ledge (a := -1) ⟨le_rfl, by norm_num⟩
      ⟨hpart.1.le, hpart.2.le⟩ hpart.1
    have h₂ := Detection.Collar.strictMonoOn_ledge (b := 0) ⟨hpart.1.le, hpart.2.le⟩
      ⟨by norm_num, le_rfl⟩ hpart.2
    rw [Detection.Collar.ledge_of_le le_rfl] at h₁
    rw [Detection.Collar.ledge_of_nonneg le_rfl] at h₂
    nlinarith
  have h₁ : 0 < 4 * (1 - 4 * (-ℓ) ^ 2) / (1 + 4 * (-ℓ) ^ 2) ^ 2 :=
    div_pos (by nlinarith) (by positivity)
  have h₂ : 0 < deriv ledge (a * S p) := by
    have e₁ : deriv ledge (a * S p) = deriv (fun s => Real.smoothTransition (s + 1)) (a * S p) :=
      deriv_sub_const _
    rw [e₁, deriv_comp_add_const]
    exact Port.deriv_smoothTransition_pos (by linarith [hpart.1]) (by linarith [hpart.2])
  calc a * -(a * (4 * (1 - 4 * (-ℓ) ^ 2) / (1 + 4 * (-ℓ) ^ 2) ^ 2 *
        -(deriv ledge (a * S p) * (a * (κ⁻¹ * G')))))
      = a ^ 2 * (4 * (1 - 4 * (-ℓ) ^ 2) / (1 + 4 * (-ℓ) ^ 2) ^ 2 * deriv ledge (a * S p) *
          κ⁻¹) * (a * G') := by ring
    _ < 0 := by
      rw [ha2, one_mul]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos h₁ h₂) (inv_pos.2 hκ)) hfall

/-- **Within a quarter of a vertex the field is against its direction.** -/
theorem collarField_eq_neg_directionVec {sheets : Set Square} {R : Set Vertex}
    (hac : ∀ u, IsAcuteAt sheets u) {p : ℝ × ℝ × ℝ} (hp : p ∈ openCells sheets R)
    (hv : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 4) (ho : octantCube v o ∈ cubesAt p)
    {d : Plane → ℤ} (hd : IsDirection sheets v o d) : collarField sheets p = -directionVec d := by
  rw [collarField, mixedField, neg_inj, ← one_smul ℝ (directionVec d), ← sum_vertexWeight p,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  set w := octantCube (upperCorner p) b
  by_cases hw : vertexWeight w p = 0
  · simp [hw]
  have hwv : w = v := ext_normalCoord fun q => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (isNear_of_vertexWeight_ne_zero hw q)
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hv q)
    have hwq := hw
    rw [vertexWeight, cubeWeight] at hwq
    have hc := Finset.prod_ne_zero_iff.1 hwq q (mem_planes q)
    rw [pointCoord_add_halfStep, cellWeight] at hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (normalCoord q w : ℝ) ≤ normalCoord q v - 1 := by
        exact_mod_cast (show normalCoord q w ≤ normalCoord q v - 1 by omega)
      rw [step_of_ge (by linarith), step_of_ge (by linarith), sub_self] at hc
      exact hc rfl
    · have : (normalCoord q v : ℝ) + 1 ≤ normalCoord q w := by
        exact_mod_cast (show normalCoord q v + 1 ≤ normalCoord q w by omega)
      rw [step_of_le (by linarith), step_of_le (by linarith), sub_self] at hc
      exact hc rfl
  rw [hwv, directionAt_eq hac hp.2 ho hd]

/-- A closed sector is closed. -/
theorem isClosed_closedSector (sheets : Set Square) (v : Vertex) (o : Octant) :
    IsClosed (closedSector sheets v o) := by
  have e : closedSector sheets v o = ⋃ c ∈ sectorCubes sheets v o, closedCube c := by
    ext p
    simp [closedSector, cubesAt]
  rw [e]
  exact ((Set.toFinite _).image _).isClosed_biUnion fun c _ => isClosed_closedCube c

/-- **The band of the rim.**  In a band below the level a carried parallel sheet falls, next to
every vertex with a free axis, as on the level. -/
theorem IsCarriedSheet.exists_rimBand (hN : 0 < N) (hreg : L.IsRegular) (hκ₁ : κ ≤ 1 / 16)
    {a η : ℝ} (ha : a = 1 ∨ a = -1) {g : Space → ℂ}
    (hg : IsCarriedSheet N κ L c₀ P (collarSheet P a η) e g)
    (hlev : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), ∀ v o, IsNear v (latticeCoords N y) →
      octantCube v o ∈ cubesAt (latticeCoords N y) →
        (∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
          faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
        a * (g y).im < -(3 / 4 * ‖g y‖)) :
    ∃ b₀ < (15 / 16 : ℝ), ∀ v o A B C, IsPlanarAt L.sheets L.neg v o A B C →
      SameRegion L.sheets c₀ (octantCube v o) → IsExposed L.sheets v o B →
      faceUnit L.sheets L.neg v o B = -a → ∀ d, IsDirection L.sheets v o d →
      ∀ u : ℝ × ℝ × ℝ, (∀ r, pointCoord r u = if r = A then sideSgn (o.side A) else 0) →
      ∀ p ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c},
        cellValue L.sheets κ p ∈ Icc b₀ (15 / 16) →
        |pointCoord A p - normalCoord A v| ≤ 3 / 8 → |pointCoord B p - normalCoord B v| ≤ 3 / 8 →
        |pointCoord C p - normalCoord C v| ∈ Icc (1 / 32 : ℝ) (7 / 32) →
        p ∈ closedSector L.sheets v o → |(g (latticeSpace N p)).im| ≤ 1 / 2 →
          |pointCoord A p - normalCoord A v| < κ / 4 ∧
            a * fderiv ℝ (fun z => (g (latticeSpace N z)).im) p
              (fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) (-directionVec d) • u -
                fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) u • (-directionVec d)) < 0 := by
  classical
  have hac := hreg.acute
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ {c | SameRegion L.sheets c₀ c} ↔
      s.cubeOn false ∈ {c | SameRegion L.sheets c₀ c}) := fun s hs =>
    ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
      fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩
  have : Fintype Plane := ⟨planes, mem_planes⟩
  choose d₀ hd₀ using fun v o => (hac v).exists_direction o
  let u₀ : Octant → Plane → ℝ × ℝ × ℝ := fun o A =>
    ofCoord fun r => if r = A then sideSgn (o.side A) else 0
  let g₀ : ℝ × ℝ × ℝ → ℝ := fun z => (g (latticeSpace N z)).im
  have hg₀ : ContDiff ℝ ∞ g₀ :=
    Complex.imCLM.contDiff.comp (hg.contDiff.comp contDiff_latticeSpace)
  let X : Vertex → Octant → Plane → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v o A p =>
    fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) (-directionVec (d₀ v o)) • u₀ o A -
      fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) (u₀ o A) • (-directionVec (d₀ v o))
  have hX : ∀ v o A, Continuous fun p => a * fderiv ℝ g₀ p (X v o A p) := fun v o A => by
    have hF : ∀ z, Continuous fun p => fderiv ℝ (sectorFun L.sheets v o) (magnify κ v p) z :=
      fun z => ((contDiff_sectorFun.continuous_fderiv (by simp)).comp
        (contDiff_magnify κ v).continuous).clm_apply continuous_const
    exact continuous_const.mul ((hg₀.continuous_fderiv (by simp)).clm_apply
      (((hF _).smul continuous_const).sub ((hF _).smul continuous_const)))
  have hdist : ∀ v r, Continuous fun p => |pointCoord r p - (normalCoord r v : ℝ)| := fun v r =>
    ((contDiff_pointCoord r).continuous.sub continuous_const).abs
  let T : Vertex → Octant × Plane × Plane × Plane → Set (ℝ × ℝ × ℝ) := fun v i =>
    {p | IsPlanarAt L.sheets L.neg v i.1 i.2.1 i.2.2.1 i.2.2.2 ∧
      SameRegion L.sheets c₀ (octantCube v i.1) ∧ IsExposed L.sheets v i.1 i.2.2.1 ∧
      faceUnit L.sheets L.neg v i.1 i.2.2.1 = -a} ∩
    {p | |pointCoord i.2.1 p - normalCoord i.2.1 v| ≤ 3 / 8} ∩
    {p | |pointCoord i.2.2.1 p - normalCoord i.2.2.1 v| ≤ 3 / 8} ∩
    {p | |pointCoord i.2.2.2 p - normalCoord i.2.2.2 v| ∈ Icc (1 / 32 : ℝ) (7 / 32)} ∩
    closedSector L.sheets v i.1 ∩ {p | |g₀ p| ≤ 1 / 2} ∩
    ({p | κ / 4 ≤ |pointCoord i.2.1 p - normalCoord i.2.1 v|} ∪
      {p | 0 ≤ a * fderiv ℝ g₀ p (X v i.1 i.2.1 p)})
  let box : Vertex → Set (ℝ × ℝ × ℝ) := fun v =>
    {p | ∀ r, |pointCoord r p - normalCoord r v| ≤ 1}
  have hclosed : IsClosed (⋃ v, box v ∩ ⋃ i, T v i) := by
    refine isClosed_iUnion_box (fun v => (?_ : IsClosed (box v)).inter
      (isClosed_iUnion_of_finite fun i => ?_)) fun v p hp => hp.1
    · simp only [box, Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_le (hdist v r) continuous_const
    · exact ((((((isClosed_const.inter (isClosed_le (hdist v _) continuous_const)).inter
        (isClosed_le (hdist v _) continuous_const)).inter
        (isClosed_Icc.preimage (hdist v _))).inter (isClosed_closedSector _ _ _)).inter
        (isClosed_le hg₀.continuous.abs continuous_const)).inter
        ((isClosed_le continuous_const (hdist v _)).union
          (isClosed_le continuous_const (hX v _ _))))
  obtain ⟨b₀, hb₀, hlow⟩ := exists_level_of_disjoint hac L.squares.finite_toSet hR hg.model.pos
    hg.model.le_one hclosed fun p hp hval hmem => by
      obtain ⟨v, -, hv⟩ := Set.mem_iUnion.1 hmem
      obtain ⟨⟨o, A, B, C⟩, ⟨⟨⟨⟨⟨⟨hplane, ho, he, hunit⟩, hA⟩, hB⟩, hC⟩, hsec⟩, him⟩, hbad⟩ :=
        Set.mem_iUnion.1 hv
      obtain ⟨h₁, h₂⟩ := hg.rim_falls_of_level hN hreg hκ₁ ha hlev hplane ho he hunit (hd₀ v o)
        (u := u₀ o A) (fun r => pointCoord_ofCoord _ r) hp hval hA hB hC hsec him
      exact hbad.elim (not_le.2 h₁) (not_le.2 h₂)
  refine ⟨b₀, hb₀, fun v o A B C hplane ho he hunit d hd u hu p hp hval hA hB hC hsec him => ?_⟩
  obtain rfl : d = d₀ v o := hd.eq_of_sameSector (hd₀ v o) .refl
  obtain rfl : u = u₀ o A := ext_pointCoord fun r => by rw [hu, pointCoord_ofCoord]
  by_contra hnot
  refine hlow p hp hval (Set.mem_iUnion.2 ⟨v, fun r => ?_, Set.mem_iUnion.2
    ⟨(o, A, B, C), ⟨⟨⟨⟨⟨⟨hplane, ho, he, hunit⟩, hA⟩, hB⟩, hC⟩, hsec⟩, him⟩, ?_⟩⟩)
  · rcases plane_cases hplane.ne hplane.neA hplane.neB r with rfl | rfl | rfl <;>
      linarith [hC.2]
  · by_cases h₁ : κ / 4 ≤ |pointCoord A p - normalCoord A v|
    · exact Or.inl h₁
    · exact Or.inr (show 0 ≤ a * fderiv ℝ g₀ p (X v o A p) from
        not_lt.1 fun h₂ => hnot ⟨not_le.1 h₁, h₂⟩)

/-- **The rim is a graph next to a straight endpoint.**  A carried parallel sheet extended over
the collar from a level high enough falls, where its imaginary part is small on a face of the other
sign next to a vertex where the edge goes straight on, along the step into that face. -/
theorem IsCarriedSheet.exists_rimGraph (hN : 0 < N) (hreg : L.IsRegular) (hκ₁ : κ ≤ 1 / 16)
    {a η : ℝ} (ha : a = 1 ∨ a = -1) {g : Space → ℂ}
    (hg : IsCarriedSheet N κ L c₀ P (collarSheet P a η) e g)
    (hlev : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), ∀ v o, IsNear v (latticeCoords N y) →
      octantCube v o ∈ cubesAt (latticeCoords N y) →
        (∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
          faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
        a * (g y).im < -(3 / 4 * ‖g y‖))
    (hstraight : ∀ v C, ¬(3 : ℤ) ∣ normalCoord C v → ∀ o A B, A ≠ B → A ≠ C → B ≠ C →
      IsPlanarAt L.sheets L.neg v o A B C) :
    ∃ b₀ < (15 / 16 : ℝ), ∀ (b : ℝ) (g' : Space → ℂ), b₀ ≤ b → 7 / 8 < b → b ≤ 15 / 16 →
      (∃ (r : Space → ℝ × ℝ × ℝ) (c : ℝ), ContDiffOn ℝ ∞ r (openRegion N L.sheets c₀) ∧
        (∀ y ∈ openRegion N L.sheets c₀,
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b →
            cellValue L.sheets κ (r y) = c) ∧
        ∀ y ∈ openRegion N L.sheets c₀,
        sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
          ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
            (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
              ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
            b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
            ∀ z, latticeCoords N z = γ τ → g' y = unitValue (g z)) →
      ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
        IsSectorExtension N L c₀ v o₀ g' G → ∀ f ∈ sectorFaces L.sheets v o₀,
          faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ r s : Plane, r ≠ f.2 → s ≠ f.2 → r ≠ s →
            ¬(3 : ℤ) ∣ normalCoord r v →
            ∀ y ∈ faceBox N v f.1 f.2,
              |y (axisIndex r) * N - normalCoord r v| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
              |y (axisIndex s) * N - normalCoord s v| ≤ 5 / 16 → |(G y).im| ≤ 1 / 2 →
                a * fderiv ℝ (fun z => (G z).im) y
                  (EuclideanSpace.single (axisIndex s) (sideSgn (f.1.side s))) < 0 := by
  obtain ⟨b₀, hb₀, hband⟩ := hg.exists_rimBand hN hreg hκ₁ ha hlev
  refine ⟨b₀, hb₀, fun b g' hb h78 hb15 hret v o₀ ho₀ G hG f hf hunit C A hCB hAB hCA hstr y hy
    hyC hyA him => ?_⟩
  obtain ⟨o, B⟩ := f
  obtain ⟨r, c, hrs, hlevel, hcurve⟩ := hret
  obtain ⟨hsec, he⟩ := mem_sectorFaces.1 hf
  have hac := hreg.acute
  have hκ := hg.model.pos
  have hκ1 := hg.model.le_one
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hplane := hstraight v C hstr o A B hAB hCA.symm hCB.symm
  have ho : SameRegion L.sheets c₀ (octantCube v o) := ho₀.trans hsec.sameRegion
  set R := {c | SameRegion L.sheets c₀ c}
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R) := fun s hs =>
    ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
      fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩
  have hopen : ∀ {z}, z ∈ openCells L.sheets R → latticeSpace N z ∈ openRegion N L.sheets c₀ :=
    fun {z} hz => by rwa [openRegion_eq hac, mem_preimage, latticeCoords_latticeSpace hN]
  have hvalue : ∀ z, sectorValue N κ L.sheets (vertexNear N (latticeSpace N z))
      (octantOf N (latticeSpace N z)) (latticeSpace N z) = cellValue L.sheets κ z := fun z => by
    conv_rhs => rw [← latticeCoords_latticeSpace hN z]
    rfl
  have hcurve' : ∀ x ∈ openCells L.sheets R, cellValue L.sheets κ x ≤ b →
      ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = x ∧ γ τ = r (latticeSpace N x) ∧
        (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets R ∧
          ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
        b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
        ∀ z, latticeCoords N z = γ τ → g' (latticeSpace N x) = unitValue (g z) := fun x hx hxb => by
    obtain ⟨τ, γ, h₁, h₂, h₃⟩ := hcurve _ (hopen hx) (by rw [hvalue]; linarith)
    exact ⟨τ, γ, h₁, h₂.trans (latticeCoords_latticeSpace hN x), h₃⟩
  set p := latticeCoords N y
  have hpo : octantCube v o ∈ cubesAt p := mem_octantBox_iff.1 hy.1
  have hpB : pointCoord B p = normalCoord B v := (pointCoord_latticeCoords B y).trans hy.2
  have hpA : |pointCoord A p - normalCoord A v| ≤ 5 / 16 := by
    rw [pointCoord_latticeCoords]; exact hyA
  have hpC : |pointCoord C p - normalCoord C v| ∈ Icc (1 / 8 : ℝ) (3 / 16) := by
    rw [pointCoord_latticeCoords]; exact hyC
  -- the bounds of the level
  have hc : b ≤ c ∧ c ≤ 15 / 16 := by
    have hnear : IsNear v p := fun q => by
      rcases plane_cases hplane.ne hplane.neA hplane.neB q with rfl | rfl | rfl
      · linarith
      · simp [hpB]
      · linarith [hpC.2]
    have hlow := (((contDiff_sectorFun.comp (contDiff_magnify κ v)).continuous.continuousAt
      (x := p)).eventually (gt_mem_nhds ((sectorFun_magnify_le (o := o) hac hR hκ hnear ho
        (notMem_openCells_of_face hac he hpo hpB)).trans_lt h78))).and (eventually_isNear hnear)
    obtain ⟨x, ⟨hxb, hxn⟩, hxc⟩ :=
      ((mem_closure_iff_frequently.1 (mem_closure_openCube hpo)).and_eventually hlow).exists.imp
        fun _ h => h.symm
    have hxU := openCube_subset_openCells (sheets := L.sheets) (R := R) ho hxc
    have hxb' : cellValue L.sheets κ x < b := by
      rw [cellValue_eq hac hκ hκ1 hxU hxn fun q => ⟨(hxc q).1.le, (hxc q).2.le⟩]
      exact hxb
    obtain ⟨τ, γ, -, -, hγ, -, hlo, hhi, -⟩ := hcurve' x hxU hxb'.le
    rw [hγ, hlevel _ (hopen hxU) (by rw [hvalue]; exact hxb'.le)] at hlo hhi
    exact ⟨hlo, hhi⟩
  -- the end of the point
  set g₀ : ℝ × ℝ × ℝ → ℝ := fun z => (g (latticeSpace N z)).im
  set G₀ : Space → ℝ := fun z => (G z).im
  have hg₀ : ContDiff ℝ ∞ g₀ :=
    Complex.imCLM.contDiff.comp (hg.contDiff.comp contDiff_latticeSpace)
  have hG₀ : ContDiff ℝ ∞ G₀ := Complex.imCLM.contDiff.comp hG.1
  have hEq : ∀ x ∈ openCells L.sheets R, octantCube v o ∈ cubesAt x →
      cellValue L.sheets κ x ≤ b → G₀ (latticeSpace N x) = g₀ (r (latticeSpace N x)) :=
    fun x hx hxo hxb => by
    obtain ⟨τ, γ, -, -, hγ, -, -, -, hval⟩ := hcurve' x hx hxb
    show (G (latticeSpace N x)).im = (g (latticeSpace N (r (latticeSpace N x)))).im
    rw [hG.2 ⟨mem_iUnion₂.2 ⟨o, hsec, mem_octantBox_iff.2 (by
        rwa [latticeCoords_latticeSpace hN])⟩, hopen hx⟩,
      hval (latticeSpace N (γ τ)) (latticeCoords_latticeSpace hN _), hγ, unitValue_eq_self]
    rw [hg.eq_sheet _ _ (e.apply_symm_apply _).symm, collarSheet,
      Detection.Collar.norm_turn ha2]
  obtain ⟨q, hqU, hqc, hqy, hqsec, hGq, hdG⟩ := exists_rimEnd (r := fun x => r (latticeSpace N x))
    (h := g₀) (G := fun x => G₀ (latticeSpace N x)) hac L.squares.finite_toSet hR hκ hκ₁ h78
    (hrs.comp contDiff_latticeSpace.contDiffOn fun x hx => hopen hx)
    (fun x hx hxb => hlevel _ (hopen hx) (by rw [hvalue]; exact hxb))
    (fun x hx hxb => by
      obtain ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hcurve' x hx hxb
      exact ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆⟩)
    (fun _ _ _ => hg₀.contDiffAt) (hG₀.comp contDiff_latticeSpace) ho he hpo hpB hEq
  have hpy : latticeSpace N p = y := latticeSpace_latticeCoords hN y
  have hqv : ∀ t, |pointCoord t q - normalCoord t v| ≤
      κ / 4 + |pointCoord t p - normalCoord t v| := fun t =>
    (abs_sub_le _ (pointCoord t p) _).trans (add_le_add_left (hqy t).1 _)
  have hnq : IsNear v q := fun t => by
    rcases plane_cases hplane.ne hplane.neA hplane.neB t with rfl | rfl | rfl
    · linarith [hqv t]
    · have := hqv t; rw [hpB, sub_self, abs_zero] at this; linarith
    · linarith [hqv t, hpC.2]
  obtain ⟨a', ha'⟩ := exists_octantCube_mem hnq
  have hsa : SameSector L.sheets v o a' := hqsec v o a' (fun t => by
    rcases plane_cases hplane.ne hplane.neA hplane.neB t with rfl | rfl | rfl
    · linarith
    · rw [hpB, sub_self, abs_zero]; norm_num
    · linarith [hpC.2]) rfl ha'
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  set σ := sideSgn (o.side A)
  have hu : ∀ t, pointCoord t (σ • axisUnit A) = if t = A then σ else 0 := fun t => by
    rw [show pointCoord t (σ • axisUnit A) = σ * pointCoord t (axisUnit A) by cases t <;> rfl,
      pointCoord_axisUnit, mul_ite, mul_one, mul_zero]
  have himq : |g₀ q| ≤ 1 / 2 := by
    rw [← hGq]
    simpa only [hpy] using him
  obtain ⟨hqA, hfall⟩ := hband v o A B C hplane ho he hunit d hd _ hu q hqU
    (by rw [hqc]; exact ⟨hb.trans hc.1, hc.2⟩) (by linarith [hqv A])
    (by have := hqv B; rw [hpB, sub_self, abs_zero] at this; linarith)
    ⟨by linarith [abs_sub_le (pointCoord C p) (pointCoord C q) (normalCoord C v : ℝ),
      (abs_sub_comm (pointCoord C q) (pointCoord C p) ▸ (hqy C).1), hpC.1],
      by linarith [hqv C, hpC.2]⟩ ⟨_, ⟨a', hsa, rfl⟩, ha'⟩ himq
  -- the differential there
  have hw := hdG (σ • axisUnit A) fun t ht => by
    rcases eq_or_ne t A with rfl | hne
    · refine ⟨normalCoord t v, ?_⟩
      linarith [abs_sub_le (pointCoord t p) (pointCoord t q) (normalCoord t v : ℝ),
        (abs_sub_comm (pointCoord t q) (pointCoord t p) ▸ (hqy t).1)]
    · exact absurd ((hu t).trans (if_neg hne)) ht
  have hfield : collarField L.sheets q = -directionVec d := by
    obtain ⟨d', hd'⟩ := (hac v).exists_direction a'
    rw [hd.eq_of_sameSector hd' hsa]
    refine collarField_eq_neg_directionVec hac hqU (fun t => ?_) ha' hd'
    rcases plane_cases hplane.ne hplane.neA hplane.neB t with rfl | rfl | rfl
    · linarith
    · have := hqv t; rw [hpB, sub_self, abs_zero] at this; linarith
    · linarith [hqv t, hpC.2]
  set F' := fderiv ℝ (sectorFun L.sheets v o) (magnify κ v q)
  have hderiv : ∀ z, fderiv ℝ (cellValue L.sheets κ) q z = κ⁻¹ * F' z := fun z => by
    have hev : cellValue L.sheets κ =ᶠ[𝓝 q] sectorFun L.sheets v o ∘ magnify κ v :=
      (eventually_cellValue_eq hac hκ hκ1 hqU hnq ha').trans (Eventually.of_forall fun z => by
        show sectorFun L.sheets v a' (magnify κ v z) = sectorFun L.sheets v o (magnify κ v z)
        rw [sectorFun, sectorFun, sector_eq_of_sameSector hsa])
    rw [hev.fderiv_eq, (((contDiff_sectorFun (sheets := L.sheets) (v := v) (o := o)).differentiable
      (by simp) (magnify κ v q)).hasFDerivAt.comp q (hasFDerivAt_magnify κ v q)).fderiv]
    simp [F']
  have hFq : sectorFun L.sheets v o (magnify κ v q) = c := by
    rw [← hqc, cellValue_eq hac hκ hκ1 hqU hnq ha', sectorFun, sectorFun,
      sector_eq_of_sameSector hsa]
  have hpos : 0 < F' (-directionVec d) := by
    rw [map_neg, neg_pos]
    exact fderiv_sectorFun_neg hd (by rw [hFq]; linarith [hc.1]) (by rw [hFq]; linarith [hc.2])
  rw [hfield, hderiv, hderiv, mul_div_mul_left _ _ (inv_ne_zero hκ.ne')] at hw
  have hslope : a * fderiv ℝ (fun x => G₀ (latticeSpace N x)) p (σ • axisUnit A) < 0 := by
    have e₁ : F' (-directionVec d) • (σ • axisUnit A) - F' (σ • axisUnit A) • -directionVec d =
        F' (-directionVec d) •
          (σ • axisUnit A - (F' (σ • axisUnit A) / F' (-directionVec d)) • -directionVec d) := by
      rw [smul_sub, smul_smul _ (F' (σ • axisUnit A) / _), mul_div_cancel₀ _ hpos.ne']
    rw [e₁, map_smul, smul_eq_mul, mul_left_comm, ← hw] at hfall
    exact (pos_iff_neg_of_mul_neg hfall).1 hpos
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  have hsingle : EuclideanSpace.single (axisIndex A) σ =
      σ • EuclideanSpace.single (axisIndex A) (1 : ℝ) := by
    ext i; simp
  show a * fderiv ℝ G₀ y (EuclideanSpace.single (axisIndex A) σ) < 0
  rw [hsingle, map_smul, smul_eq_mul]
  rw [map_smul, smul_eq_mul, fderiv_comp_latticeSpace (hG₀.differentiable (by simp)), hpy,
    show a * (σ * ((N : ℝ)⁻¹ * fderiv ℝ G₀ y (EuclideanSpace.single (axisIndex A) 1))) =
      (N : ℝ)⁻¹ * (a * (σ * fderiv ℝ G₀ y (EuclideanSpace.single (axisIndex A) 1))) by ring]
      at hslope
  exact (pos_iff_neg_of_mul_neg hslope).1 hN'

end FloerLinks.Lattice

end
