/-
Tangents along which the sign of a child grows and the balance of its faces does not fall.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.BalancedTangent
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Band
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Pointwise

/-!
# The balance of a child at mixed points

Near a point of the rounding of a new region off the slab let a piece be given by the old indicator
and, where this exceeds the new one, by a multiple of the sign share of the old sheets, and let a
sign be its suture function less a larger multiple of its height, with the sign of the side of
the slab.  Then, where both signs are near, a tangent in the overlap raises the sign and does
not lower the balance of the faces of the new sector: where no added face is near, that of the
piece, elsewhere the balanced tangent of the new sector.

## Main results

* `FloerLinks.Lattice.exists_balanced_frame`: the hypothesis `hmixed` of
  `hasChildrenAt_of_sign`.
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {K : ℕ} {κ : ℝ}
  {y : Space}

/-- The slope of the balance in magnified coordinates. -/
theorem balanceSlope_eq (L : Layout) (y w : Space) :
    let v := vertexNear K y
    let o := octantOf K y
    let p := magnified K κ v y
    balanceSlope K κ L y w =
      faceShare L.sheets v o p *
          fderiv ℝ (signShare L.sheets L.neg v o) p (κ⁻¹ • latticeCoords K w) -
        signShare L.sheets L.neg v o p *
          fderiv ℝ (faceShare L.sheets v o) p (κ⁻¹ • latticeCoords K w) := by
  intro v o p
  rw [balanceSlope,
    fderiv_comp_magnified (contDiff_signShare.differentiable (by simp) _),
    fderiv_comp_magnified (contDiff_faceShare.differentiable (by simp) _)]

variable {P : Piece SphereThree} {u : SphereThree → ℝ} {c : ℝ}

/-- **The sign grows along a tangent at mixed points and keeps the balance.**  Only where the old
indicator exceeds the new need the piece be given near the point by the share. -/
theorem exists_balanced_frame (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (hside : ∀ a b c, SameSector (L.refined M).sheets (vertexNear K y) c a →
      SameSector (L.refined M).sheets (vertexNear K y) c b →
        octantCube (vertexNear K y) c ∈ slab → octantCube (vertexNear K y) a ∉ slab →
          octantCube (vertexNear K y) b ∉ slab →
            above (octantCube (vertexNear K y) a) = above (octantCube (vertexNear K y) b))
    (hcube : cubeOf K y ∉ slab)
    (hu15 : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y =
      15 / 16)
    (hker : ∀ w, fderiv ℝ (sectorValue K κ (L.split M slab above).sheets (vertexNear K y)
      (octantOf K y)) y w = 0 → fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0)
    (hheight : (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) z - 15 / 16)
    {S : SphereThree → ℝ} {lam : ℝ}
    (hdS : ∀ w, fderiv ℝ (fun z => S (Canon.toSphereThree z)) y w =
      fderiv ℝ (fun z => P.sign (Canon.toSphereThree z)) y w -
        lam * fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y w)
    (hnear : 0 < P.height (Canon.toSphereThree y) → 2 * |c| < |lam| ∧
      (above (cubeOf K y) = true ↔ 0 < lam) ∧
      (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
        c * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) (octantOf K y)
          (magnified K κ (vertexNear K y) z))
    (hband : P.height (Canon.toSphereThree y) = 0 →
      ¬IsPureAt K κ (L.refined M) y true → ¬IsPureAt K κ (L.refined M) y false →
      ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
        fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y w = 0 ∧
        0 < fderiv ℝ (fun z => P.sign (Canon.toSphereThree z)) y w ∧
        0 ≤ balanceSlope K κ (L.refined M) y w)
    (hneg : ¬IsPureAt K κ (L.split M slab above) y true)
    (hpos : ¬IsPureAt K κ (L.split M slab above) y false) :
    ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 ∧
      0 < fderiv ℝ (fun z => S (Canon.toSphereThree z)) y w ∧
      0 ≤ balanceSlope K κ (L.split M slab above) y w := by
  classical
  set v := vertexNear K y
  set o := octantOf K y
  set p := magnified K κ v y
  set Sh := (L.refined M).sheets
  set Sh' := (L.split M slab above).sheets
  set U := sectorValue K κ Sh v o
  have hH : P.height (Canon.toSphereThree y) = U y - 15 / 16 := hheight.eq_of_nhds
  have hdH : fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y = fderiv ℝ U y := by
    rw [hheight.fderiv_eq, fderiv_sub_const]
  have hsub : Sh ⊆ Sh' := Layout.subset_split
  have hacr : IsAcuteAt Sh v := (hac _).refine hM (Layout.mem_refined hM)
  have hU' : sectorFun Sh' v o p = 15 / 16 := hu15
  have h₀ : 0 < sectorFun Sh' v o p := by rw [hU']; norm_num
  have hle : sectorFun Sh' v o p ≤ sectorFun Sh v o p := sectorFun_le_of_subset hsub
  -- not all weighted faces of the new sector have one sign
  have hall : ∀ b, (∀ a r, SameSector Sh' v o a → IsExposed Sh' v a r → 0 < octantWeight v a p →
      0 < octantWeight v (a.flip r) p →
      (IsNegFace Sh' (L.split M slab above).neg v a r ↔ b = true)) → False := fun b h => by
    cases b
    exacts [hpos h, hneg h]
  have hmem : ∀ a, SameSector Sh' v o a → octantCube v a ∉ slab := fun a ha hm =>
    hcube ((Layout.mem_slab_iff_of_sameRegion (SameSector.sameRegion ha)).1 hm)
  have hneg' : ∀ {a r}, SameSector Sh' v o a → IsExposed Sh' v a r → ¬IsExposed Sh v a r →
      (IsNegFace Sh' (L.split M slab above).neg v a r ↔ above (cubeOf K y) = true) :=
    fun {a r} ha he hne => by
      rw [Layout.isNegFace_split_iff (hmem a ha) he hne,
        Layout.above_eq_of_side hside hcube ha he hne]
      rfl
  have hold1 : sectorFun Sh v o p < 1 := by
    by_contra h1
    refine hall (above (cubeOf K y)) fun a r ha he hw hw' => hneg' ha he fun hne => ?_
    exact h1 (sectorValue_lt_one_of_face hacr (ha.of_subset hsub) hne hw')
  have holdneg : ∀ {a r}, IsExposed Sh v a r →
      (IsNegFace Sh' (L.split M slab above).neg v a r ↔ IsNegFace Sh (L.refined M).neg v a r) :=
    fun {a r} he => (and_iff_right (hsub he)).trans
      (Iff.trans (by rw [Layout.split_neg_of_mem he]) (and_iff_right he).symm)
  obtain ⟨b₀, q₀, hb₀, hq₀, -, -⟩ := exists_weighted_exit (p := p) (h₀.trans_le hle) hold1
  -- the new sector is the old one times a pattern off the coarse planes
  have hold : ∀ r, IsReached Sh v o r → OnCoarse M v r := fun r ⟨_, _, he⟩ =>
    Layout.onCoarse_of_isExposed hM he
  have hkey : ∀ a b, SameSector Sh' v o a → SameSector Sh v o b →
      (∀ r, ¬OnCoarse M v r → b.side r = a.side r) → SameSector Sh' v o b := fun a b ha hb h =>
    Layout.sameSector_split_of_agree_offCoarse hM hac hstill ha hb hb₀ hq₀ h
  have hu : ∀ a b r, SameSector Sh v o a → IsExposed Sh v a r →
      (∀ s, OnCoarse M v s → b.side s = a.side s) →
        faceUnit Sh (L.refined M).neg v b r = faceUnit Sh (L.refined M).neg v a r :=
    fun a b r _ _ h => by
      have hco : coarseOctant M v b = coarseOctant M v a := Octant.ext_side fun s => by
        by_cases hs : OnCoarse M v s
        · rw [side_coarseOctant_of_on hs, side_coarseOctant_of_on hs, h s hs]
        · rw [side_coarseOctant_of_not_on hs, side_coarseOctant_of_not_on hs]
      have hiff := fun a => isNegFace_refine_iff (v := v) (o := a) (p := r) hM
        (Layout.mem_refined (L := L) hM) (neg := L.neg) (neg' := (L.refined M).neg)
        fun _ _ _ hs => (Layout.refined_keep (L := L) hM hs).1
      simp only [faceUnit, Sh, hiff, hco]
  have hsame : ∀ a r, SameSector Sh' v o a → IsExposed Sh v a r →
      faceUnit Sh' (L.split M slab above).neg v a r = faceUnit Sh (L.refined M).neg v a r :=
    fun a r _ he => if_congr (holdneg he) rfl rfl
  set σ : ℝ := if above (cubeOf K y) = true then -1 else 1 with hσdef
  have hadd : ∀ a r, SameSector Sh' v o a → IsExposed Sh' v a r → ¬IsExposed Sh v a r →
      ¬OnCoarse M v r ∧ faceUnit Sh' (L.split M slab above).neg v a r = σ :=
    fun a r ha he hne => ⟨Layout.not_onCoarse_of_added hM hstill hb₀ hq₀ (ha.of_subset hsub) he
      hne, if_congr (hneg' ha he hne) rfl rfl⟩
  rcases hle.eq_or_lt with heq | hlt
  · -- no added face is weighted: follow the tangent of the piece
    have hpure : ∀ b, ¬IsPureAt K κ (L.refined M) y b := fun b hb =>
      hall b fun a r ha he hw hw' => by
        by_cases hne : IsExposed Sh v a r
        · exact (holdneg hne).trans (hb a r (ha.of_subset hsub) hne hw hw')
        · exact absurd heq (sectorFun_lt_of_added_face hac' hsub ha he hne hw').ne
    obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ :=
      hband (by rw [hH]; linarith [show U y = 15 / 16 from heq.symm.trans hU']) (hpure true)
        (hpure false)
    refine ⟨w, hw₁, hker w ?_, by rwa [hdS, hw₂, mul_zero, sub_zero], ?_⟩
    · rw [fderiv_sectorValue_eq_of_eq hsub heq, ← hdH, hw₂]
    · obtain ⟨hE, hdE, hT, hdT⟩ := shares_eq_of_sectorFun_eq hacr hac' hsub hold hkey hu hsame
        hadd (h₀.trans_le hle) heq
      rw [balanceSlope_eq, hE, hdE, hT, hdT]
      rwa [balanceSlope_eq] at hw₄
  -- elsewhere follow the balanced tangent
  obtain ⟨hlam, habove, hsign⟩ :=
    hnear (by rw [hH]; linarith [show 15 / 16 < U y from hU'.symm.trans_lt hlt])
  have hlam0 : lam ≠ 0 := fun h => by rw [h, abs_zero] at hlam; linarith [abs_nonneg c]
  have hσlam : σ * lam < 0 := by
    rw [hσdef]
    split_ifs with h
    · linarith [habove.1 h]
    · linarith [(lt_or_gt_of_ne hlam0).resolve_right fun h' => h (habove.2 h')]
  obtain ⟨C, hC⟩ := exists_not_onCoarse_of_lt hM hstill (h₀.trans hlt) hold1 hlt
  obtain ⟨e, he₁, he₂, he₃, he₄, he₅⟩ := exists_balanced_tangent hacr hac' hsub
    (R := OnCoarse M v) hC hold hkey hu hsame
    (by rw [hσdef]; split_ifs <;> simp) hσlam hadd h₀ hold1 hlt
  have hlin : κ⁻¹ • latticeCoords K (κ • latticeSpace K e) = e := by
    obtain ⟨F, hF⟩ := exists_latticeCoords_eq K
    rw [← hF, map_smul, hF, latticeCoords_latticeSpace hK, inv_smul_smul₀ hκ.ne']
  refine ⟨κ • latticeSpace K e, fun q hq => by simp [latticeSpace_apply, he₁ q hq],
    hker _ (by rw [fderiv_sectorValue, hlin]; exact he₂), ?_, ?_⟩
  · rw [hdS, hdH, show fderiv ℝ U y (κ • latticeSpace K e) = fderiv ℝ (sectorFun Sh v o) p e by
      rw [fderiv_sectorValue, hlin], hsign.fderiv_eq,
      fderiv_comp_magnified (G := fun x => c * signShare Sh (L.refined M).neg v o x)
        ((contDiff_signShare.differentiable (by simp) _).const_mul c),
      fderiv_const_mul (contDiff_signShare.differentiable (by simp) _), smul_apply, smul_eq_mul,
      hlin]
    set a := fderiv ℝ (sectorFun Sh v o) p e
    set b := fderiv ℝ (signShare Sh (L.refined M).neg v o) p e
    have h1 : |c| * |b| ≤ |c| * (2 * |a|) := mul_le_mul_of_nonneg_left he₄ (abs_nonneg c)
    have ha : a ≠ 0 := right_ne_zero_of_mul he₃.ne
    have h2 : 2 * |c| * |a| < |lam| * |a| := mul_lt_mul_of_pos_right hlam (abs_pos.2 ha)
    have h3 : |lam| * |a| = -(lam * a) := by rw [← abs_mul, abs_of_neg he₃]
    linarith [neg_abs_le (c * b), abs_mul c b]
  · rw [balanceSlope_eq, hlin]
    exact he₅

end FloerLinks.Lattice

end
