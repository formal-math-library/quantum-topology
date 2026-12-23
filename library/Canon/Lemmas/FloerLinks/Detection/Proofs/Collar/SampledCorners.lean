/-
Lemmas only: no corners on the far side of a sampled sheet with an opposite rim.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarCorners
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineSampled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.FineColours
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.SubsquareWalk

/-!
# No corners on the far side of the sheet

A sheet whose rim is opposite to a sign has that sign next to the faces of that sign.  So in fine
samplings a region off the slab on the other side of the sheet is shown the sign by no old square,
and the copy shows it the colour of that side.  So the region has no corner of the sign, and none
of the other if there was none before.

## Main results

* `FloerLinks.Lattice.HasOppositeRim.not_showsFace_off_slab`
* `FloerLinks.Lattice.IsPlacedSheet.hasNoCornerAt_far`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point)
open FloerLinks.Detection (refinedCurve refinedNext)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {L : Layout} {c₀ c : Vertex} {g : Space → ℂ} {a δ R : ℝ}
  {l : ℝ × (Fin 3 → ℝ)} {κ : ℝ} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- The centre of a fine cube over the region is in the open region and in the cube. -/
theorem centrePoint_mem (hN : 0 < N) (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hc : SameRegion L.sheets c₀ (coarseCube M c)) :
    centrePoint N M c ∈ openRegion N L.sheets c₀ ∧
      latticeCoords (N * M) (centrePoint N M c) ∈ closedCube c := by
  constructor
  · rw [openRegion_eq hac, mem_preimage, centrePoint, latticeCoords_latticeSpace hN]
    exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hc
      (lt_pointCoord_point hM c)
  · rw [centrePoint, latticeCoords_mul, latticeCoords_latticeSpace hN]
    intro q
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e₁ : pointCoord q ((M : ℝ) • point (M : ℝ)⁻¹ c) =
        (M : ℝ) * pointCoord q (point (M : ℝ)⁻¹ c) := by
      cases q <;> simp [pointCoord]
    rw [e₁, pointCoord_point, mul_div_cancel₀ _ hM']
    constructor <;> linarith

/-- Each side cube of a square is that of a face at the base. -/
theorem exists_octantFace_base (s : Square) (up : Bool) :
    ∃ o, s = octantFace s.base o s.plane ∧ o.side s.plane = up ∧
      s.cubeOn up = octantCube s.base o :=
  exists_octantFace_of_cubeOn (fun w => by
    refine ⟨if w then (true, true, true) else Octant.flip (true, true, true) s.plane, ?_⟩
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> cases w <;> simp [Square.cubeOn, Plane.normal, octantCube, Octant.flip]) up

/-- **No old square shows a region on the far side the sign of the rim.** -/
theorem HasOppositeRim.not_showsFace_off_slab (hN : 0 < N) (hM : 0 < M)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    {d : ℝ} (hrim : HasOppositeRim N a d L c₀ g) {s f : Square} (hs : s ∈ L.sheets)
    (hf : IsSubsquare M s f) {up : Bool} (hsign : (L.neg s == up) = decide (a < 0))
    (hc : SameRegion L.sheets c₀ (s.cubeOn up))
    (hfar : ∀ y ∈ openRegion N L.sheets c₀, latticeCoords (N * M) y ∈ closedCube (f.cubeOn up) →
      (0 < (g y).im ↔ a < 0)) : False := by
  obtain ⟨o, hface, hside, hcube⟩ := exists_octantFace_base s up
  set v := s.base
  set p := s.plane
  have hex : IsExposed L.sheets v o p := show octantFace v o p ∈ L.sheets from hface ▸ hs
  have hreg : SameRegion L.sheets c₀ (octantCube v o) := hcube ▸ hc
  have hunit : faceUnit L.sheets L.neg v o p = a := by
    have hiff : IsNegFace L.sheets L.neg v o p ↔ a < 0 := by
      rw [IsNegFace, ← hface, hside, and_iff_right hex]
      simpa using congrArg (· = true) hsign
    rcases ha with rfl | rfl <;> simp [faceUnit, hiff]
  obtain ⟨G, hG, hGg, -⟩ := hg.sector v o hreg
  set X := point (M : ℝ)⁻¹ (f.cubeOn up)
  set Y := point (M : ℝ)⁻¹ (f.cubeOn !up)
  let r : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t) • X + t • Y
  obtain ⟨hfp, hfn, -⟩ := isSubsquare_iff_coords.1 hf
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hcoord : ∀ t q, pointCoord q (r t) * M =
      (1 - t) * (normalCoord q (f.cubeOn up) + 1 / 2) +
        t * (normalCoord q (f.cubeOn !up) + 1 / 2) := fun t q => by
    have := pointCoord_point (M := M) (f.cubeOn up) q
    have := pointCoord_point (M := M) (f.cubeOn !up) q
    cases q <;> simp only [pointCoord, r, X, Y, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at * <;> simp only [*] <;> field_simp
  have hdiff : ∀ q, |(normalCoord q (f.cubeOn !up) : ℝ) - normalCoord q (f.cubeOn up)| ≤ 1 :=
    fun q => by
      exact_mod_cast (abs_normalCoord_cubeOn_sub_le f up q).trans (by split <;> norm_num)
  have hin : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ q, (normalCoord q (f.cubeOn up) : ℝ) <
      pointCoord q (r t) * M ∧ pointCoord q (r t) * M < normalCoord q (f.cubeOn up) + 1 := by
    intro t ht q
    rw [hcoord]
    have := abs_le.1 (hdiff q)
    constructor <;> nlinarith [ht.1, ht.2]
  have hcoarse : coarseCube M (f.cubeOn up) = octantCube v o :=
    (hf.coarseCube_cubeOn hM up).trans hcube
  have hopen : ∀ t ∈ Ico (0 : ℝ) (1 / 2), r t ∈ openCube (octantCube v o) := fun t ht q => by
    obtain ⟨h₁, h₂⟩ := hin t ht q
    have hM'' : (0 : ℤ) < M := by exact_mod_cast hM
    have k₁ : ((M : ℤ) : ℝ) * ((normalCoord q (f.cubeOn up) / M : ℤ) : ℝ) ≤
        normalCoord q (f.cubeOn up) := by
      exact_mod_cast Int.mul_ediv_self_le hM''.ne'
    have k₂ : (normalCoord q (f.cubeOn up) : ℝ) + 1 ≤
        (M : ℤ) * ((normalCoord q (f.cubeOn up) / M : ℤ) : ℝ) + M := by
      exact_mod_cast Int.lt_mul_ediv_self_add hM''
    rw [Int.cast_natCast] at k₁ k₂
    rw [← hcoarse, normalCoord_coarseCube]
    constructor <;> nlinarith
  have hr : Continuous r := by fun_prop
  have hhalf : latticeSpace N (r (1 / 2)) ∈ faceBox N v o p := by
    refine ⟨(latticeSpace_mem_octantBox_iff hN).2 fun q => ?_, ?_⟩
    · have hlim : Tendsto (fun t => pointCoord q (r t)) (𝓝[<] (1 / 2))
          (𝓝 (pointCoord q (r (1 / 2)))) :=
        ((contDiff_pointCoord q).continuous.comp hr).continuousWithinAt
      have hev : ∀ᶠ t in 𝓝[<] (1 / 2 : ℝ), pointCoord q (r t) ∈
          Icc (normalCoord q (octantCube v o) : ℝ) (normalCoord q (octantCube v o) + 1) := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
        exact ⟨(hopen t ⟨ht.1.le, ht.2⟩ q).1.le, (hopen t ⟨ht.1.le, ht.2⟩ q).2.le⟩
      exact isClosed_Icc.mem_of_tendsto hlim hev
    · rw [latticeSpace_apply]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      rw [div_mul_cancel₀ _ hN']
      have h := hcoord (1 / 2) p
      have e₁ : (normalCoord p (f.cubeOn up) : ℝ) + normalCoord p (f.cubeOn !up) + 1 =
          2 * ((M : ℝ) * normalCoord p v) := by
        have hz : normalCoord p (f.cubeOn up) + normalCoord p (f.cubeOn !up) + 1 =
            2 * normalCoord p f.base := by
          rw [show p = f.plane from hfp.symm]
          obtain ⟨⟨x, y, z⟩, q⟩ := f
          cases q <;> cases up <;> simp [Square.cubeOn, Plane.normal, normalCoord] <;> omega
        rw [hfn] at hz
        exact_mod_cast hz
      have : pointCoord p (r (1 / 2)) * M = (normalCoord p v : ℝ) * M := by linarith
      exact mul_right_cancel₀ hM'.ne' this
  have hbound := hrim.same v o hreg G ⟨hG, hGg⟩ (o, p) (mem_sectorFaces.2 ⟨.refl, hex⟩) hunit _
    hhalf
  have hcont : Continuous fun t => a * (G (latticeSpace N (r t))).im :=
    continuous_const.mul (Complex.continuous_im.comp
      (hG.continuous.comp (contDiff_latticeSpace.continuous.comp hr)))
  obtain ⟨t, ht, hpos⟩ : ∃ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < a * (G (latticeSpace N (r t))).im := by
    have hev : ∀ᶠ t in 𝓝[<] (1 / 2 : ℝ), 0 < a * (G (latticeSpace N (r t))).im :=
      (hcont.continuousWithinAt.tendsto.eventually_const_lt (lt_of_lt_of_le (by norm_num) hbound))
    obtain ⟨t, h, h'⟩ :=
      (hev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨t, h', h⟩
  have hmem : latticeSpace N (r t) ∈ openRegion N L.sheets c₀ := by
    rw [openRegion_eq hac, mem_preimage, latticeCoords_latticeSpace hN]
    exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hreg
      (hopen t ⟨ht.1.le, ht.2⟩)
  have hbox : latticeSpace N (r t) ∈ sectorBox N L.sheets v o :=
    mem_iUnion₂.2 ⟨o, .refl, (latticeSpace_mem_octantBox_iff hN).2 fun q =>
      ⟨(hopen t ⟨ht.1.le, ht.2⟩ q).1.le, (hopen t ⟨ht.1.le, ht.2⟩ q).2.le⟩⟩
  rw [hGg ⟨hbox, hmem⟩] at hpos
  have hfine : latticeCoords (N * M) (latticeSpace N (r t)) ∈ closedCube (f.cubeOn up) := by
    rw [latticeCoords_mul, latticeCoords_latticeSpace hN]
    intro q
    have e₁ : pointCoord q ((M : ℝ) • r t) = pointCoord q (r t) * M := by
      cases q <;> simp [pointCoord, mul_comm]
    rw [e₁]
    exact ⟨(hin t ⟨ht.1.le, ht.2⟩ q).1.le, (hin t ⟨ht.1.le, ht.2⟩ q).2.le⟩
  have := hfar _ hmem hfine
  rcases ha with rfl | rfl
  · have h' := this.1 (by linarith)
    linarith
  · have h' := this.2 (by norm_num)
    linarith

/-- **No corners on the far side.**  In fine samplings of a sheet with its rim opposite to a sign,
a region off the slab with a point on the other side has no corner of that sign, and none of the
other if the region sampled had none. -/
theorem IsPlacedSheet.hasNoCornerAt_far (hN : 0 < N) (hL : L.IsRegular)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1) {d : ℝ}
    (hrim : HasOppositeRim N a d L c₀ g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → c₁ ∉ slabCubes N M L c₀ g R δ l →
        (∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∃ y ∈ roundedPart (N * M) κ₁ L'.sheets c₁,
          (0 < (g y).im ↔ a < 0)) →
        ∀ K S next (h : L.IsSampledAt K S next), c₀ ∉ K →
          ∀ b, b = decide (a < 0) ∨ L.HasNoCornerAt S next c₀ b →
            L'.HasNoCornerAt (refinedCurve M S next) (refinedNext M h.curve) c₁ b := by
  have hgood : HoldsForFineSamplings N L c₀ g (IsGoodSampling N · L c₀ g · · ·) :=
    ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ h => h⟩⟩⟩⟩
  refine ((hg.sign_off_slab hN hL.acute hrim.ne_neg_one).and hgood).mono ?_
  rintro M R δ l ⟨hsign, hl⟩ L' c₁ hc₁ hcs ⟨κ₁, hκ₁, y, hy, hyfar⟩ K S next hat hK b hb
  set slab := slabCubes N M L c₀ g R δ l
  have hM := hl.pos
  have hside₁ : 0 < (g (centrePoint N M c₁)).im ↔ a < 0 := by
    refine (hsign c₁ _ hc₁ hcs hy.1 y ?_ (mem_closedCube_cubeOf (N * M) y)).trans hyfar
    exact mem_openRegion_of_fine hM hL.acute (fun s hs => Layout.mem_split.2 (.inl hs))
      (hl.isRegular hL).acute hc₁
      (roundedPart_subset_openRegion (hl.isRegular hL).acute hκ₁.1 hκ₁.2 hy)
  -- the cubes of the region are off the slab, in the sampled region and on the far side
  have hregion : ∀ c, SameRegion L'.sheets c₁ c → c ∉ slab ∧
      SameRegion L.sheets c₀ (coarseCube M c) ∧ ∀ z ∈ openRegion N L.sheets c₀,
        latticeCoords (N * M) z ∈ closedCube c → (0 < (g z).im ↔ a < 0) := fun c hc =>
    ⟨fun hm => hcs (Layout.isRegion_slab.mem_of_sameRegion hc.symm hm),
      hc₁.trans ((Layout.sameRegion_refined_iff hM).1 (Relation.ReflTransGen.mono
        (fun _ _ h' => (Layout.isRegionStep_split_iff.1 h').1) _ _ hc)),
      fun z hz hzc => (hsign c₁ c hc₁ hcs hc z hz hzc).symm.trans hside₁⟩
  refine Layout.hasNoCornerAt_split (c₁ := c₁) (K := coarseCube M ⁻¹' K) (x := decide (a < 0)) hM
    (fun c hc => (Layout.sameRegion_refined_iff hM).2
      (hc₁.symm.trans ((mem_slabCubes hM).1 hc).1))
    (fun h => hK (hat.regions _ _ hc₁.symm h))
    (hat.refine hL hM (Layout.mem_refined hM) fun _ _ _ hsub => Layout.refined_keep hM hsub)
    hl.unate hl.side hl.line .refl hcs ?_ ?_
  · -- next to the slab the colour is the sign
    intro f up hf hfc hfs
    obtain ⟨hns, hcc, hfar⟩ := hregion _ hfc
    obtain ⟨o, hface, hside, hcube⟩ := exists_octantFace_base f up
    have hsec : SameSector (L.refined M).sheets f.base (o.flip f.plane) o :=
      (SameSector.flip
        (show octantFace f.base o f.plane ∉ (L.refined M).sheets from hface ▸ hf)).symm
    have hcube' : octantCube f.base (o.flip f.plane) = f.cubeOn (!up) := by
      rw [← cubeOn_octantFace_not, ← hface, hside]
    obtain ⟨-, hR, hre, -⟩ := hl.near _ _ _ hsec ((mem_slabCubes hM).1 (hcube' ▸ hfs))
    rw [← hcube] at hR hre
    obtain ⟨hz, hzc⟩ := centrePoint_mem hN hM hL.acute hcc
    rw [hl.sheetAbove_eq_sign hcc hR hre hns, decide_eq_decide]
    exact hfar _ hz hzc
  · rcases eq_or_ne b (decide (a < 0)) with rfl | hne
    · refine .inl fun f hfm ⟨up, hup, hbeq⟩ => ?_
      rw [Layout.split_neg_of_mem hfm] at hbeq
      obtain ⟨s, hs, hsub⟩ := (Layout.mem_refined hM _).1 hfm
      rw [(Layout.refined_keep hM hsub).1] at hbeq
      obtain ⟨-, hcc, hfar⟩ := hregion _ hup
      rw [hsub.coarseCube_cubeOn hM up] at hcc
      exact hrim.not_showsFace_off_slab hN hM hL.acute hg ha hs hsub hbeq hcc hfar
    · exact .inr ⟨(hb.resolve_left hne).refined hat.curve hM hc₁, hne⟩

end FloerLinks.Lattice

end
