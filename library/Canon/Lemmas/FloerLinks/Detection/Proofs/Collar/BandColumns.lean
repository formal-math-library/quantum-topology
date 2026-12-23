/-
Lemmas only: the ranks along the columns of a face in fine samplings.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.BandEdges
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.BandFaces

/-!
# The ranks along columns

The rank of a subsquare of a face falls as its pushed value grows.  So in fine samplings of a map
with its rim opposite to a sign the deep subsquares have rank `0` and the rank does not grow
inwards along the columns at straight indices: near the side the values rise where they are
small.

## Main results

* `FloerLinks.Lattice.HasOppositeRim.deep_rank_eq_zero`
* `FloerLinks.Lattice.HasOppositeRim.column_rank_le`
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical
open FloerLinks.Sampling (point tilt)
open scoped ContDiff Manifold

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ a δ R δ₁ : ℝ} {L : Layout} {c₀ : Vertex}
  {P : Canon.Sutured.Piece Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {e : Canon.SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree} {g : Space → ℂ}
  {G : ℝ × ℝ × ℝ → ℂ} {s f : Square} {up : Bool} {l : ℝ × (Fin 3 → ℝ)}

/-- The deep subsquares by coordinates. -/
theorem IsDeepSubsquare.coord_mem {w : ℕ} (h : IsDeepSubsquare M w s f) {q : Plane}
    (hq : q ≠ s.plane) : (M : ℤ) * normalCoord q s.base + w ≤ normalCoord q f.base ∧
      normalCoord q f.base + w < M * normalCoord q s.base + M := by
  obtain ⟨i, j, ⟨hi₁, hi₂⟩, ⟨hj₁, hj₂⟩, rfl⟩ := h
  obtain ⟨b, p⟩ := s
  cases p <;> cases q <;> simp [subsquareAt, normalCoord] at hq ⊢ <;> omega

/-- Deep subsquares subdivide. -/
theorem IsDeepSubsquare.isSubsquare {w : ℕ} (h : IsDeepSubsquare M w s f) :
    IsSubsquare M s f := by
  obtain ⟨i, j, ⟨-, hi⟩, ⟨-, hj⟩, rfl⟩ := h
  exact (isSubsquare_iff_exists_subsquareAt (by omega)).2 ⟨i, j, by omega, by omega, rfl⟩

/-- An open set round a compact one has room for near points. -/
theorem exists_near_mem {K U : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ η > 0, ∀ x, ∀ y ∈ K, ‖x - y‖ ≤ η → x ∈ U := by
  obtain ⟨η, hη, hsub⟩ := hK.exists_cthickening_subset_open hU h
  exact ⟨η, hη, fun x y hy hxy =>
    hsub (mem_cthickening_of_dist_le x y η _ hy (by rwa [dist_eq_norm]))⟩

/-- The foot on a square of the centre of the cube of one of its subsquares. -/
theorem exists_foot (hM : 0 < M) (hf : IsSubsquare M s f) (up : Bool) :
    ∃ y ∈ s.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ (M : ℝ)⁻¹ ∧
      ∀ q, q ≠ s.plane → pointCoord q y = ((normalCoord q f.base : ℝ) + 1 / 2) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨ofCoord fun q => if q = s.plane then (normalCoord q s.base : ℝ)
    else ((normalCoord q f.base : ℝ) + 1 / 2) / M, mem_carrier_of_pointCoord fun q => ?_,
    norm_sub_le_iff_inBox.2 fun q => ?_, fun q hq => by rw [pointCoord_ofCoord, if_neg hq]⟩ <;>
    rw [pointCoord_ofCoord]
  · by_cases hq : q = s.plane
    · simp [hq]
    · obtain ⟨k₁, k₂⟩ := hf.coord_mem hM hq
      have k₁' : (M : ℝ) * normalCoord q s.base ≤ normalCoord q f.base := by exact_mod_cast k₁
      have k₂' : (normalCoord q f.base : ℝ) + 1 ≤ M * normalCoord q s.base + M := by
        exact_mod_cast k₂
      rw [if_neg hq, if_neg hq, le_div_iff₀ hM', div_le_iff₀ hM']
      constructor <;> linarith
  · rw [pointCoord_centre_subsquare hf]
    by_cases hq : q = s.plane
    · rw [if_pos hq, if_pos hq, abs_le]
      cases up <;> push_cast <;> constructor <;> field_simp <;> norm_num <;> nlinarith
    · rw [if_neg hq, if_neg hq, sub_self, abs_zero]
      positivity

/-- The rank of a subsquare of a face by the pushed value at the centre of its cube. -/
theorem IsGoodSampling.colourRank_eq (h : IsGoodSampling N M L c₀ g R δ l) (hδ : 0 < δ)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) (hf : IsSubsquare M s f)
    (hR : ‖point (M : ℝ)⁻¹ (f.cubeOn up)‖ ≤ R)
    (hre : |pushedValue L s up G l (point (M : ℝ)⁻¹ (f.cubeOn up))| < δ →
      0 < (G (point (M : ℝ)⁻¹ (f.cubeOn up))).re) :
    colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) (L.neg s == up) (f.cubeOn up) =
      if |pushedValue L s up G l (point (M : ℝ)⁻¹ (f.cubeOn up))| < δ then 1
      else if pushedValue L s up G l (point (M : ℝ)⁻¹ (f.cubeOn up)) < 0 then 2 else 0 := by
  set x := point (M : ℝ)⁻¹ (f.cubeOn up)
  have hv : sheetValue N M g l (f.cubeOn up) = (G x).im + tilt l x := by
    rw [sheetValue, hG.apply_centre h.pos hf]
  have habs : |pushedValue L s up G l x| = |(G x).im + tilt l x| := by
    rw [pushedValue, abs_mul, L.abs_sideFactor, one_mul]
  by_cases hp : |pushedValue L s up G l x| < δ
  · rw [if_pos hp, colourRank, if_pos ((mem_slabCubes h.pos).2 ⟨?_, hR, ?_, ?_⟩)]
    · rw [hf.coarseCube_cubeOn h.pos]
      exact hs.2
    · rwa [hv, ← habs]
    · rw [hG.apply_centre h.pos hf]
      exact hre hp
  rw [if_neg hp, colourRank, if_neg fun hin => hp (by
    have := ((mem_slabCubes h.pos).1 hin).2.2.1
    rwa [hv, ← habs] at this)]
  rw [habs, not_lt] at hp
  refine if_congr ?_ rfl rfl
  rw [sheetAbove, hv, pushedValue, Layout.sideFactor]
  by_cases hn : L.neg s = up
  · simp only [hn, beq_self_eq_true, decide_eq_true_eq, if_true]
    constructor <;> intro <;> linarith
  · simp only [beq_false_of_ne hn, decide_eq_false_iff_not, not_lt, if_neg hn, one_mul]
    refine ⟨fun hle => lt_of_le_of_ne hle fun e => ?_, le_of_lt⟩
    rw [e, abs_zero] at hp
    linarith

/-- The rank falls as the pushed value grows. -/
theorem rank_le_of_le {p p' : ℝ} (hδ : 0 < δ) (h : p ≤ p') :
    (if |p'| < δ then 1 else if p' < 0 then 2 else 0 : ℕ) ≤
      if |p| < δ then 1 else if p < 0 then 2 else 0 := by
  rcases lt_or_ge |p| δ with hp | hp <;> rcases lt_or_ge |p'| δ with hp' | hp'
  · simp [hp, hp']
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hp
    rcases le_abs.1 hp' with h₃ | h₃ <;> simp [hp, not_lt.2 hp'] <;> split_ifs <;>
      linarith
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hp'
    rcases le_abs.1 hp with h₃ | h₃
    · linarith
    · simp [hp', not_lt.2 hp, show p < 0 by linarith]
  · rcases le_abs.1 hp with h₃ | h₃
    · simp [not_lt.2 hp, not_lt.2 hp', show ¬p < 0 by linarith, show ¬p' < 0 by linarith]
    · simp [not_lt.2 hp, not_lt.2 hp', show p < 0 by linarith]
      split_ifs <;> norm_num

/-- Near the face small values keep the real part positive. -/
theorem HasOppositeRim.exists_re_pos (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) :
    ∃ c > 0, ∃ η > 0, ∀ x, ∀ y ∈ s.carrier, ‖x - y‖ ≤ η → |(G x).im| ≤ c → 0 < (G x).re := by
  obtain ⟨G', hG', hn⟩ := hg.exists_cubeExtension hN hac hs.2
  obtain ⟨v, o, hface, hup, -, -⟩ := exists_corner s up fun _ => false
  have hvo := (cubeOn_eq_octantCube hface hup).symm
  obtain ⟨Gs, hGs, he, -⟩ := hg.sector v o (hvo.symm ▸ hs.2)
  obtain ⟨c, hc, -, h⟩ := exists_re_pos_near s hG.contDiff.continuous fun y hy h0 => by
    have hC := mem_closedCube_of_mem_carrier hy up
    have e₁ := (hG.eq_sector hN hac hvo hs.2 hGs he hC).1
    have e₂ := (hG'.eq_sector hN hac hvo hs.2 hGs he hC).1
    have hnorm : ‖G y‖ = 1 := by rw [e₁, ← e₂]; exact hn y hC
    rw [← Complex.abs_re_eq_norm.2 h0] at hnorm
    refine ((abs_eq zero_le_one).1 hnorm).elim (fun h => h ▸ one_pos) fun h => absurd ?_
      (hrim.ne_neg_one_sector v o (hvo.symm ▸ hs.2) Gs ⟨hGs, he⟩ (latticeSpace N y)
        (mem_biUnion (x := o) .refl ((latticeSpace_mem_octantBox_iff hN).2 (hvo.symm ▸ hC))))
    rw [← e₁]
    exact Complex.ext (by simpa using h) (h0.trans (by simp))
  exact ⟨c, hc, h⟩

/-- **The ranks of a face in fine samplings.**  The rank is a fixed decreasing function of the
pushed value, and where this is above a quarter it is `0`. -/
theorem HasOppositeRim.rank_by_pushed (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) {d e' h : ℝ} (hd : 0 < d)
    (he : 0 < e') (hh : 0 < h) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => 0 < δ ∧ δ < d ∧ (∀ m, |l.2 m| ≤ e') ∧
      (M : ℝ)⁻¹ ≤ h ∧ IsGoodSampling N M L c₀ g R δ l ∧ ∀ f, IsSubsquare M s f →
        let x := point (M : ℝ)⁻¹ (f.cubeOn up)
        let T := colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) (L.neg s == up)
          (f.cubeOn up)
        |pushedValue L s up G l x - L.sideFactor s up * (G x).im| ≤ δ / 8 ∧
          T = (if |pushedValue L s up G l x| < δ then 1
            else if pushedValue L s up G l x < 0 then 2 else 0) ∧
          (1 / 4 < L.sideFactor s up * (G x).im → T = 0) := by
  obtain ⟨c, hc, η, hη, hre⟩ := hrim.exists_re_pos hN hac hg hs hG
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (isCompact_carrier s).isBounded
  refine (holdsForFineSamplings_bounds N L c₀ g (B + 1)
    (lt_min (lt_min hd (half_pos hc)) (show (0 : ℝ) < 1 / 16 by norm_num)) he
    (lt_min (lt_min hh hη) one_pos) 0).mono
    fun M R δ l ⟨hR, hδ, hδd, hl, hmesh, _, hgood⟩ => ?_
  simp only [lt_min_iff] at hδd
  simp only [le_min_iff] at hmesh
  refine ⟨hδ, hδd.1.1, hl, hmesh.1.1, hgood, fun f hf => ?_⟩
  intro x T
  obtain ⟨y, hy, hxy, -⟩ := exists_foot hgood.pos hf up
  have hxR : ‖x‖ ≤ R := by linarith [norm_le_norm_add_norm_sub' x y, hB y hy, hmesh.2]
  have hdiff : |pushedValue L s up G l x - L.sideFactor s up * (G x).im| ≤ δ / 8 := by
    rw [pushedValue, ← mul_sub, add_sub_cancel_left, abs_mul, L.abs_sideFactor, one_mul]
    exact hgood.tilt_le x hxR
  have hT : T = (if |pushedValue L s up G l x| < δ then 1
      else if pushedValue L s up G l x < 0 then 2 else 0) := by
    refine hgood.colourRank_eq hδ hs hG hf hxR fun hp => ?_
    refine hre x y hy (hxy.trans hmesh.1.2) ?_
    have h₁ := abs_sub_abs_le_abs_sub (L.sideFactor s up * (G x).im) (pushedValue L s up G l x)
    rw [abs_mul, L.abs_sideFactor, one_mul, abs_sub_comm] at h₁
    linarith [hδd.1.2]
  refine ⟨hdiff, hT, fun hbig => ?_⟩
  have := abs_le.1 hdiff
  rw [hT, if_neg (not_lt.2 ((show δ ≤ pushedValue L s up G l x by linarith).trans (le_abs_self _))),
    if_neg (not_lt.2 (by linarith))]

/-- Points away from the border of a face keep values above a quarter near them. -/
theorem HasOppositeRim.exists_inner_margin (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ₁ : δ₁ ≤ 1 / 16) (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) :
    ∃ η > 0, ∀ x, ∀ y ∈ s.carrier, (∀ q, q ≠ s.plane →
      pointCoord q y - normalCoord q s.base ∈ Icc (3 / 32 : ℝ) (29 / 32)) → ‖x - y‖ ≤ η →
        1 / 4 < L.sideFactor s up * (G x).im := by
  let K := s.carrier ∩ {y | ∀ q, q ≠ s.plane →
    pointCoord q y - normalCoord q s.base ∈ Icc (3 / 32 : ℝ) (29 / 32)}
  have hclosed : IsClosed {y : ℝ × ℝ × ℝ | ∀ q, q ≠ s.plane →
      pointCoord q y - normalCoord q s.base ∈ Icc (3 / 32 : ℝ) (29 / 32)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_Icc.preimage
      ((contDiff_pointCoord q).continuous.sub continuous_const)
  obtain ⟨η, hη, h⟩ := exists_near_mem ((isCompact_carrier s).inter_right hclosed)
    (isOpen_lt continuous_const (continuous_const.mul
      (Complex.continuous_im.comp hG.contDiff.continuous)))
    (fun y ⟨hy, hin⟩ => (show (1 / 4 : ℝ) < 1 / 2 by norm_num).trans_le
      (hrim.pushed_of_inner hN hac hg ha hs hG hy fun q hq => by
        obtain ⟨h₁, h₂⟩ := hin q hq
        constructor <;> linarith))
  exact ⟨η, hη, fun x y hy hin => h x y ⟨hy, hin⟩⟩

/-- **The deep subsquares have rank `0`.** -/
theorem HasOppositeRim.deep_rank_eq_zero (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ₁ : δ₁ ≤ 1 / 16) (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ w : ℕ, 3 * M ≤ 32 * w → ∀ f,
      IsDeepSubsquare M w s f → colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
        (L.neg s == up) (f.cubeOn up) = 0 := by
  obtain ⟨η, hη, hin⟩ := hrim.exists_inner_margin hN hac hg ha hδ₁ hs hG
  refine (hrim.rank_by_pushed hN hac hg hs hG one_pos one_pos hη).mono
    fun M R δ l ⟨_, _, _, hmesh, hgood, hrank⟩ w hw f hf => ?_
  have hM : (0 : ℝ) < M := by exact_mod_cast hgood.pos
  obtain ⟨y, hy, hxy, hyc⟩ := exists_foot hgood.pos hf.isSubsquare up
  refine (hrank f hf.isSubsquare).2.2 (hin _ y hy (fun q hq => ?_) (hxy.trans hmesh))
  obtain ⟨h₁, h₂⟩ := hf.coord_mem hq
  have h₁' : (M : ℝ) * normalCoord q s.base + w ≤ normalCoord q f.base := by exact_mod_cast h₁
  have h₂' : (normalCoord q f.base : ℝ) + w + 1 ≤ M * normalCoord q s.base + M := by
    exact_mod_cast h₂
  have hw' : (3 : ℝ) * M ≤ 32 * w := by exact_mod_cast hw
  rw [hyc q hq, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hM, div_le_iff₀ hM]
  constructor <;> nlinarith

/-- Near a strip next to the straight end of a side the values are above a quarter, or the pushed
values rise inwards where they are small and a face of the other sign begins at the side. -/
theorem HasOppositeRim.exists_strip_margin (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ₁ : δ₁ ≤ 1 / 16) (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)
    {r q : Plane} {ι hi : Bool} (hr : r ≠ s.plane) (hq : q ≠ s.plane) (hrq : r ≠ q)
    (hn : ¬(3 : ℤ) ∣ normalCoord r s.base + if hi then 1 else 0) :
    let k₀ := L.sideFactor s up
    let E : ℝ := normalCoord q s.base + if ι then 0 else 1
    let A : ℝ := normalCoord r s.base + if hi then 1 else 0
    let K := {y ∈ s.carrier | |pointCoord r y - A| ∈ Icc (1 / 8 : ℝ) (3 / 16) ∧
      |pointCoord q y - E| ≤ 1 / 4}
    ∃ γ > 0, ∃ η > 0, (∀ x, ∀ y ∈ K, ‖x - y‖ ≤ η → |(G x).im| ≤ 1 / 8 →
        γ < k₀ * fderiv ℝ (fun z => (G z).im) x (sideSgn ι • axisUnit q)) ∧
      ((∀ x, ∀ y ∈ K, ‖x - y‖ ≤ η → 1 / 4 < k₀ * (G x).im) ∨
        ∃ t : L.squares, ∃ ut, L.IsFaceOf c₀ t ut ∧
          InSector L.sheets (s.cubeOn up) ((t : Square).cubeOn ut) ∧
          k₀ ≠ L.sideFactor t ut ∧ ∀ y ∈ s.carrier,
            pointCoord q y = E → y ∈ (t : Square).carrier) := by
  intro k₀ E A K
  set h := fun z => (G z).im
  set u := sideSgn ι • axisUnit q
  have hk₀ : k₀ = L.sideFactor s up := rfl
  have hsmooth : ContDiff ℝ ∞ h := Complex.imCLM.contDiff.comp hG.contDiff
  have hhc : Continuous h := hsmooth.continuous
  have hDc : Continuous fun y => k₀ * fderiv ℝ h y u :=
    continuous_const.mul ((hsmooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hK : IsCompact K := by
    refine (isCompact_carrier s).of_isClosed_subset ?_ fun y hy => hy.1
    exact (isCompact_carrier s).isClosed.inter ((isClosed_Icc.preimage
      ((contDiff_pointCoord r).continuous.sub continuous_const).abs).inter (isClosed_le
        ((contDiff_pointCoord q).continuous.sub continuous_const).abs continuous_const))
  rcases hrim.side_or_edgeFace hN hac hg ha hδ₁ hs hG (ι := ι) hr hq hrq hn with hbig | ⟨ht, hD⟩
  · obtain ⟨η, hη, hbig'⟩ := exists_near_mem hK
      (isOpen_lt continuous_const (continuous_const.mul hhc)) fun y hy =>
        (show (1 / 4 : ℝ) < 1 / 2 by norm_num).trans_le (hbig y hy)
    refine ⟨1, one_pos, η, hη, fun x y hy hxy hx => ?_, .inl hbig'⟩
    have h₁ : 1 / 4 < k₀ * h x := hbig' x y hy hxy
    have h₂ := le_abs_self (k₀ * h x)
    rw [abs_mul, hk₀, L.abs_sideFactor, one_mul] at h₂
    linarith
  · obtain ⟨c, hc, hmin⟩ := (hK.inter_right (isClosed_le hhc.abs continuous_const)
      ).exists_forall_le' (a := (0 : ℝ)) hDc.continuousOn fun y hy => hD y hy.1 hy.2
    obtain ⟨η, hη, hnear⟩ := exists_near_mem hK
      ((isOpen_lt (continuous_const (y := (1 / 8 : ℝ))) hhc.abs).union
        (isOpen_lt (continuous_const (y := c / 2)) hDc)) fun y hy => by
      rcases le_or_gt |h y| (1 / 4) with hle | hgt
      · exact .inr ((half_lt_self hc).trans_le (hmin y ⟨hy, hle⟩))
      · exact .inl ((show (1 / 8 : ℝ) < 1 / 4 by norm_num).trans hgt)
    exact ⟨c / 2, half_pos hc, η, hη,
      fun x y hy hxy hx => (hnear x y hy hxy).resolve_left (not_lt.2 hx), .inr ht⟩

/-- **Along a column at a straight index the rank does not grow inwards**, and it begins with `0`
unless a face of the other sign begins at the side of the column. -/
theorem HasOppositeRim.column_rank_le (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ₁ : δ₁ ≤ 1 / 16) (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)
    {σ : Bool × Bool} {r q : Plane} {ι hi : Bool} (hr : r ≠ s.plane) (hq : q ≠ s.plane)
    (hrq : r ≠ q) (hn : ¬(3 : ℤ) ∣ normalCoord r s.base + if hi then 1 else 0)
    (hax : ∀ M k d : ℕ,
      normalCoord r (columnAt M s σ k d).base = M * normalCoord r s.base + k ∧
      (d < M → normalCoord q (columnAt M s σ k d).base =
        M * normalCoord q s.base + if ι then (d : ℤ) else M - 1 - d)) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let T := fun f : Square => colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
        (L.neg s == up) (f.cubeOn up)
      ∀ w k : ℕ, 8 * w ≤ M → k < M →
        |((k : ℝ) + 1 / 2) / M - (if hi then 1 else 0)| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
        (∀ d < w, T (columnAt M s σ k (d + 1)) ≤ T (columnAt M s σ k d)) ∧
        (T (columnAt M s σ k 0) = 0 ∨
          ∃ t : L.squares, ∃ ut, L.IsFaceOf c₀ t ut ∧
            InSector L.sheets (s.cubeOn up) ((t : Square).cubeOn ut) ∧
            L.sideFactor s up ≠ L.sideFactor t ut ∧ ∀ y ∈ s.carrier,
              pointCoord q y = normalCoord q s.base + (if ι then 0 else 1) →
                y ∈ (t : Square).carrier) := by
  set k₀ := L.sideFactor s up with hk₀
  set h := fun z => (G z).im with hh
  set E : ℝ := normalCoord q s.base + if ι then 0 else 1
  set u := sideSgn ι • axisUnit q with hu
  let A : ℝ := normalCoord r s.base + if hi then 1 else 0
  let K := {y ∈ s.carrier | |pointCoord r y - A| ∈ Icc (1 / 8 : ℝ) (3 / 16) ∧
    |pointCoord q y - E| ≤ 1 / 4}
  have hsmooth : ContDiff ℝ ∞ h := Complex.imCLM.contDiff.comp hG.contDiff
  have hhc : Continuous h := hsmooth.continuous
  -- where values are small near the strip they rise inwards, or all are large
  obtain ⟨γ, hγ, η₂, hη₂, hstrip, hedge⟩ :=
    hrim.exists_strip_margin hN hac hg ha hδ₁ hs hG (ι := ι) hr hq hrq hn
  obtain ⟨η₃, hη₃, hval⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_carrier s).cthickening (r := 1)).uniformContinuousOn_of_continuous
      hhc.continuousOn) (1 / 32) (by norm_num)
  have hmin₀ : 0 < min η₂ (min (η₃ / 2) (1 / 4)) :=
    lt_min hη₂ (lt_min (half_pos hη₃) (by norm_num))
  refine (hrim.rank_by_pushed hN hac hg hs hG (show (0 : ℝ) < 1 / 64 by norm_num) (half_pos hγ)
    hmin₀).mono fun M R δ l ⟨hδ, hδd, hl, hmesh, hgood, hrank⟩ => ?_
  intro T w k hw hkM hwin
  simp only [le_min_iff] at hmesh
  have hMn := hgood.pos
  have hM : (0 : ℝ) < M := by exact_mod_cast hMn
  have hwR : (8 : ℝ) * w ≤ M := by exact_mod_cast hw
  -- the feet of the column
  have foot : ∀ d, d < M → IsSubsquare M s (columnAt M s σ k d) ∧
      ∃ y ∈ s.carrier, ‖point (M : ℝ)⁻¹ ((columnAt M s σ k d).cubeOn up) - y‖ ≤ (M : ℝ)⁻¹ ∧
        |pointCoord r y - A| ∈ Icc (1 / 8 : ℝ) (3 / 16) ∧
          pointCoord q y = E + sideSgn ι * ((d + 1 / 2) / M) := by
    intro d hd
    have hf := isSubsquare_columnAt (s := s) σ hkM hd
    obtain ⟨y, hy, hxy, hyc⟩ := exists_foot hMn hf up
    obtain ⟨hcr, hcq⟩ := hax M k d
    refine ⟨hf, y, hy, hxy, ?_, ?_⟩
    · rw [hyc r hr, hcr]
      rw [show (((M * normalCoord r s.base + k : ℤ) : ℝ) + 1 / 2) / M -
          (normalCoord r s.base + if hi then (1 : ℝ) else 0) =
          ((k : ℝ) + 1 / 2) / M - if hi then (1 : ℝ) else 0 by push_cast; field_simp; ring]
      exact hwin
    · rw [hyc q hq, hcq hd]
      cases ι <;> simp only [E, sideSgn, Bool.false_eq_true, if_false, if_true] <;> push_cast <;>
        field_simp <;> ring
  refine ⟨fun d hd => ?_, ?_⟩
  swap
  · refine hedge.imp (fun hbig => ?_) id
    obtain ⟨hf, y, hy, hxy, hyr, hyq⟩ := foot 0 hMn
    refine (hrank _ hf).2.2 (hbig _ y ⟨hy, hyr, ?_⟩ (hxy.trans hmesh.1))
    have hM4 : (0 + 1 / 2) / (M : ℝ) ≤ 1 / 4 := by
      rw [div_eq_mul_inv]
      linarith [hmesh.2.2, inv_pos.2 hM]
    rw [hyq, Nat.cast_zero, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (0 + 1 / 2) / M by positivity),
      show |sideSgn ι| = 1 by cases ι <;> simp [sideSgn], one_mul]
    exact hM4
  obtain ⟨hf, y, hy, hxy, hyr, hyq⟩ := foot d (by omega)
  obtain ⟨hf', y', hy', hxy', hyr', hyq'⟩ := foot (d + 1) (by omega)
  obtain ⟨hdiff, hT, -⟩ := hrank _ hf
  obtain ⟨hdiff', hT', -⟩ := hrank _ hf'
  have hd' : ((d : ℝ) + 1) ≤ w := by exact_mod_cast hd
  set x := point (M : ℝ)⁻¹ ((columnAt M s σ k d).cubeOn up) with hx
  set x' := point (M : ℝ)⁻¹ ((columnAt M s σ k (d + 1)).cubeOn up) with hx'
  have hshift : x' = x + (M : ℝ)⁻¹ • u := by
    refine (eq_add_smul_axisUnit (x := x) (r := q) fun t ht => ?_).trans ?_
    · rw [hx, hx', pointCoord_centre_subsquare hf, pointCoord_centre_subsquare hf']
      by_cases htp : t = s.plane
      · simp only [if_pos htp]
      · obtain rfl : t = r := by
          revert htp hr hq hrq ht
          generalize s.plane = p
          cases t <;> cases r <;> cases q <;> cases p <;> simp
        rw [if_neg htp, if_neg htp, (hax M k d).1, (hax M k (d + 1)).1]
    · congr 1
      rw [hu, smul_smul]
      congr 1
      rw [hx, hx', pointCoord_centre_subsquare hf, pointCoord_centre_subsquare hf', if_neg hq,
        if_neg hq, (hax M k d).2 (by omega), (hax M k (d + 1)).2 (by omega)]
      cases ι <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true] <;> push_cast <;>
        field_simp <;> ring
  -- the segment stays near the strip
  have hseg : ∀ t ∈ Icc (0 : ℝ) (M : ℝ)⁻¹, ∃ z ∈ K, ‖x + t • u - z‖ ≤ (M : ℝ)⁻¹ := fun t ht => by
    have htM : t * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ht.2 hM.le
      rwa [inv_mul_cancel₀ hM.ne'] at this
    have hbound : (d + 1 / 2 : ℝ) / M + t ≤ 1 / 4 := by
      rw [← le_sub_iff_add_le, div_le_iff₀ hM]
      have := mul_le_mul_of_nonneg_right hmesh.2.2 hM.le
      rw [inv_mul_cancel₀ hM.ne'] at this
      nlinarith
    have hqu : pointCoord q u = sideSgn ι := by
      cases q <;> simp [hu, axisUnit, directionVec, pointCoord]
    have hou : ∀ b, b ≠ q → pointCoord b u = 0 := fun b hb => by
      cases b <;> cases q <;> simp [hu, axisUnit, directionVec, pointCoord] at hb ⊢
    have habs : ∀ b : ℝ, |sideSgn ι * b| = |b| := fun b => by cases ι <;> simp [sideSgn]
    refine ⟨y + t • u, ⟨?_, ?_, ?_⟩, by rwa [add_sub_add_right_eq_sub]⟩
    · refine mem_carrier_of_pointCoord fun b => ?_
      have hb := pointCoord_mem_of_mem_carrier hy b
      rw [pointCoord_add_smul]
      rcases eq_or_ne b q with rfl | hbq
      · rw [if_neg hq, hqu, hyq]
        have h0 : (0 : ℝ) ≤ (d + 1 / 2) / M := by positivity
        cases ι <;> simp only [E, sideSgn, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [ht.1]
      · rwa [hou b hbq, mul_zero, add_zero]
    · rw [pointCoord_add_smul, hou r hrq, mul_zero, add_zero]
      exact hyr
    · rw [pointCoord_add_smul, hqu, hyq, show E + sideSgn ι * ((d + 1 / 2) / M) + t * sideSgn ι -
        E = sideSgn ι * ((d + 1 / 2) / M + t) by ring, habs,
        abs_of_nonneg (by have := ht.1; positivity)]
      exact hbound
  have hclose : ∀ t ∈ Icc (0 : ℝ) (M : ℝ)⁻¹, |h (x + t • u) - h x| < 1 / 32 := fun t ht => by
    obtain ⟨z, hz, hzd⟩ := hseg t ht
    have hmem : ∀ p z, z ∈ s.carrier → ‖p - z‖ ≤ (M : ℝ)⁻¹ → p ∈ cthickening 1 s.carrier :=
      fun p z hz hp => mem_cthickening_of_dist_le p z 1 _ hz
        (by rw [dist_eq_norm]; exact hp.trans (hmesh.2.2.trans (by norm_num)))
    have hn : ‖u‖ ≤ 1 := by
      have : ‖u - 0‖ ≤ 1 := norm_sub_le_iff_inBox.2 fun b => by
        cases b <;> cases q <;> cases ι <;>
          simp [hu, axisUnit, directionVec, pointCoord, sideSgn]
      simpa using this
    have := hval _ (hmem _ z hz.1 hzd) _ (hmem _ y hy hxy) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, hmesh.2.1, ht.1, norm_nonneg u, inv_pos.2 hM])
    rwa [Real.dist_eq] at this
  set p := pushedValue L s up G l x with hp
  set p' := pushedValue L s up G l x' with hp'
  have hpu : ∀ z, pushedValue L s up G l z = k₀ * h z + k₀ * tilt l z := fun z => by
    rw [pushedValue, mul_add]
  show T (columnAt M s σ k (d + 1)) ≤ T (columnAt M s σ k d)
  simp only [T, hT, hT']
  by_cases hsmall : |h x| ≤ 1 / 16
  · -- they rise
    have hlt : p < p' := by
      set ψ := fun t : ℝ => pushedValue L s up G l (x + t • u) with hψ
      have hder : ∀ t, HasDerivAt ψ (k₀ * (fderiv ℝ h (x + t • u) u) +
          k₀ * (sideSgn ι * l.2 (Sampling.axisIndex q))) t := fun t => by
        have hline : HasDerivAt (fun t : ℝ => x + t • u) u t := by
          simpa using ((hasDerivAt_id t).smul_const u).const_add x
        have h₁ := ((hsmooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
          ).const_mul k₀
        have h₂ : HasDerivAt (fun t : ℝ => k₀ * tilt l (x + t • u))
            (k₀ * (sideSgn ι * l.2 (Sampling.axisIndex q))) t := by
          have e : (fun t : ℝ => k₀ * tilt l (x + t • u)) = fun t =>
              k₀ * tilt l x + k₀ * (sideSgn ι * l.2 (Sampling.axisIndex q)) * t := by
            funext t
            rw [hu, smul_smul, tilt_add_smul_axisUnit]
            ring
          rw [e]
          simpa using ((hasDerivAt_id t).const_mul _).const_add (k₀ * tilt l x)
        exact (h₁.add h₂).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [hψ, hpu])
      have hmono : ψ 0 < ψ (M : ℝ)⁻¹ := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun t _ => (hder t).continuousAt.continuousWithinAt)
        (fun t _ => (hder t).hasDerivWithinAt) (fun t ht => by
          have ht' : t ∈ Icc (0 : ℝ) (M : ℝ)⁻¹ := interior_subset ht
          obtain ⟨z, hz, hzd⟩ := hseg t ht'
          have h8 : |h (x + t • u)| ≤ 1 / 8 := by
            have := abs_sub_abs_le_abs_sub (h (x + t • u)) (h x)
            linarith [hclose t ht']
          have h₁ := hstrip _ z hz (hzd.trans hmesh.1) h8
          have h₂ : |k₀ * (sideSgn ι * l.2 (Sampling.axisIndex q))| ≤ γ / 2 := by
            rw [abs_mul, hk₀, L.abs_sideFactor, one_mul]
            cases ι <;> simpa [sideSgn] using hl _
          linarith [(abs_le.1 h₂).1])
        (left_mem_Icc.2 (inv_nonneg.2 hM.le)) (right_mem_Icc.2 (inv_nonneg.2 hM.le))
        (inv_pos.2 hM)
      simpa [hψ, ← hshift] using hmono
    exact rank_le_of_le hδ hlt.le
  · -- both are large with one sign
    have hx'val := hclose _ (right_mem_Icc.2 (inv_nonneg.2 hM.le))
    rw [← hshift] at hx'val
    have hk : |k₀| = 1 := L.abs_sideFactor s up
    have e₁ : |k₀ * h x| = |h x| := by rw [abs_mul, hk, one_mul]
    have e₂ : |k₀ * h x' - k₀ * h x| < 1 / 32 := by
      rwa [← mul_sub, abs_mul, hk, one_mul]
    have e₃ : |p - k₀ * h x| ≤ δ / 8 := hdiff
    have e₄ : |p' - k₀ * h x'| ≤ δ / 8 := hdiff'
    rw [abs_lt] at e₂
    rw [abs_le] at e₃ e₄
    rw [not_le, ← e₁, lt_abs] at hsmall
    rcases hsmall with h₁ | h₁
    · rw [if_neg fun h : |p'| < δ => by linarith [(abs_lt.1 h).2], if_neg (by linarith)]
      exact zero_le
    · rw [if_neg fun h : |p| < δ => by linarith [(abs_lt.1 h).1], if_pos (show p < 0 by linarith)]
      split_ifs <;> norm_num

end FloerLinks.Lattice

end
