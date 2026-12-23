/-
Lemmas only: mixed points of narrower roundings reach the rounding in mixed points.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Margin
import Canon.Lemmas.FloerLinks.Detection.Collar.RimSigns
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Balance

/-!
# Mixed points along the lines of the field

Where a face of a given sign is weighted on both sides at a narrower overlap, such a face has a
share bounded below at the end of each line of the field on the rounding: by one margin on every
compact set of such points in the narrower roundings, and by one margin at all very narrow
overlaps.  So where both signs are near at the beginning the balance of the signs at the end stays
away from one and minus one.

## Main results

* `FloerLinks.Lattice.exists_signMargin`: compact sets of points of narrower roundings.
* `FloerLinks.Lattice.exists_signMargin_fine`: very narrow overlaps.
* `FloerLinks.Lattice.exists_balanceMargin`, `exists_balanceMargin_fine`: the balance.
-/

open Grid.Cubical Finset Set Filter
open scoped Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {neg : Square → Bool} {κ s : ℝ} {v : Vertex}
  {o o₀ : Octant} {p : Plane}

/-- **One margin on a compact set of points of narrower roundings.**  From them the lines of the
field end on the rounding where a face of the given sign has at least this share. -/
theorem exists_signMargin (hac : ∀ u, IsAcuteAt sheets u) (hκ₁ : κ ≤ 1 / 16)
    {C : Set (ℝ × (ℝ × ℝ × ℝ))} (hC : IsCompact C)
    (hmem : ∀ c ∈ C, 0 < c.1 ∧ c.1 ≤ κ ∧ c.2 ∈ openCells sheets R ∧
      15 / 16 ≤ cellValue sheets c.1 c.2)
    (hs : ∀ c ∈ C, ∃ o p, (o, p) ∈ sectorFaces sheets (nearestVertex c.2) (nearOctant c.2) ∧
      faceUnit sheets neg (nearestVertex c.2) o p = s ∧
      faceWeight (nearestVertex c.2) o p (magnify c.1 (nearestVertex c.2) c.2) ≠ 0) :
    ∃ m, 0 < m ∧ ∀ c ∈ C, ∀ (γ : ℝ → ℝ × ℝ × ℝ) (τ : ℝ), 0 ≤ τ → γ 0 = c.2 →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 →
      ∃ v o₀ o p, IsNear v (γ τ) ∧ octantCube v o₀ ∈ cubesAt (γ τ) ∧
        (o, p) ∈ sectorFaces sheets v o₀ ∧ faceUnit sheets neg v o p = s ∧
        m ≤ faceWeight v o p (magnify κ v (γ τ)) := by
  let Q : Set (ℝ × (ℝ × ℝ × ℝ)) → Prop := fun S => ∃ m, 0 < m ∧ ∀ c ∈ S, c ∈ C →
    ∀ (γ : ℝ → ℝ × ℝ × ℝ) (τ : ℝ), 0 ≤ τ → γ 0 = c.2 →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 →
      ∃ v o₀ o p, IsNear v (γ τ) ∧ octantCube v o₀ ∈ cubesAt (γ τ) ∧
        (o, p) ∈ sectorFaces sheets v o₀ ∧ faceUnit sheets neg v o p = s ∧
        m ≤ faceWeight v o p (magnify κ v (γ τ))
  suffices h : Q C by
    obtain ⟨m, hm, hall⟩ := h
    exact ⟨m, hm, fun c hc => hall c hc hc⟩
  refine hC.induction_on (p := Q) ⟨1, one_pos, fun c hc => absurd hc (Set.notMem_empty c)⟩
    (fun S T hST hT => ?_) (fun S T hS hT => ?_) fun c₁ hc₁ => ?_
  · obtain ⟨m, hm, hall⟩ := hT
    exact ⟨m, hm, fun c hc => hall c (hST hc)⟩
  · obtain ⟨m, hm, hall⟩ := hS
    obtain ⟨m', hm', hall'⟩ := hT
    refine ⟨min m m', lt_min hm hm', fun c hc hcC γ τ hτ hγ0 hγ hend => ?_⟩
    rcases hc with hc | hc
    · obtain ⟨v, o₀, o, p, h₁, h₂, h₃, h₄, h₅⟩ := hall c hc hcC γ τ hτ hγ0 hγ hend
      exact ⟨v, o₀, o, p, h₁, h₂, h₃, h₄, (min_le_left _ _).trans h₅⟩
    · obtain ⟨v, o₀, o, p, h₁, h₂, h₃, h₄, h₅⟩ := hall' c hc hcC γ τ hτ hγ0 hγ hend
      exact ⟨v, o₀, o, p, h₁, h₂, h₃, h₄, (min_le_right _ _).trans h₅⟩
  obtain ⟨hκ₁', hκ₁'', hx₁, -⟩ := hmem c₁ hc₁
  obtain ⟨o, p, hf, hu, hne⟩ := hs c₁ hc₁
  obtain ⟨ho, he⟩ := mem_sectorFaces.1 hf
  obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
  set v := nearestVertex c₁.2 with hv_def
  have hκ : 0 < κ := hκ₁'.trans_le hκ₁''
  -- a margin of the signed coordinates of both octants
  let ξ : Octant → Plane → ℝ × (ℝ × ℝ × ℝ) → ℝ := fun a r c =>
    sideSgn (a.side r) * ((pointCoord r c.2 - normalCoord r v) / c.1)
  have hξ : ∀ a, 0 < octantWeight v a (magnify c₁.1 v c₁.2) → ∀ r, -1 / 4 < ξ a r c₁ :=
    fun a ha r => by
    have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 ha) r)
    rwa [pointCoord_magnify] at h
  obtain ⟨θ, hθ, hθo⟩ : ∃ θ, 0 < θ ∧ ∀ r, θ - 1 / 4 < ξ o r c₁ ∧ θ - 1 / 4 < ξ (o.flip p) r c₁ := by
    refine ⟨planes.inf' ⟨p, mem_planes p⟩ (fun r => min (ξ o r c₁ + 1 / 4)
      (ξ (o.flip p) r c₁ + 1 / 4)) / 2, half_pos ((Finset.lt_inf'_iff _).2 fun r _ =>
        lt_min (by linarith [hξ o hw r]) (by linarith [hξ _ hw' r])), fun r => ?_⟩
    have h := Finset.inf'_le (fun r => min (ξ o r c₁ + 1 / 4) (ξ (o.flip p) r c₁ + 1 / 4))
      (mem_planes r)
    have hpos : 0 < planes.inf' ⟨p, mem_planes p⟩ (fun r => min (ξ o r c₁ + 1 / 4)
        (ξ (o.flip p) r c₁ + 1 / 4)) := (Finset.lt_inf'_iff _).2 fun r _ =>
      lt_min (by linarith [hξ o hw r]) (by linarith [hξ _ hw' r])
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := h.trans (min_le_right _ _)
    constructor <;> linarith
  have hcoord : ∀ r, Continuous fun c : ℝ × (ℝ × ℝ × ℝ) => pointCoord r c.2 := fun r =>
    (contDiff_pointCoord r).continuous.comp continuous_snd
  have hev : ∀ᶠ c in 𝓝 c₁, c₁.1 / 2 < c.1 ∧ cubesAt c.2 ⊆ cubesAt c₁.2 ∧ ∀ r,
      |pointCoord r c.2 - normalCoord r v| ≤ 5 / 8 ∧ θ - 1 / 4 < ξ o r c ∧
        θ - 1 / 4 < ξ (o.flip p) r c := by
    refine ((continuous_fst.tendsto c₁).eventually (lt_mem_nhds (half_lt_self hκ₁'))).and
      (((continuous_snd.tendsto c₁).eventually (eventually_cubesAt_subset c₁.2)).and ?_)
    have hr : ∀ r ∈ planes, ∀ᶠ c in 𝓝 c₁,
        |pointCoord r c.2 - normalCoord r v| ≤ 5 / 8 ∧ θ - 1 / 4 < ξ o r c ∧
          θ - 1 / 4 < ξ (o.flip p) r c := fun r _ => by
      have hc : ∀ a, ContinuousAt (ξ a r) c₁ := fun a => continuousAt_const.mul
        (((hcoord r).sub continuous_const).continuousAt.div continuous_fst.continuousAt hκ₁'.ne')
      exact ((((hcoord r).sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        ((abs_sub_nearestVertex c₁.2 r).trans_lt (by norm_num : (1 : ℝ) / 2 < 5 / 8))).mono
          fun c h => h.le).and (((hc o).eventually (lt_mem_nhds (hθo r).1)).and
          ((hc _).eventually (lt_mem_nhds (hθo r).2)))
    exact ((eventually_all_finset planes).2 hr).mono fun c h r => h r (mem_planes r)
  -- the margin that is kept
  set σ := step (c₁.1 / (2 * κ) * θ - 1 / 4) with hσdef
  have hθ' : 0 < c₁.1 / (2 * κ) * θ := mul_pos (div_pos hκ₁' (by linarith)) hθ
  have hσ : 0 < σ := Real.smoothTransition.pos_of_pos (by linarith)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, σ * σ * σ * σ, by positivity,
    fun c hc hcC γ τ hτ hγ0 hγ hend => ?_⟩
  obtain ⟨hhalf, hsub, hall⟩ : c₁.1 / 2 < c.1 ∧ cubesAt c.2 ⊆ cubesAt c₁.2 ∧ ∀ r,
      |pointCoord r c.2 - normalCoord r v| ≤ 5 / 8 ∧ θ - 1 / 4 < ξ o r c ∧
        θ - 1 / 4 < ξ (o.flip p) r c := hc
  obtain ⟨hpos, hle, hxU, hval⟩ := hmem c hcC
  have hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8 := hγ0.symm ▸ fun r => (hall r).1
  have hnear₀ : IsNear v c.2 := fun r => (hall r).1.trans_lt (by norm_num)
  obtain ⟨o₁, ho₁⟩ := exists_octantCube_mem hnear₀
  have hsec : SameSector sheets v (nearOctant c₁.2) o₁ :=
    sameSector_of_pairwise hac hx₁.2 (nearOctant_mem _) (hsub ho₁)
  have ho' : SameSector sheets v o₁ o := hsec.symm.trans ho
  rw [cellValue_eq hac hpos (hle.trans (hκ₁.trans (by norm_num))) hxU hnear₀ ho₁] at hval
  rw [← hγ0] at hval ho₁
  have hwc : ∀ a, (∀ r, θ - 1 / 4 < ξ a r c) → 0 < octantWeight v a (magnify c.1 v (γ 0)) :=
    fun a ha => octantWeight_pos_iff.2 fun r => sideWeight_pos_iff.2 <| by
      rw [hγ0, pointCoord_magnify]
      linarith [ha r]
  have hwo := hwc o fun r => (hall r).2.1
  have hwf := hwc _ fun r => (hall r).2.2
  have hmargin : ∀ a, (∀ r, θ - 1 / 4 < ξ a r c) → ∀ r,
      σ ≤ sideWeight (a.side r) (pointCoord r (magnify κ v (γ τ)) - normalCoord r v) := by
    intro a ha r
    have h := sideMargin_of_fieldLine hac hκ₁ hpos hle hτ hγ (hend.trans hval) hv ho₁ ho' he hwo
      hwf (θ := θ) (up := a.side r) (r := r) (by rw [hγ0, pointCoord_magnify]; exact (ha r).le)
    have hmono : c₁.1 / (2 * κ) * θ - 1 / 4 ≤
        sideSgn (a.side r) * (pointCoord r (magnify κ v (γ τ)) - normalCoord r v) := by
      refine le_trans ?_ h
      have : c₁.1 / (2 * κ) ≤ c.1 / κ := by
        rw [div_le_div_iff₀ (by linarith) hκ]
        nlinarith
      nlinarith
    refine (monotone_step hmono).trans_eq ?_
    cases a.side r <;> simp only [sideWeight, sideSgn, Bool.false_eq_true, if_false, if_true,
      one_mul, neg_one_mul, step_neg]
  have hmove : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤
      (κ - c.1) / 4 := fun t ht r =>
    abs_sub_le_of_fieldLine hac hκ₁ hpos hle hτ hγ (hend.trans hval) hv ho₁ ho' he hwo hwf ht r
  have hnear : ∀ t ∈ Icc (0 : ℝ) τ, IsNear v (γ t) := fun t ht r => by
    have := abs_sub_le (pointCoord r (γ t)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [hmove t ht r, hv r]
  obtain ⟨a₀, ha₀⟩ := exists_octantCube_mem (hnear τ (Set.right_mem_Icc.2 hτ))
  refine ⟨v, a₀, o, p, hnear τ (Set.right_mem_Icc.2 hτ), ha₀,
    mem_sectorFaces.2 ⟨(sameSector_of_curve hac hτ hγ hnear ho₁ ha₀).symm.trans ho', he⟩, hu, ?_⟩
  rw [faceWeight]
  refine mul_le_mul ?_ ?_ hσ.le (octantWeight_nonneg _ _ _)
  · calc σ * σ * σ = ∏ _r ∈ planes, σ := by
          rw [prod_const, show planes.card = 3 from rfl, pow_three, mul_assoc]
      _ ≤ octantWeight v o (magnify κ v (γ τ)) :=
          prod_le_prod (fun _ _ => hσ.le) fun r _ => hmargin o (fun r => (hall r).2.1) r
  · have h := hmargin (o.flip p) (fun r => (hall r).2.2) p
    rwa [Octant.side_flip_self] at h

/-- **One margin at very narrow overlaps.**  Where at such an overlap a face of the given sign is
weighted on both sides, the lines of the field end on the rounding where such a face has at least
this share. -/
theorem exists_signMargin_fine : ∃ η m : ℝ, 0 < η ∧ 0 < m ∧
    ∀ {sheets : Set Square} {R : Set Vertex} {neg : Square → Bool} {κ κ' s τ : ℝ}
      {γ : ℝ → ℝ × ℝ × ℝ} {v : Vertex} {o₀ o : Octant} {p : Plane},
      (∀ u, IsAcuteAt sheets u) → 0 < κ → κ ≤ 1 / 16 → 0 < κ' → κ' ≤ η * κ → 0 ≤ τ →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 →
      (∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8) → octantCube v o₀ ∈ cubesAt (γ 0) →
      (o, p) ∈ sectorFaces sheets v o₀ → faceUnit sheets neg v o p = s →
      faceWeight v o p (magnify κ' v (γ 0)) ≠ 0 →
      ∃ a₀, IsNear v (γ τ) ∧ octantCube v a₀ ∈ cubesAt (γ τ) ∧
        (o, p) ∈ sectorFaces sheets v a₀ ∧ faceUnit sheets neg v o p = s ∧
        m ≤ faceWeight v o p (magnify κ v (γ τ)) := by
  obtain ⟨η, m, hη, hm, hall⟩ := exists_faceMargin
  refine ⟨η, m, hη, hm, fun {sheets R neg κ κ' s τ γ v o₀ o p} hac hκ hκ₁ hκ' hle hτ hγ hend hv
    ho₀ hf hu hne => ?_⟩
  obtain ⟨ho, he⟩ := mem_sectorFaces.1 hf
  obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
  obtain ⟨hmove, hshare⟩ := hall hac hκ hκ₁ hκ' hle hτ hγ hend hv ho₀ ho he hw hw'
  have hnear : ∀ t ∈ Icc (0 : ℝ) τ, IsNear v (γ t) := fun t ht r => by
    have := abs_sub_le (pointCoord r (γ t)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [hmove t ht r, hv r]
  obtain ⟨a₀, ha₀⟩ := exists_octantCube_mem (hnear τ (Set.right_mem_Icc.2 hτ))
  exact ⟨a₀, hnear τ (Set.right_mem_Icc.2 hτ), ha₀, mem_sectorFaces.2
    ⟨(sameSector_of_curve hac hτ hγ hnear ho₀ ha₀).symm.trans ho, he⟩, hu,
    hshare.trans_eq (faceWeight_eq_mul _).symm⟩

/-- Near a vertex a shrunk point has the shares of the faces of the magnified one. -/
theorem faceWeight_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {x : ℝ × ℝ × ℝ} (hx : IsNear v x) :
    faceWeight v o p (shrinkPoint κ x) = faceWeight v o p (magnify κ v x) := by
  rw [faceWeight, faceWeight, magnify_eq_magnifyAt, octantWeight_shrinkPoint hκ hκ₁ hx,
    shrinkPoint, magnifyAt, pointCoord_ofCoord, pointCoord_ofCoord, add_sub_cancel_left]
  simp only [sideWeight, (shrinkCoord_spec hκ hκ₁ (hx p)).2]

/-- A share of a face is at most one. -/
theorem faceWeight_le_one (x : ℝ × ℝ × ℝ) : faceWeight v o p x ≤ 1 :=
  mul_le_one₀ (sum_octantWeight v x ▸
      Finset.single_le_sum (fun a _ => octantWeight_nonneg v a x) (Finset.mem_univ o))
    (sideWeight_nonneg _ _) (by
      linarith [sideWeight_add (!o.side p) (pointCoord p x - normalCoord p v),
        sideWeight_nonneg (!!o.side p) (pointCoord p x - normalCoord p v)])

/-- **The balance of two signs.**  Where near a point a face of each sign has at least the share
`m`, the sum of the signs is at most `1 - m / 12` times the sum of the shares, seen from every
near vertex. -/
theorem abs_signShare_le_mul_faceShare (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ openCells sheets R) {m : ℝ}
    (hm : ∀ s ∈ ({1, -1} : Set ℝ), ∃ v o₀ o p, IsNear v x ∧ octantCube v o₀ ∈ cubesAt x ∧
      (o, p) ∈ sectorFaces sheets v o₀ ∧ faceUnit sheets neg v o p = s ∧
      m ≤ faceWeight v o p (magnify κ v x))
    (hm₀ : 0 < m) (hv : IsNear v x) (ho₀ : octantCube v o₀ ∈ cubesAt x) :
    |signShare sheets neg v o₀ (magnify κ v x)| ≤
      (1 - m / 12) * faceShare sheets v o₀ (magnify κ v x) := by
  classical
  have hsign : ∀ s ∈ ({1, -1} : Set ℝ), ∃ f ∈ sectorFaces sheets v o₀,
      faceUnit sheets neg v f.1 f.2 = s ∧ m ≤ faceWeight v f.1 f.2 (magnify κ v x) := by
    intro s hs
    obtain ⟨v', o', o, p, hv', ho', hf, hu, hw⟩ := hm s hs
    obtain ⟨a, ha⟩ := exists_octant_of_isNear hv' ho₀
    have hsame : SameSector sheets v' o' a :=
      sameSector_of_pairwise hac hx.2 ho' (ha.symm ▸ ho₀)
    have hf' : (o, p) ∈ sectorFaces sheets v' a := by
      rwa [sectorFaces, sector_eq_of_sameSector hsame]
    rw [← faceWeight_shrinkPoint hκ hκ₁ hv'] at hw
    obtain ⟨u, -, hfu, huu, hwu⟩ := exists_sectorFace_eq (neg := neg) (hac v')
      (isNear_shrinkPoint hκ hκ₁ hv') (isNear_shrinkPoint hκ hκ₁ hv) ha hf'
      (hm₀.trans_le hw).ne'
    exact ⟨(u, p), hfu, huu.trans hu, by rw [← faceWeight_shrinkPoint hκ hκ₁ hv, hwu]; exact hw⟩
  set z := magnify κ v x
  set S := sectorFaces sheets v o₀
  have hnn : ∀ f : Octant × Plane, 0 ≤ faceWeight v f.1 f.2 z := fun f =>
    faceWeight_nonneg
  have hcard : faceShare sheets v o₀ z ≤ 24 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun f _ => faceWeight_le_one z).trans ?_
    rw [nsmul_eq_mul, mul_one]
    have : S.card ≤ ((Finset.univ : Finset Octant) ×ˢ planes).card :=
      Finset.card_le_card (fun f hf => by simp [mem_planes])
    rw [Finset.card_product, Finset.card_univ, show planes.card = 3 from rfl,
      show Fintype.card Octant = 8 by rfl] at this
    exact_mod_cast this
  -- the sum of the shares exceeds either signed sum by twice the share of one face
  have key : ∀ ε ∈ ({1, -1} : Set ℝ),
      ε * signShare sheets neg v o₀ z + 2 * m ≤ faceShare sheets v o₀ z := by
    intro ε hε
    obtain ⟨f, hf, hu, hw⟩ := hsign (-ε) (by
      rcases hε with rfl | rfl <;> simp)
    have hle : ∀ g ∈ S, 0 ≤ (1 - ε * faceUnit sheets neg v g.1 g.2) * faceWeight v g.1 g.2 z :=
      fun g _ => mul_nonneg (by
        rcases hε with rfl | rfl <;> simp only [faceUnit] <;> split_ifs <;> norm_num) (hnn g)
    have hsum := Finset.single_le_sum hle hf
    rw [hu, show ε * -ε = -1 by rcases hε with rfl | rfl <;> norm_num] at hsum
    have e : ∑ g ∈ S, (1 - ε * faceUnit sheets neg v g.1 g.2) * faceWeight v g.1 g.2 z =
        faceShare sheets v o₀ z - ε * signShare sheets neg v o₀ z := by
      rw [faceShare, signShare, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    linarith
  have h₁ := key 1 (by simp)
  have h₂ := key (-1) (by simp)
  rw [abs_le]
  constructor <;> nlinarith

/-- **The balance on a compact set of mixed points of narrower roundings.**  At the ends of the
lines of the field from them it stays below one constant less than one. -/
theorem exists_balanceMargin (hac : ∀ u, IsAcuteAt sheets u) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1 / 16)
    {C : Set (ℝ × (ℝ × ℝ × ℝ))} (hC : IsCompact C)
    (hmem : ∀ c ∈ C, 0 < c.1 ∧ c.1 ≤ κ ∧ c.2 ∈ openCells sheets R ∧
      15 / 16 ≤ cellValue sheets c.1 c.2)
    (hs : ∀ c ∈ C, ∀ s ∈ ({1, -1} : Set ℝ), ∃ o p,
      (o, p) ∈ sectorFaces sheets (nearestVertex c.2) (nearOctant c.2) ∧
      faceUnit sheets neg (nearestVertex c.2) o p = s ∧
      faceWeight (nearestVertex c.2) o p (magnify c.1 (nearestVertex c.2) c.2) ≠ 0) :
    ∃ b, b < 1 ∧ ∀ c ∈ C, ∀ (γ : ℝ → ℝ × ℝ × ℝ) (τ : ℝ), 0 ≤ τ → γ 0 = c.2 →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 → ∀ v o₀, IsNear v (γ τ) →
      octantCube v o₀ ∈ cubesAt (γ τ) →
        |signShare sheets neg v o₀ (magnify κ v (γ τ))| ≤
          b * faceShare sheets v o₀ (magnify κ v (γ τ)) := by
  obtain ⟨m₁, hm₁, h₁⟩ := exists_signMargin (s := 1) hac hκ₁ hC hmem fun c hc => hs c hc 1 (by simp)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_signMargin (s := -1) hac hκ₁ hC hmem
    fun c hc => hs c hc (-1) (by simp)
  refine ⟨1 - min m₁ m₂ / 12, by linarith [lt_min hm₁ hm₂],
    fun c hc γ τ hτ hγ0 hγ hend v o₀ hv ho₀ => ?_⟩
  refine abs_signShare_le_mul_faceShare hac hκ₀ (hκ₁.trans (by norm_num))
    (hγ τ (Set.right_mem_Icc.2 hτ)).1 (fun s hs => ?_) (lt_min hm₁ hm₂) hv ho₀
  rcases hs with rfl | rfl
  · obtain ⟨v, o₀, o, p, e₁, e₂, e₃, e₄, e₅⟩ := h₁ c hc γ τ hτ hγ0 hγ hend
    exact ⟨v, o₀, o, p, e₁, e₂, e₃, e₄, (min_le_left _ _).trans e₅⟩
  · obtain ⟨v, o₀, o, p, e₁, e₂, e₃, e₄, e₅⟩ := h₂ c hc γ τ hτ hγ0 hγ hend
    exact ⟨v, o₀, o, p, e₁, e₂, e₃, e₄, (min_le_right _ _).trans e₅⟩

/-- **The balance at very narrow overlaps.**  One constant serves all layouts. -/
theorem exists_balanceMargin_fine : ∃ η b : ℝ, 0 < η ∧ b < 1 ∧
    ∀ {sheets : Set Square} {R : Set Vertex} {neg : Square → Bool} {κ κ' τ : ℝ}
      {γ : ℝ → ℝ × ℝ × ℝ} {v : Vertex} {o₀ : Octant},
      (∀ u, IsAcuteAt sheets u) → 0 < κ → κ ≤ 1 / 16 → 0 < κ' → κ' ≤ η * κ → 0 ≤ τ →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 →
      (∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8) → octantCube v o₀ ∈ cubesAt (γ 0) →
      (∀ s ∈ ({1, -1} : Set ℝ), ∃ o p, (o, p) ∈ sectorFaces sheets v o₀ ∧
        faceUnit sheets neg v o p = s ∧ faceWeight v o p (magnify κ' v (γ 0)) ≠ 0) →
      ∀ v' o', IsNear v' (γ τ) → octantCube v' o' ∈ cubesAt (γ τ) →
        |signShare sheets neg v' o' (magnify κ v' (γ τ))| ≤
          b * faceShare sheets v' o' (magnify κ v' (γ τ)) := by
  obtain ⟨η, m, hη, hm, hall⟩ := exists_signMargin_fine
  refine ⟨η, 1 - m / 12, hη, by linarith, fun {sheets R neg κ κ' τ γ v o₀} hac hκ hκ₁ hκ' hle hτ
    hγ hend hv ho₀ hs v' o' hv' ho' => ?_⟩
  refine abs_signShare_le_mul_faceShare hac hκ (hκ₁.trans (by norm_num))
    (hγ τ (Set.right_mem_Icc.2 hτ)).1 (fun s hs' => ?_) hm hv' ho'
  obtain ⟨o, p, hf, hu, hne⟩ := hs s hs'
  obtain ⟨a₀, e₁, e₂, e₃, e₄, e₅⟩ := hall hac hκ hκ₁ hκ' hle hτ hγ hend hv ho₀ hf hu hne
  exact ⟨v, a₀, o, p, e₁, e₂, e₃, e₄, e₅⟩

end FloerLinks.Lattice
