/-
Lemmas only: a weighted face along a line of the collar field.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Invariance
import Canon.Lemmas.FloerLinks.Detection.Collar.Value
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer

/-!
# Weighted faces along the lines of the field

Let a curve follow the field up to a point of value at most `15 / 16` at the overlap `κ`.  If an
exposed face is weighted on both sides at its beginning at a much smaller overlap, the coordinate
along the normal of the face moves away from it and no other moves more; this movement is less
than a quarter of `κ`, as all octants that are not in the sector lose their weight otherwise.  So
the face is weighted on both sides at the end at the overlap `κ`: where both signs are near below,
both are near on the rounding.

## Main results

* `FloerLinks.Lattice.monotoneOn_cellValue_curve`: along the field the value does not fall.
* `FloerLinks.Lattice.weighted_of_fieldLine`: the weighted face at the end.
* `FloerLinks.Lattice.exists_faceMargin`: its share there is bounded below for all overlaps.
-/

open Grid.Cubical Finset Set
open scoped Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ κ' ζ : ℝ} {v : Vertex} {o o₀ b : Octant}
  {p q : Plane} {γ : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}

/-- The step is above any number less than one before the end of its width. -/
theorem exists_lt_step {r : ℝ} (hr : r < 1) : ∃ ζ, 0 < ζ ∧ ζ < 1 / 4 ∧ r < step ζ := by
  have h : ∀ᶠ t in 𝓝 (1 / 4 : ℝ), r < step t ∧ 0 < t := by
    refine (contDiff_step.continuous.continuousAt.eventually (lt_mem_nhds ?_)).and
      (lt_mem_nhds (by norm_num))
    rwa [step_of_ge le_rfl]
  obtain ⟨ζ, ⟨h₁, h₂⟩, h₃⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Iio (1 / 4 : ℝ) ∈ 𝓝[<] (1 / 4))).exists
  exact ⟨ζ, h₂, h₃, h₁⟩

/-- A side has a weight until a quarter beyond its end. -/
theorem sideWeight_pos_iff {up : Bool} {t : ℝ} :
    0 < sideWeight up t ↔ -1 / 4 < sideSgn up * t := by
  have key : ∀ s : ℝ, 0 < step s ↔ -1 / 4 < s := fun s => by
    refine ⟨fun h => lt_of_not_ge fun hle => h.ne' (step_of_le hle), fun h => ?_⟩
    exact Real.smoothTransition.pos_of_pos (by linarith)
  cases up
  · simp only [sideWeight, sideSgn, Bool.false_eq_true, if_false, ← step_neg, key, neg_mul,
      one_mul]
  · simp [sideWeight, sideSgn, key]

/-- The components of the field are at most one in size. -/
theorem abs_pointCoord_collarField_le (r : Plane)
    (y : ℝ × ℝ × ℝ) : |pointCoord r (collarField sheets y)| ≤ 1 := by
  classical
  have hdir : ∀ (S : Set Vertex) w, |pointCoord r (directionAt sheets S w)| ≤ 1 := fun S w => by
    rw [directionAt]
    split_ifs with h
    · obtain ⟨o, -, hd⟩ := h.choose_spec
      rw [pointCoord_directionVec]
      by_cases he : ∃ a, SameSector sheets w o a ∧ IsExposed sheets w a r
      · obtain ⟨a, ha, hea⟩ := he
        rw [hd.2 a r ha hea]
        split_ifs <;> simp
      · rw [(hd.1 r).2 fun a ha hea => he ⟨a, ha, hea⟩]
        simp
    · cases r <;> simp [pointCoord]
  have hlin : ∀ f : Octant → ℝ × ℝ × ℝ,
      pointCoord r (-∑ a, f a) = -∑ a, pointCoord r (f a) := fun f => by
    cases r <;> simp [pointCoord, Prod.fst_sum, Prod.snd_sum]
  have hsmul : ∀ (c : ℝ) (z : ℝ × ℝ × ℝ), pointCoord r (c • z) = c * pointCoord r z :=
    fun c z => by cases r <;> rfl
  have hvw : ∀ w, 0 ≤ vertexWeight w y := fun w => by
    rw [vertexWeight, cubeWeight]
    exact prod_nonneg fun _ _ => cellWeight_nonneg _ _
  rw [collarField, mixedField, hlin, abs_neg, ← sum_vertexWeight (p := y)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [hsmul, abs_mul, abs_of_nonneg (hvw _)]
  exact mul_le_of_le_one_right (hvw _) (hdir _ _)

/-- **Along the field the value does not fall.** -/
theorem monotoneOn_cellValue_curve (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) :
    MonotoneOn (fun t => cellValue sheets κ (γ t)) (Icc 0 τ) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) τ, ∃ c, 0 ≤ c ∧
      HasDerivAt (fun s => cellValue sheets κ (γ s)) c t := fun t ht => by
    obtain ⟨hU, k, hk, hd⟩ := hγ t ht
    refine ⟨_, ?_, (((contDiffOn_cellValue hac hκ hκ₁).differentiableOn (by simp)).differentiableAt
      ((isOpen_openCells sheets R).mem_nhds hU)).hasFDerivAt.comp_hasDerivAt t hd⟩
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg hk ?_
    rcases (sectorFun_le_one (sheets := sheets) _ :
        cellValue sheets κ (γ t) ≤ 1).lt_or_eq with h | h
    · exact (fderiv_cellValue_collarField_pos hac hκ hκ₁ hU h).le
    · have : IsLocalMax (cellValue sheets κ) (γ t) :=
        Filter.Eventually.of_forall fun z => (sectorFun_le_one _).trans_eq h.symm
      rw [this.fderiv_eq_zero, zero_apply]
  choose c hc hd using hd
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => if ht : t ∈ Icc (0 : ℝ) τ then
    c t ht else 0) (convex_Icc 0 τ)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [dif_pos (interior_subset ht)]
      exact (hd t _).hasDerivWithinAt)
    fun t ht => by
      rw [dif_pos (interior_subset ht)]
      exact hc t _

/-- **A weighted face moves exactly.**  While no coordinate moves more than `1 / 32`, an exposed
face near at the beginning, on the sides of the point on the axes on which it is not near, has its
normal coordinate move at the speed of the curve, away from it, and no coordinate moves more. -/
theorem abs_sub_le_sub_of_fieldLine (hac : ∀ u, IsAcuteAt sheets u)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0))
    (hsmall : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ 1 / 32)
    (hb : SameSector sheets v o₀ b) (he : IsExposed sheets v b p)
    (hp : |pointCoord p (γ 0) - normalCoord p v| < 1 / 8)
    (hfar : ∀ r, 1 / 8 ≤ |pointCoord r (γ 0) - normalCoord r v| →
      (b.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r (γ 0)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) (r : Plane) :
    |pointCoord r (γ t) - pointCoord r (γ 0)| ≤
      sideSgn (b.side p) * (pointCoord p (γ t) - pointCoord p (γ 0)) := by
  have hγc : ContinuousOn γ (Icc 0 τ) := fun t ht => by
    obtain ⟨-, k, -, hd⟩ := hγ t ht
    exact hd.continuousAt.continuousWithinAt
  have hnear : ∀ s ∈ Icc (0 : ℝ) τ, IsNear v (γ s) := fun s hs r => by
    have := abs_sub_le (pointCoord r (γ s)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [hsmall s hs r, hv r]
  -- the field on the axis of the face
  have hval : ∀ s ∈ Icc (0 : ℝ) τ,
      pointCoord p (collarField sheets (γ s)) = sideSgn (b.side p) := fun s hs => by
    obtain ⟨a, ha⟩ := exists_octantCube_mem (hnear s hs)
    have hoa : SameSector sheets v o₀ a := sameSector_of_isPreconnected (R := R) hac
      (isPreconnected_Icc.image γ hγc) (image_subset_iff.2 fun s hs => (hγ s hs).1)
      (fun y ⟨s, hs, e⟩ => e ▸ hnear s hs) (mem_image_of_mem γ (left_mem_Icc.2 (hs.1.trans hs.2)))
      ho₀ (mem_image_of_mem γ hs) ha
    obtain ⟨d, hd⟩ := (hac v).exists_direction a
    rw [collarField, pointCoord_mixedField hac (hγ s hs).1.2 (hnear s hs) ha ha hd
      (hoa.symm.trans hb) he ?_ fun u hu => ?_, hd.2 b p (hoa.symm.trans hb) he]
    · cases b.side p <;> simp [sideSgn]
    · have := abs_sub_le (pointCoord p (γ s)) (pointCoord p (γ 0)) (normalCoord p v : ℝ)
      linarith [hsmall s hs p]
    · have h₁ := abs_le.1 (hsmall s hs u)
      have h₂ := abs_sub_le (pointCoord u (γ s)) (pointCoord u (γ 0)) (normalCoord u v : ℝ)
      rw [hfar u (by linarith [hsmall s hs u])]
      rcases le_abs.1 hu with h | h
      · exact iff_of_true (by linarith) (by linarith)
      · exact iff_of_false (fun _ => by linarith) (fun _ => by linarith)
  let F : ℝ → ℝ → ℝ := fun σ s =>
    σ * pointCoord r (γ s) - sideSgn (b.side p) * pointCoord p (γ s)
  have hcoord : ∀ (u : Plane) (s : ℝ) (w : ℝ × ℝ × ℝ), HasDerivAt γ w s →
      HasDerivAt (fun s => pointCoord u (γ s)) (pointCoord u w) s := fun u s w hw => by
    cases u
    exacts [hw.snd.snd, hw.snd.fst, hw.fst]
  have hsmul : ∀ (u : Plane) (c : ℝ) (z : ℝ × ℝ × ℝ), pointCoord u (c • z) = c * pointCoord u z :=
    fun u c z => by cases u <;> rfl
  have hanti : ∀ σ : ℝ, |σ| = 1 → AntitoneOn (F σ) (Icc 0 τ) := fun σ hσ => by
    have hd : ∀ s ∈ Icc (0 : ℝ) τ, ∃ c, c ≤ 0 ∧ HasDerivAt (F σ) c s := fun s hs => by
      obtain ⟨-, k, hk, hd⟩ := hγ s hs
      refine ⟨_, ?_, ((hcoord r s _ hd).const_mul σ).sub
        ((hcoord p s _ hd).const_mul (sideSgn (b.side p)))⟩
      rw [hsmul, hsmul, hval s hs, sub_nonpos]
      have h₁ : σ * pointCoord r (collarField sheets (γ s)) ≤ 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul]
        exact abs_pointCoord_collarField_le r _
      have h₂ : sideSgn (b.side p) * sideSgn (b.side p) = 1 := by
        cases b.side p <;> norm_num [sideSgn]
      calc σ * (k * pointCoord r (collarField sheets (γ s)))
          = k * (σ * pointCoord r (collarField sheets (γ s))) := by ring
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left h₁ hk
        _ = sideSgn (b.side p) * (k * sideSgn (b.side p)) := by rw [mul_left_comm, h₂]
    choose c hc hd using hd
    exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => if hs : s ∈ Icc (0 : ℝ) τ then
      c s hs else 0) (convex_Icc 0 τ)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [dif_pos (interior_subset hs)]
        exact (hd s _).hasDerivWithinAt)
      fun s hs => by
        rw [dif_pos (interior_subset hs)]
        exact hc s _
  have h0 : (0 : ℝ) ∈ Icc 0 τ := Set.left_mem_Icc.2 (ht.1.trans ht.2)
  have h₁ := hanti 1 abs_one h0 ht ht.1
  have h₂ := hanti (-1) (by simp) h0 ht ht.1
  simp only [F] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

/-- **The movement is small.**  An exposed face weighted on both sides at the beginning at a
smaller overlap moves less than `ζ * κ + κ' / 4` while the value is at most `15 / 16`. -/
theorem sub_lt_of_cellValue_le (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 16)
    (hζ : ζ < 1 / 4) (hstep : 1 - 1 / 128 < step ζ) (hκ' : 0 < κ') (hκ'₁ : κ' ≤ 1 / 4)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0))
    (hsmall : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ 1 / 32)
    (ho : SameSector sheets v o₀ o) (he : IsExposed sheets v o p)
    (hw : 0 < octantWeight v o (magnify κ' v (γ 0)))
    (hw' : 0 < octantWeight v (o.flip p) (magnify κ' v (γ 0)))
    (hτ : 0 ≤ τ) (hend : cellValue sheets κ (γ τ) ≤ 15 / 16) :
    (∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤
      sideSgn (o.side p) * (pointCoord p (γ t) - pointCoord p (γ 0))) ∧
      sideSgn (o.side p) * (pointCoord p (γ τ) - pointCoord p (γ 0)) < ζ * κ + κ' / 4 := by
  set ξ : Plane → ℝ → ℝ := fun r t => sideSgn (o.side r) * (pointCoord r (γ t) - normalCoord r v)
    with hξ
  have hlow : ∀ r, -(κ' / 4) < ξ r 0 := fun r => by
    have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw) r)
    rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ'] at h
    simp only [hξ]
    linarith
  have hhigh : ξ p 0 < κ' / 4 := by
    have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw') p)
    rw [Octant.side_flip_self, pointCoord_magnify, mul_div, lt_div_iff₀ hκ'] at h
    simp only [hξ]
    cases hs : o.side p <;> simp [hs, sideSgn] at h ⊢ <;> linarith
  have habs : ∀ r t, |pointCoord r (γ t) - normalCoord r v| = |ξ r t| := fun r t => by
    simp only [hξ, abs_mul]
    cases o.side r <;> simp [sideSgn]
  have hsides : ∀ r, 1 / 8 ≤ |ξ r 0| →
      1 / 8 ≤ ξ r 0 ∧ (o.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r (γ 0)) :=
    fun r hr => by
      have h := hlow r
      have h8 : 1 / 8 ≤ ξ r 0 := (le_abs.1 hr).resolve_right fun h' => by linarith
      refine ⟨h8, ?_⟩
      simp only [hξ] at h8
      cases hs : o.side r <;> simp [hs, sideSgn] at h8 ⊢ <;> linarith
  have hp8 : |pointCoord p (γ 0) - normalCoord p v| < 1 / 8 := by
    rw [habs, abs_lt]
    constructor <;> linarith [hlow p]
  have hexact := abs_sub_le_sub_of_fieldLine hac hγ hv ho₀ hsmall ho he hp8
    fun r hr => (hsides r ((habs r 0) ▸ hr)).2
  refine ⟨hexact, lt_of_not_ge fun hge => ?_⟩
  -- the axes that move with the face or are far have full weight at the end
  set T := sideSgn (o.side p) * (pointCoord p (γ τ) - pointCoord p (γ 0))
  let A : Plane → Prop := fun r => |ξ r 0| < 1 / 8 ∧ ∃ c, SameSector sheets v o₀ c ∧
    IsExposed sheets v c r ∧ c.side r = o.side r ∧ ∀ u, 1 / 8 ≤ |ξ u 0| → c.side u = o.side u
  have hτmem : τ ∈ Icc (0 : ℝ) τ := right_mem_Icc.2 hτ
  have hfull : ∀ r, (A r ∨ 1 / 8 ≤ |ξ r 0|) → ζ * κ ≤ ξ r τ := by
    intro r hr
    have hmove : ξ r τ - ξ r 0 =
        sideSgn (o.side r) * (pointCoord r (γ τ) - pointCoord r (γ 0)) := by
      simp only [hξ]
      ring
    rcases hr with ⟨hr, c, hc, hce, hcr, hcu⟩ | hr
    · have h := abs_sub_le_sub_of_fieldLine hac hγ hv ho₀ hsmall hc hce ((habs r 0).trans_lt hr)
        (fun u hu => by rw [habs] at hu; rw [hcu u hu]; exact (hsides u hu).2) τ hτmem p
      rw [hcr, ← hmove] at h
      have hT : T ≤ |pointCoord p (γ τ) - pointCoord p (γ 0)| :=
        (le_abs_self T).trans_eq (by
          rw [abs_mul, show |sideSgn (o.side p)| = 1 by cases o.side p <;> simp [sideSgn], one_mul])
      linarith [hlow r]
    · have h := abs_le.1 (hsmall τ hτmem r)
      have h8 := (hsides r hr).1
      have hbound : -(1 / 32) ≤ ξ r τ - ξ r 0 := by
        rw [hmove]
        cases o.side r <;> simp [sideSgn] <;> linarith
      nlinarith
  -- so every octant off the sector has almost no weight
  obtain ⟨a₀, ha₀⟩ := exists_octantCube_mem (p := γ τ) (v := v) fun r => by
    have := abs_sub_le (pointCoord r (γ τ)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [hsmall τ hτmem r, hv r]
  have hnear : ∀ s ∈ Icc (0 : ℝ) τ, IsNear v (γ s) := fun s hs r => by
    have := abs_sub_le (pointCoord r (γ s)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [hsmall s hs r, hv r]
  have hγc : ContinuousOn γ (Icc 0 τ) := fun t ht => by
    obtain ⟨-, k, -, hd⟩ := hγ t ht
    exact hd.continuousAt.continuousWithinAt
  have hsec : SameSector sheets v o₀ a₀ := sameSector_of_isPreconnected (R := R) hac
    (isPreconnected_Icc.image γ hγc) (image_subset_iff.2 fun s hs => (hγ s hs).1)
    (fun y ⟨s, hs, e⟩ => e ▸ hnear s hs) (mem_image_of_mem γ (left_mem_Icc.2 hτ)) ho₀
    (mem_image_of_mem γ hτmem) ha₀
  rw [cellValue_eq hac hκ (hκ₁.trans (by norm_num)) (hγ τ hτmem).1 (hnear τ hτmem) ha₀,
    sectorFun, sector_eq_of_sameSector hsec] at hend
  set z := magnify κ v (γ τ)
  classical
  have hout : ∀ a ∈ (sector sheets v o₀)ᶜ, octantWeight v a z ≤ 1 - step ζ := by
    intro a ha
    rw [Finset.mem_compl, mem_sector] at ha
    obtain ⟨u, hu, hne⟩ : ∃ u, (A u ∨ 1 / 8 ≤ |ξ u 0|) ∧ a.side u ≠ o.side u := by
      by_contra! hall
      refine ha (sameSector_of_translate (a := o) ho fun r c hc hce hcr hne hmix => ?_)
      have hr : ¬(A r ∨ 1 / 8 ≤ |ξ r 0|) := fun h => hne (hall r h).symm
      push Not at hr
      exact hr.1 ⟨hr.2, c, hc, hce, hcr, fun w hw => hmix w (hall w (.inr hw)).symm⟩
    have hζu : ζ ≤ sideSgn (o.side u) * (pointCoord u z - normalCoord u v) := by
      rw [pointCoord_magnify, mul_div, le_div_iff₀ hκ]
      exact hfull u hu
    calc octantWeight v a z ≤ ∏ r ∈ planes, if r = u then
          sideWeight (a.side u) (pointCoord u z - normalCoord u v) else 1 :=
          prod_le_prod (fun r _ => sideWeight_nonneg _ _) fun r _ => by
            split_ifs with hru
            · rw [hru]
            · linarith [sideWeight_add (a.side r) (pointCoord r z - normalCoord r v),
                sideWeight_nonneg (!a.side r) (pointCoord r z - normalCoord r v)]
      _ = sideWeight (a.side u) (pointCoord u z - normalCoord u v) := by
          rw [Finset.prod_ite_eq' planes u, if_pos (mem_planes u)]
      _ ≤ 1 - step ζ := by
          rw [Bool.eq_not.2 hne]
          cases hs : o.side u <;> simp only [hs, sideSgn, Bool.false_eq_true, if_false, if_true,
            Bool.not_false, Bool.not_true, sideWeight, one_mul, neg_one_mul] at hζu ⊢
          · have := monotone_step hζu
            rw [step_neg] at this
            linarith
          · linarith [monotone_step hζu]
  have hsum := sum_octantWeight v z
  rw [← sum_add_sum_compl (sector sheets v o₀)] at hsum
  have h8 : ∑ a ∈ (sector sheets v o₀)ᶜ, octantWeight v a z ≤ 8 * (1 - step ζ) := by
    refine (sum_le_card_nsmul _ _ _ hout).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (step_le_one ζ))
    exact_mod_cast (card_le_univ _).trans_eq (by simp)
  linarith

/-- **A face weighted below is weighted on the rounding.** -/
theorem weighted_of_fieldLine (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 16)
    (hζ₀ : 0 ≤ ζ) (hstep : 1 - 1 / 128 < step ζ) (hκ' : 0 < κ') (hle : ζ * κ + κ' / 2 ≤ κ / 4)
    (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hend : cellValue sheets κ (γ τ) ≤ 15 / 16)
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0)) (ho : SameSector sheets v o₀ o)
    (he : IsExposed sheets v o p) (hw : 0 < octantWeight v o (magnify κ' v (γ 0)))
    (hw' : 0 < octantWeight v (o.flip p) (magnify κ' v (γ 0))) :
    (∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ ζ * κ + κ' / 4) ∧
      0 < octantWeight v o (magnify κ v (γ τ)) ∧
      0 < octantWeight v (o.flip p) (magnify κ v (γ τ)) := by
  have hζ : ζ < 1 / 4 := by nlinarith
  have hκ'₁ : κ' ≤ 1 / 4 := by nlinarith
  have hγc : ContinuousOn γ (Icc 0 τ) := fun t ht => by
    obtain ⟨-, k, -, hd⟩ := hγ t ht
    exact hd.continuousAt.continuousWithinAt
  have hmono := monotoneOn_cellValue_curve hac hκ (hκ₁.trans (by norm_num)) hγ
  -- as long as the coordinates move at most `1 / 32` they move less
  have key : ∀ t ∈ Icc (0 : ℝ) τ,
      (∀ s ∈ Icc (0 : ℝ) t, ∀ r, |pointCoord r (γ s) - pointCoord r (γ 0)| ≤ 1 / 32) →
      ∀ s ∈ Icc (0 : ℝ) t, ∀ r,
        |pointCoord r (γ s) - pointCoord r (γ 0)| < ζ * κ + κ' / 4 := fun t ht hsmall s hs r => by
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 τ := Icc_subset_Icc_right (hs.2.trans ht.2)
    obtain ⟨h₁, h₂⟩ := sub_lt_of_cellValue_le hac hκ hκ₁ hζ hstep hκ' hκ'₁
      (fun u hu => hγ u (hsub hu)) hv ho₀ (fun u hu => hsmall u ⟨hu.1, hu.2.trans hs.2⟩) ho he hw
      hw' hs.1 ((hmono (hsub (right_mem_Icc.2 hs.1)) (right_mem_Icc.2 hτ)
        (hs.2.trans ht.2)).trans hend)
    exact (h₁ s (right_mem_Icc.2 hs.1) r).trans_lt h₂
  have hall : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ 1 / 32 := by
    by_contra! hne
    obtain ⟨t, ht, r, hr⟩ := hne
    have hc : ∀ r, ContinuousOn (fun s => |pointCoord r (γ s) - pointCoord r (γ 0)|) (Icc 0 τ) :=
      fun r => (((contDiff_pointCoord r).continuous.comp_continuousOn hγc).sub
        continuousOn_const).abs
    let B : Set ℝ := {s ∈ Icc (0 : ℝ) τ | ∃ r, 1 / 32 ≤ |pointCoord r (γ s) - pointCoord r (γ 0)|}
    have hBc : IsClosed B := by
      have : B = ⋃ r ∈ planes, Icc (0 : ℝ) τ ∩
          (fun s => |pointCoord r (γ s) - pointCoord r (γ 0)|) ⁻¹' Ici (1 / 32) := by
        ext s
        simp [B, mem_iUnion, mem_planes]
      rw [this]
      exact isClosed_biUnion_finset fun r _ =>
        (hc r).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBb : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
    obtain ⟨hs₀, r₀, hr₀⟩ := hBc.csInf_mem ⟨t, ht, r, hr.le⟩ hBb
    set s₀ := sInf B
    have hsmall : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ r,
        |pointCoord r (γ s) - pointCoord r (γ 0)| ≤ 1 / 32 := by
      have hlt : ∀ s ∈ Ico (0 : ℝ) s₀, ∀ r,
          |pointCoord r (γ s) - pointCoord r (γ 0)| ≤ 1 / 32 := fun s hs r =>
        le_of_not_gt fun h => hs.2.not_ge (csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hs₀.2⟩, r, h.le⟩)
      intro s hs r
      rcases hs.2.lt_or_eq with h | h
      · exact hlt s ⟨hs.1, h⟩ r
      subst h
      rcases hs.1.lt_or_eq with h0 | h0
      · have hcl : s₀ ∈ closure (Ico 0 s₀) := by rw [closure_Ico h0.ne]; exact hs
        exact ContinuousWithinAt.closure_le hcl
          (((hc r) s₀ hs₀).mono fun u hu => ⟨hu.1, hu.2.le.trans hs₀.2⟩)
          continuousWithinAt_const fun u hu => hlt u hu r
      · rw [← h0]
        simp
    linarith [key s₀ hs₀ hsmall s₀ (right_mem_Icc.2 hs₀.1) r₀]
  have hmove := key τ (right_mem_Icc.2 hτ) hall
  refine ⟨fun t ht r => (hmove t ht r).le, ?_, ?_⟩
  all_goals
    refine octantWeight_pos_iff.2 fun r => sideWeight_pos_iff.2 ?_
    rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ]
  · have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw) r)
    rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ'] at h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hmove τ (right_mem_Icc.2 hτ) r)
    cases hs : o.side r <;> simp [hs, sideSgn] at h ⊢ <;> linarith
  · have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw') r)
    rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ'] at h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hmove τ (right_mem_Icc.2 hτ) r)
    cases hs : (o.flip p).side r <;> simp [hs, sideSgn] at h ⊢ <;> linarith

/-- **The share of the face at the end is bounded below.**  One margin serves all layouts, all
overlaps and all lines of the field. -/
theorem exists_faceMargin : ∃ η m : ℝ, 0 < η ∧ 0 < m ∧
    ∀ {sheets : Set Square} {R : Set Vertex} {κ κ' τ : ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {v : Vertex}
      {o₀ o : Octant} {p : Plane}, (∀ u, IsAcuteAt sheets u) → 0 < κ → κ ≤ 1 / 16 → 0 < κ' →
      κ' ≤ η * κ → 0 ≤ τ →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) →
      cellValue sheets κ (γ τ) ≤ 15 / 16 →
      (∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8) → octantCube v o₀ ∈ cubesAt (γ 0) →
      SameSector sheets v o₀ o → IsExposed sheets v o p →
      0 < octantWeight v o (magnify κ' v (γ 0)) →
      0 < octantWeight v (o.flip p) (magnify κ' v (γ 0)) →
      (∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ κ / 4) ∧
        m ≤ step (pointCoord p (magnify κ v (γ τ)) - normalCoord p v) *
          (1 - step (pointCoord p (magnify κ v (γ τ)) - normalCoord p v)) *
            crossWeight v p o (magnify κ v (γ τ)) := by
  obtain ⟨ζ, hζ₀, hζ, hstep⟩ := exists_lt_step (show (1 : ℝ) - 1 / 128 < 1 by norm_num)
  set θ := (ζ + 1 / 4) / 2 with hθ
  have hσ : 0 < step (-θ) := Real.smoothTransition.pos_of_pos (by linarith)
  refine ⟨θ - ζ, step (-θ) * step (-θ) * (step (-θ) * step (-θ)), by linarith, by positivity,
    fun {sheets R κ κ' τ γ v o₀ o p} hac hκ hκ₁ hκ' hle hτ hγ hend hv ho₀ ho he hw hw' => ?_⟩
  have hle' : ζ * κ + κ' / 2 ≤ κ / 4 := by nlinarith
  obtain ⟨hmove, -, -⟩ :=
    weighted_of_fieldLine hac hκ hκ₁ hζ₀.le hstep hκ' hle' hτ hγ hend hv ho₀ ho he hw hw'
  refine ⟨fun t ht r => (hmove t ht r).trans (by linarith), ?_⟩
  -- each side weight at the end is at least the step at `-θ`
  have key : ∀ r (up : Bool), -(κ' / 4) < sideSgn up * (pointCoord r (γ 0) - normalCoord r v) →
      step (-θ) ≤ sideWeight up (pointCoord r (magnify κ v (γ τ)) - normalCoord r v) := by
    intro r up h
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hmove τ (right_mem_Icc.2 hτ) r)
    rw [pointCoord_magnify]
    cases up <;> simp only [sideWeight, sideSgn, Bool.false_eq_true, if_false, if_true,
      one_mul, neg_one_mul] at h ⊢
    · rw [← step_neg]
      refine monotone_step ?_
      rw [hθ, neg_le_neg_iff, div_le_iff₀ hκ]
      nlinarith
    · refine monotone_step ?_
      rw [le_div_iff₀ hκ]
      nlinarith
  have hside : ∀ (a : Octant) r, 0 < octantWeight v a (magnify κ' v (γ 0)) →
      step (-θ) ≤ sideWeight (a.side r) (pointCoord r (magnify κ v (γ τ)) - normalCoord r v) :=
    fun a r ha => by
    have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 ha) r)
    rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ'] at h
    exact key r _ (by linarith)
  have hp : step (-θ) * step (-θ) ≤ step (pointCoord p (magnify κ v (γ τ)) - normalCoord p v) *
      (1 - step (pointCoord p (magnify κ v (γ τ)) - normalCoord p v)) := by
    have h₁ := hside o p hw
    have h₂ := hside (o.flip p) p hw'
    rw [Octant.side_flip_self] at h₂
    cases hs : o.side p <;> simp only [hs, sideWeight, Bool.false_eq_true, if_false, if_true,
      Bool.not_false, Bool.not_true] at h₁ h₂
    · exact mul_le_mul h₂ h₁ hσ.le (step_nonneg _)
    · exact mul_le_mul h₁ h₂ hσ.le (step_nonneg _)
  refine mul_le_mul hp ?_ (by positivity) (mul_nonneg (step_nonneg _)
    (sub_nonneg.2 (step_le_one _)))
  have hcard : (planes.erase p).card = 2 := by cases p <;> rfl
  calc step (-θ) * step (-θ) = ∏ _r ∈ planes.erase p, step (-θ) := by
        rw [prod_const, hcard, sq]
    _ ≤ crossWeight v p o (magnify κ v (γ τ)) :=
        prod_le_prod (fun _ _ => hσ.le) fun r _ => hside o r hw

end FloerLinks.Lattice
