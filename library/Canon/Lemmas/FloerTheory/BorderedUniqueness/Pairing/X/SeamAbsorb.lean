/-
Sides absorbed across a seam.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.SeamRegions

/-!
# Absorbing sides across a seam

Sides of a sewn surface at some quarters, with the quarters of the chart as coordinates that agree
with the chart near the centre, continue the band below the middle.  Squeezing the band into the
second side shows that a part of it with these quarters and sides is homeomorphic to the part.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsSideFamily`: sides with coordinates.

## Main statements

* `FloerTheory.BorderedUniqueness.nonempty_homeomorph_seamPiece`: absorbing the sides.
-/

open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]
  {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}
  [T2Space Y]

/-- Sides at some quarters, with the quarters of the chart as coordinates that agree with the
chart near the centre. -/
structure IsSideFamily (c₁ : OpenPartialHomeomorph S₁ ℂ) (J : Set (ZMod 4))
    (C : ZMod 4 → Set M₁) (e : ZMod 4 → ℂ → M₁) (η : ℝ) : Prop where
  /-- The coordinates agree with the chart on a disc inside the unit disc. -/
  pos : η ∈ Ioc (0 : ℝ) 1
  /-- The sides avoid the centre. -/
  subset : ∀ j ∈ J, C j ⊆ S₁ \ {centre c₁}
  /-- They are disjoint. -/
  disjoint : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (C j) (C j')
  /-- The coordinates are continuous. -/
  continuousOn : ∀ j ∈ J, ContinuousOn (e j) (sector j)
  /-- They are injective. -/
  injOn : ∀ j ∈ J, InjOn (e j) (sector j)
  /-- They fill the side. -/
  image_eq : ∀ j ∈ J, e j '' sector j = C j
  /-- They are open. -/
  isOpenIn : ∀ j ∈ J, ∀ V, IsOpen V → IsOpenIn S₁ (e j '' (V ∩ sector j))
  /-- Near the centre they are the chart. -/
  small : ∀ j ∈ J, ∀ z ∈ sector j, ‖z‖ < η → e j z = ((c₁.symm z : S₁) : M₁)

/-- The band continued by coordinates of a side below it and by the chart above it. -/
def crossPoint (σ₁ : M₁ → Y) (σ₂ : M₂ → Y) (N : Circle × ℝ → Y)
    (c₂ : OpenPartialHomeomorph S₂ ℂ) (e : ℂ → M₁) (p : Circle × ℝ) : Y :=
  if p.2 < 0 then σ₁ (e (((-p.2 / 2 : ℝ) : ℂ) * p.1))
  else if p.2 = 0 then N (p.1, 0)
  else σ₂ ((c₂.symm (((p.2 / 2 : ℝ) : ℂ) * turnSide p.1) : S₂) : M₂)

/-- The height slowed down below `1 / 2`. -/
def slowHeight (s : ℝ) : ℝ :=
  max s (1 / 2 + (s - 1 / 2) / 5)

/-- The height sped up below `1 / 2`. -/
def fastHeight (t : ℝ) : ℝ :=
  min t (1 / 2 + 5 * (t - 1 / 2))

theorem fastHeight_slowHeight (s : ℝ) : fastHeight (slowHeight s) = s := by
  rcases le_total s (1 / 2) with h | h
  · rw [slowHeight, max_eq_right (by linarith), fastHeight, min_eq_right (by linarith)]
    ring
  · rw [slowHeight, max_eq_left (by linarith), fastHeight, min_eq_left (by linarith)]

theorem slowHeight_fastHeight (t : ℝ) : slowHeight (fastHeight t) = t := by
  rcases le_total t (1 / 2) with h | h
  · rw [fastHeight, min_eq_right (by linarith), slowHeight, max_eq_right (by linarith)]
    ring
  · rw [fastHeight, min_eq_left (by linarith), slowHeight, max_eq_left (by linarith)]

theorem slowHeight_mem {s : ℝ} (h : s ∈ Ioo (-2 : ℝ) 2) : slowHeight s ∈ Ioo (0 : ℝ) 2 :=
  ⟨lt_max_of_lt_right (by linarith [h.1]), max_lt h.2 (by linarith [h.2])⟩

theorem fastHeight_mem {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 2) : fastHeight t ∈ Ioo (-2 : ℝ) 2 :=
  ⟨lt_min (by linarith [h.1]) (by linarith [h.1]), (min_le_left _ _).trans_lt h.2⟩

/-- The parameters of a point of a corner of the second side, sped up. -/
def cornerParam (w : ℂ) : Circle × ℝ :=
  (turnSide (unitDir w), fastHeight (2 * ‖w‖))

/-- The point of a corner of the second side with given parameters. -/
def cornerPoint (p : Circle × ℝ) : ℂ :=
  ((slowHeight p.2 / 2 : ℝ) : ℂ) * turnSide p.1

theorem cornerParam_mem {j : ZMod 4} {w : ℂ} (hw : w ∈ sector (-j)) :
    cornerParam w ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2 := by
  refine ⟨show turnSide (unitDir w) ∈ quarterArc j by
      simpa using turnSide_mem_quarterArc (unitDir_mem_quarterArc hw),
    fastHeight_mem ⟨?_, by linarith [hw.1]⟩⟩
  have : w ≠ 0 := fun e => Manifold3.re_ne_zero_of_mem_sector hw (by simp [e])
  positivity

theorem cornerPoint_mem {j : ZMod 4} {p : Circle × ℝ}
    (hp : p ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2) : cornerPoint p ∈ sector (-j) :=
  mul_mem_sector (turnSide_mem_quarterArc hp.1)
    ⟨by linarith [(slowHeight_mem hp.2).1], by linarith [(slowHeight_mem hp.2).2]⟩

theorem cornerPoint_cornerParam (w : ℂ) : cornerPoint (cornerParam w) = w := by
  rw [cornerPoint, cornerParam, slowHeight_fastHeight, turnSide_turnSide,
    mul_div_cancel_left₀ _ two_ne_zero, norm_mul_unitDir]

theorem cornerParam_cornerPoint {p : Circle × ℝ} (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    cornerParam (cornerPoint p) = p := by
  have h : 0 < slowHeight p.2 / 2 := by linarith [(slowHeight_mem hp).1]
  rw [cornerParam, cornerPoint, unitDir_mul h, turnSide_turnSide, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_of_nonneg h.le, mul_div_cancel₀ _ two_ne_zero,
    fastHeight_slowHeight]

theorem continuous_cornerPoint : Continuous cornerPoint := by
  have := continuous_turnSide
  unfold cornerPoint slowHeight
  fun_prop

theorem continuousOn_cornerParam : ContinuousOn cornerParam {0}ᶜ := by
  refine (continuous_turnSide.comp_continuousOn continuousOn_unitDir).prodMk ?_
  unfold fastHeight
  fun_prop

theorem eq_of_mem_quarterArc {j j' : ZMod 4} {u : Circle} (h : u ∈ quarterArc j)
    (h' : u ∈ quarterArc j') : j = j' :=
  Manifold3.sector_eq_of_mem h h'

omit [TopologicalSpace M₁] [TopologicalSpace Y] [T2Space Y] in
/-- The point of a side below the middle, or of a corner above it. -/
theorem crossPoint_spec (σ₁ : M₁ → Y) (σ₂ : M₂ → Y) (N : Circle × ℝ → Y)
    (c₂ : OpenPartialHomeomorph S₂ ℂ) (e : ℂ → M₁) {j : ZMod 4} {p : Circle × ℝ}
    (hp : p ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2) :
    (p.2 < 0 ∧ ((-p.2 / 2 : ℝ) : ℂ) * p.1 ∈ sector j ∧
        crossPoint σ₁ σ₂ N c₂ e p = σ₁ (e (((-p.2 / 2 : ℝ) : ℂ) * p.1))) ∨
      (p.2 = 0 ∧ crossPoint σ₁ σ₂ N c₂ e p = N (p.1, 0)) ∨
      (0 < p.2 ∧ ((p.2 / 2 : ℝ) : ℂ) * turnSide p.1 ∈ sector (-j) ∧
        crossPoint σ₁ σ₂ N c₂ e p =
          σ₂ ((c₂.symm (((p.2 / 2 : ℝ) : ℂ) * turnSide p.1) : S₂) : M₂)) := by
  obtain ⟨hu, hs1, hs2⟩ := hp
  rcases lt_trichotomy p.2 0 with hs | hs | hs
  · exact .inl ⟨hs, mul_mem_sector hu ⟨by linarith, by linarith⟩, if_pos hs⟩
  · exact .inr (.inl ⟨hs, by rw [crossPoint, if_neg (by linarith), if_pos hs]⟩)
  · exact .inr (.inr ⟨hs, mul_mem_sector (turnSide_mem_quarterArc hu) ⟨by linarith, by linarith⟩,
      by rw [crossPoint, if_neg (by linarith), if_neg hs.ne']⟩)

variable (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N) {J : Set (ZMod 4)} {C : ZMod 4 → Set M₁}
  {e : ZMod 4 → ℂ → M₁} {η : ℝ} (he : IsSideFamily c₁ J C e η)

include h he

omit [T2Space Y] in
/-- Near the middle it is the band. -/
theorem crossPoint_eq_neck {j : ZMod 4} (hj : j ∈ J) {p : Circle × ℝ} (hu : p.1 ∈ quarterArc j)
    (hs : p.2 ∈ Ioo (-η) 1) : crossPoint σ₁ σ₂ N c₂ (e j) p = N p := by
  obtain ⟨u, s⟩ := p
  obtain ⟨hs1, hs2⟩ := hs
  have hη := he.pos
  rcases crossPoint_spec σ₁ σ₂ N c₂ (e j) (p := (u, s))
      ⟨hu, by linarith [hη.2], by linarith⟩ with
    ⟨hs0, hm, e'⟩ | ⟨hs0, e'⟩ | ⟨hs0, -, e'⟩
  · rw [e', he.small j hj _ hm (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ -s / 2)]
      linarith), h.neck_neg u s ⟨by linarith [hη.2], hs0⟩]
    exact congrArg σ₁ (congrArg (fun z => ((c₁.symm z : S₁) : M₁)) (by push_cast; ring))
  · rw [e', show s = 0 from hs0]
  · rw [e', h.neck_pos u s ⟨hs0, hs2.le⟩]
    exact congrArg σ₂ (congrArg (fun z => ((c₂.symm z : S₂) : M₂)) (by push_cast; ring))

omit [T2Space Y] he in
/-- The side of a corner of the second chart. -/
theorem cornerPoint_mem_diff {j : ZMod 4} {w : ℂ} (hw : w ∈ sector j) :
    ((c₂.symm w : S₂) : M₂) ∈ S₂ \ {centre c₂} :=
  cornerSet_subset_left h.symm j ⟨w, hw, rfl⟩

omit [T2Space Y] in
/-- **The continued bands are injective and disjoint.** -/
theorem crossPoint_inj {j j' : ZMod 4} (hj : j ∈ J) (hj' : j' ∈ J) {p q : Circle × ℝ}
    (hp : p ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2) (hq : q ∈ quarterArc j' ×ˢ Ioo (-2 : ℝ) 2)
    (hpq : crossPoint σ₁ σ₂ N c₂ (e j) p = crossPoint σ₁ σ₂ N c₂ (e j') q) : j = j' ∧ p = q := by
  have hC : ∀ {i}, i ∈ J → ∀ {z}, z ∈ sector i → e i z ∈ S₁ \ {centre c₁} := fun hi z hz =>
    he.subset _ hi (he.image_eq _ hi ▸ mem_image_of_mem _ hz)
  have polar : ∀ {r r' : ℝ} {u u' : Circle}, 0 < r → 0 < r' →
      (r : ℂ) * (u : ℂ) = (r' : ℂ) * u' → r = r' ∧ u = u' := fun {r r' u u'} hr hr' e' => by
    refine ⟨?_, by rw [← unitDir_mul hr u, e', unitDir_mul hr']⟩
    simpa [Circle.norm_coe, abs_of_pos hr, abs_of_pos hr'] using congrArg norm e'
  rcases crossPoint_spec σ₁ σ₂ N c₂ (e j) hp with
      ⟨a, am, ae⟩ | ⟨a, ae⟩ | ⟨a, am, ae⟩ <;>
    rcases crossPoint_spec σ₁ σ₂ N c₂ (e j') hq with
      ⟨b, bm, be⟩ | ⟨b, be⟩ | ⟨b, bm, be⟩ <;>
    rw [ae, be] at hpq
  · have e' := h.injOn_left (hC hj am) (hC hj' bm) hpq
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (he.disjoint _ hj _ hj' hne) (he.image_eq _ hj ▸ mem_image_of_mem _ am)
        (he.image_eq _ hj' ▸ e' ▸ mem_image_of_mem _ bm)
    obtain ⟨e1, e2⟩ := polar (by linarith) (by linarith) (he.injOn j hj am bm e')
    exact ⟨rfl, Prod.ext e2 (by linarith)⟩
  · exact absurd (.inl (hpq ▸ mem_image_of_mem σ₁ (hC hj am))) (h.middle_notMem q.1)
  · exact (disjoint_left.1 h.disjoint_images (mem_image_of_mem σ₁ (hC hj am))
      (hpq ▸ mem_image_of_mem σ₂ (cornerPoint_mem_diff h bm))).elim
  · exact absurd (.inl (hpq.symm ▸ mem_image_of_mem σ₁ (hC hj' bm))) (h.middle_notMem p.1)
  · have e' : p.1 = q.1 := h.injective_middle hpq
    exact ⟨eq_of_mem_quarterArc hp.1 (e' ▸ hq.1), Prod.ext e' (a.trans b.symm)⟩
  · exact absurd (.inr (hpq.symm ▸ mem_image_of_mem σ₂ (cornerPoint_mem_diff h bm)))
      (h.middle_notMem p.1)
  · exact (disjoint_left.1 h.disjoint_images (mem_image_of_mem σ₁ (hC hj' bm))
      (hpq.symm ▸ mem_image_of_mem σ₂ (cornerPoint_mem_diff h am))).elim
  · exact absurd (.inr (hpq ▸ mem_image_of_mem σ₂ (cornerPoint_mem_diff h am)))
      (h.middle_notMem q.1)
  · have e' := h.injOn_right (cornerPoint_mem_diff h am) (cornerPoint_mem_diff h bm) hpq
    have ht : ∀ {i} {z}, z ∈ sector i → z ∈ c₂.target := fun {i} {z} hz =>
      h.target_right ▸ Manifold3.sector_subset_ball i hz
    have e'' := c₂.symm.injOn (ht am) (ht bm) (Subtype.ext e')
    obtain rfl : j = j' := neg_injective (Manifold3.sector_eq_of_mem am (e'' ▸ bm))
    obtain ⟨e1, e2⟩ := polar (by linarith) (by linarith) e''
    exact ⟨rfl, Prod.ext (by rw [← turnSide_turnSide p.1, e2, turnSide_turnSide]) (by linarith)⟩

omit [T2Space Y] in
/-- A continued band is continuous. -/
theorem continuousOn_crossPoint {j : ZMod 4} (hj : j ∈ J) :
    ContinuousOn (crossPoint σ₁ σ₂ N c₂ (e j)) (quarterArc j ×ˢ Ioo (-2 : ℝ) 2) := by
  have hQ : IsOpen (quarterArc j ×ˢ Ioo (-2 : ℝ) 2) := (isOpen_quarterArc j).prod isOpen_Ioo
  refine hQ.continuousOn_iff.2 fun p hp => ?_
  rcases lt_or_ge p.2 0 with hs | hs
  · set U := quarterArc j ×ˢ Ioo (-2 : ℝ) 0
    have hU : IsOpen U := (isOpen_quarterArc j).prod isOpen_Ioo
    refine ((ContinuousOn.congr (f := fun q : Circle × ℝ =>
      σ₁ (e j (((-q.2 / 2 : ℝ) : ℂ) * q.1))) ?_ fun q hq => if_pos hq.2.2).continuousAt
        (hU.mem_nhds ⟨hp.1, hp.2.1, hs⟩))
    refine h.continuousOn_left.comp ((he.continuousOn j hj).comp (by fun_prop) fun q hq =>
      mul_mem_sector hq.1 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩) fun q hq => ?_
    exact he.subset j hj (he.image_eq j hj ▸ mem_image_of_mem _
      (mul_mem_sector hq.1 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩))
  rcases lt_or_ge p.2 1 with hs1 | hs1
  · set U := quarterArc j ×ˢ Ioo (-η) 1
    have hU : IsOpen U := (isOpen_quarterArc j).prod isOpen_Ioo
    refine (((h.continuousOn_neck.mono fun q hq => ⟨trivial, ?_, ?_⟩).congr
      fun q hq => crossPoint_eq_neck h he hj hq.1 hq.2).continuousAt
        (hU.mem_nhds ⟨hp.1, by linarith [he.pos.1], hs1⟩))
    · linarith [hq.2.1, he.pos.2]
    · exact hq.2.2.le
  · set U := quarterArc j ×ˢ Ioo (0 : ℝ) 2
    have hU : IsOpen U := (isOpen_quarterArc j).prod isOpen_Ioo
    refine ((ContinuousOn.congr (f := fun q : Circle × ℝ =>
      σ₂ ((c₂.symm (((q.2 / 2 : ℝ) : ℂ) * turnSide q.1) : S₂) : M₂)) ?_ fun q hq => by
        rw [crossPoint, if_neg (by linarith [hq.2.1]), if_neg hq.2.1.ne']).continuousAt
        (hU.mem_nhds ⟨hp.1, by linarith, hp.2.2⟩))
    have := continuous_turnSide
    have hmem : ∀ q ∈ U, ((q.2 / 2 : ℝ) : ℂ) * turnSide q.1 ∈ sector (-j) := fun q hq =>
      mul_mem_sector (turnSide_mem_quarterArc hq.1) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    refine h.continuousOn_right.comp (continuous_subtype_val.comp_continuousOn
      (c₂.continuousOn_symm.comp (by fun_prop) fun q hq => ?_)) fun q hq =>
        cornerPoint_mem_diff h (hmem q hq)
    rw [h.target_right]
    exact Manifold3.sector_subset_ball _ (hmem q hq)

/-- A continued band is open. -/
theorem isOpenIn_image_crossPoint {j : ZMod 4} (hj : j ∈ J) {W : Set (Circle × ℝ)} (hW : IsOpen W)
    (hsub : W ⊆ quarterArc j ×ˢ Ioo (-2 : ℝ) 2) :
    IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (crossPoint σ₁ σ₂ N c₂ (e j) '' W) := by
  have hη := he.pos
  set V₁ : Set ℂ := {0}ᶜ ∩ (fun z => (unitDir z, -(2 * ‖z‖))) ⁻¹' W
  have hV₁ : IsOpen V₁ :=
    (continuousOn_unitDir.prodMk (by fun_prop)).isOpen_inter_preimage isOpen_compl_singleton hW
  set V₂ : Set ℂ := {0}ᶜ ∩ (fun w => (turnSide (unitDir w), 2 * ‖w‖)) ⁻¹' W
  have hV₂ : IsOpen V₂ :=
    ((continuous_turnSide.comp_continuousOn continuousOn_unitDir).prodMk
      (by fun_prop)).isOpen_inter_preimage isOpen_compl_singleton hW
  have h₂ : ∀ w ∈ V₂, w ∈ sector (-j) := fun w hw => by
    obtain ⟨hu, -, hs⟩ := hsub hw.2
    have := mul_mem_sector (turnSide_mem_quarterArc hu) (r := ‖w‖)
      ⟨norm_pos_iff.2 hw.1, by simp only [] at hs; linarith⟩
    rwa [turnSide_turnSide, norm_mul_unitDir] at this
  set W₀ := W ∩ univ ×ˢ Ioo (-η) 1
  obtain ⟨O, hO, hOe⟩ := h.exists_isOpen_neck (hW.inter (isOpen_univ.prod isOpen_Ioo) : IsOpen W₀)
  have heq : crossPoint σ₁ σ₂ N c₂ (e j) '' W =
      σ₁ '' (e j '' (V₁ ∩ sector j)) ∪ N '' (univ ×ˢ Ioo (-1) 1 ∩ W₀) ∪
        σ₂ '' ((fun z => ((c₂.symm z : S₂) : M₂)) '' V₂) := by
    refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨p, hp, rfl⟩
      rcases crossPoint_spec σ₁ σ₂ N c₂ (e j) (hsub hp) with
        ⟨a, am, ae⟩ | ⟨a, ae⟩ | ⟨a, am, ae⟩
      · rw [ae]
        refine .inl (.inl (mem_image_of_mem σ₁ (mem_image_of_mem _ ⟨⟨?_, ?_⟩, am⟩)))
        · exact fun e' => Manifold3.re_ne_zero_of_mem_sector am
            (by rw [mem_singleton_iff.1 e', Complex.zero_re])
        · show (unitDir _, _) ∈ W
          rw [unitDir_mul (by linarith), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          convert hp using 1
          exact Prod.ext rfl (by ring)
      · rw [ae]
        refine .inl (.inr ⟨p, ⟨⟨trivial, ?_⟩, hp, trivial, ?_⟩, ?_⟩)
        · rw [a]; norm_num
        · rw [a]; exact ⟨by linarith [hη.1], one_pos⟩
        · exact congrArg N (Prod.ext rfl a)
      · rw [ae]
        refine .inr (mem_image_of_mem σ₂ ⟨_, ⟨?_, ?_⟩, rfl⟩)
        · exact fun e' => Manifold3.re_ne_zero_of_mem_sector am
            (by rw [mem_singleton_iff.1 e', Complex.zero_re])
        · show (turnSide (unitDir _), _) ∈ W
          rw [unitDir_mul (by linarith), turnSide_turnSide, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          convert hp using 1
          exact Prod.ext rfl (by ring)
    · rintro _ ⟨_, ⟨z, ⟨⟨hz0, hz⟩, -⟩, rfl⟩, rfl⟩
      refine ⟨_, hz, ?_⟩
      rw [crossPoint, if_pos (by simp only [neg_neg_iff_pos]; have := norm_pos_iff.2 hz0; linarith)]
      congr 2
      convert norm_mul_unitDir z using 3
      ring
    · rintro _ ⟨p, ⟨-, hp, -, hs⟩, rfl⟩
      exact ⟨p, hp, crossPoint_eq_neck h he hj (hsub hp).1 hs⟩
    · rintro _ ⟨_, ⟨w, ⟨hw0, hw⟩, rfl⟩, rfl⟩
      refine ⟨_, hw, ?_⟩
      have := norm_pos_iff.2 hw0
      rw [crossPoint, if_neg (by simp only []; linarith), if_neg (by simp only []; linarith),
        turnSide_turnSide, mul_div_cancel_left₀ _ two_ne_zero, norm_mul_unitDir]
  rw [heq]
  refine ((isOpenIn_image_left h (he.isOpenIn j hj V₁ hV₁) ?_).union ⟨O, hO, hOe⟩).union
    (isOpenIn_image_right h (isOpenIn_chart_image c₂ hV₂ fun w hw => ?_) ?_)
  · exact fun x hx => he.subset j hj (he.image_eq j hj ▸ image_mono inter_subset_right hx)
  · rw [h.target_right]
    exact Manifold3.sector_subset_ball _ (h₂ w hw)
  · rintro _ ⟨w, hw, rfl⟩
    exact cornerPoint_mem_diff h (h₂ w hw)

variable [T2Space M₂]

/-- **The sides are absorbed.**  The part `A₂` of the second side meets the small disc at the
centre only in the corners at the quarters `J`; with these quarters and their sides it is
homeomorphic to itself. -/
theorem nonempty_homeomorph_seamPiece {A₂ : Set M₂} (hA : IsOpenIn S₂ A₂)
    (hA' : A₂ ⊆ S₂ \ {centre c₂}) (hJ : ∀ j ∈ J, cornerSet c₂ (-j) ⊆ A₂)
    (hcorner : ∀ j ∈ J, cornerSet c₁ j ⊆ C j)
    (hnear : ∀ z ∈ closedBall (0 : ℂ) (1 / 4), ((c₂.symm z : S₂) : M₂) ∈ A₂ →
      ∃ j ∈ J, z ∈ sector (-j)) :
    Nonempty (seamPiece σ₁ σ₂ N (⋃ j ∈ J, C j) A₂ J ≃ₜ A₂) := by
  classical
  set q : ℂ → M₂ := fun z => ((c₂.symm z : S₂) : M₂)
  have hball : closedBall (0 : ℂ) (1 / 4) ⊆ c₂.target := by
    rw [h.target_right]
    exact closedBall_subset_ball (by norm_num)
  have hqi : ∀ {z w : ℂ}, z ∈ c₂.target → w ∈ c₂.target → q z = q w → z = w :=
    fun hz hw e' => c₂.symm.injOn hz hw (Subtype.ext e')
  have ht : ∀ {i : ZMod 4} {z : ℂ}, z ∈ sector i → z ∈ c₂.target := fun {i} {z} hz => by
    rw [h.target_right]
    exact Manifold3.sector_subset_ball i hz
  set D := q '' closedBall (0 : ℂ) (1 / 4)
  have hD : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn (c₂.continuousOn_symm.mono hball))).isClosed
  let G : ZMod 4 → Circle × ℝ → Y := fun j => crossPoint σ₁ σ₂ N c₂ (e j)
  let F : M₂ → Y := fun x =>
    if hx : ∃ jw : ZMod 4 × ℂ, jw.1 ∈ J ∧ jw.2 ∈ sector (-jw.1) ∧ q jw.2 = x then
      G hx.choose.1 (cornerParam hx.choose.2) else σ₂ x
  have hF : ∀ j ∈ J, ∀ w ∈ sector (-j), F (q w) = G j (cornerParam w) := fun j hj w hw => by
    have hx : ∃ jw : ZMod 4 × ℂ, jw.1 ∈ J ∧ jw.2 ∈ sector (-jw.1) ∧ q jw.2 = q w :=
      ⟨(j, w), hj, hw, rfl⟩
    simp only [F, dif_pos hx]
    obtain ⟨-, h1, h2⟩ := hx.choose_spec
    have e' := hqi (ht h1) (ht hw) h2
    show G hx.choose.1 (cornerParam hx.choose.2) = _
    have e'' : hx.choose.1 = j := neg_injective (Manifold3.sector_eq_of_mem h1 (e'.symm ▸ hw))
    rw [e', e'']
  have hout : ∀ x ∈ A₂, x ∉ D → F x = σ₂ x := fun x hx hxD => by
    by_cases hc : ∃ jw : ZMod 4 × ℂ, jw.1 ∈ J ∧ jw.2 ∈ sector (-jw.1) ∧ q jw.2 = x
    · obtain ⟨⟨j, w⟩, hj, hw, rfl⟩ := hc
      have hn : 1 / 4 < ‖w‖ := lt_of_not_ge fun hle =>
        hxD (mem_image_of_mem q (mem_closedBall_zero_iff.2 hle))
      rw [hF j hj w hw]
      simp only [G, crossPoint, cornerParam, fastHeight,
        min_eq_left (show 2 * ‖w‖ ≤ 1 / 2 + 5 * (2 * ‖w‖ - 1 / 2) by linarith),
        if_neg (show ¬2 * ‖w‖ < 0 by linarith), if_neg (show ¬2 * ‖w‖ = 0 by linarith),
        turnSide_turnSide, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), norm_mul_unitDir]
      rfl
    · simp only [F, dif_neg hc]
  have hcase : ∀ x ∈ A₂, x ∉ D ∨ ∃ j ∈ J, ∃ w ∈ sector (-j), q w = x := fun x hx => by
    by_cases hxD : x ∈ D
    · obtain ⟨z, hz, rfl⟩ := hxD
      obtain ⟨j, hj, hzj⟩ := hnear z hz hx
      exact .inr ⟨j, hj, z, hzj, rfl⟩
    · exact .inl hxD
  set P := seamPiece σ₁ σ₂ N (⋃ j ∈ J, C j) A₂ J
  have hmaps : MapsTo F A₂ P := fun x hx => by
    rcases hcase x hx with hxD | ⟨j, hj, w, hw, rfl⟩
    · rw [hout x hx hxD]
      exact .inl (.inr (mem_image_of_mem σ₂ hx))
    · have hp := cornerParam_mem hw
      rw [hF j hj w hw]
      rcases crossPoint_spec σ₁ σ₂ N c₂ (e j) hp with
      ⟨a, am, ae⟩ | ⟨a, ae⟩ | ⟨a, am, ae⟩ <;>
        simp only [G] <;> rw [ae]
      · exact .inl (.inl (mem_image_of_mem σ₁
          (mem_iUnion₂.2 ⟨j, hj, he.image_eq j hj ▸ mem_image_of_mem _ am⟩)))
      · exact .inr (mem_iUnion₂.2 ⟨j, hj, ((cornerParam w).1, 0), ⟨hp.1, by norm_num⟩, rfl⟩)
      · exact .inl (.inr (mem_image_of_mem σ₂ (hJ j hj ⟨_, am, rfl⟩)))
  have hkey : ∀ x ∈ A₂, ∀ j ∈ J, ∀ p ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2, σ₂ x = G j p →
      F x = σ₂ x → x = q (cornerPoint p) := fun x hx j hj p hp e' hFx => by
    rcases crossPoint_spec σ₁ σ₂ N c₂ (e j) hp with
      ⟨a, am, ae⟩ | ⟨a, ae⟩ | ⟨a, am, ae⟩ <;>
      simp only [G] at e' <;> rw [ae] at e'
    · exact (disjoint_left.1 h.disjoint_images (mem_image_of_mem σ₁
        (he.subset j hj (he.image_eq j hj ▸ mem_image_of_mem _ am)))
          (e' ▸ mem_image_of_mem σ₂ (hA' hx))).elim
    · exact absurd (.inr (e' ▸ mem_image_of_mem σ₂ (hA' hx))) (h.middle_notMem p.1)
    · have ex := h.injOn_right (hA' hx) (cornerPoint_mem_diff h am) e'
      have : G j (cornerParam (((p.2 / 2 : ℝ) : ℂ) * turnSide p.1)) = G j p := by
        rw [← hF j hj _ am, show q _ = x from ex.symm, hFx]
        simp only [G]
        rw [ae, ← e']
      obtain ⟨-, e''⟩ := crossPoint_inj h he hj hj (cornerParam_mem am) hp this
      rw [← e'', cornerPoint_cornerParam]
      exact ex
  have hinj : InjOn F A₂ := fun x hx y hy e' => by
    rcases hcase x hx with hxD | ⟨j, hj, w, hw, rfl⟩ <;>
      rcases hcase y hy with hyD | ⟨j', hj', w', hw', rfl⟩
    · rw [hout x hx hxD, hout y hy hyD] at e'
      exact h.injOn_right (hA' hx) (hA' hy) e'
    · rw [hout x hx hxD, hF j' hj' w' hw'] at e'
      rw [hkey x hx j' hj' _ (cornerParam_mem hw') e' (hout x hx hxD), cornerPoint_cornerParam]
    · rw [hF j hj w hw, hout y hy hyD] at e'
      rw [hkey y hy j hj _ (cornerParam_mem hw) e'.symm (hout y hy hyD), cornerPoint_cornerParam]
    · rw [hF j hj w hw, hF j' hj' w' hw'] at e'
      obtain ⟨-, e''⟩ := crossPoint_inj h he hj hj' (cornerParam_mem hw) (cornerParam_mem hw') e'
      rw [← cornerPoint_cornerParam w, e'', cornerPoint_cornerParam]
  have hcross : ∀ j ∈ J, ∀ p ∈ quarterArc j ×ˢ Ioo (-2 : ℝ) 2, G j p ∈ F '' A₂ :=
    fun j hj p hp => ⟨_, hJ j hj ⟨_, cornerPoint_mem hp, rfl⟩, by
      rw [hF j hj _ (cornerPoint_mem hp), cornerParam_cornerPoint hp.2]⟩
  have hside : ∀ j ∈ J, ∀ x ∈ C j, σ₁ x ∈ F '' A₂ := fun j hj x hxC => by
    obtain ⟨z, hz, rfl⟩ := (he.image_eq j hj).ge hxC
    have hz0 : 0 < ‖z‖ :=
      norm_pos_iff.2 fun e' => Manifold3.re_ne_zero_of_mem_sector hz (by simp [e'])
    convert hcross j hj (unitDir z, -(2 * ‖z‖))
      ⟨unitDir_mem_quarterArc hz, by linarith [hz.1], by linarith⟩ using 1
    simp only [G, crossPoint, if_pos (show -(2 * ‖z‖) < 0 by linarith)]
    rw [show -(-(2 * ‖z‖)) / 2 = ‖z‖ by ring, norm_mul_unitDir]
  have hsurj : P ⊆ F '' A₂ := by
    rintro y ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hy)
    · obtain ⟨j, hj, hxC⟩ := mem_iUnion₂.1 hx
      exact hside j hj x hxC
    · rcases hcase x hx with hxD | ⟨j, hj, w, hw, rfl⟩
      · exact ⟨x, hx, hout x hx hxD⟩
      · have hw0 : 0 < ‖w‖ :=
          norm_pos_iff.2 fun e' => Manifold3.re_ne_zero_of_mem_sector hw (by simp [e'])
        convert hcross j hj (turnSide (unitDir w), 2 * ‖w‖)
          ⟨by simpa using turnSide_mem_quarterArc (unitDir_mem_quarterArc hw),
            by linarith, by linarith [hw.1]⟩ using 1
        simp only [G, crossPoint, if_neg (show ¬2 * ‖w‖ < 0 by linarith),
          if_neg (show ¬2 * ‖w‖ = 0 by linarith), turnSide_turnSide,
          mul_div_cancel_left₀ _ (two_ne_zero' ℝ), norm_mul_unitDir]
        rfl
    · obtain ⟨j, hj, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ := mem_iUnion₂.1 hy
      rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
      · obtain ⟨x, hx, ex⟩ := neck_mem_left_corner h hu (t := s) ⟨hs.1.le, hs0⟩
        exact ex ▸ hside j hj x (hcorner j hj hx)
      · rw [← crossPoint_eq_neck h he hj hu ⟨by rw [hs0]; linarith [he.pos.1], hs.2⟩]
        exact hcross j hj _ ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩
      · rw [← crossPoint_eq_neck h he hj hu ⟨by linarith [he.pos.1], hs.2⟩]
        exact hcross j hj _ ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩
  let φ : A₂ ≃ P := Equiv.ofBijective (hmaps.restrict F A₂ P) ⟨fun x y e' =>
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val e')), fun y => by
      obtain ⟨x, hx, e'⟩ := hsurj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e'⟩⟩
  refine ⟨(Equiv.toHomeomorphOfContinuousOpen φ ?_ ?_).symm⟩
  · show Continuous fun x : A₂ => (⟨F x, hmaps x.2⟩ : P)
    refine Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict (s := A₂) (f := F)).1 ?_) _
    intro x hx
    rcases hcase x hx with hxD | ⟨j, hj, w, hw, rfl⟩
    · refine (((h.continuousOn_right.mono hA').mono (inter_subset_left (t := Dᶜ))).congr
        fun y hy => hout y hy.1 hy.2).continuousWithinAt ⟨hx, hxD⟩ |>.mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin _ (hD.isOpen_compl.mem_nhds hxD)
    · rw [ContinuousWithinAt, _root_.tendsto_nhds]
      intro O hO hxO
      rw [hF j hj w hw] at hxO
      have hV : IsOpen (sector (-j) ∩ (G j ∘ cornerParam) ⁻¹' O) := by
        refine ((continuousOn_crossPoint h he hj).comp (continuousOn_cornerParam.mono
          fun z hz e' => Manifold3.re_ne_zero_of_mem_sector hz
            (by rw [mem_singleton_iff.1 e', Complex.zero_re])) fun z hz => cornerParam_mem hz
          ).isOpen_inter_preimage ?_ hO
        exact isOpen_sector (-j)
      obtain ⟨U, hU, hUe⟩ := isOpenIn_chart_image c₂ hV fun z hz => ht hz.1
      rw [mem_nhdsWithin]
      refine ⟨U, hU, (hUe.le ⟨w, ⟨hw, hxO⟩, rfl⟩).1, ?_⟩
      rintro y ⟨hyU, hy⟩
      obtain ⟨z, ⟨hz, hzO⟩, rfl⟩ := hUe.ge ⟨hyU, (hA' hy).1⟩
      show F (q z) ∈ O
      rw [hF j hj z hz]
      exact hzO
  · intro B hB
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hB
    set B₀ := A₂ ∩ O
    have hB₀ : IsOpenIn S₂ B₀ := hA.inter_isOpen hO
    have hset : F '' B₀ = σ₂ '' (B₀ ∩ Dᶜ) ∪ ⋃ j ∈ J, G j ''
        (quarterArc j ×ˢ Ioo (-2 : ℝ) 2 ∩ (q ∘ cornerPoint) ⁻¹' O) := by
      refine Subset.antisymm ?_ (union_subset ?_ (iUnion₂_subset fun j hj => ?_))
      · rintro _ ⟨x, hx, rfl⟩
        rcases hcase x hx.1 with hxD | ⟨j, hj, w, hw, rfl⟩
        · exact .inl ⟨x, ⟨hx, hxD⟩, (hout x hx.1 hxD).symm⟩
        · refine .inr (mem_iUnion₂.2 ⟨j, hj, cornerParam w, ⟨cornerParam_mem hw, ?_⟩,
            (hF j hj w hw).symm⟩)
          show q (cornerPoint (cornerParam w)) ∈ O
          rw [cornerPoint_cornerParam]
          exact hx.2
      · rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩
        exact ⟨x, hx, hout x hx.1 hxD⟩
      · rintro _ ⟨p, ⟨hp, hpO⟩, rfl⟩
        exact ⟨_, ⟨hJ j hj ⟨_, cornerPoint_mem hp, rfl⟩, hpO⟩, by
          rw [hF j hj _ (cornerPoint_mem hp), cornerParam_cornerPoint hp.2]⟩
    obtain ⟨O', hO', hO'e⟩ : IsOpenIn (sewn c₁ c₂ σ₁ σ₂ N) (F '' B₀) := by
      rw [hset]
      refine (isOpenIn_image_right h (hB₀.inter_isOpen hD.isOpen_compl)
        fun x hx => hA' hx.1.1).union
        (IsOpenIn.iUnion fun j => IsOpenIn.iUnion fun hj =>
          isOpenIn_image_crossPoint h he hj ?_ inter_subset_left)
      refine ContinuousOn.isOpen_inter_preimage ?_ ((isOpen_quarterArc j).prod isOpen_Ioo) hO
      exact continuous_subtype_val.comp_continuousOn (c₂.continuousOn_symm.comp
        continuous_cornerPoint.continuousOn fun p hp => ht (cornerPoint_mem hp))
    refine isOpen_induced_iff.2 ⟨O', hO', ?_⟩
    have hP : P ⊆ sewn c₁ c₂ σ₁ σ₂ N := by
      rintro y ((hy | hy) | hy)
      · obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨j, hj, hxC⟩ := mem_iUnion₂.1 hx
        exact .inl (.inl (mem_image_of_mem σ₁ (he.subset j hj hxC)))
      · exact .inl (.inr (image_mono hA' hy))
      · obtain ⟨j, -, p, hp, rfl⟩ := mem_iUnion₂.1 hy
        exact h.neck_mem_sewn (Ioo_subset_Icc_self hp.2)
    ext ⟨y, hy⟩
    constructor
    · intro hyO
      obtain ⟨x, ⟨hx, hxO⟩, rfl⟩ := hO'e.ge ⟨hyO, hP hy⟩
      exact ⟨⟨x, hx⟩, hxO, Subtype.ext rfl⟩
    · rintro ⟨⟨x, hx⟩, hxO, e'⟩
      exact (hO'e.le ⟨x, ⟨hx, hxO⟩, congrArg Subtype.val e'⟩).1

end FloerTheory.BorderedUniqueness
