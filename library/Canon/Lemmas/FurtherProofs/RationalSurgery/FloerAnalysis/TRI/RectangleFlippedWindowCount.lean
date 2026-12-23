/-
The multiplicity at the basepoint carried by a rectangle whose height tends to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleWindowSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Bubbling

/-!
# The count at the basepoint in a rectangle of small height

Let rectangles of heights tending to zero converge, off finitely many points, in the coordinates
magnified at the first middle vertex and in those of the rectangle to two triangles, and in
windows that move to the four vertices or into the neck to discs.  With one basepoint, the
multiplicities of the triangles and of the discs and the numbers of points of concentration sum
to at most the winding of the rectangles (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.flippedWindowChart`: the charts of the two triangles and the five sorts of
  windows.

## Main results

* `FloerAnalysis.eventually_injOn_flippedWindowChart`: the windows are eventually apart.
* `FloerAnalysis.MultiAnalyticData.multiplicity_add_sum_le_of_flipped`: the count.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The turns of the charts: the magnified and the other triangle, then the windows at the two
middle vertices, in the neck, below and above. -/
def flippedWindowTurn : Fin 7 → Circle :=
  ![1, 1, 1, circleNegI, 1, 1, 1]

/-- The charts of the magnified triangle, at the middle vertices and in the neck are magnified
by `R`; the others are those of the rectangle. -/
def flippedWindowMap (R : ℝ) : Fin 7 → ℂ → ℂ :=
  ![flippedPoint R, id, flippedPoint R, flippedPoint R, flippedPoint R, id, id]

/-- The charts from the strip in a rectangle magnified by `R`. -/
def flippedWindowChart (R : ℝ) (a : Fin 7) (w : ℂ) : ℂ :=
  flippedWindowMap R a (discChart (flippedWindowTurn a) w)

/-- Each is magnified or not. -/
theorem flippedWindowMap_cases (R : ℝ) (a : Fin 7) :
    flippedWindowMap R a = flippedPoint R ∨ flippedWindowMap R a = id := by
  fin_cases a <;> simp [flippedWindowMap]

/-- The closed strip goes into the closed disc. -/
theorem norm_flippedWindowChart_le (R : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖flippedWindowChart R a w‖ ≤ 1 := by
  have h := norm_discChart_le (Circle.norm_coe (flippedWindowTurn a)) hw
  rcases flippedWindowMap_cases R a with e | e <;> rw [flippedWindowChart, e]
  exacts [norm_flippedPoint_le _ h, h]

/-- The open strip goes into the open disc. -/
theorem norm_flippedWindowChart_lt (R : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖flippedWindowChart R a w‖ < 1 := by
  have h := norm_discChart_lt (Circle.norm_coe (flippedWindowTurn a)) hw
  rcases flippedWindowMap_cases R a with e | e <;> rw [flippedWindowChart, e]
  exacts [norm_flippedPoint_lt _ h, h]

/-- The edges go to the circle. -/
theorem norm_flippedWindowChart_eq_one (R : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re = 0 ∨ w.re = 1) :
    ‖flippedWindowChart R a w‖ = 1 := by
  have hp : ((w.re, w.im) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨by rcases hw with e | e <;> simp [e], mem_univ _⟩
  have h : ‖discChart (flippedWindowTurn a : ℂ) w‖ = 1 := by
    simpa [re_add_im] using norm_discChart_eq_one (Circle.norm_coe (flippedWindowTurn a)) hp
      fun hΩ => by rcases hw with e | e <;> simp [e] at hΩ
  rcases flippedWindowMap_cases R a with e | e <;> rw [flippedWindowChart, e]
  · rw [flippedPoint, norm_mul, norm_neg, norm_I, one_mul, norm_stripShift_eq _ h]
  · exact h

/-- They are holomorphic on the closed strip. -/
theorem differentiableAt_flippedWindowChart (R : ℝ) (a : Fin 7) {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ (flippedWindowChart R a) w := by
  have hr : ‖(flippedWindowTurn a : ℂ)‖ = 1 := Circle.norm_coe _
  obtain ⟨_, -, hc⟩ := exists_hasDerivAt_discChart hr hw
  obtain ⟨_, -, hd⟩ := exists_hasDerivAt_stripShift (-R) (norm_discChart_le hr hw)
  show DifferentiableAt ℂ (fun w => flippedWindowMap R a (discChart (flippedWindowTurn a) w)) w
  rcases flippedWindowMap_cases R a with e | e <;> rw [e]
  exacts [(((hd.comp w hc).const_mul (-I)).differentiableAt :), hc.differentiableAt]

/-- They are injective on the open strip. -/
theorem injOn_flippedWindowChart (R : ℝ) (a : Fin 7) :
    InjOn (flippedWindowChart R a) (Complex.re ⁻¹' Ioo 0 1) := fun z hz z' hz' e => by
  have hr : ‖(flippedWindowTurn a : ℂ)‖ = 1 := Circle.norm_coe _
  refine injOn_discChart (norm_pos_iff.1 (hr ▸ one_pos)) hz hz' ?_
  rcases flippedWindowMap_cases R a with h | h <;>
    simp only [flippedWindowChart, h, id, flippedPoint] at e
  · rw [← stripShift_neg_stripShift (-R) (norm_discChart_le hr (Ioo_subset_Icc_self hz)),
      ← stripShift_neg_stripShift (-R) (norm_discChart_le hr (Ioo_subset_Icc_self hz'))]
    exact congrArg _ (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e)
  · exact e

/-- **The windows are eventually apart.**  On compact sets of windows that move to the vertices
or into the neck and drift apart, and of the two triangles without their middle vertices, the
charts have eventually no value in common. -/
theorem eventually_injOn_flippedWindowChart {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {κ : Type*} [Finite κ] (za : κ → Fin 7) {c : ℕ → κ → ℝ}
    (hcore : ∀ q, za q < 2 → ∀ n, c n q = 0)
    (hmove : ∀ q, 2 ≤ za q →
      Tendsto (fun n => ![(1 : ℝ), 1, -1, -1, 1, -1, 1] (za q) * c n q) atTop atTop)
    (hneck : ∀ q, za q = 4 → Tendsto (fun n => R n - c n q) atTop atTop)
    (hdrift : ∀ q q', q ≠ q' → za q = za q' →
      Tendsto (fun n => |c n q - c n q'|) atTop atTop)
    {K : κ → Set (ℝ × ℝ)} (hK : ∀ q, IsCompact (K q)) (hK₀ : ∀ q, za q < 2 → (0 : ℝ × ℝ) ∉ K q) :
    ∀ᶠ n in atTop, InjOn
      (fun s : Σ _ : κ, ℝ × ℝ =>
        flippedWindowChart (R n) (za s.1) (s.2.1 + s.2.2 * I + (c n s.1 : ℝ) * I))
      {s | s.2 ∈ K s.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ} := by
  obtain ⟨M₀, hM₀⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall 0
  set L := max M₀ 0
  have hL : ∀ q {p : ℝ × ℝ}, p ∈ K q → -L ≤ p.2 ∧ p.2 ≤ L := fun q p hp => by
    have h' : |p.2| ≤ M₀ := by simpa using hM₀ ⟨p, mem_iUnion.2 ⟨q, hp⟩, rfl⟩
    exact abs_le.1 (h'.trans (le_max_left _ _))
  have hL₀ : 0 ≤ L := le_max_right _ _
  obtain ⟨ρ, ⟨hρ1, hρK⟩, hρ⟩ : ∃ ρ : ℝ, (ρ ≤ 1 ∧
      ∀ q, za q < 2 → ∀ p ∈ K q, ρ ≤ ‖p‖) ∧ 0 < ρ := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and (Eventually.and ?_ ?_) ?_)
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
    · refine eventually_all.2 fun q => ?_
      by_cases hq : za q < 2
      swap
      · exact Eventually.of_forall fun _ hq' => absurd hq' hq
      obtain ⟨r, hr, hrK⟩ :=
        Metric.mem_nhds_iff.1 ((hK q).isClosed.isOpen_compl.mem_nhds (hK₀ q hq))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr)] with ρ hρ _ p hp
      by_contra hlt
      exact hrK (mem_ball_zero_iff.2 ((not_le.1 hlt).trans_le hρ)) hp
    · exact self_mem_nhdsWithin
  obtain ⟨T, hT⟩ := exists_forall_norm_stripInv_lt hρ
  have hfar : ∀ᶠ n in atTop, ∀ q, 2 ≤ za q →
      2 * L + 2 + |T| < ![(1 : ℝ), 1, -1, -1, 1, -1, 1] (za q) * c n q :=
    eventually_all.2 fun q => by
      by_cases hq : 2 ≤ za q
      · exact ((hmove q hq).eventually_gt_atTop _).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hq
  have hfar' : ∀ᶠ n in atTop, ∀ q, za q = 4 → 2 * L + 2 + |T| < R n - c n q :=
    eventually_all.2 fun q => by
      by_cases hq : za q = 4
      · exact ((hneck q hq).eventually_gt_atTop _).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hq
  have hpair : ∀ᶠ n in atTop, ∀ q q', q ≠ q' → za q = za q' → 2 * L < |c n q - c n q'| :=
    eventually_all.2 fun q => eventually_all.2 fun q' => by
      by_cases hq : q = q'
      · exact Eventually.of_forall fun n h' => absurd hq h'
      by_cases hv : za q = za q'
      · exact ((hdrift q q' hq hv).eventually_gt_atTop _).mono fun n h' _ _ => h'
      · exact Eventually.of_forall fun n _ h' => absurd h' hv
  filter_upwards [hfar, hfar', hpair, hR.eventually_gt_atTop (2 * L + 3 + |T|)]
    with n hn hn₄ hn₂ hnR
  rintro ⟨q, p⟩ ⟨hp, hpΩ⟩ ⟨q', p'⟩ ⟨hp', hpΩ'⟩ heq
  -- seven places in the disc, by the coordinates of a point and of its turn
  set Z : Fin 7 → ℂ → ℂ → Prop := ![
    fun η ζ => ‖η‖ < ρ ∧ -L ≤ ζ.im + R n ∧ ζ.im + R n ≤ L ∧ ρ ≤ ‖ζ + (R n : ℝ) * I‖,
    fun η _ => -L ≤ η.im ∧ η.im ≤ L ∧ ρ ≤ ‖η‖,
    fun η ζ => ‖η‖ < ρ ∧ ζ.im < -R n - L - 1,
    fun η ζ => ‖η‖ < ρ ∧ ‖ζ + (R n : ℝ) * I‖ < ρ,
    fun η ζ => ‖η‖ < ρ ∧ -R n + L + 1 < ζ.im,
    fun η _ => η.im < -L - 1,
    fun η _ => L + 1 < η.im] with hZ
  have hT₀ := le_abs_self T
  have hT₁ := abs_nonneg T
  have hzone : ∀ q {p : ℝ × ℝ}, p ∈ K q → p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      Z (za q) (stripInv (flippedWindowChart (R n) (za q) (p.1 + p.2 * I + (c n q : ℝ) * I)))
        (stripInv (I * flippedWindowChart (R n) (za q) (p.1 + p.2 * I + (c n q : ℝ) * I))) := by
    intro q p hp hpΩ
    obtain ⟨hl, hu⟩ := hL q hp
    set w : ℂ := p.1 + p.2 * I + (c n q : ℝ) * I with hw
    have hwre' : w.re ∈ Ioo (0 : ℝ) 1 := by simpa [hw] using hpΩ.1
    have hwre := Ioo_subset_Icc_self hwre'
    have hwim : w.im = p.2 + c n q := by simp [hw]
    have hρle : za q < 2 → ρ ≤ ‖w‖ := fun hq => by
      refine (hρK q hq p hp).trans (max_le ?_ ?_)
      · simpa [hw, hcore q hq n] using abs_re_le_norm w
      · simpa [hw, hcore q hq n] using abs_im_le_norm w
    -- the magnified charts lie near the first middle vertex
    have hflip : ∀ t : Circle, ∀ ζ : ℂ,
        stripInv (FloerAnalysis.stripShift (-R n) (discChart (t : ℂ) w)) = ζ → ζ.im ≤ -T →
        ‖stripInv (flippedPoint (R n) (discChart (t : ℂ) w))‖ < ρ ∧
          stripInv (I * flippedPoint (R n) (discChart (t : ℂ) w)) = ζ := by
      rintro t ζ rfl hle
      set x := FloerAnalysis.stripShift (-R n) (discChart (t : ℂ) w) with hx
      have hxn : ‖x‖ < 1 := norm_stripShift_lt _ (norm_discChart_lt (Circle.norm_coe _) hwre')
      have h := hT (stripInv x) ⟨(re_stripInv_pos hxn).le, (re_stripInv_lt_one hxn).le⟩ hle
      rw [discChart, stripMap_stripInv hxn] at h
      refine ⟨h, ?_⟩
      rw [flippedPoint, ← hx, ← mul_assoc, show I * -I = 1 by simp, one_mul]
    have hone : stripInv (FloerAnalysis.stripShift (-R n) (discChart ((1 : Circle) : ℂ) w)) =
        w + (-R n : ℝ) * I := by
      simp only [Circle.coe_one, discChart, one_mul]
      rw [stripInv_stripShift (-R n) (norm_stripMap_le hwre.1 hwre.2)
        (stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hwre.1 hwre.2)) (stripMap_ne_I hwre),
        stripInv_stripMap hwre]
    have hid : stripInv (discChart ((1 : Circle) : ℂ) w) = w := by
      simp only [Circle.coe_one, discChart, one_mul, stripInv_stripMap hwre]
    have hneg : w.im ≤ -T → w.im < 0 → ‖stripInv (FloerAnalysis.stripShift (-R n)
        (discChart (circleNegI : ℂ) w)) + (R n : ℝ) * I‖ < ρ := by
      intro hwT hw0
      have hc : (circleNegI : ℂ) = -I := rfl
      have hd := discChart_notMem_vertices hwre hw0
      simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hd
      rw [hc, stripInv_stripShift (-R n) (norm_discChart_le (by simp) hwre) hd.1 hd.2.2]
      convert hT w hwre hwT using 2
      push_cast
      ring
    have him : (w + (-R n : ℝ) * I).im = p.2 + c n q - R n := by simp [hwim, sub_eq_add_neg]
    have hcases : za q = 0 ∨ za q = 1 ∨ za q = 2 ∨ za q = 3 ∨ za q = 4 ∨ za q = 5 ∨ za q = 6 := by
      generalize za q = a
      fin_cases a <;> simp
    rcases hcases with e | e | e | e | e | e | e
    all_goals (first
      | (have h₁ := hcore q (by rw [e]; decide) n)
      | (have h₁ := hn q (by simp [e])))
    all_goals simp only [e] at h₁ ⊢
    · obtain ⟨g₁, g₂⟩ := hflip 1 _ hone (by rw [him, h₁]; linarith)
      change Z 0 (stripInv (flippedPoint (R n) _)) (stripInv (I * flippedPoint (R n) _))
      refine ⟨g₁, ?_⟩
      simp only [flippedWindowTurn, Matrix.cons_val_zero] at g₂ ⊢
      rw [g₂, him, h₁]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [show w + (-R n : ℝ) * I + (R n : ℝ) * I = w by push_cast; ring]
      exact hρle (by rw [e]; decide)
    · change Z 1 (stripInv (discChart ((1 : Circle) : ℂ) w)) _
      rw [hid]
      show -L ≤ w.im ∧ w.im ≤ L ∧ ρ ≤ ‖w‖
      rw [hwim, h₁]
      exact ⟨by linarith, by linarith, hρle (by rw [e]; decide)⟩
    · simp at h₁
      obtain ⟨g₁, g₂⟩ := hflip 1 _ hone (by rw [him]; linarith)
      change Z 2 (stripInv (flippedPoint (R n) (discChart ((1 : Circle) : ℂ) w)))
        (stripInv (I * flippedPoint (R n) (discChart ((1 : Circle) : ℂ) w)))
      refine ⟨g₁, ?_⟩
      rw [g₂, him]
      linarith
    · simp at h₁
      have h₃ := hneg (by rw [hwim]; linarith) (by rw [hwim]; linarith)
      have h₃' := abs_le.1 ((abs_im_le_norm _).trans h₃.le)
      obtain ⟨g₁, g₂⟩ := hflip circleNegI _ rfl (by simp at h₃'; linarith)
      exact ⟨g₁, by rw [← g₂] at h₃; exact h₃⟩
    · simp at h₁
      have h₄ := hn₄ q e
      obtain ⟨g₁, g₂⟩ := hflip 1 _ hone (by rw [him]; linarith)
      change Z 4 (stripInv (flippedPoint (R n) (discChart ((1 : Circle) : ℂ) w)))
        (stripInv (I * flippedPoint (R n) (discChart ((1 : Circle) : ℂ) w)))
      refine ⟨g₁, ?_⟩
      rw [g₂, him]
      linarith
    · simp at h₁
      change Z 5 (stripInv (discChart ((1 : Circle) : ℂ) w)) _
      rw [hid]
      show w.im < -L - 1
      linarith
    · simp at h₁
      change Z 6 (stripInv (discChart ((1 : Circle) : ℂ) w)) _
      rw [hid]
      show L + 1 < w.im
      linarith
  have huniq : ∀ a b η ζ, Z a η ζ → Z b η ζ → a = b := by
    intro a b η ζ ha hb
    have h1 := abs_le.1 (abs_im_le_norm η)
    have h2 : -‖ζ + (R n : ℝ) * I‖ ≤ ζ.im + R n ∧ ζ.im + R n ≤ ‖ζ + (R n : ℝ) * I‖ := by
      simpa [abs_le] using abs_im_le_norm (ζ + (R n : ℝ) * I)
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [Z] at ha hb; linarith)
  have hre : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ∀ s : ℝ,
      ((p.1 : ℂ) + p.2 * I + s * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := fun hp s => by
    simpa using hp.1
  simp only at heq
  have h₁ := hzone q hp hpΩ
  rw [heq] at h₁
  have hzz : za q = za q' := huniq _ _ _ _ h₁ (hzone q' hp' hpΩ')
  rw [hzz] at heq
  have e := injOn_flippedWindowChart _ _ (hre hpΩ _) (hre hpΩ' _) heq
  have hqq : q = q' := by
    by_contra hne
    have him : p.2 + c n q = p'.2 + c n q' := by simpa using congrArg Complex.im e
    have := hn₂ q q' hne hzz
    rw [show c n q - c n q' = p'.2 - p.2 by linarith] at this
    linarith [abs_sub_le_iff.2 (show p'.2 - p.2 ≤ 2 * L ∧ p.2 - p'.2 ≤ 2 * L from
      ⟨by linarith [hL q hp, hL q' hp'], by linarith [hL q hp, hL q' hp']⟩)]
  subst hqq
  obtain rfl : p = p' := by
    have e' := add_right_cancel e
    exact Prod.ext (by simpa using congrArg Complex.re e') (by simpa using congrArg Complex.im e')
  rfl

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData
open FloerAnalysis.FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

set_option maxHeartbeats 1600000 in
/-- **The count.**  With one basepoint the multiplicities of the two triangles, those of the discs
in the windows at the four vertices and in the neck and the numbers of points of concentration
sum to at most the winding of the rectangles. -/
theorem multiplicity_add_sum_le_of_flipped [Subsingleton (Fin D.k)] (m : Fin D.k)
    {Qa Qb Qc Qd Qe Qf : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T₁ T₂ : ℝ} {F₃ F₄ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Qa Qb Qc T₁ F₃)
    (hF₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Qd Qe Qf T₂ F₄)
    {h R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hpos : ∀ n, 0 < h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hI : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ,
      J n z x a = Complex.I • a)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {p₀ p₁ p₂ p₃ : SymmetricProductSpace D.Surface D.d}
    (hbd : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) p₀ p₁ p₂ p₃) (u n))
    {M : ℤ} (hM : ∀ n,
      HasRectangleWinding (D.w m) (rectangleClassAt (tanh_heights (hpos n)) (u n) (hbd n)) M)
    {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e)
    {a₁ b₁ v₁ a₂ b₂ v₂ : SymmetricProductSpace D.Surface D.d}
    {C₁ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) a₁ b₁ v₁}
    {C₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) a₂ b₂ v₂}
    {U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU₁ : U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃ C₁)
    (hU₂ : U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄ C₂)
    {n₁ n₂ : ℤ} (hn₁ : IsTriangleMultiplicity (D.w m) C₁ n₁)
    (hn₂ : IsTriangleMultiplicity (D.w m) C₂ n₂)
    {B₁ B₂ : Set (ℝ × ℝ)}
    (hB₁ : Δ.IsBubbledCore (range D.w) e (fun n => (u n).comp (flippedShift (R n))) U₁ B₁)
    (hB₂ : Δ.IsBubbledCore (range D.w) e u U₂ B₂)
    {mx my mn mz mv : ℕ} {cx : ℕ → Fin mx → ℝ} {cy : ℕ → Fin my → ℝ} {cn : ℕ → Fin mn → ℝ}
    {cz : ℕ → Fin mz → ℝ} {cv : ℕ → Fin mv → ℝ} {Bx : Fin mx → Set (ℝ × ℝ)}
    {By : Fin my → Set (ℝ × ℝ)} {Bn : Fin mn → Set (ℝ × ℝ)} {Bz : Fin mz → Set (ℝ × ℝ)}
    {Bv : Fin mv → Set (ℝ × ℝ)}
    {ax bx : Fin mx → SymmetricProductSpace D.Surface D.d}
    {ay byy : Fin my → SymmetricProductSpace D.Surface D.d}
    {an bn : Fin mn → SymmetricProductSpace D.Surface D.d}
    {az bz : Fin mz → SymmetricProductSpace D.Surface D.d}
    {av bv : Fin mv → SymmetricProductSpace D.Surface D.d}
    {wx : Fin mx → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wy : Fin my → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wn : Fin mn → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wz : Fin mz → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wv : Fin mv → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hx : Δ.IsEndWindows (range D.w) e i j 1 (-1) u cx Bx ax bx wx)
    (hy : Δ.IsEndWindows (range D.w) e j l 1 (-1) (fun n => (u n).comp (flippedShift (R n)))
      cy By ay byy wy)
    (hnk : Δ.IsEndWindows (range D.w) e j o 1 1 (fun n => (u n).comp (flippedShift (R n)))
      cn Bn an bn wn)
    (hneck : ∀ q, Tendsto (fun n => R n - cn n q) atTop atTop)
    (hz : Δ.IsEndWindows (range D.w) e l o (-Complex.I) (-1)
      (fun n => (u n).comp (flippedShift (R n))) cz Bz az bz wz)
    (hv : Δ.IsEndWindows (range D.w) e i o 1 1 u cv Bv av bv wv)
    {nx : Fin mx → ℤ} {ny : Fin my → ℤ} {nn : Fin mn → ℤ} {nz : Fin mz → ℤ} {nv : Fin mv → ℤ}
    (hnx : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (D.w m) (Quot.mk _ ⟨wx q, hx.whitney q⟩) (nx q))
    (hny : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (D.w m) (Quot.mk _ ⟨wy q, hy.whitney q⟩) (ny q))
    (hnn : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve o) (D.w m) (Quot.mk _ ⟨wn q, hnk.whitney q⟩) (nn q))
    (hnz : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve l)
      (range ∘ D.curve o) (D.w m) (Quot.mk _ ⟨wz q, hz.whitney q⟩) (nz q))
    (hnv : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve o) (D.w m) (Quot.mk _ ⟨wv q, hv.whitney q⟩) (nv q)) :
    n₁ + B₁.ncard + n₂ + B₂.ncard + ∑ q, (nx q + (Bx q).ncard) + ∑ q, (ny q + (By q).ncard) +
      ∑ q, (nn q + (Bn q).ncard) + ∑ q, (nz q + (Bz q).ncard) + ∑ q, (nv q + (Bv q).ncard) ≤
      M := by
  classical
  have hw : ∀ a k, D.w m ∉ (range ∘ D.curve a) k := D.w_notMem_circle' m
  let κ := Fin 2 ⊕ Fin mx ⊕ Fin my ⊕ Fin mn ⊕ Fin mz ⊕ Fin mv
  set za : κ → Fin 7 := Sum.elim ![0, 1] (Sum.elim (fun _ => 5) (Sum.elim (fun _ => 2)
    (Sum.elim (fun _ => 4) (Sum.elim (fun _ => 3) fun _ => 6)))) with hza
  set c : ℕ → κ → ℝ := fun n => Sum.elim (fun _ => 0) (Sum.elim (cx n) (Sum.elim (cy n)
    (Sum.elim (cn n) (Sum.elim (cz n) (cv n))))) with hc
  set v : κ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim ![U₁, U₂] (Sum.elim wx (Sum.elim wy (Sum.elim wn (Sum.elim wz wv)))) with hvdef
  set Mo : κ → ℤ := Sum.elim ![n₁, n₂] (Sum.elim nx (Sum.elim ny (Sum.elim nn (Sum.elim nz nv))))
    with hMo
  set B : κ → Set (ℝ × ℝ) :=
    Sum.elim ![B₁, B₂] (Sum.elim Bx (Sum.elim By (Sum.elim Bn (Sum.elim Bz Bv)))) with hBdef
  set X : κ → Set (ℝ × ℝ) := Sum.elim (fun _ => {0}) fun _ => ∅ with hX
  set Φ : ℕ → κ → ℂ → ℂ := fun n q w => flippedWindowChart (R n) (za q) (w + (c n q : ℝ) * I)
    with hΦ
  -- the maps that the windows read
  set rd : ℕ → Fin 7 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => ![(u n).comp (flippedShift (R n)), u n, (u n).comp (flippedShift (R n)),
      (u n).comp (flippedShift (R n)), (u n).comp (flippedShift (R n)), u n, u n] with hrd
  have hread : ∀ n a {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 → diskExtension (rd n a)
      (discChart (flippedWindowTurn a) w) = diskExtension (u n) (flippedWindowChart (R n) a w) :=
    fun n a w hw => by
      have hd : ‖discChart (flippedWindowTurn a : ℂ) w‖ ≤ 1 :=
        norm_discChart_le (Circle.norm_coe _) hw
      fin_cases a <;> simp only [hrd, flippedWindowChart, flippedWindowMap] <;>
        first | rfl | exact diskExtension_comp_flippedShift _ _ hd
  have hends : ∀ n q, EqOn (fun z : ℝ × ℝ => diskExtension (u n) (Φ n q (z.1 + z.2 * I)))
      (Bubble.shiftTime (cornerForm (flippedWindowTurn (za q) : ℂ) (diskExtension (rd n (za q))))
        (c n q)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro n q z hz
    simp only [Bubble.shiftTime, cornerForm, hΦ]
    rw [hread n _ (by simpa using hz.1)]
    simp [add_mul, add_assoc]
  have hshift : ∀ (n : ℕ) (q : κ) {w : ℂ} {A : Set ℝ}, w.re ∈ A →
      (w + (c n q : ℝ) * I).re ∈ A := fun n q w A hw => by simpa using hw
  have hsum := Δ.sum_winding_add_ncard_le_of_rectangles m hpos hI hu hbd hM he (Φ := Φ) (X := X)
    (B := B) (v := v) (Mo := Mo) (fun n q => ?_) (fun n q w hw => ?_) (fun n q w hw => ?_)
    (fun n q w hw => ?_) (fun n q w hw => ?_) (fun n q w hw w' hw' e' => ?_) (fun q => ?_)
    (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    (fun q z hz' => ?_) (fun q => ?_) (fun K hK hKX => ?_)
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_two] at hsum
    simp only [hMo, hBdef, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hsum
    linarith
  · exact ContinuousOn.comp (g := flippedWindowChart (R n) (za q)) (t := Complex.re ⁻¹' Icc 0 1)
      (fun w hw => (differentiableAt_flippedWindowChart _ _ hw).continuousAt.continuousWithinAt)
      (Continuous.continuousOn (by fun_prop)) fun w hw => hshift n q hw
  · exact mem_closedBall_zero_iff.2 (norm_flippedWindowChart_le _ _ (hshift n q hw))
  · exact norm_flippedWindowChart_eq_one _ _ (by simpa using hw)
  · exact ((differentiableAt_flippedWindowChart _ _ (hshift n q (Ioo_subset_Icc_self hw))).comp
      (f := fun w => w + (c n q : ℝ) * I) w (by fun_prop)).differentiableWithinAt
  · exact mem_ball_zero_iff.2 (norm_flippedWindowChart_lt _ _ (hshift n q hw))
  · exact add_right_cancel (injOn_flippedWindowChart _ _ (hshift n q hw) (hshift n q hw') e')
  · rcases q with _ | q <;> simp [hX]
  · rcases q with _ | q <;> simp [hX]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [hB₁.finite, hB₂.finite]
    exacts [hx.finite q, hy.finite q, hnk.finite q, hz.finite q, hv.finite q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [hB₁.subset, hB₂.subset]
    all_goals simp only [hBdef, hX, Sum.elim_inl, Sum.elim_inr, sdiff_empty]
    exacts [hx.subset q, hy.subset q, hnk.subset q, hz.subset q, hv.subset q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [Δ.isHolomorphicIn_of_triangle hF₃ hU₁, Δ.isHolomorphicIn_of_triangle hF₄ hU₂]
    exacts [hx.holo q, hy.holo q, hnk.holo q, hz.holo q, hv.holo q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [exists_mem_torus_of_isWhitneyTriangle hU₁.1,
        exists_mem_torus_of_isWhitneyTriangle hU₂.1]
    exacts [exists_mem_torus_of_isWhitneyDisk (hx.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hy.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hnk.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hz.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hv.whitney q)]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      · obtain ⟨hW, e', -⟩ := hU₁
        exact (isTriangleMultiplicity_mk_iff (hw j) (hw l) (hw o) hW).1 (e'.symm ▸ hn₁)
      · obtain ⟨hW, e', -⟩ := hU₂
        exact (isTriangleMultiplicity_mk_iff (hw i) (hw j) (hw o) hW).1 (e'.symm ▸ hn₂)
    exacts [hasDiscWinding_of_hasClassMultiplicity (hw i) (hw j) (hx.whitney q) (hnx q),
      hasDiscWinding_of_hasClassMultiplicity (hw j) (hw l) (hy.whitney q) (hny q),
      hasDiscWinding_of_hasClassMultiplicity (hw j) (hw o) (hnk.whitney q) (hnn q),
      hasDiscWinding_of_hasClassMultiplicity (hw l) (hw o) (hz.whitney q) (hnz q),
      hasDiscWinding_of_hasClassMultiplicity (hw i) (hw o) (hv.whitney q) (hnv q)]
  · obtain ⟨w', hw', hm'⟩ : ∃ w' ∈ range D.w, Δ.MeetsNear w' (fun n => Bubble.shiftTime
        (cornerForm (flippedWindowTurn (za q) : ℂ) (diskExtension (rd n (za q)))) (c n q)) z := by
      rcases q with b | q | q | q | q | q
      · fin_cases b
        · simpa [hza, hc, hrd, flippedWindowTurn, Bubble.shiftTime_zero] using hB₁.meets z hz'
        · simpa [hza, hc, hrd, flippedWindowTurn, Bubble.shiftTime_zero] using hB₂.meets z hz'
      exacts [hx.meets q z hz', hy.meets q z hz', hnk.meets q z hz', hz.meets q z hz',
        hv.meets q z hz']
    exact ⟨w', hw', hm'.congr fun n => hends n q⟩
  · have hlim : TendstoLocallyUniformlyOn (fun n z => e (Bubble.shiftTime
        (cornerForm (flippedWindowTurn (za q) : ℂ) (diskExtension (rd n (za q)))) (c n q) z))
        (fun z => e (diskExtension (v q) (stripMap (z.1 + z.2 * I)))) atTop
        (Icc (0 : ℝ) 1 ×ˢ univ \ (B q ∪ X q)) := by
      rcases q with b | q | q | q | q | q
      · fin_cases b
        · simpa [hza, hc, hrd, hBdef, hvdef, hX, flippedWindowTurn, Bubble.shiftTime, cornerForm,
            discChart] using hB₁.tendsto
        · simpa [hza, hc, hrd, hBdef, hvdef, hX, flippedWindowTurn, Bubble.shiftTime, cornerForm,
            discChart] using hB₂.tendsto
      all_goals simp only [hBdef, hX, Sum.elim_inl, Sum.elim_inr, union_empty]
      exacts [hx.tendsto q, hy.tendsto q, hnk.tendsto q, hz.tendsto q, hv.tendsto q]
    exact hlim.congr fun n z hz' => congrArg e (hends n q hz'.1).symm
  · refine eventually_injOn_flippedWindowChart hR za (fun q hq n => ?_) (fun q hq => ?_)
      (fun q hq => ?_) (fun q q' hne hq => ?_) hK fun q hq h0 => ?_
    · rcases q with b | q | q | q | q | q
      · rfl
      all_goals simp [hza] at hq
    · rcases q with b | q | q | q | q | q
      · fin_cases b <;> simp [hza] at hq
      exacts [hx.moves q, hy.moves q, hnk.moves q, hz.moves q, hv.moves q]
    · rcases q with b | q | q | q | q | q
      · fin_cases b <;> simp [hza] at hq
      all_goals simp [hza] at hq
      exact hneck q
    · rcases q with b | q | q | q | q | q <;> rcases q' with b' | q' | q' | q' | q' | q'
      all_goals (first
        | exact absurd (show b = b' by fin_cases b <;> fin_cases b' <;> simp [hza] at hq ⊢)
            (fun e' => hne (by rw [e']))
        | exact hx.drift q q' fun e' => hne (by rw [e'])
        | exact hy.drift q q' fun e' => hne (by rw [e'])
        | exact hnk.drift q q' fun e' => hne (by rw [e'])
        | exact hz.drift q q' fun e' => hne (by rw [e'])
        | exact hv.drift q q' fun e' => hne (by rw [e'])
        | (fin_cases b <;> simp [hza] at hq)
        | (fin_cases b' <;> simp [hza] at hq)
        | simp [hza] at hq)
    · rcases q with b | q | q | q | q | q
      · exact (hKX _ h0).2 (by simp [hX])
      all_goals simp [hza] at hq

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis

end
