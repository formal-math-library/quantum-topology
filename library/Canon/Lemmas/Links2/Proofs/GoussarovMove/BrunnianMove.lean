import Canon.Bridge.Proofs.Knot.BrunnianBox
import Canon.Lemmas.Knot.CurveFamily

/-!
# The moves of Goussarov and Habiro

The official move `Knot.IsGoussarovMove n` and the move `Canon.BrunnianMove n` of the proofs draw
the Brunnian tangle `B_n` in two ways, in boxes of two sizes, and `Canon.BrunnianMove` relates knot
types instead of knots.  `Knot.IsGoussarovMove.of_brunnianMove` passes from the wide box of the
proofs to the narrow official one.  Here the narrow box is stretched to the wide one by a
diffeomorphism of space that moves the strands by a translation.

## Main result

* `Published2.Links.GoussarovMove.brunnianMove_iff`: the two moves agree on the types of any two
  knots.
* `Published2.Links.GoussarovMove.brunnianMove_iff_exists`: so they agree on any two knot types.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Real Braid Knot Knot.IsGoussarovMove

namespace Published2.Links.GoussarovMove

variable {m : ℕ}

/-- The amount by which a point with first coordinate `x` is moved to the right: `1` over the
strands, where `0 ≤ x ≤ m - 1`, more on their right and less on their left. -/
def push (m : ℕ) (x : ℝ) : ℝ :=
  1 + smoothTransition (2 * (x - (m - 1))) / 2 - smoothTransition (-(2 * x)) / 2

/-- The amount grows with the first coordinate. -/
theorem monotone_push (m : ℕ) : Monotone (push m) := fun x y h => by
  have h₁ := smoothTransition.monotone (show 2 * (x - (m - 1)) ≤ 2 * (y - (m - 1)) by linarith)
  have h₂ := smoothTransition.monotone (show -(2 * y) ≤ -(2 * x) by linarith)
  simp only [push]
  linarith

/-- The amount is a smooth function of the first coordinate. -/
theorem contDiff_push (m : ℕ) : ContDiff ℝ ∞ (push m) :=
  (contDiff_const.add ((smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)).sub
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg).div_const 2)

/-- Over the strands the amount is `1`. -/
theorem push_of_mem {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ m - 1) : push m x = 1 := by
  rw [push, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- At the time `u` each point is moved to the right by `u` times the amount of its first
coordinate. -/
def widen (m : ℕ) (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + (u * push m (x 0)) • EuclideanSpace.single 0 1

/-- The first coordinate of a moved point. -/
theorem widen_zero (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    widen m u x 0 = x 0 + u * push m (x 0) := by simp [widen]

/-- The second coordinate is kept. -/
theorem widen_one (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : widen m u x 1 = x 1 := by simp [widen]

/-- The third coordinate is kept. -/
theorem widen_two (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : widen m u x 2 = x 2 := by simp [widen]

/-- Different points are moved to different points. -/
theorem injective_widen (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : Injective (widen m u) := fun x y h => by
  have h₀ := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  have h₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
  have h₂ := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
  simp only [widen_zero, widen_one, widen_two] at h₀ h₁ h₂
  have e : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hlt
    · have := mul_le_mul_of_nonneg_left (monotone_push m hlt.le) hu
      linarith
    · exact heq
    · have := mul_le_mul_of_nonneg_left (monotone_push m hlt.le) hu
      linarith
  ext i
  fin_cases i
  exacts [e, h₁, h₂]

/-- The moved curve is a smooth function of the time and of the parameter. -/
theorem contDiff_widen {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (m : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => widen m p.1 (γ p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
  exact h.add ((contDiff_fst.mul ((contDiff_push m).comp (contDiff_euclidean.1 h 0))).smul
    contDiff_const)

/-- A moved immersed curve is immersed. -/
theorem deriv_widen_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (h : deriv γ t ≠ 0) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    deriv (fun s => widen m u (γ s)) t ≠ 0 := by
  intro hz
  apply h
  have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have hp : HasDerivAt (push m) (deriv (push m) (γ t 0)) (γ t 0) :=
    ((contDiff_push m).differentiable (by simp) _).hasDerivAt
  have hc := Knot.hasDerivAt_euclidean_iff.1 hd
  have hw : HasDerivAt (fun s => widen m u (γ s)) 0 t := by
    rw [← hz]
    exact (((contDiff_widen hγ m).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  have hw' := Knot.hasDerivAt_euclidean_iff.1 hw
  have h₀ := hw' 0
  have h₁ := hw' 1
  have h₂ := hw' 2
  simp only [widen_zero, widen_one, widen_two] at h₀ h₁ h₂
  have e₁ := (hc 1).unique h₁
  have e₂ := (hc 2).unique h₂
  have hq : HasDerivAt (fun s => push m (γ s 0)) (deriv (push m) (γ t 0) * deriv γ t 0) t :=
    HasDerivAt.comp (h := fun s => γ s 0) t hp (hc 0)
  have e₀ := h₀.unique ((hc 0).add (hq.const_mul u))
  have hpos : 0 ≤ deriv (push m) (γ t 0) := (monotone_push m).deriv_nonneg
  have e₀' : deriv γ t 0 * (1 + u * deriv (push m) (γ t 0)) = 0 := by
    simp only [PiLp.zero_apply] at e₀
    linear_combination -e₀
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 e₀').resolve_right (by positivity)
  · exact e₁
  · exact e₂

/-- Every link is isotopic to the link moved by the full amount. -/
theorem exists_widen {n : ℕ} (m : ℕ)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t = widen m 1 (L i t) := by
  have hper : ∀ u i, Periodic (fun t => widen m u (L i t)) (2 * π) := fun u i t => by
    simp only [L.periodic i t]
  refine ⟨Link.ofContDiff (fun i t => widen m 1 (L i t))
    (fun i => (contDiff_widen (L.contDiff i) m).comp (contDiff_const.prodMk contDiff_id))
    (hper 1) (fun i t => deriv_widen_ne_zero (L.contDiff i) (L.deriv_ne_zero i t) m zero_le_one)
    fun i j s t h => L.injective (injective_widen m zero_le_one h),
    Link.isotopic_of_curveFamily _ _ (fun u i t => widen m u (L i t))
      (fun i => contDiff_widen (L.contDiff i) m) (fun u _ => hper u)
      (fun u hu i t => deriv_widen_ne_zero (L.contDiff i) (L.deriv_ne_zero i t) m hu.1)
      (fun u hu i j s t h => L.injective (injective_widen m hu.1 h)) (fun i t => ?_)
      fun i t => rfl, fun i t => rfl⟩
  simp [widen]

/-- The moved point lies in the wide box exactly when the point lies in the narrow one. -/
theorem widen_mem_box_iff (hm : 0 < m) (x : EuclideanSpace ℝ (Fin 3)) :
    widen m 1 x ∈ Canon.BraidWord.box m ↔ x ∈ braidBox m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : push m (-1 / 2) = 1 / 2 := by
    rw [push, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hr : push m (m - 1 / 2) = 3 / 2 := by
    rw [push, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have h₀ : 0 ≤ x 0 + push m (x 0) ↔ -1 / 2 ≤ x 0 := by
    rcases le_or_gt (-1 / 2) (x 0) with h | h
    · have := monotone_push m h
      exact iff_of_true (by linarith) h
    · have := monotone_push m h.le
      exact iff_of_false (by linarith) h.not_ge
  have h₁ : x 0 + push m (x 0) ≤ m + 1 ↔ x 0 ≤ m - 1 / 2 := by
    rcases le_or_gt (x 0) (m - 1 / 2) with h | h
    · have := monotone_push m h
      exact iff_of_true (by linarith) h
    · have := monotone_push m h.le
      exact iff_of_false (by linarith) h.not_ge
  simp only [Canon.BraidWord.box, braidBox, mem_ofPred_eq, mem_Icc, widen_zero, widen_one,
    widen_two, one_mul, h₀, h₁]
  tauto

/-- The braid of a word, drawn as in the proofs, moved by one to the left. -/
def bumpBraid (w : List (Fin (m - 1) × Bool)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (k : Fin m) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    x = !₂[(bumpStrand w k (w.length * s)).re, (bumpStrand w k (w.length * s)).im, 1 - s]}

/-- The straight strands are drawn alike. -/
theorem bumpBraid_nil :
    bumpBraid ([] : List (Fin (m - 1) × Bool)) =
      geometricBraid ([] : List (Fin (m - 1) × Bool)) := by
  simp [bumpBraid, geometricBraid, bumpStrand, Canon.BraidWord.strandX, Canon.BraidWord.strandY]

/-- The braid is moved onto the braid of the same word in the proofs. -/
theorem widen_image_bumpBraid (w : List (Fin (m - 1) × Bool)) :
    widen m 1 '' bumpBraid w = Canon.BraidWord.geometricBraid w := by
  have h : ∀ (k : Fin m) (s : ℝ), widen m 1
      !₂[(bumpStrand w k (w.length * s)).re, (bumpStrand w k (w.length * s)).im, 1 - s] =
        Canon.BraidWord.strand w k (1 - s) := fun k s => by
    have hX := (Canon.BraidWord.strand_mem_box w k (w.length * s)).1
    ext i
    fin_cases i
    · change widen m 1 _ 0 = _
      rw [widen_zero]
      simp only [bumpStrand, Matrix.cons_val_zero]
      rw [push_of_mem (by linarith [hX.1]) (by linarith [hX.2])]
      simp [Canon.BraidWord.strand]
    · change widen m 1 _ 1 = _
      rw [widen_one]
      simp [bumpStrand, Canon.BraidWord.strand]
    · change widen m 1 _ 2 = _
      rw [widen_two]
      simp [Canon.BraidWord.strand]
  ext x
  constructor
  · rintro ⟨_, ⟨k, s, h₀, h₁, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨k, 1 - s, ⟨by linarith, by linarith⟩, (h k s).symm⟩
  · intro hx
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
    refine ⟨_, ⟨k, 1 - z, by linarith [hz.2], by linarith [hz.1], rfl⟩, ?_⟩
    rw [h, sub_sub_cancel]

/-- A knot that meets the narrow box in a braid drawn as in the proofs is moved to one that meets
the wide box in that braid. -/
theorem range_inter_box (hm : 0 < m) {w : List (Fin (m - 1) × Bool)}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.carrier ∩ braidBox m = bumpBraid w) (h : ∀ i t, L' i t = widen m 1 (L i t)) :
    range L'.toPeriodOneKnot.curve ∩ Canon.BraidWord.box m = Canon.BraidWord.geometricBraid w := by
  have hp : (2 * π) ≠ 0 := by positivity
  rw [← widen_image_bumpBraid, ← hL]
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    rw [Link.toPeriodOneKnot_curve, h] at hx ⊢
    exact ⟨_, ⟨mem_iUnion.2 ⟨0, _, rfl⟩, (widen_mem_box_iff hm _).1 hx⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hb⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨⟨t / (2 * π), ?_⟩, (widen_mem_box_iff hm _).2 hb⟩
    rw [Link.toPeriodOneKnot_curve, h, mul_div_cancel₀ _ hp]

/-- A replacement of the braid of a pure word by straight strands in the narrow box is one in the
wide box, up to isotopy. -/
theorem replacement_of_isReplacement (hm : 0 < m) {w : List (Fin (m - 1) × Bool)}
    (hw : strandPerm w = 1)
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsReplacement (braidBox m) (geometricBraid w)
      (geometricBraid ([] : List (Fin (m - 1) × Bool))) k₁ k₂) :
    Canon.BraidWord.Replacement w k₁.toPeriodOneKnot.type k₂.toPeriodOneKnot.type := by
  obtain ⟨h₁, h₂, hout⟩ := h
  have hperm : strandPerm w = strandPerm ([] : List (Fin (m - 1) × Bool)) := by
    rw [hw, strandPerm_nil]
  have hΓ := isBraidFamily_drawingHomotopy hw
  have hinj : ∀ u s, Injective fun k => drawingHomotopy w u k s := fun u s k k' h =>
    eq_of_mix_eq w (smoothTransition.nonneg u) (smoothTransition.le_one u) _ h
  have hemb : ∀ u, Vassiliev.IsEmbCurve
      (BoxFamily.curve k₂ ([] : List (Fin (m - 1) × Bool)) (drawingHomotopy w) u) := fun u =>
    BoxFamily.isEmbCurve_curve h₂ hΓ (mem_univ u) (hinj u)
  have hend : ∀ k s, drawingHomotopy w 1 k s = bumpStrand w k (w.length * s) := fun k s => by
    simp [drawingHomotopy]
  -- the knot with the braid drawn as in the proofs
  set C := fun u => (hemb u).link with hC
  have hCk : k₁.IsotopicB (C 1) := by
    refine (BoxFamily.isotopic_link_wordCurve h₁ h₂ hout hperm).trans
      ⟨C, fun i => ?_, Link.ext fun i t => ?_, rfl⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (BoxFamily.contDiff_curve h₂ hΓ).contMDiff
    · change BoxFamily.curve k₂ _ (drawingHomotopy w) 0 t = BoxFamily.wordCurve k₂ _ w t
      exact congrFun (BoxFamily.curve_congr fun k s => by simp [drawingHomotopy]) t
  have hCout : ∀ t, k₂ 0 t ∉ braidBox m → C 1 0 t = k₂ 0 t := fun t ht =>
    BoxFamily.curve_of_notMem hΓ 1 ht
  have hCmem : ∀ t, C 1 0 t ∈ braidBox m ↔ k₂ 0 t ∈ braidBox m := fun t =>
    BoxFamily.curve_mem_braidBox_iff h₂ hΓ (mem_univ _) t
  have hCbox : (C 1).carrier ∩ braidBox m = bumpBraid w := by
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨k, s, hs₀, hs₁, -, hc⟩ := BoxFamily.curve_of_mem h₂ (drawingHomotopy w) 1
        ((hCmem t).1 hb)
      exact ⟨k, s, hs₀, hs₁, by rw [← hend]; exact hc⟩
    · rintro ⟨k, s, hs₀, hs₁, rfl⟩
      obtain ⟨hx, hb⟩ := h₂.symm.subset (show (!₂[(k : ℝ), 0, 1 - s] : EuclideanSpace ℝ (Fin 3)) ∈
        geometricBraid ([] : List (Fin (m - 1) × Bool)) from ⟨k, s, hs₀, hs₁, by simp⟩)
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have e : k₂ 0 t 2 = 1 - s := by rw [ht]; simp
      have hc := BoxFamily.curve_of_eq_point (drawingHomotopy w) (1 : ℝ)
        (show k₂ 0 t = Traversal.point ([] : List (Fin (m - 1) × Bool)) k (1 - k₂ 0 t 2) by
          rw [e, sub_sub_cancel, ht]
          simp [Traversal.point])
      rw [e, sub_sub_cancel, hend] at hc
      rw [← hc]
      exact ⟨mem_iUnion.2 ⟨0, t, rfl⟩, (hCmem t).2 (ht ▸ hb)⟩
  obtain ⟨K, hK, hKw⟩ := exists_widen m (C 1)
  obtain ⟨K', hK', hKw'⟩ := exists_widen m k₂
  refine ⟨K.toPeriodOneKnot, K'.toPeriodOneKnot,
    Link.type_toPeriodOneKnot_eq_iff.2 (hCk.trans hK).symm,
    Link.type_toPeriodOneKnot_eq_iff.2 hK'.symm, range_inter_box hm hCbox hKw,
    range_inter_box hm (h₂.trans bumpBraid_nil.symm) hKw', ?_, fun s t hst hs => ?_⟩
  · have hcurve : ∀ t, k₂ 0 (2 * π * t) ∉ braidBox m →
        K.toPeriodOneKnot.curve t = K'.toPeriodOneKnot.curve t := fun t ht => by
      rw [Link.toPeriodOneKnot_curve, Link.toPeriodOneKnot_curve, hKw, hKw', hCout _ ht]
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      refine ⟨⟨t, (hcurve t fun hb => hx ?_).symm⟩, hx⟩
      rw [Link.toPeriodOneKnot_curve, hKw, widen_mem_box_iff hm, hCmem]
      exact hb
    · rintro ⟨⟨t, rfl⟩, hx⟩
      refine ⟨⟨t, hcurve t fun hb => hx ?_⟩, hx⟩
      rw [Link.toPeriodOneKnot_curve, hKw', widen_mem_box_iff hm]
      exact hb
  · rw [Link.toPeriodOneKnot_curve, hKw, widen_mem_box_iff hm, hCmem] at hs
    rw [Link.toPeriodOneKnot_curve, Link.toPeriodOneKnot_curve, hKw, hKw'] at hst
    have e := injective_widen m zero_le_one hst
    rw [hCout _ hs] at e
    obtain ⟨-, j, hj⟩ := k₂.injective e
    have hj' : s = t + j := by
      have hp : (2 * π) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp
      linear_combination hj
    have hopen : IsOpen {s : ℝ | k₂ 0 (2 * π * s) ∉ braidBox m} :=
      (Traversal.isClosed_braidBox m).isOpen_compl.preimage
        ((k₂.contDiff 0).continuous.comp (continuous_const.mul continuous_id))
    have hev : K.toPeriodOneKnot.curve =ᶠ[nhds s] K'.toPeriodOneKnot.curve := by
      filter_upwards [hopen.mem_nhds hs] with r hr
      rw [Link.toPeriodOneKnot_curve, Link.toPeriodOneKnot_curve, hKw, hKw', hCout _ hr]
    have hper : (fun r => K'.toPeriodOneKnot.curve (r + j)) = K'.toPeriodOneKnot.curve :=
      funext fun r => by
        rw [Link.toPeriodOneKnot_curve, Link.toPeriodOneKnot_curve]
        have := (K'.periodic 0).int_mul j (2 * π * r)
        rw [← this]
        ring_nf
    rw [hev.deriv_eq, hj', ← deriv_comp_add_const, hper]

/-- The move `M_n` of the proofs takes the type of one knot to the type of another exactly when the
official move `M_n` takes the first knot to the second. -/
theorem brunnianMove_iff {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    Canon.BrunnianMove n K₁.toPeriodOneKnot.type K₂.toPeriodOneKnot.type ↔
      IsGoussarovMove n K₁ K₂ := by
  refine ⟨of_brunnianMove, ?_⟩
  rintro ⟨k₁, k₂, e₁, e₂, h⟩
  have hw : strandPerm (brunnianWord n) = 1 := by
    have hp : BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈ PureBraidGroup (n + 2) :=
      Subgroup.lowerCentralSeries_antitone (PureBraidGroup (n + 2)) (Nat.zero_le n)
        (mk_brunnianWord_mem_gamma n)
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hp, inv_one]
  unfold Canon.BrunnianMove
  rw [← brunnianWord_eq, ← Link.type_toPeriodOneKnot_eq_iff.2 e₁,
    ← Link.type_toPeriodOneKnot_eq_iff.2 e₂]
  exact replacement_of_isReplacement (by omega) hw h

/-- The moves `M_n` of the proofs, between any two knot types, are the official moves `M_n` between
knots of these types. -/
theorem brunnianMove_iff_exists {n : ℕ} {k k' : Canon.KnotType} :
    Canon.BrunnianMove n k k' ↔
      ∃ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K₁.toPeriodOneKnot.type = k ∧ K₂.toPeriodOneKnot.type = k' ∧ IsGoussarovMove n K₁ K₂ := by
  constructor
  · induction k using Quotient.inductionOn with | h K => ?_
    induction k' using Quotient.inductionOn with | h K' => ?_
    obtain ⟨K₁, h₁, -⟩ := Link.exists_type_toPeriodOneKnot K
    obtain ⟨K₂, h₂, -⟩ := Link.exists_type_toPeriodOneKnot K'
    intro h
    exact ⟨K₁, K₂, h₁, h₂, brunnianMove_iff.1 (by rw [h₁, h₂]; exact h)⟩
  · rintro ⟨K₁, K₂, rfl, rfl, h⟩
    exact brunnianMove_iff.2 h

end Published2.Links.GoussarovMove
