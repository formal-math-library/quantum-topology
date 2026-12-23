/-
Every planar web is given by heights of bricks.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.HopRows
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Stacks
import Canon.Lemmas.Skein.Spider.PlaneGraph.PlaneDrawing

/-!
# Drawn webs are given by heights of bricks

A planar web in a strip is drawn layer by layer. Each layer is drawn by two rows of heights if its
strands are far enough from each other, and between the layers the strands are moved column by
column. So every planar web is given by heights on all bricks of the plane, up to a homeomorphism of
the plane that is explicit far below and above.

* `FoamCat.Sl2.IsDrawnBy`: the rows of heights draw the layers.
* `FoamCat.Sl2.IsDrawnBy.concat`, `FoamCat.Sl2.IsDrawnBy.hop`: a further layer, and a strand that
  moves.
* `FoamCat.Sl2.exists_isDrawnBy`: **every planar web is drawn by rows of heights.**
-/

open Set Jordan Skein Skein.WebDrawing Skein.PlanarWebSignature Function

namespace FoamCat.Sl2

variable {θ θ' η : ℝ ≃o ℝ} {φ ψ : ℂ ≃ₜ ℂ} {z : ℂ} {b : ℝ}

/-- The homeomorphism of the plane that carries vertical lines onto vertical lines and keeps
heights. -/
noncomputable def acrossLines (θ : ℝ ≃o ℝ) : ℂ ≃ₜ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    (θ.toHomeomorph.prodCongr (.refl ℝ))).trans Complex.equivRealProdCLM.toHomeomorph.symm

/-- The image of a point. -/
theorem acrossLines_apply (θ : ℝ ≃o ℝ) (z : ℂ) : acrossLines θ z = ⟨θ z.re, z.im⟩ := rfl

/-- The preimage of a point. -/
theorem acrossLines_symm_apply (θ : ℝ ≃o ℝ) (z : ℂ) :
    (acrossLines θ).symm z = ⟨θ.symm z.re, z.im⟩ := rfl

/-- If the homeomorphism is explicit above a line, then no other points are carried there. -/
theorem le_im_iff (h : ∀ z, b ≤ z.im → φ z = ⟨θ z.re, z.im⟩) : b ≤ (φ z).im ↔ b ≤ z.im := by
  refine ⟨fun h' => ?_, fun h' => by rwa [h z h']⟩
  have e : φ ⟨θ.symm (φ z).re, (φ z).im⟩ = φ z :=
    (h ⟨θ.symm (φ z).re, (φ z).im⟩ h').trans (Complex.ext (θ.apply_symm_apply _) rfl)
  rw [← φ.injective e]
  exact h'

/-- If the homeomorphism is explicit below a line, then no other points are carried there. -/
theorem im_le_iff (h : ∀ z, z.im ≤ b → φ z = ⟨θ z.re, z.im⟩) : (φ z).im ≤ b ↔ z.im ≤ b := by
  refine ⟨fun h' => ?_, fun h' => by rwa [h z h']⟩
  have e : φ ⟨θ.symm (φ z).re, (φ z).im⟩ = φ z :=
    (h ⟨θ.symm (φ z).re, (φ z).im⟩ h').trans (Complex.ext (θ.apply_symm_apply _) rfl)
  rw [← φ.injective e]
  exact h'

/-- The same without the line. -/
theorem lt_im_iff (h : ∀ z, b ≤ z.im → φ z = ⟨θ z.re, z.im⟩) : b < (φ z).im ↔ b < z.im := by
  refine ⟨fun h' => ?_, fun h' => by rwa [h z h'.le]⟩
  rwa [h z ((le_im_iff h).1 h'.le)] at h'

/-- The same without the line. -/
theorem im_lt_iff (h : ∀ z, z.im ≤ b → φ z = ⟨θ z.re, z.im⟩) : (φ z).im < b ↔ z.im < b := by
  refine ⟨fun h' => ?_, fun h' => by rwa [h z h'.le]⟩
  rwa [h z ((im_le_iff h).1 h'.le)] at h'

/-- Two homeomorphisms that agree on a line are joined. -/
theorem exists_glue (hφ : ∀ z, b ≤ z.im → φ z = ⟨θ z.re, z.im⟩)
    (hψ : ∀ z, z.im ≤ b → ψ z = ⟨θ z.re, z.im⟩) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ z, z.im ≤ b → χ z = φ z) ∧ ∀ z, b ≤ z.im → χ z = ψ z := by
  refine ⟨φ.trans ((acrossLines θ).symm.trans ψ), fun z hz => ?_, fun z hz => ?_⟩
  · have h : (φ z).im ≤ b := by
      by_contra! h
      have := (le_im_iff hφ).1 h.le
      rw [hφ z this] at h
      exact h.not_ge hz
    obtain ⟨w, hw⟩ := (acrossLines θ).surjective (φ z)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← hw, Homeomorph.symm_apply_apply,
      hψ w (by rwa [← hw, acrossLines_apply] at h), acrossLines_apply]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hφ z hz, ← acrossLines_apply,
      Homeomorph.symm_apply_apply]

/-- A homeomorphism that is explicit above the real line moves down by two and is continued. -/
theorem exists_continuation (hφ : ∀ z, 0 ≤ z.im → φ z = ⟨θ z.re, z.im⟩)
    (hψ : ∀ z, z.im ≤ -2 → ψ z = ⟨θ z.re, z.im⟩) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ z, z.im ≤ -2 → ∃ w, φ ⟨z.re, z.im + 2⟩ = w ∧ χ z = ⟨w.re, w.im - 2⟩) ∧
      ∀ z, -2 ≤ z.im → χ z = ψ z := by
  have e (z : ℂ) : z + 2 * Complex.I = ⟨z.re, z.im + 2⟩ := Complex.ext (by simp) (by simp)
  obtain ⟨χ, h₁, h₂⟩ := exists_glue (b := -2) (φ := (Homeomorph.addRight (2 * Complex.I)).trans
    (φ.trans (Homeomorph.addRight (-(2 * Complex.I))))) (fun z hz => by
      have := hφ ⟨z.re, z.im + 2⟩ (by simp only; linarith)
      apply Complex.ext <;> simp [e, this]) hψ
  refine ⟨χ, fun z hz => ⟨_, rfl, ?_⟩, h₂⟩
  rw [h₁ z hz]
  apply Complex.ext <;> simp [e, sub_eq_add_neg]

variable {s t : List webSignature.Colour} {d : List webSignature.Layer} {x : webSignature.Layer}
  {Y X X' : ℤ → ℤ} {W : ℤ → ℤ → ℤ}

/-- **The rows `W` of heights draw the layers `d`** from the word `s` to the word `t`, with the ends
at the positions `Y` below and `X` above: the homeomorphism `φ` of the plane carries the web given
by the heights onto the drawing, with its vertices, labels and directions. -/
structure IsDrawnBy (s t : List webSignature.Colour) (d : List webSignature.Layer) (Y X : ℤ → ℤ)
    (η θ : ℝ ≃o ℝ) (W : ℤ → ℤ → ℤ) (φ : ℂ ≃ₜ ℂ) : Prop where
  /-- The edges are labelled at most `2`. -/
  isClose : ∀ N, IsClose (W N) (W (N + 1))
  /-- The upper ends. -/
  top : ∀ N, 0 ≤ N → W N = level X (wordLabels t)
  /-- The lower ends. -/
  bottom : ∃ R : ℤ, ∀ N ≤ R, W N = level Y (wordLabels s)
  /-- The homeomorphism at the upper ends. -/
  of_ge : ∀ z, 0 ≤ z.im → φ z = ⟨θ z.re, z.im⟩
  /-- The homeomorphism at the lower ends. -/
  of_le : ∃ b c : ℝ, ∀ z, z.im ≤ b → φ z = ⟨η z.re, z.im + c⟩
  /-- The edges correspond. -/
  mem_iff : ∀ z, φ z ∈ planeDrawing s t d ↔ z ∈ rowsPicture W
  /-- The vertices correspond. -/
  mem_nodes_iff : ∀ z, φ z ∈ nodes d ↔ z ∈ rowsNodes W
  /-- A line between two layers, or across the lower ends, is the image of a line that crosses a row
  of bricks, from left to right, and what is above it stays above it. The heights on this row are
  given by the labels of the strands that cross the line. -/
  line : ∀ j < (d.length : ℤ), ∃ N < 0, ∃ (Z : ℤ → ℤ) (ζ : ℝ ≃o ℝ), StrictMono Z ∧
    (∀ k : ℤ, ζ (Z k) = k) ∧ W N = level Z (wordLabels (levelWord s d j.toNat)) ∧
    ∀ z, ((2 * N : ℝ) ≤ z.im ↔ 2 * (j - d.length : ℝ) ≤ (φ z).im) ∧
      (z.im = 2 * N → φ z = ⟨ζ z.re, 2 * (j - d.length)⟩)

/-- A row that is repeated is close to itself. -/
theorem isClose_self (hX : StrictMono X) {t : List webSignature.Colour} :
    IsClose (level X (wordLabels t)) (level X (wordLabels t)) := by
  refine ⟨by simp, fun i => ?_⟩
  have := natAbs_level_sub_le hX (natAbs_wordLabels_le (s := t)) i
  exact ⟨this, by simp, this⟩

/-- The uprights of a row are carried to the ends. -/
theorem exists_ne_iff (hX : StrictMono X) (hθ : ∀ k : ℤ, θ (X k) = k)
    {t : List webSignature.Colour} {x : ℝ} :
    (∃ i : ℤ, x = i ∧ level X (wordLabels t) (i - 1) ≠ level X (wordLabels t) i) ↔
      ∃ k < t.length, θ x = (k : ℕ) := by
  simp only [level_ne_iff hX wordLabels_ne_zero, length_wordLabels]
  constructor
  · rintro ⟨_, rfl, k, hk, rfl⟩
    exact ⟨k, hk, by exact_mod_cast hθ k⟩
  · rintro ⟨k, hk, e⟩
    refine ⟨_, θ.injective (e.trans ?_), k, hk, rfl⟩
    exact_mod_cast (hθ k).symm

/-- Without layers there are only straight strands. -/
theorem isDrawnBy_nil (hX : StrictMono X) (hθ : ∀ k : ℤ, θ (X k) = k) :
    IsDrawnBy t t [] X X θ θ (fun _ => level X (wordLabels t)) (acrossLines θ) where
  isClose _ := isClose_self hX
  top _ _ := rfl
  bottom := ⟨0, fun _ _ => rfl⟩
  of_ge _ _ := rfl
  of_le := ⟨0, 0, fun z _ => by rw [add_zero]; rfl⟩
  mem_iff z := by
    rw [mem_rowsPicture_const, exists_ne_iff hX hθ, acrossLines_apply]
    simp only [planeDrawing, drawing_nil, mem_ofPred_eq, mem_empty_iff_false, false_or,
      List.length_nil, Nat.cast_zero, mul_zero, neg_zero, ← or_and_right]
    exact and_iff_right (le_total _ _)
  mem_nodes_iff z := by
    refine iff_of_false (by simp) ?_
    rintro ⟨N, hN⟩
    rwa [rowNodes_self] at hN
  line j hj := by
    rw [List.length_nil, Nat.cast_zero] at hj
    refine ⟨j, hj, X, θ, hX, hθ, ?_, fun z => ?_⟩
    · rw [Int.toNat_of_nonpos hj.le]
      rfl
    · rw [acrossLines_apply, List.length_nil, Nat.cast_zero, sub_zero]
      exact ⟨.rfl, fun h => Complex.ext rfl h⟩

/-- The vertices of a drawing with a further layer. -/
theorem mem_nodes_concat : z ∈ nodes (d ++ [x]) ↔
    (⟨z.re, z.im + 2⟩ : ℂ) ∈ nodes d ∨ (∃ v, x.2.1 = .vertex v) ∧ z = piecePoint x := by
  rw [nodes_concat, mem_union, mem_shift_iff, show z + 2 * Complex.I = ⟨z.re, z.im + 2⟩ from
    Complex.ext (by simp) (by simp)]
  rfl

/-- The vertices of a drawing are below the real line. -/
theorem im_neg_of_mem_nodes (hz : z ∈ nodes d) : z.im < 0 := by
  induction d using List.reverseRecOn generalizing z with
  | nil => simp at hz
  | append_singleton d x ih =>
    rcases mem_nodes_concat.1 hz with h | ⟨-, rfl⟩
    · have := ih h
      simp only at this
      linarith
    · simp [piecePoint]

/-- The words between the layers below. -/
theorem levelWord_concat {j : ℕ} (hj : j ≤ d.length) :
    levelWord s (d ++ [x]) j = levelWord s d j := by
  obtain - | j := j
  · rfl
  · rw [levelWord, levelWord, List.getElem?_append_left (by omega)]

/-- **A further layer.** -/
theorem IsDrawnBy.concat (hd : webSignature.IsWeb s (x.1 ++ x.2.1.dom ++ x.2.2) d)
    (h : IsDrawnBy s (x.1 ++ x.2.1.dom ++ x.2.2) d Y (spread x.1.length x.2.1.dom.length) η θ W φ)
    (hθ : ∀ k : ℤ, θ (spread x.1.length x.2.1.dom.length k) = k)
    (hθ' : ∀ k : ℤ, θ' (spread x.1.length x.2.1.cod.length k) = k) :
    ∃ χ, IsDrawnBy s (x.1 ++ x.2.1.cod ++ x.2.2) (d ++ [x]) Y (spread x.1.length x.2.1.cod.length)
      η θ' (addRow W (level (spread x.1.length x.2.1.cod.length)
        (wordLabels (x.1 ++ x.2.1.cod ++ x.2.2)))) χ := by
  have hX := strictMono_spread x.1.length (length_legs_le x.2.1).1
  have hX' := strictMono_spread x.1.length (length_legs_le x.2.1).2
  have hd' : webSignature.IsWeb s (x.1 ++ x.2.1.cod ++ x.2.2) (d ++ [x]) :=
    hd.append ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_layer x hθ hθ'
  obtain ⟨χ, h₁, h₂⟩ := exists_continuation h.of_ge hψ.low
  have h₃ (z : ℂ) (hz : 0 ≤ z.im) : χ z = ⟨θ' z.re, z.im⟩ := by
    rw [h₂ z (by linarith), hψ.high z hz]
  refine ⟨χ, fun N => ?_, fun N hN => addRow_of_nonneg hN, ?_, h₃, ?_, fun z => ?_, fun z => ?_, ?_⟩
  · rcases lt_trichotomy N (-1) with hN | rfl | hN
    · rw [addRow_of_neg (by omega), addRow_of_neg (by omega)]
      exact h.isClose _
    · rw [addRow_of_neg (by omega), addRow_of_nonneg (by omega), h.top _ (by omega)]
      exact isClose_layer x
    · rw [addRow_of_nonneg (by omega), addRow_of_nonneg (by omega)]
      exact isClose_self hX'
  · obtain ⟨R, hR⟩ := h.bottom
    refine ⟨min R 0 - 1, fun N hN => ?_⟩
    rw [addRow_of_neg (by omega), hR _ (by omega)]
  · obtain ⟨b, c, hbc⟩ := h.of_le
    refine ⟨min b 0 - 2, c, fun z hz => ?_⟩
    have hb := min_le_left b 0
    have h0 := min_le_right b 0
    obtain ⟨w, rfl, e⟩ := h₁ z (by linarith)
    rw [e, hbc _ (by simp only; linarith)]
    exact Complex.ext rfl (by simp only; ring)
  · rcases le_total z.im (-2) with hz | hz
    · obtain ⟨w, hw, e⟩ := h₁ z hz
      have hw' : w.im ≤ 0 := by
        rw [← hw, ← not_lt, lt_im_iff h.of_ge]
        simp only
        linarith
      rw [(mem_addRow_of_le hz).1, ← h.mem_iff, hw, e,
        mem_planeDrawing_concat_of_le (by simp only; linarith)]
      simp
    rcases le_total z.im 0 with hz' | hz'
    · have h₄ : (ψ z).im ∈ Icc (-2 : ℝ) 0 := by
        constructor
        · rwa [← not_lt, im_lt_iff hψ.low, not_lt]
        · rwa [← not_lt, lt_im_iff hψ.high, not_lt]
      rw [h₂ z hz, mem_planeDrawing_concat hd h₄, (mem_addRow h.top ⟨hz, hz'⟩).1, ← hψ.image,
        ψ.injective.mem_set_image]
    · rw [mem_rowsPicture_of_const (fun N => addRow_of_nonneg) (by linarith), exists_ne_iff hX' hθ',
        h₃ z hz', mem_planeDrawing_of_ge (z := ⟨θ' z.re, z.im⟩) hd' hz']
  · rcases le_total z.im (-2) with hz | hz
    · obtain ⟨w, hw, e⟩ := h₁ z hz
      have hw' : w.im ≤ 0 := by
        rw [← hw, ← not_lt, lt_im_iff h.of_ge]
        simp only
        linarith
      rw [(mem_addRow_of_le hz).2, ← h.mem_nodes_iff, hw, e, mem_nodes_concat, or_iff_left]
      · simp
      · rintro ⟨-, h'⟩
        have := congrArg Complex.im h'
        simp [piecePoint] at this
        linarith
    rcases le_total z.im 0 with hz' | hz'
    · have h₄ : -2 ≤ (ψ z).im := by rwa [← not_lt, im_lt_iff hψ.low, not_lt]
      rw [h₂ z hz, mem_nodes_concat, (mem_addRow h.top ⟨hz, hz'⟩).2, or_iff_right,
        ← ψ.injective.mem_set_image (s := rowNodes _ _), hψ.image_nodes]
      · rfl
      · intro h'
        have := im_neg_of_mem_nodes h'
        simp only at this
        linarith
    · refine iff_of_false (fun h' => ?_)
        (notMem_rowsNodes (fun N => addRow_of_nonneg) (by linarith))
      have := im_neg_of_mem_nodes h'
      rw [h₃ z hz'] at this
      exact this.not_ge hz'
  · intro j hj
    rw [List.length_append, List.length_singleton] at hj ⊢
    have h₄ (z : ℂ) (hz : -2 ≤ z.im) : -2 ≤ (χ z).im := by
      rwa [h₂ z hz, ← not_lt, im_lt_iff hψ.low, not_lt]
    obtain hj | rfl : j < d.length ∨ j = d.length := by omega
    · obtain ⟨N, hN, Z, ζ, hZ, hζ, hW, hl⟩ := h.line j hj
      refine ⟨N - 1, by omega, Z, ζ, hZ, hζ, ?_, fun z => ?_⟩
      · rw [addRow_of_neg (by omega), sub_add_cancel, hW, levelWord_concat (by omega)]
      have hN' : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hN
      have hj' : (j : ℝ) + 1 ≤ d.length := by exact_mod_cast hj
      push_cast
      rcases le_total z.im (-2) with hz | hz
      · obtain ⟨w, hw, e⟩ := h₁ z hz
        obtain ⟨h₅, h₆⟩ := hl ⟨z.re, z.im + 2⟩
        rw [hw] at h₅ h₆
        simp only at h₅ h₆
        rw [e]
        refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_⟩
        · linarith [h₅.1 (by linarith)]
        · linarith [h₅.2 (by simp only at h'; linarith)]
        · rw [h₆ (by linarith)]
          exact Complex.ext rfl (by simp only; ring)
      · have := h₄ z hz
        exact ⟨iff_of_true (by linarith) (by linarith), fun h' => by linarith⟩
    · refine ⟨-1, by omega, _, θ, hX, hθ, ?_, fun z => ?_⟩
      · rw [addRow_of_neg (by omega), h.top _ (by omega), Int.toNat_natCast,
          levelWord_eq hd' (x := x) (by simp)]
      have e₀ : 2 * (((d.length : ℤ) : ℝ) - (d.length + 1 : ℕ)) = -2 := by
        push_cast
        ring
      rw [e₀]
      push_cast
      rw [mul_neg_one]
      rcases le_or_gt (-2) z.im with hz | hz
      · refine ⟨iff_of_true hz (h₄ z hz), fun h' => ?_⟩
        obtain ⟨w, rfl, e⟩ := h₁ z h'.le
        rw [e, h.of_ge _ (by simp only; linarith)]
        exact Complex.ext rfl (by simp only; linarith)
      · refine ⟨iff_of_false hz.not_ge fun h' => ?_, fun h' => absurd h' hz.ne⟩
        obtain ⟨w, rfl, e⟩ := h₁ z hz.le
        rw [e] at h'
        have := (le_im_iff h.of_ge (z := ⟨z.re, z.im + 2⟩)).1 (by simp only at h'; linarith)
        simp only at this
        linarith

/-- A strip above which and below which nothing changes, but for a shift, is squeezed. -/
theorem exists_squeeze : ∃ κ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → κ z = z) ∧
    (∀ z, z.im ≤ -9 / 4 → κ z = ⟨z.re, z.im + 2⟩) ∧
      ∀ z, (κ z).re = z.re ∧ (-9 / 4 ≤ z.im → -1 / 4 ≤ (κ z).im) := by
  let f (y : ℝ) : ℝ := max y (min (y + 2) (y / 9))
  have hf : StrictMono f := fun y y' h => by
    simp only [f]
    refine max_lt_max h (min_lt_min ?_ ?_) <;> linarith
  have hf' : Function.Surjective f := by
    refine Continuous.surjective (by fun_prop) ?_ ?_
    · exact Filter.tendsto_atTop_mono (fun y => le_max_left _ _) Filter.tendsto_id
    · refine Filter.tendsto_atBot_mono (fun y => max_le ?_ (min_le_left _ _))
        (Filter.tendsto_atBot_add_const_right _ 2 Filter.tendsto_id)
      simp
  let σ := StrictMono.orderIsoOfSurjective f hf hf'
  refine ⟨(Complex.equivRealProdCLM.toHomeomorph.trans ((Homeomorph.refl ℝ).prodCongr
    σ.toHomeomorph)).trans Complex.equivRealProdCLM.toHomeomorph.symm, fun z hz => ?_,
    fun z hz => ?_, fun z => ⟨rfl, fun hz => ?_⟩⟩
  · refine Complex.ext rfl (show f z.im = z.im from max_eq_left ?_)
    exact (min_le_right _ _).trans (by linarith)
  · refine Complex.ext rfl (show f z.im = z.im + 2 from ?_)
    simp only [f]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · change _ ≤ f z.im
    exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)

/-- **A strand moves by one column.** -/
theorem IsDrawnBy.hop (h : IsDrawnBy s t d Y X η θ W φ)
    (hX : IsHop t.length X X') (hθ : ∀ k : ℤ, θ (X k) = k) (hθ' : ∀ k : ℤ, θ' (X' k) = k) :
    ∃ χ, IsDrawnBy s t d Y X' η θ' (addRow W (level X' (wordLabels t))) χ := by
  rw [← length_wordLabels] at hX
  obtain ⟨ψ, hψ⟩ := hX.exists_draws wordLabels_ne_zero hθ hθ'
  obtain ⟨κ, hκ₀, hκ₁, hκ₂⟩ := exists_squeeze
  -- the strands are made straight, and the new row is squeezed
  have h₁ (z : ℂ) (hz : 0 ≤ z.im) : φ (κ ((acrossLines θ).symm (ψ z))) = ⟨θ' z.re, z.im⟩ := by
    rw [hψ.high z hz, acrossLines_symm_apply, hκ₀ ⟨θ.symm (θ' z.re), z.im⟩ hz,
      h.of_ge ⟨θ.symm (θ' z.re), z.im⟩ hz]
    simp
  have h₂ (z : ℂ) (hz : z.im ≤ -2) : (acrossLines θ).symm (ψ z) = z := by
    rw [hψ.low z hz, acrossLines_symm_apply]
    simp
  have h₀ (z : ℂ) (hz : -2 ≤ z.im) : -2 ≤ (ψ z).im := by rwa [← not_lt, im_lt_iff hψ.low, not_lt]
  have h₃ (w : ℂ) : κ w ∈ rowsPicture W ↔ (⟨w.re, w.im + 2⟩ : ℂ) ∈ rowsPicture W := by
    rcases le_total w.im (-9 / 4) with hw | hw
    · rw [hκ₁ w hw]
    · have := (hκ₂ w).2 hw
      rw [mem_rowsPicture_of_const h.top (by linarith), mem_rowsPicture_of_const h.top (by
        simp only
        linarith), (hκ₂ w).1]
  have h₄ (w : ℂ) : κ w ∈ rowsNodes W ↔ (⟨w.re, w.im + 2⟩ : ℂ) ∈ rowsNodes W := by
    rcases le_total w.im (-9 / 4) with hw | hw
    · rw [hκ₁ w hw]
    · have := (hκ₂ w).2 hw
      exact iff_of_false (notMem_rowsNodes h.top (by linarith)) (notMem_rowsNodes h.top (by
        simp only
        linarith))
  refine ⟨ψ.trans ((acrossLines θ).symm.trans (κ.trans φ)), fun N => ?_,
    fun N hN => addRow_of_nonneg hN, ?_, h₁, ?_, fun z => ?_, fun z => ?_, fun j hj => ?_⟩
  · rcases lt_trichotomy N (-1) with hN | rfl | hN
    · rw [addRow_of_neg (by omega), addRow_of_neg (by omega)]
      exact h.isClose _
    · rw [addRow_of_neg (by omega), addRow_of_nonneg (by omega), h.top _ (by omega)]
      exact hX.isClose natAbs_wordLabels_le
    · rw [addRow_of_nonneg (by omega), addRow_of_nonneg (by omega)]
      exact isClose_self hX.2.1
  · obtain ⟨R, hR⟩ := h.bottom
    refine ⟨min R 0 - 1, fun N hN => ?_⟩
    rw [addRow_of_neg (by omega), hR _ (by omega)]
  · obtain ⟨b, c, hbc⟩ := h.of_le
    refine ⟨min b 0 - 3, c + 2, fun z hz => ?_⟩
    have hb := min_le_left b 0
    have h0 := min_le_right b 0
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h₂ z (by linarith), Homeomorph.trans_apply,
      hκ₁ z (by linarith), hbc _ (by simp only; linarith)]
    exact Complex.ext rfl (by simp only; ring)
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply, h.mem_iff, h₃]
    rcases le_total z.im (-2) with hz | hz
    · rw [h₂ z hz, (mem_addRow_of_le hz).1]
    have h₅ := h₀ z hz
    rw [mem_rowsPicture_of_const h.top (by rw [acrossLines_symm_apply]; simp only; linarith),
      exists_ne_iff hX.1 hθ, acrossLines_symm_apply, OrderIso.apply_symm_apply]
    rcases le_total z.im 0 with hz' | hz'
    · rw [(mem_addRow h.top ⟨hz, hz'⟩).1, ← ψ.injective.mem_set_image, hψ.image, length_wordLabels]
      exact (and_iff_right ⟨h₅, by rwa [← not_lt, lt_im_iff hψ.high, not_lt]⟩).symm
    · rw [mem_rowsPicture_of_const (fun N => addRow_of_nonneg) (by linarith),
        exists_ne_iff hX.2.1 hθ', hψ.high z hz']
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply, h.mem_nodes_iff, h₄]
    rcases le_total z.im (-2) with hz | hz
    · rw [h₂ z hz, (mem_addRow_of_le hz).2]
    have h₅ := h₀ z hz
    refine iff_of_false (notMem_rowsNodes h.top (by
      rw [acrossLines_symm_apply]
      simp only
      linarith)) ?_
    rcases le_total z.im 0 with hz' | hz'
    · rw [(mem_addRow h.top ⟨hz, hz'⟩).2, ← ψ.injective.mem_set_image, hψ.image_nodes]
      exact notMem_empty _
    · exact notMem_rowsNodes (fun N => addRow_of_nonneg) (by linarith)
  · obtain ⟨N, hN, Z, ζ, hZ, hζ, hW, hl⟩ := h.line j hj
    refine ⟨N - 1, by omega, Z, ζ, hZ, hζ, ?_, fun z => ?_⟩
    · rw [addRow_of_neg (by omega), sub_add_cancel, hW]
    have hN' : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hN
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply]
    push_cast
    rcases le_total z.im (-9 / 4) with hz | hz
    · rw [h₂ z (by linarith), hκ₁ z hz]
      obtain ⟨h₅, h₆⟩ := hl ⟨z.re, z.im + 2⟩
      simp only at h₅ h₆
      refine ⟨Iff.trans ?_ h₅, fun h' => h₆ (by linarith)⟩
      constructor <;> intro <;> linarith
    · have h₅ : -9 / 4 ≤ ((acrossLines θ).symm (ψ z)).im := by
        rcases le_total z.im (-2) with hz' | hz'
        · rwa [h₂ z hz']
        · have := h₀ z hz'
          rw [acrossLines_symm_apply]
          simp only
          linarith
      have h₆ := (hκ₂ _).2 h₅
      exact ⟨iff_of_true (by linarith) ((hl _).1.1 (by linarith)), fun h' => by linarith⟩

/-- The strands above a drawing move to any other positions. -/
theorem IsDrawnBy.exists_of_strictMono (h : IsDrawnBy s t d Y X η θ W φ) (hX : StrictMono X)
    (hθ : ∀ k : ℤ, θ (X k) = k) (hX' : StrictMono X') (hθ' : ∀ k : ℤ, θ' (X' k) = k) :
    ∃ W φ, IsDrawnBy s t d Y X' η θ' W φ := by
  have key : ∃ (ζ : ℝ ≃o ℝ) (W : ℤ → ℤ → ℤ) (φ : ℂ ≃ₜ ℂ), (∀ k : ℤ, ζ (X' k) = k) ∧
      IsDrawnBy s t d Y X' η ζ W φ := by
    have hR := reflTransGen_isHop (n := t.length) hX hX'
    clear hX' hθ'
    induction hR with
    | refl => exact ⟨θ, W, φ, hθ, h⟩
    | tail _ hZ ih =>
      obtain ⟨ζ, W, φ, hζ, h'⟩ := ih
      obtain ⟨ζ', hζ'⟩ := exists_orderIso hZ.2.1
      obtain ⟨χ, hχ⟩ := h'.hop hZ hζ hζ'
      exact ⟨ζ', _, χ, hζ', hχ⟩
  obtain ⟨ζ, W, φ, hζ, h'⟩ := key
  obtain ⟨χ, hχ⟩ := h'.hop ⟨hX', hX', .inl fun _ _ _ => rfl⟩ hζ hθ'
  exact ⟨_, χ, hχ⟩

/-- **Every planar web is drawn by rows of heights.** -/
theorem exists_isDrawnBy (d : webSignature.Web s t) (hY : StrictMono Y) (hX : StrictMono X)
    (hη : ∀ k : ℤ, η (Y k) = k) (hθ : ∀ k : ℤ, θ (X k) = k) :
    ∃ W φ, IsDrawnBy s t d.1 Y X η θ W φ := by
  obtain ⟨d, hd⟩ := d
  induction d using List.reverseRecOn generalizing t X θ with
  | nil =>
    obtain rfl : s = t := hd
    exact (isDrawnBy_nil hY hη).exists_of_strictMono hY hη hX hθ
  | append_singleton d x ih =>
    obtain ⟨hd', rfl⟩ := isWeb_concat hd
    have hm := strictMono_spread x.1.length (length_legs_le x.2.1).1
    have hn := strictMono_spread x.1.length (length_legs_le x.2.1).2
    obtain ⟨ζ, hζ⟩ := exists_orderIso hm
    obtain ⟨ζ', hζ'⟩ := exists_orderIso hn
    obtain ⟨W, φ, h⟩ := ih hm hζ hd'
    obtain ⟨χ, hχ⟩ := h.concat hd' hζ hζ'
    exact hχ.exists_of_strictMono hn hζ' hX hθ

end FoamCat.Sl2
