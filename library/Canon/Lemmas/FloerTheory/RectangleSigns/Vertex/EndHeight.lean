/-
The sign of the gluing at an infinite end does not depend on the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndHeightPath
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSignExists
import Canon.Lemmas.FloerTheory.RectangleSigns.PushAppend

/-!
# The sign of the gluing at all heights

For orientations that moves respect, the gluing at an infinite end has one sign at all heights.  A
move that fixes the late and early times carries blocks of the pieces to blocks, so the value of a
configuration at one height is that of the configuration read at the least height, where it agrees
with the value of any other.

## Main results

* `FloerTheory.RectangleSigns.exists_moved_block_main`,
  `FloerTheory.RectangleSigns.exists_moved_block_strip`: moved blocks.
* `FloerTheory.RectangleSigns.exists_isVertexSign_heights`: one sign for all heights.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H R : ℝ} {g : ℝ → ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H} {σ : ℤˣ}

section Blocks

variable {m n : ℕ}

/-- **Moved borders of the punctured strip have moved blocks.** -/
theorem exists_moved_block_main (hg : IsHeightMove h H g) (ψ : Fin m → RectangleE d H)
    {x : Fin n → ℝ × ℝ} (hx : ∀ i, x i ∈ puncturedStrip ({0, H} : Finset ℝ))
    (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (T : ℝ), L ≤ T → ∀ (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T) (hF' : IsFarBelow ({0, H} : Finset ℝ) T),
      ∃ Ψ QG ℓG ℓG',
        (endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF').IsBorderBlock
          (pointRealisation d (isSpaced_pair hH) two_lt_four four_ne_top)
          (pointRealisation d (isSpaced_pair hH) two_lt_four four_ne_top) ψ
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) Ψ QG ℓG δ ∧
        (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (fun j => moveFields hg hh hH (ψ j))
          (fun i => (a i).comp
            (pointEval two_lt_four four_ne_top (movePoint (Function.invFun g) (x i))))
          (fun j => moveFields hg hh hH (Ψ j))
          (fun u => QG ((moveSections hg hh hH).symm u)) ℓG' δ := by
  have hx' : ∀ i, movePoint (Function.invFun g) (x i) ∈ puncturedStrip ({0, h} : Finset ℝ) :=
    fun i => hg.inverse.mapsTo_puncturedStrip (hx i)
  obtain ⟨b, hb, L, hL⟩ :=
    exists_isBlock_main (hC := isSpaced_pair hH) two_lt_four four_ne_top ψ hx a hδ
  obtain ⟨b', hb', L', hL'⟩ := exists_isBlock_main (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (fun j => moveFields hg hh hH (ψ j)) hx' a hδ
  choose M hM using fun j =>
    exists_norm_cutE_main_sub_le (hC := isSpaced_pair hH) four_ne_top (ψ j) hb
  choose M' hM' using fun j =>
    exists_norm_cutE_main_sub_le (hC := isSpaced_pair hh) four_ne_top
      (moveFields hg hh hH (ψ j)) hb'
  refine ⟨max (max L L') (∑ j, (|M j| + |M' j|)), fun σ T hl hT hF hF' => ?_⟩
  simp only [max_le_iff] at hl
  have hj : ∀ j, M j ≤ T ∧ M' j ≤ T := fun j => by
    have := Finset.single_le_sum (f := fun j => |M j| + |M' j|) (fun j _ => by positivity)
      (Finset.mem_univ j)
    constructor <;> linarith [le_abs_self (M j), le_abs_self (M' j), abs_nonneg (M j),
      abs_nonneg (M' j), hl.2]
  refine ⟨ψ, fun u i => a i (rep u (x i)), fun i => (a i).comp (pointEval two_lt_four four_ne_top
      (x i)), fun i => (a i).comp
        (pointEval two_lt_four four_ne_top (movePoint (Function.invFun g) (x i))),
    ⟨fun j => trivial, fun j => trivial, fun i => ⟨x i, hx i, a i, rfl⟩, fun i u => rfl,
      hL σ T T hl.1.1 le_rfl hT hF' _ fun j => hM j σ T T (hj j).1 le_rfl hT hF'⟩,
    ⟨fun j => trivial, fun j => trivial, fun i => ⟨_, hx' i, a i, ?_⟩, fun i u => ?_,
      hL' σ T T hl.1.2 le_rfl hT hF _ fun j => hM' j σ T T (hj j).2 le_rfl hT hF⟩⟩
  · funext u
    simp only [rep_moveSections_symm]
  · exact congrArg (a i) (congrFun (rep_moveSections_symm (hg := hg) (hh := hh) (hH := hH) _) _)

/-- **Moved borders of the strip have moved blocks.** -/
theorem exists_moved_block_strip (hg : IsHeightMove h H g) (hfix : ∀ t, R ≤ |t| → g t = t)
    {ψ : Fin m → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ψ j ∈ targetSubmodule d) {y : Fin n → ℝ × ℝ}
    (hy : ∀ i, y i ∈ strip) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (T : ℝ), L ≤ T → ∀ (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T) (hF' : IsFarBelow ({0, H} : Finset ℝ) T),
      ∃ Ψ QG ℓG ℓG',
        (endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF').swap.IsBorderBlock (stripSpaces d)
          (pointRealisation d (isSpaced_pair hH) two_lt_four four_ne_top) ψ
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (y i))) Ψ QG ℓG δ ∧
        (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) ψ
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (y i)))
          (fun j => moveFields hg hh hH (Ψ j))
          (fun u => QG ((moveSections hg hh hH).symm u)) ℓG' δ := by
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_strip (hC := isSpaced_pair hH) two_lt_four four_ne_top
    (fun j => (stripSpaces d).tgt ⟨ψ j, hψ j⟩) hy a hδ
  obtain ⟨b', hb', L', hL'⟩ := exists_isBlock_strip (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (fun j => (stripSpaces d).tgt ⟨ψ j, hψ j⟩) hy a hδ
  refine ⟨max (max L L') (4 * (∑ i, |(y i).2|) + 4 * |R| + 1), fun σ T hl hT hF hF' => ?_⟩
  simp only [max_le_iff] at hl
  have hs : 0 ≤ ∑ i, |(y i).2| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hyT : ∀ i, |(y i).2| ≤ T / 4 := fun i => by
    linarith [Finset.single_le_sum (f := fun i => |(y i).2|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i), hl.2, abs_nonneg R]
  have hRT : 4 * R < T := by linarith [hl.2, le_abs_self R]
  have hz' : ∀ i, ((y i).1, (y i).2 + sideShift σ T) ∈ puncturedStrip ({0, H} : Finset ℝ) :=
    fun i => (moved_mem_puncturedStrip le_rfl hT hF' (hy i) (hyT i)).1
  have hz : ∀ i, ((y i).1, (y i).2 + sideShift σ T) ∈ puncturedStrip ({0, h} : Finset ℝ) :=
    fun i => (moved_mem_puncturedStrip le_rfl hT hF (hy i) (hyT i)).1
  have hinv : ∀ i, movePoint (Function.invFun g) ((y i).1, (y i).2 + sideShift σ T) =
      ((y i).1, (y i).2 + sideShift σ T) := fun i => by
    have hge : R ≤ |(y i).2 + sideShift σ T| := by
      have h1 : |sideShift σ T| = 2 * T := by
        rw [sideShift, abs_mul, abs_coe_units, one_mul, abs_of_pos (by linarith)]
      have h2 := abs_sub_abs_le_abs_sub (sideShift σ T) (-(y i).2)
      rw [sub_neg_eq_add, abs_neg, h1, add_comm] at h2
      linarith [hyT i]
    refine Prod.ext rfl ?_
    conv_lhs => simp only [movePoint]; rw [← hfix _ hge]
    exact hg.invFun_apply _
  have he : ∀ v, moveFields hg hh hH
      ((endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF').cutE' v) =
        (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).cutE' v :=
    (endPatching_move (d := d) (hh := hh) (hH := hH) (σ := σ) hg hfix hRT le_rfl hT hF
      hF').2.2.2.2.2.1
  refine ⟨fun j => (endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF').cutE'
      ((stripSpaces d).tgt ⟨ψ j, hψ j⟩),
    fun u i => a i (rep u ((y i).1, (y i).2 + sideShift σ T)),
    fun i => (a i).comp (pointEval two_lt_four four_ne_top ((y i).1, (y i).2 + sideShift σ T)),
    fun i => (a i).comp (pointEval two_lt_four four_ne_top ((y i).1, (y i).2 + sideShift σ T)),
    ⟨hψ, fun j => trivial, fun i => ⟨_, hz' i, a i, rfl⟩, fun i u => rfl,
      hL σ T T hl.1.1 le_rfl hT hF' _
        fun j => le_of_eq_of_le (norm_eq_zero.2 (sub_self _)) hb.le⟩,
    ⟨hψ, fun j => trivial, fun i => ⟨_, hz i, a i, ?_⟩, fun i u => ?_,
      hL' σ T T hl.1.2 le_rfl hT hF _
        fun j => le_of_eq_of_le (norm_eq_zero.2 (sub_eq_zero.2 (he _))) hb'.le⟩⟩
  · funext u
    simp only [rep_moveSections_symm, hinv]
  · refine congrArg (a i)
      ((congrFun (rep_moveSections_symm (hg := hg) (hh := hh) (hH := hH) _) _).trans ?_)
    simp only [hinv]
    rfl

end Blocks

variable {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ}
  {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgn sgn' : ∀ K : ℝ, ∀ hK : 1 / 5 ≤ K,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hK → ℤ}

section Moved

/-- **A moved framing reads at the moved points.** -/
theorem exists_moved_framing (hg : IsHeightMove h H g)
    {D : RectangleW d hH →L[ℝ] RectangleE d H} {m n : ℕ} {ψ : Fin m → RectangleE d H}
    {Q : RectangleW d hH → Fin n → ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hf : Border.IsFraming (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH) D ⊤ ⊤
      (pointForms d 4 (isSpaced_pair hH))) :
    ∃ (x : Fin n → ℝ × ℝ) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ),
      (∀ i, x i ∈ puncturedStrip ({0, H} : Finset ℝ)) ∧
      (∀ i u, Q u i = (a i).comp (pointEval two_lt_four four_ne_top (x i)) u) ∧
      (∀ i u, (moveBorder hg hh hH (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH)).Q u i = (a i).comp
        (pointEval two_lt_four four_ne_top (movePoint (Function.invFun g) (x i))) u) ∧
      (moveBorder hg hh hH (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH)).IsFraming
        (moveOperator hg hh hH D) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)) := by
  choose x hx a ha using fun i : Fin n => exists_eval_of_pointForms (hh := hH) two_lt_four
    four_ne_top (show (fun u => Q u i) ∈ pointForms d 4 (isSpaced_pair hH) from hf.2.1 i)
  have ha' : ∀ i u, Q u i = a i (rep u (x i)) := fun i u => ha i ⟨u, trivial⟩
  have hQ : ∀ u (i : Fin n),
      (moveBorder hg hh hH (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH)).Q u i =
        Q ((moveSections hg hh hH).symm u) i := fun u i => rfl
  have hread : ∀ (i : Fin n) u,
      (moveBorder hg hh hH (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH)).Q u i =
        a i (rep u (movePoint (Function.invFun g) (x i))) := fun i u =>
    (hQ u i).trans ((ha' i _).trans (congrArg (a i)
      (congrFun (rep_moveSections_symm (hg := hg) (hh := hh) (hH := hH) u) _)))
  have h1 : IsRectangleFraming (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH) D :=
    isFraming_mono (U0 := ⊤) (T0 := ⊤) hf (pointForms_subset two_lt_four four_ne_top)
  have h2 := (isRectangleFraming_moveBorder hg hh hH).2 h1
  exact ⟨x, a, hx, ha', hread, h2.1,
    fun i => ⟨movePoint (Function.invFun g) (x i), hg.inverse.mapsTo_puncturedStrip (hx i), a i,
      funext fun u => hread i u⟩, h2.2.2⟩

/-- **Moved configurations are patched from the same pieces at large necks.** -/
theorem eventually_isPatched_heights (hg : IsHeightMove h H g)
    (hfix : ∀ t, R ≤ |t| → g t = t) {B₀ B₁ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {G₀ G₁ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c₀ c₁ : ℝ}
    (hp₀ : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh (G₀ T))
        (rectangleModelMap hh B₀) (spacedStripMap S) c₀ ε)
    (hp₁ : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, H} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF).IsPatched (rectangleModelMap hH (G₁ T))
        (rectangleModelMap hH B₁) (spacedStripMap S) c₁ ε) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh (G₀ T))
        (rectangleModelMap hh B₀) (spacedStripMap S) c₀ ε ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched
        (moveOperator hg hh hH (rectangleModelMap hH (G₁ T)))
        (moveOperator hg hh hH (rectangleModelMap hH B₁)) (spacedStripMap S) c₀ ε := fun ε hε => by
  set K := (1 + ‖(moveFields (d := d) hg hh hH).toContinuousLinearMap‖) *
    (1 + ‖(moveSections (d := d) hg hh hH).symm.toContinuousLinearMap‖)
  have hK : 0 < K := mul_pos
    (add_pos_of_pos_of_nonneg one_pos (ContinuousLinearMap.opNorm_nonneg _))
    (add_pos_of_pos_of_nonneg one_pos (ContinuousLinearMap.opNorm_nonneg _))
  filter_upwards [hp₀ ε hε, hp₁ (ε / K) (div_pos hε hK),
    eventually_isFarBelow ({0, H} : Finset ℝ), eventually_gt_atTop (4 * R)]
    with T p₀ p₁ hF' hR hT hF
  have q₁ := isPatched_moveOperator (hh := hh) hg hfix hR le_rfl hT hF hF' (div_pos hε hK).le
    (p₁ hT hF') (p₀ hT hF)
  rw [mul_div_cancel₀ ε hK.ne'] at q₁
  exact ⟨p₀ hT hF, q₁⟩

/-- **The value read at the other height is the value itself.** -/
theorem append_value_moveBorder (hg : IsHeightMove h H g) (o o₁ : RectangleBorder d hH → ℤ)
    (o₂ : StripBorder d → ℤ) {m n : ℕ} (ψ : Fin m → RectangleE d H)
    (Q : RectangleW d hH → Fin n → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (k : StripBorder d)
    (Ψ : Fin m → RectangleE d H) (QG : RectangleW d hH → Fin n → ℝ)
    (Φ : Fin k.m → RectangleE d H) (PG : RectangleW d hH → Fin k.n → ℝ) :
    o (moveBorder hg.inverse hH hh (Border.append
        (⟨m, n, fun j => moveFields hg hh hH (Ψ j),
          fun u => QG ((moveSections hg hh hH).symm u), A⟩ : RectangleBorder d hh)
        ⟨k.m, k.n, fun j => moveFields hg hh hH (Φ j),
          fun u => PG ((moveSections hg hh hH).symm u), k.M⟩)) *
      pieceValue (fun c => o₁ (moveBorder hg.inverse hH hh c)) o₂
        (moveBorder hg hh hH (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH)) k =
    o (Border.append (⟨m, n, Ψ, QG, A⟩ : RectangleBorder d hH)
        ⟨k.m, k.n, Φ, PG, k.M⟩) * pieceValue o₁ o₂ (⟨m, n, ψ, Q, A⟩ : RectangleBorder d hH) k := by
  have hpush := borderEquiv_push_append (moveBorderEquiv (d := d) hg hh hH)
    ⟨m, n, Ψ, QG, A⟩ ⟨k.m, k.n, Φ, PG, k.M⟩
  have h2 := (moveBorder_inverse (d := d) (hh := hh) (hH := hH) hg).2
  refine congrArg₂ (· * ·) (congrArg o ?_) ?_
  · exact (congrArg (moveBorder hg.inverse hH hh) hpush.symm).trans (h2 _)
  · exact congrArg (fun z => (-1 : ℤ) ^ (m * (k.m + k.n)) * (o₁ z * o₂ k)) (h2 _)

end Moved

-- The patchings of function spaces make the instance searches long.
set_option maxHeartbeats 400000 in
/-- **The sign at a height is that at a height that a fixing move reaches.** -/
theorem isVertexSign_eq_of_move (hs : IsModelSign e e' s) (hr : IsRectangleSignSystem φ sgn)
    (hr' : IsRectangleSignSystem φ' sgn') (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
    (he : IsGluedEnds σ φ φ' e e') (hg : IsHeightMove h H g)
    (hfix : ∀ t, R ≤ |t| → g t = t) {κ κ' : ℤ}
    (hκ : IsVertexSign σ hh φ φ' e e' s (sgn h hh) (sgn' h hh) κ)
    (hκ' : IsVertexSign σ hH φ φ' e e' s (sgn H hH) (sgn' H hH) κ')
    (hB : ∃ B, IsRectanglePotential H φ B) (hB' : ∃ B, IsRectanglePotential H φ' B) : κ = κ' := by
  obtain ⟨hge, hge'⟩ := he.isGeneric hφ hφ'
  have h0 : (0 : ℝ) ≤ h := le_trans (by norm_num) hh
  have hH0 : (0 : ℝ) ≤ H := le_trans (by norm_num) hH
  obtain ⟨B₁, hB₁, hst₁⟩ := exists_static_rectanglePotential hB.choose_spec hH0 σ
  obtain ⟨B₀, hB₀, hst₀⟩ := exists_static_rectanglePotential
    (isRectanglePotential_moveTerm hg hh hH hB.choose_spec) h0 σ
  obtain ⟨S, hS, hSs⟩ := exists_static_potential e e'
  obtain ⟨L₁, hL₁⟩ := exists_isRectanglePotential_endGlueField hH0 hB'.choose_spec he hS hSs
  obtain ⟨L₀, hL₀⟩ := exists_isRectanglePotential_endGlueField h0
    (isRectanglePotential_moveTerm hg hh hH hB'.choose_spec) he hS hSs
  set G₀ := endGlueField σ B₀ S (diagI (φ (endIndex σ)))
  set G₁ := endGlueField σ B₁ S (diagI (φ (endIndex σ)))
  have hG₀ : ∀ T ≥ max L₀ L₁, IsRectanglePotential h φ' (G₀ T) :=
    fun T hT => hL₀ T ((le_max_left _ _).trans hT) B₀ hB₀
  have hG₁ : ∀ T ≥ max L₀ L₁, IsRectanglePotential H φ' (G₁ T) :=
    fun T hT => hL₁ T ((le_max_right _ _).trans hT) B₁ hB₁
  obtain ⟨c₀, hc₀⟩ := exists_isPatched_endGlueField (hh := hh) he hB₀ hst₀ hS hSs
  obtain ⟨c₁, hc₁⟩ := exists_isPatched_endGlueField (hh := hH) he hB₁ hst₁ hS hSs
  have hp₀ : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh (G₀ T))
        (rectangleModelMap hh B₀) (spacedStripMap S) c₀ ε := fun ε hε => by
    filter_upwards [hc₀ ε hε, eventually_ge_atTop (max L₀ L₁)] with T p hT' hT hF
    exact p T le_rfl hT hF (hG₀ T hT')
  have hp₁ : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, H} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hH) le_rfl hT hF).IsPatched (rectangleModelMap hH (G₁ T))
        (rectangleModelMap hH B₁) (spacedStripMap S) c₁ ε := fun ε hε => by
    filter_upwards [hc₁ ε hε, eventually_ge_atTop (max L₀ L₁)] with T p hT' hT hF
    exact p T le_rfl hT hF (hG₁ T hT')
  have hW : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) :=
    instCompleteRectangleW (hh := hh)
  have hW' : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hH) 4) :=
    instCompleteRectangleW (hh := hH)
  obtain ⟨f₀, hf₀⟩ := (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top).exists_framing
    (pointRealisation_realises _ _ (rectangleModelMap hh B₀)) (hB₀.isFredholm_index hφ hh).1
  obtain ⟨f, hf⟩ := (pointRealisation d (isSpaced_pair hH) two_lt_four four_ne_top).exists_framing
    (pointRealisation_realises _ _ (rectangleModelMap hH B₁)) (hB₁.isFredholm_index hφ hH).1
  obtain ⟨g₀, hg₀⟩ := (stripSpaces d).exists_framing (realises_stripModelMap hge hge' hS).1
    (realises_stripModelMap hge hge' hS).2
  choose x₀ hx₀ a₀ ha₀ using fun i => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top
    (hf₀.2.1 i)
  obtain ⟨m, n, ψ, Q, A⟩ := f
  obtain ⟨x, a, hx, ha, hread, hf₁⟩ := exists_moved_framing (hh := hh) hg hf
  choose y hy b hb using fun i => exists_eval_of_stripForms (d := d) two_lt_four four_ne_top
    (hg₀.2.1 i)
  obtain ⟨η₀, hη₀, v₀⟩ := hκ B₀ S hB₀ hS f₀ g₀ hf₀ hg₀
    (fun i => (a₀ i).comp (pointEval two_lt_four four_ne_top (x₀ i)))
    (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
    (fun i u => ha₀ i ⟨u, trivial⟩) hb c₀
  obtain ⟨η₁, hη₁, v₁⟩ := hκ' B₁ S hB₁ hS ⟨m, n, ψ, Q, A⟩ g₀ hf hg₀
    (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
    ha hb c₁
  obtain ⟨η₂, hη₂, v₂⟩ := exists_value_heights hs hr hr' hφ hφ' hge hge' hg hB₀ hB₁ hS hG₀ hG₁
    (eventually_isPatched_heights hg hfix hp₀ hp₁)
    hf₀ hf₁ hg₀ (ℓ₀ := fun i => (a₀ i).comp (pointEval two_lt_four four_ne_top (x₀ i)))
    (ℓ₁ := fun i => (a i).comp
      (pointEval two_lt_four four_ne_top (movePoint (Function.invFun g) (x i))))
    (ℓ' := fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
    (fun i u => ha₀ i ⟨u, trivial⟩) hread hb
  set η := min η₀ (min η₁ η₂)
  have hη : 0 < η := lt_min hη₀ (lt_min hη₁ hη₂)
  have le₁ : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have le₂ : η ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_value_unique hf₀.1 hg₀.1 hx₀ a₀ hy b hη
  obtain ⟨N, hN⟩ := exists_moved_block_main (hh := hh) (hH := hH) hg ψ hx a hη
  obtain ⟨N', hN'⟩ := exists_moved_block_strip (hh := hh) (hH := hH) hg hfix hg₀.1 hy b hη
  obtain ⟨T, ⟨⟨w₀, w₁⟩, ⟨w₂, p₀⟩, p₁⟩, hT, hF, hF', hTL, hTN⟩ :=
    (((v₀.and v₁).and ((v₂.and (hp₀ η₀ hη₀)).and (hp₁ η₁ hη₁))).and
      ((eventually_ge_atTop (4 : ℝ)).and ((eventually_isFarBelow ({0, h} : Finset ℝ)).and
        ((eventually_isFarBelow ({0, H} : Finset ℝ)).and
          ((eventually_ge_atTop (max L₀ L₁)).and
            (eventually_ge_atTop (max N₀ (max N N')))))))).exists
  simp only [max_le_iff] at hTN
  have u₀ := w₀ hT hF (G₀ T) (hG₀ T hTL) (p₀ hT hF)
  have u₁ := w₁ hT hF' (G₁ T) (hG₁ T hTL) (p₁ hT hF')
  obtain ⟨z, z₀, z₁⟩ := w₂ hT hF
  have ez : κ = z := (hN₀ σ T T T hTN.1 hTN.1 le_rfl hT hF le_rfl hT hF _ _ _).2 κ z
    (u₀.mono (min_le_left _ _)) (z₀.mono le₂)
  obtain ⟨Ψ, QG, ℓG, ℓG', k, k'⟩ := hN σ T hTN.2.1 hT hF hF'
  obtain ⟨Φ, PG, mG, mG', l, l'⟩ := hN' σ T hTN.2.2 hT hF hF'
  have e₁ := u₁ _ _ _ _ _ _ (isBorderBlock_mono k le₁) (isBorderBlock_mono l le₁)
  have e₂ := z₁ _ _ _ _ _ _ (isBorderBlock_mono k' le₂) (isBorderBlock_mono l' le₂)
  rw [ez, ← e₂, ← e₁]
  exact append_value_moveBorder (hh := hh) hg (sgn' H hH (G₁ T)) (sgn H hH B₁) (s S) ψ Q A g₀
    Ψ QG Φ PG

/-- **One sign of the gluing at all heights** for orientations that moves respect. -/
theorem exists_isVertexSign_heights (hs : IsModelSign e e' s)
    (hr : IsRectangleSignSystem φ sgn) (hr' : IsRectangleSignSystem φ' sgn')
    (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ') (he : IsGluedEnds σ φ φ' e e') :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      ∀ K hK, IsVertexSign σ hK φ φ' e e' s (sgn K hK) (sgn' K hK) κ := by
  obtain ⟨κ, hκ, hκs⟩ := exists_isVertexSign (hh := le_refl (1 / 5 : ℝ)) hs (hr.model _ _)
    (hr'.model _ _) hφ hφ' he
  refine ⟨κ, hκ, fun K hK => ?_⟩
  by_cases hB : ∃ B, IsRectanglePotential K φ B
  swap
  · exact fun B S hB' => absurd ⟨B, hB'⟩ hB
  by_cases hB' : ∃ B', IsRectanglePotential K φ' B'
  swap
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos,
      Eventually.of_forall fun _ _ _ B' hp => absurd ⟨B', hp⟩ hB'⟩
  obtain ⟨κ', -, hκ'⟩ := exists_isVertexSign (hh := hK) hs (hr.model _ _) (hr'.model _ _) hφ hφ' he
  obtain ⟨g, R, hg, hfix⟩ := exists_isHeightMove_fixed hK
  rwa [isVertexSign_eq_of_move hs hr hr' hφ hφ' he hg hfix hκs hκ' hB hB']

end FloerTheory.RectangleSigns

end
