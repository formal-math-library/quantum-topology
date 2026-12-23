/-
A disc moving at the first corner of the first of two triangles glued at a long neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSide
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.CutPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.MovedBlocks

/-!
# A disc at the first corner of a glued pair

Two static triangles glued to a rectangle of height `2 T`, with a static disc read at the time
`-2 U` before the first corner, are the rectangle of the two triangles patched with the disc at
its first vertex and also the gluing of the first triangle with the disc and of the second.  Both
patchings are fine, the border of the disc read on the triangle and pushed to the rectangle is
nearly that of the disc inserted at the vertex, and operators and borders move continuously with
`U` while `T` stays.

## Main results

* `FloerTheory.RectangleSigns.pushBorder_append`: a pushed pair is a pair of pushed borders.
* `FloerTheory.RectangleSigns.exists_norm_pushed_movedTarget_sub_le`: the vectors of the disc.
* `FloerTheory.RectangleSigns.eventually_norm_incoming_sub_le`: continuity in `U`.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  incomingField sideCut sideShift movedTarget movedTarget_mem triangleSpaces)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Push

variable {U T X W Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **A pushed pair is the pair of the pushed borders.** -/
theorem pushBorder_append (cut : Y →L[ℝ] E) (res : W →L[ℝ] X) (f g : Border U T)
    (e : Fin f.m → Y) (e' : Fin g.m → Y) (ℓ : Fin f.n → X →L[ℝ] ℝ)
    (ℓ' : Fin g.n → X →L[ℝ] ℝ) :
    pushBorder cut res (Fin.append e e') (Fin.append ℓ ℓ') (f.append g).M =
      (pushBorder cut res e ℓ f.M).append (pushBorder cut res e' ℓ' g.M) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, P, N⟩ := g
  have h₁ : (fun j => cut (Fin.append e e' j)) =
      Fin.append (fun j => cut (e j)) fun j => cut (e' j) := funext fun j => by
    induction j using Fin.addCases <;> simp
  have h₂ : (fun w i => Fin.append ℓ ℓ' i (res w)) =
      fun w => Fin.append (fun i => ℓ i (res w)) fun i => ℓ' i (res w) := funext₂ fun w i => by
    induction i using Fin.addCases <;> simp
  show (⟨m + m', n + n', _, _, _⟩ : Border W E) = _
  rw [h₁, h₂]
  rfl

/-- Two families of vectors and forms that are blocks are one block. -/
theorem isBlock_append {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {P : Patching X X' W Y Y' E} {m n m' n' : ℕ}
    {e : Fin m → Y} {ℓ : Fin n → X →L[ℝ] ℝ} {eG : Fin m → E} {ℓG : Fin n → W →L[ℝ] ℝ}
    {e' : Fin m' → Y} {ℓ' : Fin n' → X →L[ℝ] ℝ} {eG' : Fin m' → E}
    {ℓG' : Fin n' → W →L[ℝ] ℝ} {δ : ℝ} (h : P.IsBlock e ℓ eG ℓG δ)
    (h' : P.IsBlock e' ℓ' eG' ℓG' δ) :
    P.IsBlock (Fin.append e e') (Fin.append ℓ ℓ') (Fin.append eG eG') (Fin.append ℓG ℓG') δ := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · induction j using Fin.addCases <;> simp [h.vec_cut, h'.vec_cut]
  · induction j using Fin.addCases <;> simp [h.vec_res, h'.vec_res]
  · induction j using Fin.addCases <;> simp [h.vec_other, h'.vec_other]
  · induction i using Fin.addCases <;> simp [h.form_cut, h'.form_cut]
  · induction i using Fin.addCases <;> simp [h.form_other, h'.form_other]
  · induction i using Fin.addCases <;> simp [h.form_res, h'.form_res]

end Push

variable {d : ℕ} {a' a b m c e : Fin d → ℝ} {R : ℝ}
  {D S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The vectors of a moved disc pushed to the rectangle** are nearly those inserted at its first
vertex. -/
theorem exists_norm_pushed_movedTarget_sub_le (f : targetSubmodule d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (T : NeckLength) (U : ℝ), L ≤ U → ∀ (hU : 4 ≤ U)
      (hF : IsFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ) U),
      ‖(trianglePatching d T).cutE
          ((triangleSpaces d).tgt ⟨movedTarget (-1) U f.1, movedTarget_mem f.2 (-1) U⟩) -
        (endPatching d 4 (-1) (isSpaced_pair (neckHeight_le T)) le_rfl hU hF).cutE'
          ((FarFloer.Signs.spacedStripRealisation two_lt_four
            four_ne_top).tgt f)‖ ≤ δ := by
  obtain ⟨L, hL⟩ := FarFloer.Signs.exists_norm_movedTarget_sub_le two_lt_four
    four_ne_top f (show 0 < δ / 100 by positivity)
  refine ⟨L, fun T U hLU hU hF => ?_⟩
  set u := (FarFloer.Signs.spacedStripRealisation (p := 4) two_lt_four
    four_ne_top).tgt f
  have hs := FarFloer.Signs.isShiftCut_sideCut_strip (σ := -1) (le_refl U) hU
  have hcut := isShiftCut_cutIns (isNeckCut_self T) false
  have hend := isShiftCut_endCut_strip (σ := -1) (le_refl U) hU hF
  have hc : ∀ t, sideCut (-1) U U true t =
      sideCut 1 (T : ℝ) T false t * sideCut (-1) U U true (t - 0) := fun t => by
    rw [sub_zero]
    by_cases h0 : sideCut (-1) U U true t = 0
    · rw [h0, mul_zero]
    · have h1 := (FarFloer.Signs.side_support (σ := -1) hU).2.1 h0
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      have hT : (4 : ℝ) < T := T.2
      rw [((isNeckCut_self T).of_lt (t := t) (by linarith) false).1]
      simp
  have eχ : (fun t => sideCut 1 (T : ℝ) T false t *
      sideCut (-1) U U true (t - glueShift (T : ℝ) false)) = sideCut (-1) U U true :=
    funext fun t => by
      rw [show glueShift (T : ℝ) false = 0 from rfl]
      exact (hc t).symm
  have eτ : sideShift (-1) U + glueShift (T : ℝ) false = sideShift (-1) U := by
    rw [show glueShift (T : ℝ) false = 0 from rfl, add_zero]
  have h'' : IsShiftCut (∅ : Finset ℝ) {0, 2 * (T : ℝ)} (fun t => sideCut 1 (T : ℝ) T false t *
      sideCut (-1) U U true (t - glueShift (T : ℝ) false))
      (sideShift (-1) U + glueShift (T : ℝ) false) := by
    rw [eχ, eτ]
    exact hend
  have e₀ : shiftValue hcut (shiftValue hs u) = shiftValue hend u := by
    rw [← shiftValue_congr (d := d) (p := 4) h'' hend eχ eτ]
    exact shiftValue_shiftValue hs hcut h'' u
  have hP : (trianglePatching d T).cutE = shiftValue hcut := by
    rw [← cutPatching_self]
    rfl
  rw [hP, show (endPatching d 4 (-1) (isSpaced_pair (neckHeight_le T)) le_rfl hU hF).cutE' u =
    shiftValue hend u from rfl, ← e₀, ← map_sub]
  refine (norm_shiftValue_le_hundred hcut (by simp)
    ((Finset.card_insert_le _ _).trans (by simp)) _).trans ?_
  linarith [hL (-1) U U hLU le_rfl hU]

/-- **The potentials with the disc move continuously.** -/
theorem eventually_norm_incoming_sub_le (hD : IsPotential a' a D) (hD' : IsStatic a' a R D)
    (h₁ : IsTriangleStaticPotential a b m R S₁) {K : Set ℝ} {U : ℝ → ℝ} (hc : ContinuousOn U K)
    (hU : ∀ τ ∈ K, R ≤ U τ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ K) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[K] τ₀, ∀ x ∈ strip, ‖gluedPotential T (incomingField D S₁ (U τ)) S₂ x -
      gluedPotential T (incomingField D S₁ (U τ₀)) S₂ x‖ ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := IsStatic.exists_modulus hD hD' hε
  have hJ := FarFloer.Signs.isJunction_incoming hD' h₁
  filter_upwards [(hc τ₀ hτ₀).eventually (Metric.ball_mem_nhds (U τ₀) (half_pos hδ)),
    self_mem_nhdsWithin] with τ hτ hτK x hx
  unfold gluedPotential
  split_ifs
  · rw [← FarFloer.Signs.sideField_neg_one, ← FarFloer.Signs.sideField_neg_one,
      hJ.sideField_eq (hU τ hτK), hJ.sideField_eq (hU τ₀ hτ₀)]
    split_ifs
    · refine hmod x.1 hx.1 _ _ ?_
      simp only [sideShift, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      rw [Real.dist_eq] at hτ
      rw [show x.2 - -1 * (2 * U τ) - (x.2 - -1 * (2 * U τ₀)) = 2 * (U τ - U τ₀) by ring,
        abs_mul, abs_two]
      linarith
    · rw [sub_self, norm_zero]
      exact hε.le
  · rw [sub_self, norm_zero]
    exact hε.le

/-- With the disc far down it is glued above the middle as without it, and is the triangle with
the disc below the upper piece. -/
theorem gluedPotential_incoming_eq (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) {T U : ℝ} (hT : 2 * R + 2 ≤ T) (hU : R ≤ U)
    {x : ℝ × ℝ} :
    (x.2 ≤ 3 * T / 2 → gluedPotential T (incomingField D S₁ U) S₂ x = incomingField D S₁ U x) ∧
      (T / 2 ≤ x.2 →
        gluedPotential T (incomingField D S₁ U) S₂ x = S₂ (x.1, x.2 - 2 * T)) := by
  have hR := h₁.1
  constructor <;> intro hx <;> unfold gluedPotential <;> split_ifs with h
  · rfl
  · rw [incomingField, if_neg (by linarith),
      (h₂.2 _ _).1 (show x.2 - 2 * T ≤ -R by linarith), (h₁.2 _ _).2.1 (by linarith)]
  · rw [incomingField, if_neg (by linarith),
      (h₂.2 _ _).1 (show x.2 - 2 * T ≤ -R by linarith), (h₁.2 _ _).2.1 (by linarith)]
  · rfl

/-- The potential with the disc is one of the rectangle. -/
theorem exists_isRectanglePotential_incoming (a' a b m c e : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ U ≥ L, ∀ T ≥ 2 * R + 2, ∀ D S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsPotential a' a D → IsStatic a' a R D → IsTrianglePotential a b m S₁ →
      IsTriangleStaticPotential a b m R S₁ → IsTrianglePotential m c e S₂ →
      IsTriangleStaticPotential m c e R S₂ →
        IsTrianglePotential a' b m (incomingField D S₁ U) ∧
          IsTriangleStaticPotential a' b m (2 * U + R) (incomingField D S₁ U) ∧
          IsRectanglePotential (2 * T) ![a', b, c, e]
            (gluedPotential T (incomingField D S₁ U) S₂) := by
  obtain ⟨L, hL⟩ := FarFloer.Signs.exists_isTrianglePotential_incoming a' a b m R
  refine ⟨max L R, fun U hU T hT D S₁ S₂ hD hD' hS₁ h₁ hS₂ h₂ => ?_⟩
  obtain ⟨hX, kX⟩ := hL U ((le_max_left _ _).trans hU) D S₁ hD hD' hS₁ h₁
  rw [FarFloer.Signs.sideField_neg_one] at hX kX
  have hR := h₁.1
  exact ⟨hX, kX, isRectanglePotential_of_pieces (t₀ := T / 2) (t₁ := 3 * T / 2) hX kX hS₂ h₂
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun _ => (gluedPotential_incoming_eq h₁ h₂ hT ((le_max_right _ _).trans hU)).1)
    fun _ => (gluedPotential_incoming_eq h₁ h₂ hT ((le_max_right _ _).trans hU)).2⟩

end FloerTheory.RectangleSigns

end
