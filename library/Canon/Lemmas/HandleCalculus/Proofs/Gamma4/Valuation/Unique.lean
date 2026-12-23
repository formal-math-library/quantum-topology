/-
A straight ball has one value.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Positive
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Symmetric
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Recut

/-!
# Values are unique

A value of a straight ball with admissible levels is glued from values of the sides of any cut:
along the same circle the cut is moved to the new one, and along another circle gluing is
associative. So, as star-like values are unique, there is one value up to equivalence, and its
number of cuts is determined.

## Main results

* `HandleCalculus.Gamma4.IsGlue.markingEquiv`: gluing is well defined.
* `HandleCalculus.Gamma4.IsValueN.exists_isGlue`: values are glued at every cut.
* `HandleCalculus.Gamma4.IsValueN.unique`, `HandleCalculus.Gamma4.IsValue.markingEquiv`
* `HandleCalculus.Gamma4.IsValue.transport`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {c c' : Cut} {B B₁ B₂ B₁' B₂' : Set (ℂ × ℝ)} {n m : ℕ}
  {φ φ' φ₁ φ₁' φ₂ φ₂' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A star-like value preserves the orientation. -/
theorem IsStarValue.isPositive (h : IsStarValue B φ) : IsPositive φ := by
  obtain ⟨Φ, hΦ, -, ⟨a, r, hr, h0⟩, -, he⟩ := h
  refine he.isPositive (IsPositive.of_path hΦ (s := 0) (fun p => ?_) 1)
  have hd : HasFDerivAt (fun q : ℂ × ℝ => a + r • q) (r • ContinuousLinearMap.id ℝ (ℂ × ℝ)) p :=
    ((hasFDerivAt_id p).const_smul r).const_add a
  rw [show ⇑(Φ 0) = fun q : ℂ × ℝ => a + r • q from funext h0, hd.fderiv,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  simp [hr]

/-- A value preserves the orientation. -/
theorem IsValueN.isPositive (h : IsValueN A n B φ) : IsPositive φ := by
  induction h with
  | star h => exact h.isPositive
  | push c _ _ _ _ hR _ he _ ih => exact he.isPositive (ih.trans hR.isPositive)

/-- **Gluing is well defined.** -/
theorem IsGlue.markingEquiv (hg : IsGlue c B B₁ B₂ φ₁ φ₂ φ) (hg' : IsGlue c B B₁ B₂ φ₁' φ₂' φ')
    (h : c.Divides B B₁ B₂) (hp₁ : IsPositive φ₁) (hp₂ : IsPositive φ₂)
    (hi₁ : φ₁ '' unitBall = B₁) (hi₂ : φ₂ '' unitBall = B₂) (h₁ : MarkingEquiv φ₁ φ₁')
    (h₂ : MarkingEquiv φ₂ φ₂') : MarkingEquiv φ φ' := by
  have key : ∀ {c : Cut} {B₁ B₂ : Set (ℂ × ℝ)} {φ φ' φ₁ φ₁' φ₂ φ₂' R R' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)},
      c.Divides B B₁ B₂ → c.map 0 ∉ B₁ → c.map 0 ∉ B₂ → IsPositive φ₁ → IsPositive φ₂ →
      φ₁ '' unitBall = B₁ → φ₂ '' unitBall = B₂ → MarkingEquiv φ₁ φ₁' → MarkingEquiv φ₂ φ₂' →
      IsPush c B₂ φ₁ R → MarkingEquiv (φ₂.trans R) φ → IsPush c.flip B₁ φ₂' R' →
      MarkingEquiv (φ₁'.trans R') φ' → MarkingEquiv φ φ' := by
    intro c B₁ B₂ φ φ' φ₁ φ₁' φ₂ φ₂' R R' h hn₁ hn₂ hp₁ hp₂ hi₁ hi₂ h₁ h₂ hR he hR' he'
    have hs : c.Splits B B₁ B₂ := Cut.splits_iff.2 ⟨h, hn₁⟩
    obtain ⟨R'', hR''⟩ := exists_isPush hs (h₁.isPositive hp₁) (h₁.image_eq.symm.trans hi₁)
    refine he.symm.trans ((hR.markingEquiv hR'' hs hi₁ h₁ hi₂ h₂).trans ?_)
    exact (IsPush.markingEquiv_symmetric h hn₁ hn₂ (h₁.isPositive hp₁) (h₂.isPositive hp₂)
      (h₁.image_eq.symm.trans hi₁) (h₂.image_eq.symm.trans hi₂) hR'' hR').trans he'
  rcases hg.2 with ⟨hn, R, hR, he⟩ | ⟨hn, R, hR, he⟩ <;>
    rcases hg'.2 with ⟨hn', R', hR', he'⟩ | ⟨hn', R', hR', he'⟩
  · exact he.symm.trans ((hR.markingEquiv hR' (Cut.splits_iff.2 ⟨h, hn⟩) hi₁ h₁ hi₂ h₂).trans he')
  · exact key h hn hn' hp₁ hp₂ hi₁ hi₂ h₁ h₂ hR he hR' he'
  · exact (key h hn' hn (h₁.isPositive hp₁) (h₂.isPositive hp₂) (h₁.image_eq.symm.trans hi₁)
      (h₂.image_eq.symm.trans hi₂) h₁.symm h₂.symm hR' he' hR he).symm
  · exact he.symm.trans ((hR.markingEquiv hR'
      (Cut.splits_iff.2 ⟨h.flip, by rwa [Cut.map_flip_zero]⟩) hi₂ h₂ hi₁ h₁).trans he')

/-- The circle of a flipped cut. -/
theorem Cut.circle_flip (c : Cut) : c.flip.circle = c.circle := by
  have h : (Cut.conjPlane : ℂ → ℂ) '' sphere 0 1 = sphere 0 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨Cut.conjPlane x, ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [Cut.conjPlane] using hy
    · simpa [Cut.conjPlane] using hx
    · simp [Cut.conjPlane]
  show (fun x => c.chart (Cut.conjPlane x)) '' sphere 0 1 = c.circle
  rw [← image_image (fun x => c.chart x), h]
  rfl

/-- Values with this number of cuts are glued at every cut. -/
def CanRecut (A : Finset ℝ) (n : ℕ) : Prop :=
  ∀ (B : Set (ℂ × ℝ)) (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValueN A n B φ → IsStraight A B →
    IsAdmissible A B → ∀ (c : Cut) (B₁ B₂ : Set (ℂ × ℝ)), c.IsAt A → c.Divides B B₁ B₂ →
      ∃ n₁ n₂ φ₁ φ₂, n = n₁ + n₂ + 1 ∧ IsValueN A n₁ B₁ φ₁ ∧ IsValueN A n₂ B₂ φ₂ ∧
        IsGlue c B B₁ B₂ φ₁ φ₂ φ

/-- Recutting at a circle above, by associativity. -/
theorem recut_of_chain {n₁ n₂ : ℕ} (ih : CanRecut A n₂) (hs : IsStraight A B)
    (ha : IsAdmissible A B) (hc : c.IsAt A) (hc' : c'.IsAt A) {κ κ' : ℝ}
    {P Q P' Q' : Set (ℂ × ℝ)} (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (h₁ : IsValueN A n₁ B₁ φ₁) (h₂ : IsValueN A n₂ B₂ φ₂)
    (hg : IsGlue c B B₁ B₂ φ₁ φ₂ φ) :
    ∃ m₁ m₂ ψ₁ ψ₂, n₁ + n₂ + 1 = m₁ + m₂ + 1 ∧ IsValueN A m₁ B₁' ψ₁ ∧ IsValueN A m₂ B₂' ψ₂ ∧
      IsGlue c' B B₁' B₂' ψ₁ ψ₂ φ := by
  obtain ⟨M, hM, hM'⟩ := Cut.exists_chain h h' hd hP hQ'
  obtain ⟨k, l, φM, φC, rfl, hvM, hvC, hgM⟩ := ih B₂ φ₂ h₂
    (h.divides.isStraight_right hc hs) (h.divides.isAdmissible_right hc hs ha) c' M B₂' hc' hM
  obtain ⟨ψ, ψ', χ, hψ, hχ, hψ', hχ'⟩ := exists_isGlueChain h h' hd hP hQ' hM hM' h₁.isPositive
    hvM.isPositive hvC.isPositive h₁.image_eq hvM.image_eq hvC.image_eq
  have hm : MarkingEquiv φ₂ ψ := hgM.markingEquiv hψ hM hvM.isPositive hvC.isPositive hvM.image_eq
    hvC.image_eq (.refl _) (.refl _)
  have he : MarkingEquiv χ φ := hχ.markingEquiv hg h.divides h₁.isPositive
    (hm.isPositive h₂.isPositive) h₁.image_eq hψ.1 (.refl _) hm.symm
  exact ⟨n₁ + k + 1, l, ψ', φC, by omega, hψ'.isValueN hc hM' h₁ hvM, hvC, hχ'.congr he⟩

/-- **Values are glued at every cut.** -/
theorem canRecut (A : Finset ℝ) : ∀ n, CanRecut A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B φ hv hs ha c' B₁' B₂' hc' hd'
  rcases hv.cases_glue with
    ⟨-, -, hdisj⟩ | ⟨c, B₁, B₂, φ₁, φ₂, n₁, n₂, hc, hd, h₁, h₂, rfl, hg⟩
  · exfalso
    obtain ⟨κ, P, Q, h'⟩ := hd'.exists_sides
    have hm := Cut.circle_subset_frontier h' (x := c'.chart 1) ⟨1, by simp, rfl⟩
    exact disjoint_left.1 (hdisj _ hc'.1) hm rfl
  by_cases hsame : c'.height = c.height ∧ c'.circle = c.circle
  · obtain ⟨heq, hcirc⟩ := hsame
    rcases lt_or_gt_of_ne (mul_ne_zero c.scale_ne_zero c'.scale_ne_zero) with hsign | hsign
    · obtain ⟨ψ₂, ψ₁, hv₂, hv₁, hg'⟩ := (hd.glueMoves_of_circle hd'.flip hs ha hc hc'.flip heq
        (show 0 < c.scale * -c'.scale by linarith [mul_neg c.scale c'.scale])
        (c'.circle_flip.trans hcirc)) n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg
      exact ⟨n₂, n₁, ψ₁, ψ₂, by omega, hv₁, hv₂, by simpa only [Cut.flip_flip] using hg'.flip⟩
    · obtain ⟨ψ₁, ψ₂, hv₁, hv₂, hg'⟩ :=
        (hd.glueMoves_of_circle hd' hs ha hc hc' heq hsign hcirc) n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg
      exact ⟨n₁, n₂, ψ₁, ψ₂, rfl, hv₁, hv₂, hg'⟩
  obtain ⟨κ, P, Q, h⟩ := hd.exists_sides
  obtain ⟨κ', P', Q', h'⟩ := hd'.exists_sides
  obtain ⟨ε, hε, hεκ, hεκ', hdis⟩ := Cut.exists_disjoint_boxes hc hc' h h'
    fun e e' => hsame ⟨e, e'⟩
  replace h := h.shrink hε hεκ
  replace h' := h'.shrink hε hεκ'
  -- the four positions of the two walls
  have hup : ∀ {c : Cut} {B₁ B₂ P Q : Set (ℂ × ℝ)} {n₁ n₂ : ℕ}
      {φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, CanRecut A n₂ → c.IsAt A → c.Sides B B₁ B₂ ε P Q →
      Disjoint (c.box ε) (c'.box ε) → c'.wall (Icc (-5) 5) ⊆ P → IsValueN A n₁ B₁ φ₁ →
      IsValueN A n₂ B₂ φ₂ → IsGlue c B B₁ B₂ φ₁ φ₂ φ →
      ∃ m₁ m₂ ψ₁ ψ₂, n₁ + n₂ + 1 = m₁ + m₂ + 1 ∧ IsValueN A m₁ B₁' ψ₁ ∧ IsValueN A m₂ B₂' ψ₂ ∧
        IsGlue c' B B₁' B₂' ψ₁ ψ₂ φ := by
    intro c B₁ B₂ P Q n₁ n₂ φ₁ φ₂ ih hc h hdis hP h₁ h₂ hg
    rcases h'.wall_subset_side h hdis.symm with hw | hw
    · obtain ⟨m₁, m₂, ψ₁, ψ₂, e, hv₁, hv₂, hg'⟩ := recut_of_chain ih hs ha hc hc'.flip h h'.flip
        (by rwa [Cut.box_flip]) (by rwa [Cut.wall_flip_Icc]) hw h₁ h₂ hg
      exact ⟨m₂, m₁, ψ₂, ψ₁, by omega, hv₂, hv₁, by simpa only [Cut.flip_flip] using hg'.flip⟩
    · exact recut_of_chain ih hs ha hc hc' h h' hdis hP hw h₁ h₂ hg
  rcases h.wall_subset_side h' hdis with hw | hw
  · exact hup (ih n₂ (by omega)) hc h hdis hw h₁ h₂ hg
  · obtain ⟨m₁, m₂, ψ₁, ψ₂, e, hv₁, hv₂, hg'⟩ :=
      hup (ih n₁ (by omega)) hc.flip h.flip (by rwa [Cut.box_flip]) hw h₂ h₁ hg.flip
    exact ⟨m₁, m₂, ψ₁, ψ₂, by omega, hv₁, hv₂, hg'⟩

/-- A value is glued from values of the sides of any cut. -/
theorem IsValueN.exists_isGlue (h : IsValueN A n B φ) (hs : IsStraight A B)
    (ha : IsAdmissible A B) (hc : c.IsAt A) (hd : c.Divides B B₁ B₂) :
    ∃ n₁ n₂ φ₁ φ₂, n = n₁ + n₂ + 1 ∧ IsValueN A n₁ B₁ φ₁ ∧ IsValueN A n₂ B₂ φ₂ ∧
      IsGlue c B B₁ B₂ φ₁ φ₂ φ :=
  canRecut A n B φ h hs ha c B₁ B₂ hc hd

/-- **Values are unique**, with their number of cuts. -/
theorem IsValueN.unique (hs : IsStraight A B) (ha : IsAdmissible A B) (h : IsValueN A n B φ)
    (h' : IsValueN A m B φ') : m = n ∧ MarkingEquiv φ φ' := by
  induction n using Nat.strong_induction_on generalizing B φ φ' m with
  | _ n ih =>
  rcases h'.cases_glue with
    ⟨rfl, hsv, hdisj⟩ | ⟨c, B₁, B₂, ψ₁, ψ₂, m₁, m₂, hc, hd, h₁', h₂', rfl, hg'⟩
  · obtain ⟨rfl, hsv'⟩ := h.eq_zero hdisj
    exact ⟨rfl, hsv'.markingEquiv hsv⟩
  obtain ⟨n₁, n₂, φ₁, φ₂, rfl, h₁, h₂, hg⟩ := h.exists_isGlue hs ha hc hd
  obtain ⟨e₁, hm₁⟩ := ih n₁ (by omega) (hd.isStraight_left hc hs)
    (hd.isAdmissible_left hc hs ha) h₁ h₁'
  obtain ⟨e₂, hm₂⟩ := ih n₂ (by omega) (hd.isStraight_right hc hs)
    (hd.isAdmissible_right hc hs ha) h₂ h₂'
  exact ⟨by omega, hg.markingEquiv hg' hd h₁.isPositive h₂.isPositive h₁.image_eq h₂.image_eq
    hm₁ hm₂⟩

/-- **A straight ball has one value.** -/
theorem IsValue.markingEquiv (hs : IsStraight A B) (ha : IsAdmissible A B) (h : IsValue A B φ)
    (h' : IsValue A B φ') : MarkingEquiv φ φ' := by
  obtain ⟨n, hn⟩ := isValue_iff.1 h
  obtain ⟨m, hm⟩ := isValue_iff.1 h'
  exact (hn.unique hs ha hm).2

/-- Values are carried along steady paths. -/
theorem IsValue.transport {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hst : IsSteady A Φ) (h : IsValue A (Φ 0 '' unitBall) (Φ 0)) :
    IsValue A (Φ 1 '' unitBall) (Φ 1) := by
  obtain ⟨n, hn⟩ := isValue_iff.1 h
  exact isValue_iff.2 ⟨n, hn.transport hΦ hst⟩

end HandleCalculus.Gamma4

end
