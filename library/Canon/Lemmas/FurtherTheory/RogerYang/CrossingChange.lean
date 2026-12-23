/-
A crossing change does not change the class of a link in the classical limit.
-/
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Quantum.CrossingExists
import Canon.Lemmas.Skein.RogerYang.Quantum.SideLoop.Pictures

/-!
# Crossing changes in the classical limit

Let two links agree outside an oriented ball that misses the lines over the punctures, and let
two lengthwise strands cross in the ball, in the one link the first above the second and in the
other one below it.  A quarter turn of the ball exchanges the two smoothings, so both links are the
sum of the same two links at `q ^ (1/2) = 1`.

## Main definition and result

* `FurtherTheory.RogerYang.HasCrossing ψ e L`: two strands of the link `L` cross in the ball `ψ`.
* `FurtherTheory.RogerYang.mk_eq_of_hasCrossing`: a crossing change keeps the class.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang Skein.RogerYang.Quantum

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- In the ball `ψ` the link `L` consists of two lengthwise strands over the two axes.  The strand
over the first axis is the higher one for `e = 1` and the lower one for `e = -1`. -/
def HasCrossing (ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (e : ℝ) (L : Link V) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (k : Bool → Fin n ⊕ Fin m) (s v : Bool → ℝ),
    IsLinkParam V c a ∧ L.1 = bandSystemSet c a ∧ (∀ b, v b ≠ 0) ∧
    (∀ b, ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-1 : ℝ) 1,
      s b + v b * x ∈ KRel.coreDom (n := n) (m := m) (k b) ∧
        Sum.elim c a (k b) (s b + v b * x, y) = ψ (crossingStrip e b (x, y))) ∧
    L.1 ∩ ψ '' standardBall =
      ψ '' (crossingStrip e true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        crossingStrip e false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))

theorem image_crossingTurn_standardBall {e : ℝ} (he : e = 1 ∨ e = -1) :
    crossingTurn e '' standardBall = standardBall := by
  rcases he with rfl | rfl
  · simp [show crossingTurn 1 = id from funext fun p => if_pos rfl]
  · rw [show crossingTurn (-1) = quarterTurn from funext fun p => if_neg (by norm_num),
      image_quarterTurn_standardBall]

/-- The two smoothings of a crossing in a ball, told apart by their sense of turning. -/
theorem HasCrossing.exists_isCrossingTriple [SigmaCompactSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) Sbar} {ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {e : ℝ}
    {L : Link V} (h : HasCrossing ψ e L) (hV : V.Finite) (he : e = 1 ∨ e = -1)
    (hψ : IsOrientedBall (thickenedOrientation o) ψ) (hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ V) :
    ∃ LA LB : Link V, IsCrossingTriple o L LA LB ∧
      LA.1 = L.1 \ ψ '' standardBall ∪
        ψ '' (windTurn (-e) true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn (-e) false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      LB.1 = L.1 \ ψ '' standardBall ∪
        ψ '' (windTurn e true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn e false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨n, m, c, a, k, s, v, hP, hL, hv, hstrip, hball⟩ := h
  have hturn := image_crossingTurn_standardBall he
  have himg : ∀ S, (ψ ∘ crossingTurn e) '' S = ψ '' (crossingTurn e '' S) := fun S => image_comp ..
  have hχ : IsOrientedBall (thickenedOrientation o) (ψ ∘ crossingTurn e) := by
    rcases he with rfl | rfl
    · rwa [show crossingTurn 1 = id from funext fun p => if_pos rfl, Function.comp_id]
    · rw [show crossingTurn (-1) = quarterTurn from funext fun p => if_neg (by norm_num)]
      exact hψ.comp_quarterTurn
  have hoff' : ∀ p ∈ standardBall, ((ψ ∘ crossingTurn e) p).1 ∉ V := fun p hp =>
    hoff _ (hturn ▸ mem_image_of_mem _ hp)
  have hball' : L.1 ∩ (ψ ∘ crossingTurn e) '' standardBall =
      (ψ ∘ crossingTurn e) '' (ribbonCrossing ∩ standardBall) := by
    rw [himg, himg, hturn, crossingTurn_image_crossing he, hball]
  obtain ⟨hA, hB⟩ := crossingTurn_image_smoothings he
  have key : ∃ LA LB : Link V,
      LA.1 = L.1 \ (ψ ∘ crossingTurn e) '' standardBall ∪
        (ψ ∘ crossingTurn e) '' (ribbonASmoothing ∩ standardBall) ∧
      LB.1 = L.1 \ (ψ ∘ crossingTurn e) '' standardBall ∪
        (ψ ∘ crossingTurn e) '' (ribbonBSmoothing ∩ standardBall) ∧
      IsCrossingTriple o L LA LB := by
    rcases he with rfl | rfl
    · refine Quantum.exists_isCrossingTriple hV hP hL hχ hoff' (ko := k true) (ku := k false)
        (so := s true) (co := v true) (su := s false) (cu := v false) (e := 1) (hv _) (hv _)
        (by simp) (fun x hx y hy => ?_) (fun x hx y hy => ?_) hball'
      · obtain ⟨h1, h2⟩ := hstrip true x hx y hy
        refine ⟨h1, ?_⟩
        rw [one_mul, h2]
        simp [crossingTurn, crossingStrip, overRibbon]
      · obtain ⟨h1, h2⟩ := hstrip false x hx y hy
        refine ⟨h1, ?_⟩
        rw [one_mul, h2]
        simp [crossingTurn, crossingStrip, underRibbon]
    · have hne : ¬(-1 : ℝ) = 1 := by norm_num
      refine Quantum.exists_isCrossingTriple hV hP hL hχ hoff' (ko := k false) (ku := k true)
        (so := s false) (co := v false) (su := s true) (cu := -v true) (e := 1) (hv _)
        (neg_ne_zero.2 (hv _)) (by simp) (fun x hx y hy => ?_) (fun x hx y hy => ?_) hball'
      · obtain ⟨h1, h2⟩ := hstrip false x hx y hy
        refine ⟨h1, ?_⟩
        rw [one_mul, h2]
        simp [crossingTurn, hne, crossingStrip, overRibbon, quarterTurn_apply]
      · obtain ⟨h1, h2⟩ := hstrip true (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y hy
        rw [mul_neg, ← neg_mul] at h1 h2
        refine ⟨h1, ?_⟩
        rw [one_mul, h2]
        simp [crossingTurn, hne, crossingStrip, underRibbon, quarterTurn_apply, hill_neg]
  obtain ⟨LA, LB, h1, h2, h3⟩ := key
  refine ⟨LA, LB, h3, ?_, ?_⟩
  · rw [h1, himg, himg, hturn, hA]
  · rw [h2, himg, himg, hturn, hB]

/-- **A crossing change keeps the class in the classical limit.**  Both links are the sum of the
same two smoothings. -/
theorem mk_eq_of_hasCrossing [SigmaCompactSpace Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
    (R : Type*) [CommRing R] (u : V → Rˣ) {ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    {L L' : Link V} (hV : V.Finite) (hψ : IsOrientedBall (thickenedOrientation o) ψ)
    (hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ V) (h : HasCrossing ψ 1 L) (h' : HasCrossing ψ (-1) L')
    (hout : L.1 \ ψ '' standardBall = L'.1 \ ψ '' standardBall) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := by
  obtain ⟨LA, LB, hT, hA, hB⟩ := h.exists_isCrossingTriple hV (.inl rfl) hψ hoff
  obtain ⟨LA', LB', hT', hA', hB'⟩ := h'.exists_isCrossingTriple hV (.inr rfl) hψ hoff
  rw [neg_neg] at hA'
  obtain rfl : LA = LB' := Subtype.ext (by rw [hA, hB', hout])
  obtain rfl : LB = LA' := Subtype.ext (by rw [hB, hA', hout])
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have key : ∀ {Lp LA LB : Link V}, IsCrossingTriple o Lp LA LB →
      SkeinModule.mk o R 1 u Lp = SkeinModule.mk o R 1 u LA + SkeinModule.mk o R 1 u LB := by
    intro Lp LA LB hT
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl (.inl (.inl
      ⟨Lp, LA, LB, hT, ?_⟩))))
    simp [sub_sub]
  refine e.injective ?_
  rw [he, he, key hT, key hT', add_comm]

end FurtherTheory.RogerYang
