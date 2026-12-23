/-
Classes and coordinates of brick webs, and the round trip of a step.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Transfer
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFamilies

/-!
# Classes of brick webs

Two families of heights are of one class for `a` and `b` when their other heights agree, and the
coordinates of the class are then the heights of `a`, times `x_a - x_b`.  The round trip of a step
is, up to sign, the product of the differences of two variables to minus their Euler
characteristic, so it is a unit along a diagonal whose characteristic is zero.

## Main definitions

* `FloerLinks.ClassCyclic.classFamily`, `FloerLinks.ClassCyclic.IsCoordinate`.

## Main results

* `FloerLinks.ClassCyclic.isCoordinate_height`,
  `FloerLinks.ClassCyclic.swapCoordinate_mem`: coordinates and heights.
* `FloerLinks.ClassCyclic.stepRoundTrip`: the round trip of a step along a diagonal.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {a b : Fin N} {𝓐 : FunctionRing N} {H H' : ℤ × ℤ →₀ ℤ}

/-- The colourings of the class of a family. -/
abbrev brickClass (a b : Fin N) (h : HeightFamily H N) :
    Set (Fin (web H).numEdges → Finset (Fin N)) :=
  classOf a b (familyColouring H h.1)

variable {h₀ : HeightFamily H N}

/-- The family of a colouring of a class. -/
def classFamily (γ : brickClass a b h₀) : HeightFamily H N :=
  (colouringEquiv H N).symm ⟨γ.1, γ.2.1⟩

/-- The colouring of the family of a colouring of a class. -/
theorem familyColouring_classFamily (γ : brickClass a b h₀) :
    familyColouring H (classFamily γ).1 = γ.1 :=
  congrArg Subtype.val ((colouringEquiv H N).apply_symm_apply ⟨γ.1, γ.2.1⟩)

/-- Two families are of one class when their heights off `a` and `b` agree. -/
theorem sameClass_familyColouring_iff (h h' : HeightFamily H N) :
    SameClass a b (familyColouring H h.1) (familyColouring H h'.1) ↔
      ∀ x, x ≠ a → x ≠ b → h.1 x = h'.1 x := by
  constructor
  · intro hs x hxa hxb
    refine jump_injective fun s => ?_
    by_cases hH : jump H s = 0
    · rw [h.2.jump_eq_zero x hH, h'.2.jump_eq_zero x hH]
    obtain ⟨e, rfl⟩ := exists_segmentOf_eq hH
    have := hs e x hxa hxb
    simp only [familyColouring, Finset.mem_filter, Finset.mem_univ, true_and] at this
    by_cases hj : jump (h.1 x) (segmentOf H e) = 0
    · rw [hj]
      exact (not_not.1 fun hn => this.2 hn hj).symm
    · rw [(h.2.jump_eq hj).1, (h'.2.jump_eq (this.1 hj)).1]
  · intro hs e x hxa hxb
    simp only [familyColouring, Finset.mem_filter, hs x hxa hxb]

/-- The heights off `a` and `b` are those of the class. -/
theorem classFamily_eq (γ : brickClass a b h₀) {x : Fin N} (hxa : x ≠ a) (hxb : x ≠ b) :
    (classFamily γ).1 x = h₀.1 x :=
  ((sameClass_familyColouring_iff h₀ _).1 (by rw [familyColouring_classFamily]; exact γ.2.2) x
    hxa hxb).symm

/-- The heights of `a` and `b` add up to the same on a class. -/
theorem classFamily_add_eq (hab : a ≠ b) (γ : brickClass a b h₀) :
    (classFamily γ).1 a + (classFamily γ).1 b = h₀.1 a + h₀.1 b := by
  have key : ∀ h : HeightFamily H N,
      h.1 a + h.1 b + ∑ x ∈ (Finset.univ.erase a).erase b, h.1 x = H := fun h => by
    have hb : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
    rw [add_assoc, Finset.add_sum_erase _ _ hb, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact h.2.1
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, (classFamily γ).1 x =
      ∑ x ∈ (Finset.univ.erase a).erase b, h₀.1 x := Finset.sum_congr rfl fun x hx =>
    classFamily_eq γ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx)
  have := (key (classFamily γ)).trans (key h₀).symm
  rw [hrest] at this
  exact add_right_cancel this

/-- The class of a family, from its heights. -/
theorem mem_brickClass {h : HeightFamily H N}
    (hh : ∀ x, x ≠ a → x ≠ b → h₀.1 x = h.1 x) : familyColouring H h.1 ∈ brickClass a b h₀ :=
  ⟨h.2.isColouring, (sameClass_familyColouring_iff h₀ h).2 hh⟩

/-- The family of the colouring of a family. -/
theorem classFamily_mk {h : HeightFamily H N} (hm : familyColouring H h.1 ∈ brickClass a b h₀) :
    classFamily (⟨familyColouring H h.1, hm⟩ : brickClass a b h₀) = h :=
  familyColouring_injective (familyColouring_classFamily _)

/-- An integral function on a class that, times `x_a - x_b`, lies in the algebra. -/
def IsCoordinate (𝓐 : FunctionRing N) (a b : Fin N) {h₀ : HeightFamily H N}
    (f : brickClass a b h₀ → ℤ) : Prop :=
  (fun γ => (f γ : RatFunInt N) * diagonal ℤ a b) ∈ classAlgebra 𝓐 a b (brickClass a b h₀)

namespace IsCoordinate

variable {f g : brickClass a b h₀ → ℤ}

/-- Constants are coordinates. -/
theorem const (c : ℤ) : IsCoordinate 𝓐 a b fun _ : brickClass a b h₀ => c :=
  const_mem_classAlgebra (mul_mem (intCast_mem _ c) (𝓐.algebraMap_mem _))

/-- Differences of coordinates are coordinates. -/
theorem sub (hf : IsCoordinate 𝓐 a b f) (hg : IsCoordinate 𝓐 a b g) :
    IsCoordinate 𝓐 a b fun γ => f γ - g γ := by
  unfold IsCoordinate at hf hg ⊢
  convert sub_mem hf hg using 1
  funext γ
  simp [sub_mul]

/-- Sums of coordinates are coordinates. -/
theorem add (hf : IsCoordinate 𝓐 a b f) (hg : IsCoordinate 𝓐 a b g) :
    IsCoordinate 𝓐 a b fun γ => f γ + g γ := by
  unfold IsCoordinate at hf hg ⊢
  convert add_mem hf hg using 1
  funext γ
  simp [add_mul]

/-- Integral multiples of coordinates are coordinates. -/
theorem smul (c : ℤ) (hf : IsCoordinate 𝓐 a b f) : IsCoordinate 𝓐 a b fun γ => c * f γ := by
  unfold IsCoordinate at hf ⊢
  convert zsmul_mem hf c using 1
  funext γ
  simp [mul_assoc]

/-- A function equal to a coordinate is one. -/
theorem congr (hf : IsCoordinate 𝓐 a b f) (h : ∀ γ, g γ = f γ) : IsCoordinate 𝓐 a b g := by
  rwa [funext h]

end IsCoordinate

/-- The change of the height of `a` across a segment is a coordinate. -/
theorem isCoordinate_jump (s : Segment) :
    IsCoordinate 𝓐 a b fun γ : brickClass a b h₀ => jump ((classFamily γ).1 a) s := by
  by_cases hs : jump H s = 0
  · exact (IsCoordinate.const 0).congr fun γ => (classFamily γ).2.jump_eq_zero a hs
  obtain ⟨e, rfl⟩ := exists_segmentOf_eq hs
  have hmem : swapCoordinate a b (brickClass a b h₀) e ∈ classAlgebra 𝓐 a b (brickClass a b h₀) :=
    Algebra.subset_adjoin ⟨e, rfl⟩
  unfold IsCoordinate
  convert zsmul_mem hmem (jump H (segmentOf H e)).sign using 1
  funext γ
  simp only [Pi.smul_apply, swapCoordinate, zsmul_eq_mul, ← familyColouring_classFamily γ,
    familyColouring, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (classFamily γ).2.2 a (segmentOf H e) with h | h
  · simp [h]
  · simp [h, Int.sign_eq_zero_iff_zero, hs]

/-- **The heights of `a` are coordinates.** -/
theorem isCoordinate_height (q : ℤ × ℤ) :
    IsCoordinate 𝓐 a b fun γ : brickClass a b h₀ => (classFamily γ).1 a q := by
  classical
  set s := Finset.univ.biUnion fun γ : brickClass a b h₀ =>
    ((classFamily γ).1 a).support.image Prod.snd
  obtain ⟨B, hB⟩ : BddAbove (s : Set ℤ) := s.finite_toSet.bddAbove
  obtain ⟨i, j⟩ := q
  induction k : (B + 1 - j).toNat generalizing j with
  | zero =>
    refine (IsCoordinate.const 0).congr fun γ => ?_
    by_contra h0
    have := hB (Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ γ,
      Finset.mem_image.2 ⟨(i, j), Finsupp.mem_support_iff.2 h0, rfl⟩⟩)
    omega
  | succ k ih =>
    refine ((ih (j + 1) (by omega)).sub (isCoordinate_jump ((i, j + 1), 0))).congr fun γ => ?_
    simp [jump, leftBrick, rightBrick]

/-- A coordinate of the other web follows from those of the heights there. -/
theorem swapCoordinate_mem {h₁ : HeightFamily H' N}
    (π : brickClass a b h₀ → brickClass a b h₁)
    (hπ : ∀ q, IsCoordinate 𝓐 a b fun γ => (classFamily (π γ)).1 a q) (e : Fin (web H').numEdges) :
    (fun γ => swapCoordinate a b (brickClass a b h₁) e (π γ)) ∈
      classAlgebra 𝓐 a b (brickClass a b h₀) := by
  have key := ((hπ (leftBrick (segmentOf H' e))).sub (hπ (rightBrick (segmentOf H' e)))).smul
    (jump H' (segmentOf H' e)).sign
  unfold IsCoordinate at key
  convert key using 1
  funext γ
  show swapCoordinate a b _ e (π γ) =
    ((_ * jump ((classFamily (π γ)).1 a) (segmentOf H' e) : ℤ) : RatFunInt N) * _
  simp only [swapCoordinate, ← familyColouring_classFamily (π γ), familyColouring,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (classFamily (π γ)).2.2 a (segmentOf H' e) with h | h
  · simp [h]
  · rw [h, if_pos (by simpa [Int.sign_eq_zero_iff_zero] using jump_segmentOf_ne H' e)]
    rcases Int.sign_trichotomy (jump H' (segmentOf H' e)) with e' | e' | e'
    · simp [e']
    · exact absurd (Int.sign_eq_zero_iff_zero.1 e') (jump_segmentOf_ne H' e)
    · simp [e']

variable {p : ℤ × ℤ} {m m' : ℕ}

/-- **The round trip of a step along a diagonal.**  Times `x_a - x_b` to the Euler characteristic of
the pair, it is a unit. -/
theorem stepRoundTrip (𝓐 : FunctionRing N) [IsClassRing a b 𝓐] (hab : a ≠ b)
    {W : ℕ → FoamBetween (web H) (web H')}
    {W' : ℕ → FoamBetween (web H') (web H)} (hW : IsStepFoams N p m W)
    (hW' : IsStepFoams N p m' W') {h : HeightFamily H N} {h' : HeightFamily H' N}
    (hs : IsStep p h.1 h'.1 ∨ IsStep p h'.1 h.1)
    (hf : IsFillable (Γ := web H) (familyColouring H h.1) ∨
      IsFillable (Γ := web H') (familyColouring H' h'.1)) :
    ∃ w w', (∀ t, colourMatrix N (W t) (familyColouring H h.1) (familyColouring H' h'.1) =
        w * stepPower p h.1 h'.1 t ∧
      colourMatrix N (W' t) (familyColouring H' h'.1) (familyColouring H h.1) =
        w' * stepPower p h.1 h'.1 t) ∧
      w * w' ≠ 0 ∧
      (diagonal ℤ a b ^ stepEuler p h.1 h'.1 a b * (w * w'))⁻¹ ∈ 𝓐 := by
  classical
  obtain ⟨hb, ha⟩ : IsFillable (Γ := web H) (familyColouring H h.1) ∧
      IsFillable (Γ := web H') (familyColouring H' h'.1) := by
    obtain ⟨c, h₁, h₂⟩ := hW.exists_colouring h h' hs
    obtain ⟨c', h₁', h₂'⟩ := hW'.exists_colouring h' h hs.symm
    rcases hf with hf | hf
    · exact ⟨hf, h₂ ▸ IsFillable.of_foams (W 0) (W' 0) c c' (h₂.trans h₁'.symm) (h₁ ▸ hf)
        (h₂' ▸ hf)⟩
    · exact ⟨h₂' ▸ IsFillable.of_foams (W' 0) (W 0) c' c (h₂'.trans h₁.symm) (h₁' ▸ hf) (h₂ ▸ hf),
        hf⟩
  obtain ⟨w, hw, hsq⟩ := hW.exists_weight h h' hs hb ha
  obtain ⟨w', hw', hsq'⟩ := hW'.exists_weight h' h hs.symm ha hb
  have hoff : ∀ x q, q ≠ p → h'.1 x q = h.1 x q := fun x q hq =>
    hs.elim (fun hs => (hs x).1 q hq) fun hs => ((hs x).1 q hq).symm
  rw [stepSquare_comm hoff] at hsq'
  have nb := (webSquare_ne_zero_iff (Γ := web H) _).2 hb
  have na := (webSquare_ne_zero_iff (Γ := web H') _).2 ha
  set E := fun x : Fin N × Fin N =>
    algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (X x.1 - X x.2) ^
      (-stepEuler p h.1 h'.1 x.1 x.2)
  have hww : (w * w') ^ 2 = (∏ x ∈ pigmentPairs N, E x) ^ 2 := by
    refine mul_right_cancel₀ (mul_ne_zero nb na) ?_
    calc (w * w') ^ 2 * (_ * _) = (w ^ 2 * webSquare (Γ := web H) (familyColouring H h.1)) *
          (w' ^ 2 * webSquare (Γ := web H') (familyColouring H' h'.1)) := by ring
      _ = _ := by rw [hsq, hsq']; simp only [stepSquare, E]; ring
  obtain ⟨e, he, hpow⟩ : ∃ e ∈ pigmentPairs N, ∃ u : RatFunInt N, u⁻¹ ∈ 𝓐 ∧
      diagonal ℤ a b ^ stepEuler p h.1 h'.1 a b * E e = u ∧
      (e = (a, b) ∨ e = (b, a)) := by
    rcases lt_or_gt_of_ne hab with hl | hl
    · refine ⟨(a, b), by simp [pigmentPairs, hl], 1, by simp [one_mem], ?_, Or.inl rfl⟩
      show diagonal ℤ a b ^ _ * diagonal ℤ a b ^ _ = 1
      rw [← zpow_add₀ (diagonal_ne_zero (R := ℤ) hab), add_neg_cancel, zpow_zero]
    · refine ⟨(b, a), by simp [pigmentPairs, hl], (-1) ^ (-stepEuler p h.1 h'.1 a b), ?_, ?_,
        Or.inr rfl⟩
      · rcases Int.even_or_odd (-stepEuler p h.1 h'.1 a b) with hh | hh <;>
          simp [hh.neg_one_zpow, one_mem]
      · have hsymm : stepEuler p h.1 h'.1 b a = stepEuler p h.1 h'.1 a b := by
          simp only [stepEuler, legCount_sub_comm (h.1 b) (h.1 a),
            iff_comm (a := h'.1 b p = h.1 b p)]
        simp only [E, hsymm]
        rw [← neg_sub (X a : MvPolynomial (Fin N) ℤ), map_neg, ← neg_one_mul (algebraMap _ _ _),
          mul_zpow, mul_left_comm]
        show _ * (diagonal ℤ a b ^ _ * diagonal ℤ a b ^ _) = _
        rw [← zpow_add₀ (diagonal_ne_zero (R := ℤ) hab), add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨u, hu, hue, hcase⟩ := hpow
  have hE : ∀ x ∈ pigmentPairs N, E x ≠ 0 := fun x hx =>
    zpow_ne_zero _ (diagonal_ne_zero (R := ℤ) (Finset.mem_filter.1 hx).2.ne)
  refine ⟨w, w', fun t => ⟨hw t, by rw [hw' t, stepPower_comm p h.1 h'.1]⟩, fun h0 => ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 hE (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (hww.symm.trans (by rw [h0]; simp)))
  have hsign : (diagonal ℤ a b ^ stepEuler p h.1 h'.1 a b * ∏ x ∈ pigmentPairs N, E x)⁻¹ ∈
      𝓐 := by
    rw [← Finset.mul_prod_erase _ E he, ← mul_assoc, hue, mul_inv, ← Finset.prod_inv_distrib]
    refine mul_mem hu (prod_mem fun x hx => ?_)
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    have hlt := (Finset.mem_filter.1 hx).2
    rw [← zpow_neg]
    refine zpow_diagonal_mem (a := a) (b := b) hlt.ne (fun h1 => ?_) (fun h1 => ?_) _ <;>
      rcases hcase with rfl | rfl <;>
      first
        | exact hne h1
        | (have := (Finset.mem_filter.1 he).2
           simp only [Prod.ext_iff] at h1
           obtain ⟨h₁, h₂⟩ := h1
           rw [h₁, h₂] at hlt
           exact lt_asymm hlt this)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hww with hz | hz
  · rwa [hz]
  · rw [hz, mul_neg, inv_neg]
    exact neg_mem hsign

end FloerLinks.ClassCyclic
