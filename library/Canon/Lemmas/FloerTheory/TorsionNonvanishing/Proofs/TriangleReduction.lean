/-
Two triangle classes with the last two corners of one index differ by a class of discs.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.DualJump
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Reducing triangles to discs of the winding

Let two triangle classes of the triple of taking an index out have the distinguished point as
second corner and one third corner, and let their first corners be joined by a class of discs.
They jump alike across the dual circle, and a periodic class at the distinguished point in the
thin bands about the other circles makes their jumps across all circles of the third family
equal.  So they differ by a class of discs of the winding, with the difference of their indices
and, off the thin bands, of their multiplicities.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_class_of_triangles`: the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBandFamily wave)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- **The difference of two triangles is a class of discs.** -/
theorem exists_class_of_triangles (hs : F.IsThetaShift A j n h η ψ)
    (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {x g v : SymmetricProductSpace X d}
    (hxl : x ∈ torus (range ∘ F.lower)) (hxA : x ∈ torus (range ∘ F.family A n h))
    (hgl : g ∈ torus (range ∘ F.lower)) (hgA : g ∈ torus (range ∘ F.family A n h))
    (hvl : v ∈ torus (range ∘ F.lower))
    (hvA : v ∈ torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
    (φ₀ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h)) x g)
    {e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) x
        (F.thetaPoint A j n h ψ) v}
    {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) g
        (F.thetaPoint A j n h ψ) v}
    {μ μ₀ : ℤ} {f f₀ : X → ℤ}
    (hμ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e μ)
    (hμ₀ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ μ₀)
    (hf : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f)
    (hf₀ : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ f₀) :
    ∃ φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h)) x g,
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ (μ - μ₀) ∧
      ∀ w, (∀ l, w ∉ range (F.lower l)) → (∀ l, w ∉ range (F.family A n h l)) →
        (∀ l, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l)) →
        (∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w) →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) w φ (f w - f₀ w) := by
  classical
  have ha := F.isCurveFamily_lower
  have hB := hs.small.isCurveFamily A
  have hC := hs.small_shift.isCurveFamily (A.erase j)
  have hab := hs.small.crosses_lower_family A
  have hbc := hs.crosses
  have hac := hs.small_shift.crosses_lower_family (A.erase j)
  choose t ht₁ ht₂ using fun l => HS.exists_angle_notMem_two ha hC hB
    (Duality.crosses_symm hac) (Duality.crosses_symm hbc) l
  choose i₀ hi₀ using fun l => HS.exists_hasJump_third ha hB hC hf₀ (ht₁ l) (ht₂ l)
  choose i₁ hi₁ using fun l => HS.exists_hasJump_third ha hB hC hf (ht₁ l) (ht₂ l)
  have hdual : i₁ (F.idx j) = i₀ (F.idx j) := by
    refine hs.hasJump_dual_eq φ₀ hf hf₀ (fun hm => ?_) (fun hm => ?_) (hi₁ _) (hi₀ _)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact ht₁ (F.idx j) l (by rwa [hs.erase_idx_exp])
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact ht₂ (F.idx j) l (by rwa [hs.erase_idx_exp])
  -- the thin bands about the other circles
  have hη : (0 : ℝ) < 2 * |η| := mul_pos two_pos (abs_pos.2 hs.ne_zero)
  set G : {q // q ≠ F.idx j} → ℝ × ℝ → X :=
    fun i p => F.windBand A n i.1 (p.1, h i.1 p.1 + 2 * |η| * p.2) with hG'
  have hlt : ∀ q (p : ℝ × ℝ), |p.2| < 1 → |h q p.1 + 2 * |η| * p.2| < 1 := fun q p hp => by
    have := abs_add_le (h q p.1) (2 * |η| * p.2)
    rw [abs_mul, abs_of_pos hη] at this
    nlinarith [hb q p.1]
  have hG : IsBandFamily (∅ : Set X) G :=
    ⟨fun i => isBand_shear (F.isBand_windBand A n i.1) (hs.small.contDiff _)
        (hs.small.periodic _) hη (hb i.1),
      fun i i' p q hp hq e =>
        Subtype.ext (F.windBand_disjoint A n (hlt i.1 p hp) (hlt i'.1 q hq) e),
      fun _ _ _ => notMem_empty _⟩
  set u : ℝ := η / (2 * |η|) with hu'
  set w : ℝ × ℝ := (u * Real.cos ψ, -(u * Real.sin ψ)) with hw'
  have hu : |u| = 1 / 2 := by
    rw [hu', abs_div, abs_of_pos hη]
    field_simp [hs.ne_zero]
  have hsmall : |w.1| + |w.2| < 1 := by
    have h1 := Real.sin_sq_add_cos_sq ψ
    simp only [hw', abs_neg, abs_mul, hu]
    nlinarith [sq_abs (Real.cos ψ), sq_abs (Real.sin ψ), abs_nonneg (Real.cos ψ),
      abs_nonneg (Real.sin ψ), sq_nonneg (|Real.cos ψ| - |Real.sin ψ|)]
  have hsmall₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hwave : ∀ s, 2 * |η| * wave w s = η * Real.sin (s - ψ) := fun s => by
    have e : 2 * |η| * u = η := by
      rw [hu', mul_div_cancel₀ _ hη.ne']
    simp only [wave, hw', Real.sin_sub]
    linear_combination (Real.sin s * Real.cos ψ - Real.cos s * Real.sin ψ) * e
  obtain ⟨c, g', hg', hμc, hout, -, hjump⟩ := hG.exists_periodicClass_of_bands
    (v := 0) (v' := w) hsmall₀ hsmall hB hC hbc (e := Subtype.val) Subtype.val_injective
    (fun i => funext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [hG.bandCurve_exp hsmall₀, F.family_exp A n (hs.small.periodic _)]
      simp [G, wave])
    (fun i => funext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [hG.bandCurve_exp hsmall, hs.erase_exp i.2]
      simp [G, hwave])
    (fun l hl i p hp => by
      obtain rfl : l = F.idx j := not_not.1 fun h => hl ⟨⟨l, h⟩, rfl⟩
      rintro (⟨z, hz⟩ | ⟨z, hz⟩)
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        rw [F.family_exp A n (hs.small.periodic _)] at hz
        exact i.2 (F.windBand_disjoint A n (hs.small.abs_lt _ s) (hlt i.1 p hp) hz).symm
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        rw [hs.erase_idx_exp] at hz
        exact i.2 (F.eq_idx_of_windBand_eq_dual (q := (s, -3 / 4)) (hlt i.1 p hp) (by norm_num)
          hz.symm))
    hs.thetaPoint_mem.1 hs.thetaPoint_mem.2 (fun l => i₁ l - i₀ l)
    (fun l hl => by
      obtain rfl : l = F.idx j := not_not.1 fun h => hl ⟨⟨l, h⟩, rfl⟩
      exact sub_eq_zero.2 hdual)
  have hoff : ∀ {p : X}, (∀ l, p ∉ range (F.family A n h l)) →
      (∀ l, p ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l)) →
      p ∈ offCurves (range ∘ F.family A n h)
        (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) := fun h₂ h₃ => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, comp_apply, not_or,
      not_exists]
    exact ⟨h₂, h₃⟩
  have hμ' := Polygon.isTriangleIndex_spliceSecond ha hB hC hab hbc hac hμc hμ
  have hf' : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) (spliceSecond c e) fun p => g' p + f p :=
    fun p h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((hg' p (hoff h₂ h₃) _).2 rfl) (hf p h₁ h₂ h₃)
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_third ha hB hC hab hbc hac hxl hxA hgl hgA
    hs.thetaPoint_mem.1 hs.thetaPoint_mem.2 hvl hvA hμ₀ hμ' hf₀ hf' fun l =>
      ⟨t l, i₀ l, ht₁ l, ht₂ l, by
        have := (hjump l (t l) (ht₂ l)).add (hi₁ l)
        simpa only [neg_sub, sub_add_cancel, Pi.add_def] using this, hi₀ l⟩
  rw [zero_add] at hφ
  refine ⟨φ, hφ, fun p h₁ h₂ h₃ hp => ?_⟩
  have h0 : g' p = 0 := hout p (hoff h₂ h₃) fun i q hq => hp i.1 i.2 q.1 _ (by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hq.le)
  simpa [h0] using hmult p h₁ h₂ h₃

end FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
