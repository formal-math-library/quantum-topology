/-
Framed links in the thickened annulus that lie partly below and partly above the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.StackIsotopy
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Links separated by their heights

The part of a framed link below the annulus and the part above it can be moved into the two halves
of the annulus without passing each other.  So the class of such a link is a product.

## Main results

* `Homfly.Annulus.mk_eq_mul_of_points_eq`: the class of a link with a part below and a part above.
-/

noncomputable section

namespace Homfly.Annulus

open Set Function
open scoped ContDiff

/-- A continuous function that is negative on a framed link is bounded there by a negative
number. -/
theorem exists_forall_points_le {F : Set ℂ} (D : ClosedLink F)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (h : ∀ q ∈ D.1.points, f q.1 < 0) :
    ∃ c < 0, ∀ q ∈ D.1.points, f q.1 ≤ c := by
  obtain ⟨⟨m, n, A, C⟩, hD⟩ := D
  obtain rfl : m = 0 := IsEmbeddingFamily.arcs_eq_zero hD
  have hC : ∀ j t, f ((C j).1 t) < 0 := fun j t =>
    h _ (Or.inr (mem_iUnion.2 ⟨j, t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩))
  have key : ∀ j, ∃ c < 0, ∀ t, f ((C j).1 t) ≤ c := fun j => by
    have hp : Periodic (fun t => f ((C j).1 t)) 1 := fun t => congrArg f ((hD.2.1 j).2.2.1 t)
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (hp.compact_of_continuous one_ne_zero
      (hf.comp (hD.2.1 j).1.continuous)).exists_isGreatest (range_nonempty _)
    exact ⟨_, hC j t, fun s => ht ⟨s, rfl⟩⟩
  choose c hc hc' using key
  obtain ⟨c₀, hc₀, hle⟩ : ∃ c₀ < 0, ∀ j, c j ≤ c₀ := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨-1, by norm_num, fun j => (hn.false j).elim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_max c
      exact ⟨c j, hc j, hj⟩
  refine ⟨c₀, hc₀, ?_⟩
  rintro q (hq | hq) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  · exact j.elim0
  · obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hj
    exact (hc' j t).trans (hle j)

/-- Up to a negative number an increasing function with negative values can be the identity. -/
theorem exists_increasing_neg {c : ℝ} (hc : c < 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ≤ c, g t = t) ∧ ∀ t, g t < 0 := by
  have he : ∀ t : ℝ, 0 < deriv (fun t => c / 2 * Real.exp (-t)) t := fun t => by
    have h : HasDerivAt (fun t : ℝ => c / 2 * Real.exp (-t)) (c / 2 * (Real.exp (-t) * -1)) t :=
      ((hasDerivAt_id t).neg.exp).const_mul _
    rw [h.deriv]
    nlinarith [Real.exp_pos (-t)]
  obtain ⟨g, hg, hg', hgl, hgr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ)) (g := fun t => c / 2 * Real.exp (-t)) (by fun_prop)
    (fun t => by simp) he (hc : c < 0) (by simp; linarith)
  refine ⟨g, hg, hg', hgl, fun t => ?_⟩
  calc g t ≤ g (max t 0) := (strictMono_of_deriv_pos hg').monotone (le_max_left _ _)
    _ < 0 := by
      rw [hgr _ (le_max_right _ _)]
      nlinarith [Real.exp_pos (-max t 0)]

/-- **Links separated by their heights.**  A framed link in the thickened annulus that consists of a
link below the annulus and a link above it is the product of the two in the skein. -/
theorem mk_eq_mul_of_points_eq {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
    {D D₁ D₂ : ClosedLink region} (h : D.1.points = D₁.1.points ∪ D₂.1.points)
    (h₁ : ∀ q ∈ D₁.1.points, q.1 2 < 0) (h₂ : ∀ q ∈ D₂.1.points, 0 < q.1 2) :
    ClosedSkein.mk x v z D = mul x v z (ClosedSkein.mk x v z D₁) (ClosedSkein.mk x v z D₂) := by
  rw [mul_mk]
  refine ClosedSkein.mk_congr ?_
  obtain ⟨c₁, hc₁, hD₁⟩ := exists_forall_points_le D₁ (f := fun p => p 2) (by fun_prop) h₁
  obtain ⟨c₂, hc₂, hD₂⟩ := exists_forall_points_le D₂ (f := fun p => -p 2) (by fun_prop)
    fun q hq => neg_lt_zero.2 (h₂ q hq)
  obtain ⟨g₁, hg₁, hg₁', hgc₁, hgn₁⟩ := exists_increasing_neg (div_neg_of_neg_of_pos hc₁ two_pos)
  obtain ⟨g₂, hg₂, hg₂', hgc₂, hgn₂⟩ := exists_increasing_neg (div_neg_of_neg_of_pos hc₂ two_pos)
  let g : Fin 2 → ℝ → ℝ := ![g₁, fun t => -g₂ (-t)]
  let b : Fin 2 → ℝ → ℝ := ![fun u => u, fun u => u / 2]
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    fin_cases i
    exacts [hg₁, (hg₂.comp contDiff_neg).neg]
  have hg' : ∀ i t, 0 < deriv (g i) t := fun i t => by
    fin_cases i
    · exact hg₁' t
    · have hd := (((hg₂.differentiable (by simp) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t))).neg
      have e : deriv (g 1) t = deriv g₂ (-t) := hd.deriv.trans (by simp)
      exact e ▸ hg₂' (-t)
  have hmove : ∀ (i : Fin 2) (α β : ℝ), ∀ q ∈ (![D₁, D₂] i).1.points,
      pushPoints (radialMap α β (g i)) q = pushPoints (radialMap α β id) q := fun i α β q hq => by
    fin_cases i
    · refine pushPoints_congr (U := {p | p 2 < c₁ / 2}) (isOpen_lt (by fun_prop) continuous_const)
        (fun p hp => ?_) (show q.1 2 < c₁ / 2 by linarith [hD₁ q hq])
      simp [radialMap, g, hgc₁ _ (le_of_lt hp)]
    · refine pushPoints_congr (U := {p | -p 2 < c₂ / 2}) (isOpen_lt (by fun_prop) continuous_const)
        (fun p hp => ?_) (show -q.1 2 < c₂ / 2 by linarith [hD₂ q hq])
      simp [radialMap, g, hgc₂ _ (le_of_lt hp)]
  refine mk_eq_radialMap (a := fun _ u => 1 - u / 2) (b := b) (g := fun i _ => g i)
    (fun _ => by fun_prop) (fun i => by fin_cases i <;> simp [b] <;> fun_prop)
    (fun i => (hg i).comp contDiff_snd) (fun u hu => ?_) ![D₁, D₂] _ _ ?_ ?_
  · refine isEmbeddingFamily_radialMap (fun _ => by linarith [hu.2]) (fun i => ?_) (fun i => ?_) hg
      hg' fun i j hij _ _ _ _ s t _ => ?_
    · fin_cases i
      · simp only [b, Fin.zero_eta, Matrix.cons_val_zero]
        linarith [hu.1]
      · simp [b]
    · fin_cases i <;> simp [b] <;> linarith [hu.1]
    · have hs := hgn₁ s
      have ht := hgn₁ t
      have hs' := hgn₂ (-s)
      have ht' := hgn₂ (-t)
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;> linarith
  · have he : EqOn (radialMap 1 0 id) id (thickening region) := fun p hp => by
      ext l
      fin_cases l <;> simp [radialMap]
    have hi : ∀ i : Fin 2, pushPoints (radialMap (1 - 0 / 2) (b i 0) (g i)) ''
        (![D₁, D₂] i).1.points = (![D₁, D₂] i).1.points := fun i => by
      have hb : b i 0 = 0 := by fin_cases i <;> simp [b]
      rw [hb, zero_div, sub_zero, image_congr (hmove i 1 0), image_congr fun q hq =>
        pushPoints_congr (isOpen_thickening _) he
          (IsEmbeddingFamily.fst_mem_thickening (![D₁, D₂] i).2 hq), pushPoints_id, image_id]
    rw [iUnion_congr hi, h]
    ext q
    simp [Fin.exists_fin_two]
  · rw [iUnion_congr fun i => image_congr (hmove i _ _), points_stack]
    ext q
    simp [Fin.exists_fin_two, b]
    norm_num

end Homfly.Annulus
