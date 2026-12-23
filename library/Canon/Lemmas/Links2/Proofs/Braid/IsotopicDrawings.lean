import Canon.Braid.PlaneBraid
import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Isotopic drawings of braid words

`Canon.BraidWord.IsotopicDrawings v w` asks for a smooth family of disjoint strands in a box that
leads from the drawing of the word `v` to the drawing of `w`. The same words are related by
`Braid.PlaneBraid.Homotopic`, which deforms their geometric braids continuously and without a box.

## Main results

* `Published2.Links.Braid.isotopicDrawings_iff_homotopic`
-/

noncomputable section

open scoped ContDiff unitInterval
open Set Function
open Real (smoothTransition)

namespace Published2.Links.Braid

open _root_.Braid (PlaneBraid IsStrandFamily braidEnds strandGraph)
open _root_.Braid.PlaneBraid (ofStrands Homotopic)
open Canon.BraidWord (IsotopicDrawings strand strandX strandY)
open Clasper.BraidBall (blend)

variable {n : ℕ}

/-- An interval is fixed and the rest of the line is squeezed into a larger interval. -/
private theorem exists_squeeze {a b c d : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Injective f ∧ (∀ t ∈ Icc a b, f t = t) ∧ ∀ t, f t ∈ Ioo c d := by
  obtain ⟨f, hf, hf', hfa, hfb⟩ := Canon.exists_bounded_squeeze hbd
  obtain ⟨g, hg, hg', hga, hgb⟩ := Canon.exists_bounded_squeeze (neg_lt_neg hca)
  have hm := strictMono_of_deriv_pos hg'
  refine ⟨fun t => -g (-f t), (hg.continuous.comp hf.continuous.neg).neg,
    neg_injective.comp (hm.injective.comp (neg_injective.comp
      (strictMono_of_deriv_pos hf').injective)), fun t ht => ?_, fun t => ⟨?_, ?_⟩⟩
  · simp only [hfa t ht.2, hga (-t) (neg_le_neg ht.1), neg_neg]
  · linarith [hgb (-f t)]
  · rcases le_or_gt a (f t) with h | h
    · linarith [hga (-f t) (neg_le_neg h), hfb t]
    · linarith [hm (neg_lt_neg h), hga (-a) le_rfl]

/-- The points of the plane under the points at the height `1 - t` of curves in space. -/
private def plan (Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (p : Fin n) (t : I) : ℂ :=
  ⟨Q p (1 - t) 0, Q p (1 - t) 1⟩

private theorem strandGraph_plan {Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hQ : ∀ p z, Q p z 2 = z) : strandGraph (plan Q) =
      {x | !₂[x.1.re, x.1.im, 1 - (x.2 : ℝ)] ∈ ⋃ p, Q p '' Icc 0 1} := by
  ext ⟨z, t⟩
  simp only [strandGraph, mem_ofPred_eq, mem_iUnion]
  refine exists_congr fun p => ⟨fun h => ⟨1 - t, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, ?_⟩,
    fun ⟨y, hy, h⟩ => ?_⟩
  · ext j
    subst h
    fin_cases j <;> simp [plan, hQ]
  · obtain rfl : y = 1 - t := by
      simpa [hQ] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp [plan, h]

/-- The strands between the slides and the half turns of a word, in the places `1, …, n`. -/
private def between (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) (t : I) : ℂ :=
  blend w u p (w.length * (t : ℝ)) + 1

private theorem continuous_between (w : List (Fin (n - 1) × Bool)) (p : Fin n) :
    Continuous fun x : I × I => between w x.1 p x.2 :=
  ((Clasper.BraidBall.contDiff_blend w p).continuous.comp (by fun_prop :
    Continuous fun x : I × I => ((x.1 : ℝ), w.length * (x.2 : ℝ)))).add continuous_const

private theorem between_zero (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) :
    between w u p 0 = (p : ℕ) + 1 := by
  obtain ⟨h₀, h₁⟩ := Clasper.BraidBall.blend_re_im w u p 0
  rw [_root_.Braid.ClosedBraid.blendPoint_before w u p le_rfl] at h₀ h₁
  apply Complex.ext <;> simp [between, h₀, h₁, Canon.StrandSystem.base]

private theorem between_one (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) :
    between w u p 1 = (_root_.Braid.strandPerm w p : ℕ) + 1 := by
  obtain ⟨h₀, h₁⟩ := Clasper.BraidBall.blend_re_im w u p w.length
  rw [_root_.Braid.ClosedBraid.blendPoint_after w u p le_rfl] at h₀ h₁
  apply Complex.ext <;> simp [between, h₀, h₁, Canon.StrandSystem.base]

private theorem isStrandFamily_between (w : List (Fin (n - 1) × Bool)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsStrandFamily (between w u) where
  continuous p := (continuous_between w p).comp (continuous_const (y := (⟨u, hu⟩ : I)).prodMk
    continuous_id)
  injective t p q h := Clasper.BraidBall.blend_injective w hu _ (add_right_cancel h)
  range_zero := by simp only [between_zero]; rfl
  range_one := by
    simp only [between_one]
    exact (_root_.Braid.strandPerm w).surjective.range_comp fun k : Fin n => ((k : ℕ) : ℂ) + 1

/-- Slides deform to half turns. -/
private theorem homotopic_between (w : List (Fin (n - 1) × Bool)) :
    Homotopic (ofStrands (isStrandFamily_between w (left_mem_Icc.2 zero_le_one)))
      (ofStrands (isStrandFamily_between w (right_mem_Icc.2 zero_le_one))) :=
  ⟨fun p x => between w x.1 p x.2, continuous_between w, fun s => isStrandFamily_between w s.2,
    by simp; rfl, by simp; rfl⟩

private theorem plan_strand (w : List (Fin (n - 1) × Bool)) : plan (strand w) = between w 0 := by
  funext p t
  apply Complex.ext <;> simp [plan, between, blend, strand]

/-- The time at the height `z`. -/
private def timeAt (z : ℝ) : I := unitInterval.symm (projIcc 0 1 zero_le_one z)

private theorem timeAt_of_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : (timeAt z : ℝ) = 1 - z := by
  rw [timeAt, projIcc_of_mem _ hz, unitInterval.coe_symm_eq]

private theorem timeAt_of_le {z : ℝ} (hz : z ≤ 0) : timeAt z = 1 := by
  rw [timeAt, projIcc_of_le_left _ hz]; exact unitInterval.symm_zero

private theorem timeAt_of_ge {z : ℝ} (hz : 1 ≤ z) : timeAt z = 0 := by
  rw [timeAt, projIcc_of_right_le _ hz]; exact unitInterval.symm_one

private theorem between_timeAt (w : List (Fin (n - 1) × Bool)) (p : Fin n) (z : ℝ) :
    between w 0 p (timeAt z) = ⟨strand w p z 0, strand w p z 1⟩ := by
  rcases le_or_gt z 0 with hz | hz
  · have h : (w.length : ℝ) ≤ w.length * (1 - z) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    rw [timeAt_of_le hz, ← plan_strand]
    simp [plan, strand, Canon.BraidWord.strandX_below w p h, Canon.BraidWord.strandY_below w p h,
      Canon.BraidWord.strandX_below w p le_rfl, Canon.BraidWord.strandY_below w p le_rfl]
  rcases le_or_gt 1 z with hz' | hz'
  · have h : (w.length : ℝ) * (1 - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    rw [timeAt_of_ge hz', ← plan_strand]
    simp [plan, strand, Canon.BraidWord.strandX_above w p h, Canon.BraidWord.strandY_above w p h,
      Canon.BraidWord.strandX_above w p le_rfl, Canon.BraidWord.strandY_above w p le_rfl]
  · rw [← plan_strand, plan, timeAt_of_mem ⟨hz.le, hz'.le⟩, sub_sub_cancel]

private theorem contDiff_between_timeAt (w : List (Fin (n - 1) × Bool)) (p : Fin n) :
    ContDiff ℝ ∞ fun z => between w 0 p (timeAt z) := by
  have h := contDiff_euclidean.1 (Canon.BraidWord.contDiff_strand w p)
  have e : (fun z => between w 0 p (timeAt z)) =
      fun z => (strand w p z 0 : ℂ) + strand w p z 1 * Complex.I := funext fun z => by
    rw [between_timeAt, Complex.mk_eq_add_mul_I]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (h 0)).add
    ((Complex.ofRealCLM.contDiff.comp (h 1)).mul contDiff_const)

/-- A continuous deformation of the slides gives a smooth one in the box. -/
private theorem isotopicDrawings_of_homotopic {v w : List (Fin (n - 1) × Bool)}
    (h : Homotopic (ofStrands (isStrandFamily_between v (left_mem_Icc.2 zero_le_one)))
      (ofStrands (isStrandFamily_between w (left_mem_Icc.2 zero_le_one)))) :
    IsotopicDrawings v w := by
  obtain ⟨g, hc, hg, h0, h1⟩ := h
  obtain ⟨e, he⟩ := PlaneBraid.exists_perm_of_strandGraph_eq
    (isStrandFamily_between v (left_mem_Icc.2 zero_le_one)) (hg 0) h0.symm
  obtain ⟨f, hf⟩ := PlaneBraid.exists_perm_of_strandGraph_eq
    (isStrandFamily_between w (left_mem_Icc.2 zero_le_one)) (hg 1) h1.symm
  -- the ends stay in their places
  have hconst : ∀ t : I, (∀ s, range (fun k => g k (s, t)) = braidEnds n) → ∀ k s s',
      g k (s, t) = g k (s', t) := fun t hr k s s' =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds n)
      (f := fun s => g k (s, t)) (finite_range _).isDiscrete
      ((hc k).comp (by fun_prop)).continuousOn (fun x _ => hr x ▸ ⟨k, rfl⟩) (mem_univ _)
      (mem_univ _)
  obtain rfl : e = f := by
    refine Equiv.ext fun p => (hg 0).injective 0 ?_
    refine (congrFun (he p) 0).symm.trans (((between_zero v 0 p).trans
      (between_zero w 0 p).symm).trans ((congrFun (hf p) 0).trans ?_))
    exact hconst 0 (fun s => (hg s).range_zero) _ _ _
  have hend : ∀ t : I, t = 0 ∨ t = 1 → ∀ p s, g (e p) (s, t) = between v 0 p t ∧
      g (e p) (s, t) = between w 0 p t := fun t ht p s => by
    have hr : ∀ s, range (fun k => g k (s, t)) = braidEnds n := fun s => by
      rcases ht with rfl | rfl
      exacts [(hg s).range_zero, (hg s).range_one]
    exact ⟨(hconst t hr _ s 0).trans (congrFun (he p) t).symm,
      (hconst t hr _ s 1).trans (congrFun (hf p) t).symm⟩
  -- the plane is squeezed into the box
  obtain ⟨a, ha, ha', haf, hab⟩ := exists_squeeze (a := 1 / 2) (b := n + 1 / 2) (c := 0)
    (d := n + 1) (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)
  obtain ⟨b, hb, hb', hbf, hbb⟩ := exists_squeeze (a := -1 / 2) (b := 1 / 2) (c := -1)
    (d := 1) (by norm_num) (by norm_num) (by norm_num)
  let R : ℂ → ℂ := fun z => (a z.re : ℂ) + b z.im * Complex.I
  have hR : Continuous R := by fun_prop
  have hR' : Injective R := fun x y hxy => by
    have h₀ := congrArg Complex.re hxy
    have h₁ := congrArg Complex.im hxy
    simp [R] at h₀ h₁
    exact Complex.ext (ha' h₀) (hb' h₁)
  have hRf : ∀ (u : List (Fin (n - 1) × Bool)) p t, R (between u 0 p t) = between u 0 p t := by
    intro u p t
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := Canon.BraidWord.strand_mem_box u p (u.length * (t : ℝ))
    rw [abs_le] at h₂
    have e0 : (between u 0 p t).re = strandX u p (u.length * (t : ℝ)) := by simp [between, blend]
    have e1 : (between u 0 p t).im = strandY u p (u.length * (t : ℝ)) := by simp [between, blend]
    apply Complex.ext
    · simp only [R, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero]
      exact haf _ ⟨by linarith, by linarith⟩
    · simp only [R, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
        mul_one, zero_add]
      exact hbf _ ⟨by linarith, by linarith⟩
  -- a smooth family with the right ends, and its distance from the given one
  let S : Fin n → ℝ × ℝ → ℂ := fun p x => (1 - smoothTransition x.1) • between v 0 p (timeAt x.2) +
    smoothTransition x.1 • between w 0 p (timeAt x.2)
  have hS : ∀ p, ContDiff ℝ ∞ (S p) := fun p =>
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
      ((contDiff_between_timeAt v p).comp contDiff_snd)).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
      ((contDiff_between_timeAt w p).comp contDiff_snd))
  let H : Fin n → ℝ × ℝ → ℂ := fun p x =>
    R (g (e p) (projIcc 0 1 zero_le_one x.1, timeAt x.2))
  have hH : ∀ p, Continuous (H p) := fun p => hR.comp ((hc _).comp
    ((continuous_projIcc.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp (continuous_projIcc.comp continuous_snd))))
  have hHS : ∀ p (x : ℝ × ℝ), (x.1 ≤ 0 ∨ 1 ≤ x.1 ∨ x.2 ≤ 0 ∨ 1 ≤ x.2) → H p x = S p x := by
    rintro p ⟨s, z⟩ (hs | hs | hz)
    · simp only [H, S, projIcc_of_le_left _ hs, smoothTransition.zero_of_nonpos hs, sub_zero,
        one_smul, zero_smul, add_zero]
      exact (congrArg R (congrFun (he p) _).symm).trans (hRf v p _)
    · simp only [H, S, projIcc_of_right_le _ hs, smoothTransition.one_of_one_le hs, sub_self,
        one_smul, zero_smul, zero_add]
      exact (congrArg R (congrFun (hf p) _).symm).trans (hRf w p _)
    · have ht : timeAt z = 0 ∨ timeAt z = 1 := hz.elim (fun h => .inr (timeAt_of_le h))
        fun h => .inl (timeAt_of_ge h)
      obtain ⟨h₀, h₁⟩ := hend _ ht p (projIcc 0 1 zero_le_one s)
      simp only [H, S, ← h₁, ← h₀, ← add_smul, sub_add_cancel, one_smul]
      rw [h₀, hRf]
  have hSv : ∀ p (x : ℝ × ℝ), (x.2 ≤ 0 ∨ 1 ≤ x.2) → S p x = between v 0 p (timeAt x.2) :=
    fun p x hx => by
      rw [← hHS p x (.inr (.inr hx)), ← hRf]
      exact congrArg R (hend _ (hx.elim (fun h => .inr (timeAt_of_le h))
        fun h => .inl (timeAt_of_ge h)) _ _).1
  have toSpace : ∀ (u : List (Fin (n - 1) × Bool)) p z,
      (!₂[(between u 0 p (timeAt z)).re, (between u 0 p (timeAt z)).im, z] :
        EuclideanSpace ℝ (Fin 3)) = strand u p z := fun u p z => by
    rw [between_timeAt]
    ext j
    fin_cases j <;> simp [strand]
  -- nearby families have disjoint strands in the box
  let U : Set (Fin n → ℂ) := {y | Injective y ∧ ∀ p, (y p).re ∈ Ioo (0 : ℝ) (n + 1) ∧
    (y p).im ∈ Ioo (-1 : ℝ) 1}
  have hU : IsOpen U := by
    have : U = (⋂ p, ⋂ q, {y | p = q ∨ y p ≠ y q}) ∩ ⋂ p, {y : Fin n → ℂ |
        (y p).re ∈ Ioo (0 : ℝ) (n + 1) ∧ (y p).im ∈ Ioo (-1 : ℝ) 1} := by
      ext y
      simp only [U, mem_inter_iff, mem_iInter, mem_ofPred_eq, Injective, or_iff_not_imp_right,
        not_not]
    rw [this]
    refine (isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_).inter
      (isOpen_iInter_of_finite fun p => ?_)
    · exact isOpen_const.union (isOpen_ne_fun (continuous_apply p) (continuous_apply q))
    · exact (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply p))).inter
        (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply p)))
  have hK : IsCompact (range fun x : I × I => fun p => R (g (e p) x)) :=
    isCompact_range (continuous_pi fun p => hR.comp (hc _))
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun p q h => e.injective ((hg x.1).injective x.2 (hR' h)), fun p => ?_⟩
    simp only [R, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add]
    exact ⟨hab _, hbb _⟩)
  choose D hD hDH hDs using fun p => ((hH p).sub (hS p).continuous).exists_contDiff_approx
    (ε := fun _ => δ / 2) ⊤ continuous_const fun _ => half_pos hδ
  have hDS : ∀ p (x : ℝ × ℝ), (x.1 ≤ 0 ∨ 1 ≤ x.1 ∨ x.2 ≤ 0 ∨ 1 ≤ x.2) → D p x = 0 :=
    fun p x hx => by
      by_contra h
      exact hDs p h (sub_eq_zero.2 (hHS p x hx))
  refine ⟨fun s p z => !₂[(S p (s, z) + D p (s, z)).re, (S p (s, z) + D p (s, z)).im, z],
    fun p => ?_, fun s p z => by simp, fun s p => ⟨?_, ?_⟩, fun s hs z hz => ?_,
    iUnion_congr fun p => image_congr fun z _ => ?_,
    iUnion_congr fun p => image_congr fun z _ => ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    · exact (Complex.reCLM.contDiff.comp (hS p)).add (Complex.reCLM.contDiff.comp (hD p))
    · exact (Complex.imCLM.contDiff.comp (hS p)).add (Complex.imCLM.contDiff.comp (hD p))
    · exact contDiff_snd
  · beta_reduce
    rw [hDS p (s, 1) (by simp), hSv p (s, 1) (by simp), add_zero, toSpace]
  · beta_reduce
    rw [hDS p (s, 0) (by simp), hSv p (s, 0) (by simp), add_zero, toSpace]
  · obtain ⟨h₀, h₁⟩ : (fun p => S p (s, z) + D p (s, z)) ∈ U := by
      refine hδU (Metric.mem_thickening_iff.2 ⟨_, ⟨(⟨s, hs⟩, timeAt z), rfl⟩, ?_⟩)
      refine (dist_pi_lt_iff hδ).2 fun p => ?_
      have h := hDH p (s, z)
      have hH' : H p (s, z) = R (g (e p) (⟨s, hs⟩, timeAt z)) := by
        simp only [H, projIcc_of_mem _ hs]
      beta_reduce
      rw [← hH', dist_eq_norm]
      rw [dist_eq_norm, Pi.sub_apply, show D p (s, z) - (H p (s, z) - S p (s, z)) =
        S p (s, z) + D p (s, z) - H p (s, z) by ring] at h
      linarith
    refine ⟨fun p q h => h₀ (Complex.ext ?_ ?_), fun p => ⟨?_, ?_, ?_⟩⟩
    · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    · exact Ioo_subset_Icc_self (h₁ p).1
    · exact Ioo_subset_Icc_self (h₁ p).2
    · exact hz
  · beta_reduce
    rw [hDS p (0, z) (by simp), add_zero, ← toSpace v]
    simp [S]
  · beta_reduce
    rw [hDS p (1, z) (by simp), add_zero, ← toSpace w]
    simp [S]

/-- A smooth family of strands in the box is a deformation of the slides. -/
private theorem homotopic_of_isotopicDrawings {v w : List (Fin (n - 1) × Bool)}
    (h : IsotopicDrawings v w) :
    Homotopic (ofStrands (isStrandFamily_between v (left_mem_Icc.2 zero_le_one)))
      (ofStrands (isStrandFamily_between w (left_mem_Icc.2 zero_le_one))) := by
  obtain ⟨P, hP, hz, hend, hbox, h0, h1⟩ := h
  have hc : ∀ p, Continuous fun x : I × I => plan (P x.1) p x.2 := fun p => by
    have h := contDiff_euclidean.1 (hP p)
    have hx : Continuous fun x : I × I => ((x.1 : ℝ), 1 - (x.2 : ℝ)) := by fun_prop
    simp only [plan, Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp ((h 0).continuous.comp hx)).add
      ((Complex.continuous_ofReal.comp ((h 1).continuous.comp hx)).mul continuous_const)
  have hends : ∀ s p, plan (P s) p 0 = between v 0 p 0 ∧ plan (P s) p 1 = between v 0 p 1 :=
    fun s p => by
      rw [← plan_strand]
      simp [plan, hend s p]
  have hv := isStrandFamily_between v (left_mem_Icc.2 zero_le_one)
  have hgraph : ∀ s (u : List (Fin (n - 1) × Bool)),
      ⋃ p, P s p '' Icc 0 1 = Canon.BraidWord.geometricBraid u →
      strandGraph (plan (P s)) = strandGraph (between u 0) := fun s u h => by
    rw [strandGraph_plan (hz s), h, ← plan_strand, strandGraph_plan fun _ _ => rfl]
    rfl
  refine ⟨fun p x => plan (P x.1) p x.2, hc, fun s => ⟨fun p => (hc p).comp
    (by fun_prop : Continuous fun t : I => (s, t)), fun t p q h => ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (hbox s s.2 (1 - t) ⟨by linarith [t.2.2], by linarith [t.2.1]⟩).1 ?_
    obtain ⟨h₀, h₁⟩ := Complex.ext_iff.1 h
    ext j
    fin_cases j
    exacts [h₀, h₁, (hz s p _).trans (hz s q _).symm]
  · simpa only [hends] using hv.range_zero
  · simpa only [hends] using hv.range_one
  · exact hgraph 0 v h0
  · exact hgraph 1 w h1

/-- **Isotopic drawings are deformable braids.** Let `β` and `γ` be the geometric braids of the
words `v` and `w`, which `Braid.geometricBraid` draws from half turns, moved to the places `1, …, n`
and run through from the top to the bottom. The words have isotopic drawings in the sense of
`Canon.BraidWord.IsotopicDrawings` exactly when `β` can be deformed to `γ`. -/
theorem isotopicDrawings_iff_homotopic {v w : List (Fin (n - 1) × Bool)} {β γ : PlaneBraid n}
    (hβ : β.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid v})
    (hγ : γ.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid w}) :
    IsotopicDrawings v w ↔ β.Homotopic γ := by
  have key : ∀ {u : List (Fin (n - 1) × Bool)} {α : PlaneBraid n}, α.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid u} →
      α = ofStrands (isStrandFamily_between u (right_mem_Icc.2 zero_le_one)) := fun {u} α h => by
    refine PlaneBraid.ext (h.trans (Set.ext fun x => ?_))
    rw [mem_ofPred_eq, _root_.Braid.mk_mem_geometricBraid_iff, sub_sub_cancel]
    refine ⟨fun ⟨_, _, k, hk⟩ => ⟨k, ?_⟩, fun ⟨k, hk⟩ => ⟨by linarith [x.2.2.2],
      by linarith [x.2.2.1], k, ?_⟩⟩
    · rw [between, Clasper.BraidBall.blend_one, hk]
      apply Complex.ext <;> simp
    · rw [← hk, between, Clasper.BraidBall.blend_one]
      apply Complex.ext <;> simp
  rw [key hβ, key hγ]
  exact ⟨fun h => (homotopic_between v).symm.trans
      ((homotopic_of_isotopicDrawings h).trans (homotopic_between w)),
    fun h => isotopicDrawings_of_homotopic
      ((homotopic_between v).trans (h.trans (homotopic_between w).symm))⟩

end Published2.Links.Braid
