/-
The gaps between the legs of a configuration on a knot.
-/
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Mathlib.Data.List.TakeWhile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The gaps between the legs

A further point of the circle lies in exactly one of the gaps between the legs of a
configuration, so integrals over the gaps add up to the integral over the circle.

## Main definitions

* `Jacobi.Invariance.InGap`: a parameter lies after the last leg and before the first.
* `Jacobi.Invariance.gapIntegral`: the integral over the configurations and the last gap.

## Main results

* `Jacobi.Invariance.sum_gapIntegral`
* `Jacobi.Invariance.gapIntegral_of_no_legs`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config)

variable {t s : ℕ}

/-- The parameter of the period after `θ` for a parameter in `[0, 2π)`. -/
def afterShift (θ x : ℝ) : ℝ := if x < θ then x + 2 * Real.pi else x

/-- The parameter `θ` lies after the last of the legs and before the first. -/
def InGap (θ : ℝ) (p : Fin s → ℝ) : Prop :=
  (∀ l, p l ≠ θ) ∧ StrictMono fun l => afterShift θ (p l)

theorem afterShift_injOn (θ : ℝ) : InjOn (afterShift θ) (Ico 0 (2 * Real.pi)) := by
  intro x hx y hy h
  simp only [afterShift] at h
  split_ifs at h <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- A rotation of the list of the legs turns them. -/
theorem rotate_finRange (n : Fin s) :
    (List.finRange s).rotate n = List.ofFn fun l => finCycle n l := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_rotate, List.getElem_finRange, List.getElem_ofFn]
  ext
  simp [Fin.val_add]

/-- The legs seen from a gap are in cyclic order. -/
theorem InGap.cyclicOrder {θ : ℝ} {p : Fin s → ℝ} (h : InGap θ p)
    (hp : ∀ l, p l ∈ Ico 0 (2 * Real.pi)) :
    ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => p a < p b := by
  classical
  rcases isEmpty_or_nonempty {l // p l < θ} with hno | ⟨⟨l₀, hl₀⟩⟩
  · refine ⟨List.finRange s, List.IsRotated.refl _, ?_⟩
    rw [← List.ofFn_id, List.pairwise_ofFn]
    intro a b hab
    have := h.2 hab
    simp only [afterShift, fun l => eq_false fun hl => hno.false ⟨l, hl⟩, if_false] at this
    exact this
  · set S : Finset (Fin s) := Finset.univ.filter fun l => p l < θ with hS
    have hne : S.Nonempty := ⟨l₀, by simp [hS, hl₀]⟩
    set n := S.min' hne
    have hiff : ∀ l, p l < θ ↔ n ≤ l := by
      intro l
      refine ⟨fun hl => S.min'_le l (by simp [hS, hl]), fun hl => ?_⟩
      by_contra hlt
      have hn : p n < θ := (Finset.mem_filter.1 (S.min'_mem hne)).2
      have := h.2.monotone hl
      simp only [afterShift, hn, hlt, if_true, if_false] at this
      linarith [(hp n).1, (hp l).2]
    refine ⟨(List.finRange s).rotate n, (List.IsRotated.forall _ _), ?_⟩
    rw [rotate_finRange, List.pairwise_ofFn]
    intro a b hab
    simp only [finCycle_apply]
    rcases le_or_gt n (a + n) with ha | ha <;> rcases le_or_gt n (b + n) with hb | hb
    · have := h.2 (show a + n < b + n by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_add_eq_ite] at *; split_ifs at * <;> omega)
      simp only [afterShift, (hiff _).2 ha, (hiff _).2 hb, if_true] at this
      linarith
    · exact ((hiff _).2 ha).trans_le (not_lt.1 (mt (hiff _).1 hb.not_ge))
    · simp only [Fin.lt_def, Fin.le_def, Fin.val_add_eq_ite] at *
      split_ifs at * <;> omega
    · have := h.2 (show a + n < b + n by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_add_eq_ite] at *; split_ifs at * <;> omega)
      simp only [afterShift, mt (hiff _).1 ha.not_ge, mt (hiff _).1 hb.not_ge, if_false] at this
      exact this

/-- A parameter lies in exactly one of the gaps between legs in cyclic order. -/
theorem existsUnique_inGap {p : Fin s → ℝ} (hp : ∀ l, p l ∈ Ico 0 (2 * Real.pi)) (hs : 0 < s)
    (hcyc : ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧
      r.Pairwise fun a b => p a < p b) {θ : ℝ} (hθ : ∀ l, p l ≠ θ) :
    ∃! g : Fin s, InGap θ (p ∘ finCycle g) := by
  have := NeZero.of_pos hs
  classical
  obtain ⟨r, hr, hinc⟩ := hcyc
  have hinj : Function.Injective p := fun a b e =>
    List.inj_on_of_nodup_map ((List.pairwise_map.2 (hinc.imp fun h => h.ne)) : (r.map p).Nodup)
      (hr.perm.mem_iff.2 (List.mem_finRange a)) (hr.perm.mem_iff.2 (List.mem_finRange b)) e
  set A := r.takeWhile fun l => decide (p l < θ)
  set B := r.dropWhile fun l => decide (p l < θ)
  have hAB : A ++ B = r := List.takeWhile_append_dropWhile
  have hA : ∀ a ∈ A, p a < θ := fun a ha => by simpa using List.mem_takeWhile_imp ha
  have hB : ∀ b ∈ B, θ < p b := by
    intro b hb
    refine (hθ b).symm.lt_of_le (not_lt.1 fun hlt => ?_)
    have hBne : B ≠ [] := List.ne_nil_of_mem hb
    have hhead : ¬p (B.head hBne) < θ := by
      simpa using List.head_dropWhile_not (l := r) (fun l => decide (p l < θ)) hBne
    have hBinc : B.Pairwise fun a b => p a < p b := hinc.sublist (List.dropWhile_sublist _)
    rw [← List.cons_head_tail hBne] at hb hBinc
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hhead hlt
    · exact hhead ((List.rel_of_pairwise_cons hBinc hb).trans hlt)
  rw [← hAB, List.pairwise_append] at hinc
  have hBA : (B ++ A).Pairwise fun a b => afterShift θ (p a) < afterShift θ (p b) := by
    refine List.pairwise_append.2 ⟨hinc.2.1.imp_of_mem fun ha hb hab => ?_,
      hinc.1.imp_of_mem fun ha hb hab => ?_, fun b hb a ha => ?_⟩
    · simpa [afterShift, (hB _ ha).le.not_gt, (hB _ hb).le.not_gt] using hab
    · simpa [afterShift, hA _ ha, hA _ hb] using hab
    · simp only [afterShift, (hB b hb).le.not_gt, hA a ha, if_true, if_false]
      linarith [(hp a).1, (hp b).2]
  obtain ⟨n, hn⟩ := ((List.isRotated_append (l := B) (l' := A)).trans (hAB ▸ hr)).symm
  rw [← List.rotate_mod, List.length_finRange,
    show n % s = ((⟨n % s, Nat.mod_lt _ hs⟩ : Fin s) : ℕ) from rfl, rotate_finRange] at hn
  rw [← hn, List.pairwise_ofFn] at hBA
  set g₀ : Fin s := ⟨n % s, Nat.mod_lt _ hs⟩
  refine ⟨g₀, ⟨fun l => hθ _, fun i i' hii => hBA hii⟩, fun g hg => hinj ?_⟩
  have hmin : ∀ g₁ g₂ : Fin s, (StrictMono fun l => afterShift θ (p (finCycle g₁ l))) →
      afterShift θ (p g₁) ≤ afterShift θ (p g₂) := fun g₁ g₂ h => by
    simpa using h.monotone (Fin.zero_le (g₂ - g₁))
  exact afterShift_injOn θ (hp _) (hp _)
    (le_antisymm (hmin _ _ hg.2) (hmin _ _ fun i i' hii => hBA hii))

theorem measurableSet_inGap : MeasurableSet {q : (Fin s → ℝ) × ℝ | InGap q.2 q.1} := by
  have h : ∀ l : Fin s, Measurable fun q : (Fin s → ℝ) × ℝ => afterShift q.2 (q.1 l) := fun l =>
    Measurable.ite (measurableSet_lt ((measurable_pi_apply l).comp measurable_fst) measurable_snd)
      (((measurable_pi_apply l).comp measurable_fst).add_const _)
      ((measurable_pi_apply l).comp measurable_fst)
  have e : {q : (Fin s → ℝ) × ℝ | InGap q.2 q.1} = (⋂ l, {q | q.1 l ≠ q.2}) ∩
      ⋂ (i : Fin s) (j : Fin s) (_ : i < j),
        {q | afterShift q.2 (q.1 i) < afterShift q.2 (q.1 j)} := by
    ext q
    simp only [InGap, StrictMono, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (MeasurableSet.iInter fun l =>
    (measurableSet_eq_fun ((measurable_pi_apply l).comp measurable_fst) measurable_snd).compl).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (h i) (h j))

/-- The integral of a function over the parameters in the last gap. -/
def gapWeight (f : ℝ → ℝ) (p : Fin s → ℝ) : ℝ :=
  ∫ θ in {θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ p}, f θ

/-- The integral over the configurations and a parameter in the last gap. -/
def gapIntegral (γ : ℝ → Convergence.Space) (f : ℝ → ℝ) (D : Diagram (Fin t) (Fin s)) : ℝ :=
  ∫ c in D.knotConfigurationDomain γ, D.knotConfigurationDensity D.edgeTails γ c * gapWeight f c.1

/-- Without legs the gap is the whole circle. -/
theorem gapIntegral_of_no_legs (γ : ℝ → Convergence.Space) (f : ℝ → ℝ)
    (D : Diagram (Fin t) (Fin 0)) :
    gapIntegral γ f D =
      (∫ θ in Ico 0 (2 * Real.pi), f θ) * D.knotConfigurationIntegral γ := by
  have h : ∀ p : Fin 0 → ℝ,
      {θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ p} = Ico 0 (2 * Real.pi) := fun p => by
    ext θ
    simp [InGap, StrictMono]
  simp only [gapIntegral, gapWeight, h, integral_mul_const, knotConfigurationIntegral]
  rw [mul_comm]

theorem measurableSet_gap (p : Fin s → ℝ) :
    MeasurableSet {θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ p} :=
  measurableSet_Ico.inter (measurableSet_inGap.preimage measurable_prodMk_left)

/-- The gaps cover the circle up to the legs. -/
theorem sum_gapWeight {f : ℝ → ℝ} (hf : IntegrableOn f (Ico 0 (2 * Real.pi))) {p : Fin s → ℝ}
    (hp : ∀ l, p l ∈ Ico 0 (2 * Real.pi)) (hs : 0 < s)
    (hcyc : ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧
      r.Pairwise fun a b => p a < p b) :
    ∑ g : Fin s, gapWeight f (p ∘ finCycle g) = ∫ θ in Ico 0 (2 * Real.pi), f θ := by
  have := NeZero.of_pos hs
  have hexists : ∀ θ, θ ∉ range p → ∃! g : Fin s, InGap θ (p ∘ finCycle g) := fun θ hθ =>
    existsUnique_inGap hp hs hcyc fun l e => hθ ⟨l, e⟩
  simp only [gapWeight]
  rw [← integral_iUnion_fintype (fun g => measurableSet_gap _) (fun g g' hne => ?_)
    (fun g => hf.mono_set fun θ hθ => hθ.1)]
  · refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun θ hθ => ?_) ((finite_range p).measure_zero volume)
      obtain ⟨⟨g, hg⟩, hn⟩ := (⟨mem_iUnion.1 hθ.1, hθ.2⟩ : (∃ g, θ ∈ _) ∧ θ ∉ Ico _ _)
      exact absurd hg.1 hn
    · refine measure_mono_null (fun θ hθ => ?_) ((finite_range p).measure_zero volume)
      by_contra hn
      obtain ⟨g, hg, -⟩ := hexists θ hn
      exact hθ.2 (mem_iUnion.2 ⟨g, hθ.1, hg⟩)
  · refine disjoint_left.2 fun θ hθ hθ' => hne ?_
    refine (hexists θ ?_).unique hθ.2 hθ'.2
    rintro ⟨l, hl⟩
    exact hθ.2.1 ((finCycle g).symm l) (by simpa using hl)

theorem stronglyMeasurable_gapWeight {f : ℝ → ℝ} (hf : Measurable f) :
    StronglyMeasurable (gapWeight f : (Fin s → ℝ) → ℝ) := by
  have hm : StronglyMeasurable fun q : (Fin s → ℝ) × ℝ =>
      ({q : (Fin s → ℝ) × ℝ | q.2 ∈ Ico 0 (2 * Real.pi) ∧ InGap q.2 q.1}).indicator
        (fun q => f q.2) q :=
    (hf.comp measurable_snd).stronglyMeasurable.indicator
      ((measurableSet_Ico.preimage measurable_snd).inter measurableSet_inGap)
  convert hm.integral_prod_right' (ν := (volume : Measure ℝ)) using 1
  funext p
  rw [gapWeight, ← integral_indicator (measurableSet_gap p)]
  rfl

/-- Turning the legs sums the gaps. -/
theorem sum_gapIntegral {γ : ℝ → Convergence.Space} {f : ℝ → ℝ} (hm : Measurable f)
    (hf : IntegrableOn f (Ico 0 (2 * Real.pi))) {D : Diagram (Fin t) (Fin s)}
    (hD : IntegrableOn (D.knotConfigurationDensity D.edgeTails γ) (D.knotConfigurationDomain γ))
    (hmeas : MeasurableSet (D.knotConfigurationDomain γ)) (hs : 0 < s) :
    ∑ g : Fin s, gapIntegral γ f (rotateLegs g D) =
      (∫ θ in Ico 0 (2 * Real.pi), f θ) * D.knotConfigurationIntegral γ := by
  have := NeZero.of_pos hs
  have hmove : ∀ g : Fin s, gapIntegral γ f (rotateLegs g D) =
      ∫ c in D.knotConfigurationDomain γ,
        D.knotConfigurationDensity D.edgeTails γ c * gapWeight f (c.1 ∘ (finCycle g).symm) := by
    intro g
    rw [gapIntegral, rotateLegs,
      ← renameConfig_preimage_domain (f := Equiv.refl (Fin t)) (isRotated_map_finCycle g) D γ,
      ← (measurePreserving_renameConfig (Equiv.refl (Fin t)) (finCycle g)).setIntegral_preimage_emb
        (renameConfig (Equiv.refl (Fin t)) (finCycle g)).measurableEmbedding
        (fun c => D.knotConfigurationDensity D.edgeTails γ c *
          gapWeight f (c.1 ∘ (finCycle g).symm))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show _ * _ = _
    rw [knotConfigurationDensity_rename _ _ D (isEdgeDirection_edgeTails D) γ
      (isEdgeDirection_edgeTails _)]
    congr 2
    funext l
    simp
  have hsymm : ∀ g : Fin s, (finCycle g).symm = finCycle (-g) := fun g => by
    refine Equiv.ext fun l => ?_
    simp [sub_eq_add_neg]
  have hint : ∀ g : Fin s, IntegrableOn (fun c : Config t s =>
      D.knotConfigurationDensity D.edgeTails γ c * gapWeight f (c.1 ∘ (finCycle g).symm))
      (D.knotConfigurationDomain γ) := fun g => by
    refine Integrable.mul_bdd (c := ∫ θ in Ico 0 (2 * Real.pi), ‖f θ‖) hD
      ((stronglyMeasurable_gapWeight hm).comp_measurable (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun c => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set hf.norm (Filter.Eventually.of_forall fun θ => norm_nonneg _)
      (Filter.Eventually.of_forall fun θ hθ => hθ.1)
  rw [Finset.sum_congr rfl fun g _ => hmove g, ← integral_finsetSum _ fun g _ => hint g,
    knotConfigurationIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun c hc => ?_
  simp only [hsymm]
  rw [show (∑ x, D.knotConfigurationDensity D.edgeTails γ c *
        gapWeight f (c.1 ∘ finCycle (-x))) =
      ∑ g, D.knotConfigurationDensity D.edgeTails γ c * gapWeight f (c.1 ∘ finCycle g) from
    Equiv.sum_comp (Equiv.neg (Fin s)) fun g =>
      D.knotConfigurationDensity D.edgeTails γ c * gapWeight f (c.1 ∘ finCycle g),
    ← Finset.mul_sum, sum_gapWeight hf hc.1 hs hc.2.1, mul_comm]

end Jacobi.Invariance
