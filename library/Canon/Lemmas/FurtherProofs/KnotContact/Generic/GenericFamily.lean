/-
Families of knots and points in general position.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordJets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Folds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Multijets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SmallChange
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Submersions

/-!
# Generic families of knots and points

A family of knots with a moving point is changed by adding a trigonometric polynomial to the knots
and a vector to the point, at given times.  For almost all choices the conditions for degenerate
chords, and for lines that meet the knot and the point three times, are met transversely.  Then a
count of dimensions leaves only simple folds.

## Main results

* `KnotContact.exists_generic_family`
-/

open Set Filter Topology MeasureTheory Function
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- A linear map to a space of larger dimension is not onto. -/
theorem not_surjective_of_finrank_lt {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] {A : W →L[ℝ] L}
    (h : Module.finrank ℝ W < Module.finrank ℝ L) : ¬ Surjective A := fun hA =>
  (LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) hA).not_gt h

/-- Tuples of different points form an open set. -/
theorem isOpen_setOf_injective_space (n : ℕ) : IsOpen {x : Fin n → Space | Injective x} := by
  have h : {x : Fin n → Space | Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x
    simp [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- **Generic families of knots and points.**  A family of knots and a moving point can be changed
at given times, by as little as one likes, so that all degenerate chords are simple folds there, and
no line that is normal to the knot at two points meets the link a third time. -/
theorem exists_generic_family {F : ℝ → SpaceKnot} (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    {P : ℝ → Space} (hP : ContDiff ℝ ∞ P) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hc : HasCompactSupport β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : (Fin 9 → Fin 3 → ℂ) × Space) (G : ℝ → SpaceKnot) (Q : ℝ → Space), ‖c‖ < δ ∧
      (∀ t s, G t 0 s = F t 0 s + β t • wave c.1 s) ∧ (∀ t, Q t = P t + β t • c.2) ∧
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => G x.1 0 x.2) ∧ ContDiff ℝ ∞ Q ∧
      (∀ t, β t = 0 → G t = F t ∧ Q t = P t) ∧
      ∀ t, β t ≠ 0 → HasSimpleFolds G Q t ∧
        HasSimpleLines (unitConormal (G t) ∪ unitFibre (Q t)) := by
  obtain ⟨ε, hε, hG⟩ := exists_forall_norm_lt_exists hF hβ.continuous hc
  let _ : MeasurableSpace ((Fin 9 → Fin 3 → ℂ) × Space) := borel _
  have : BorelSpace ((Fin 9 → Fin 3 → ℂ) × Space) := ⟨rfl⟩
  let μ : Measure ((Fin 9 → Fin 3 → ℂ) × Space) := .addHaar
  have hper : ∀ t, Periodic (F t 0) (2 * Real.pi) := fun t => (F t).periodic 0
  have h2 : ∀ z : Fin 2 → Fin 3 → Space, z 0 0 ≠ z 1 0 → Injective fun i => z i 0 :=
    fun z hz i j => by fin_cases i <;> fin_cases j <;> simp [hz, hz.symm]
  have hx : ∀ i, ContDiff ℝ ∞ ((![fun w => w.2.1, fun w => w.2.2] : Fin 2 → ℝ × ℝ × ℝ → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨contDiff_snd.fst, contDiff_snd.snd⟩
  have hO : IsOpen {y : (Fin 3 → Space) × (Fin 3 → Space) | y.1 0 ≠ y.2 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  -- the point is off the knot
  have ha := ae_surjective_jets (n := 1) (by norm_num) hF hper hP hβ (W := ℝ × ℝ) contDiff_fst
    (x := fun _ => Prod.snd) (fun _ => contDiff_snd) (R := fun z => z.1 0 0 - z.2.1)
    (by fun_prop) (fun v => ⟨(0, -v, 0), fun z ε => by simp; abel⟩) (Ψ := id) contDiff_id
    (O := univ) isOpen_univ (fun z _ => injective_of_subsingleton _) (fun y _ _ => by
      rw [fderiv_id]; exact surjective_id) μ
  -- pairs of points of the knot: a Hessian without diagonal, degenerate chords, and degenerate
  -- chords along which the knot is not curved
  have hb := ae_surjective_jets (n := 2) (by norm_num) hF hper hP hβ contDiff_fst hx
    (R := fun z => (z.1 0, z.1 1)) (by fun_prop) (fun v => ⟨(![v.1, v.2], 0, 0), fun z ε => rfl⟩)
    contDiff_flatMap hO (fun z hz => h2 z.1 hz) (fun y hy _ => surjective_fderiv_flatMap hy) μ
  have hc := ae_surjective_jets (n := 2) (by norm_num) hF hper hP hβ contDiff_fst hx
    (R := fun z => (z.1 0, z.1 1)) (by fun_prop) (fun v => ⟨(![v.1, v.2], 0, 0), fun z ε => rfl⟩)
    contDiff_chordMap (hO.inter (isOpen_ne_fun contDiff_flatMap.snd.continuous continuous_const))
    (fun z hz => h2 z.1 hz.1) (fun y hy _ => surjective_fderiv_chordMap hy.1 hy.2) μ
  have hc' := ae_surjective_jets (n := 2) (by norm_num) hF hper hP hβ contDiff_fst hx
    (R := fun z => (z.1 0, z.1 1)) (by fun_prop) (fun v => ⟨(![v.1, v.2], 0, 0), fun z ε => rfl⟩)
    contDiff_chordMap_inner
    (hO.inter (isOpen_ne_fun contDiff_flatMap.snd.fst.continuous continuous_const))
    (fun z hz => h2 z.1 hz.1) (fun y hy _ => surjective_fderiv_chordMap_inner hy.1 hy.2) μ
  -- a point of the knot and the given one
  have hd := ae_surjective_jets (n := 1) (by norm_num) hF hper hP hβ (W := ℝ × ℝ) contDiff_fst
    (x := fun _ => Prod.snd) (fun _ => contDiff_snd) (R := fun z => (z.1 0, z.2.1)) (by fun_prop)
    (fun v => ⟨(fun _ => v.1, v.2, 0), fun z ε => rfl⟩) contDiff_footMap
    (O := {y | y.1 0 ≠ y.2}) (isOpen_ne_fun (by fun_prop) (by fun_prop))
    (fun z _ => injective_of_subsingleton _) (fun y hy _ => surjective_fderiv_footMap hy) μ
  -- three points on a line
  have he := ae_surjective_jets (n := 3) le_rfl hF hper hP hβ (W := ℝ × (Fin 3 → ℝ) × ℝ)
    contDiff_fst (x := fun i w => w.2.1 i) (by fun_prop)
    (R := fun z => ((fun i => z.1 i 0, fun i => z.1 i 1), z.2.2.2.2)) (by fun_prop)
    (fun v => ⟨(fun i => ![v.1.1 i, v.1.2 i, 0], 0, (0, 0, v.2)), fun z ε => rfl⟩) contDiff_lineMap
    (O := {y | Injective y.1.1}) ((isOpen_setOf_injective_space 3).preimage (by fun_prop))
    (fun z hz => hz) (fun y hy _ => surjective_fderiv_lineMap (hy.ne (by decide))) μ
  have hf := ae_surjective_jets (n := 2) (by norm_num) hF hper hP hβ (W := ℝ × (Fin 2 → ℝ) × ℝ)
    contDiff_fst (x := fun i w => w.2.1 i) (by fun_prop)
    (R := fun z => ((fun i => z.1 i 0, fun i => z.1 i 1), z.2.1, z.2.2.2.2)) (by fun_prop)
    (fun v => ⟨(fun i => ![v.1.1 i, v.1.2 i, 0], v.2.1, (0, 0, v.2.2)), fun z ε => rfl⟩)
    contDiff_pointLineMap (O := {y | Injective y.1.1})
    ((isOpen_setOf_injective_space 2).preimage (by fun_prop)) (fun z hz => hz)
    (fun y hy _ => surjective_fderiv_pointLineMap (hy.ne (by decide))) μ
  obtain ⟨c, ⟨ha, hb, hc, hc', hd, he, hf⟩, hcε⟩ := (Measure.dense_of_ae (ha.and (hb.and (hc.and
    (hc'.and (hd.and (he.and hf))))))).exists_mem_open Metric.isOpen_ball
      ⟨(0 : (Fin 9 → Fin 3 → ℂ) × Space), Metric.mem_ball_self (lt_min hε hδ)⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hcε
  obtain ⟨G, hG⟩ := hG c.1 ((norm_fst_le c).trans_lt hcε.1)
  let Q : ℝ → Space := fun t => P t + β t • c.2
  have hQ : ∀ t, Q t = P t + β t • c.2 := fun t => rfl
  have hne : ∀ t, β t ≠ 0 → ∀ s, G t 0 s ≠ Q t := fun t ht s h => not_surjective_of_finrank_lt
    (by simp) (ha _ Q hG hQ (t, s) ht trivial (sub_eq_zero.2 h))
  refine ⟨c, G, Q, hcε.2, hG, hQ, ?_, hP.add (hβ.smul contDiff_const),
    fun t ht => ⟨Knot.Link.ext fun i s => ?_, ?_⟩,
    fun t ht => ⟨⟨hne t ht, fun s s' h h0 => ?_, fun s s' h h0 h1 => ?_, fun s h0 => ?_⟩,
      hasSimpleLines_of_forall_ne (fun x r h h0 => ?_) fun x r h h0 => ?_⟩⟩
  · simp only [hG]
    exact hF.add ((hβ.comp contDiff_fst).smul
      (contDiff_wave.comp (contDiff_const.prodMk contDiff_snd)))
  · rw [Subsingleton.elim i 0, hG, ht, zero_smul, add_zero]
  · rw [hQ, ht, zero_smul, add_zero]
  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
      (hc _ Q hG hQ (t, s, s') ht ⟨h, fun h' => not_surjective_of_finrank_lt (by simp)
        (hb _ Q hG hQ (t, s, s') ht h (Prod.ext ?_ h'))⟩ h0)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    exact Prod.ext h1 (congrArg Prod.fst h2)
  · have h2 : (flatMap (jet (G t 0) s, jet (G t 0) s')).2.1 =
        ⟪deriv (G t 0) s, deriv (G t 0) s⟫ + ⟪G t 0 s - G t 0 s', deriv (deriv (G t 0)) s⟫ := rfl
    rw [h1, add_zero] at h2
    exact not_surjective_of_finrank_lt (by simp) (hc' _ Q hG hQ (t, s, s') ht ⟨h, fun h' =>
      (G t).deriv_ne_zero 0 s (inner_self_eq_zero.1 (h2.symm.trans h'))⟩ (Prod.ext h0 h1))
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
      (hd _ Q hG hQ (t, s) ht (hne t ht s) h0)
  · exact not_surjective_of_finrank_lt (by simp) (he _ Q hG hQ (t, x, r) ht h h0)
  · exact not_surjective_of_finrank_lt (by simp) (hf _ Q hG hQ (t, x, r) ht h h0)

end KnotContact
