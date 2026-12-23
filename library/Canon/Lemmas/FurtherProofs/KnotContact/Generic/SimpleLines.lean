/-
Every knot is isotopic to one with nondegenerate chords and no three points on a normal line.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.RegularParameters
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.TrigField
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Knots with simple lines

The sums of a knot and the small trigonometric fields are isotopic to the knot.  For almost all of
them the chords are nondegenerate and no line that is normal to the knot at two points meets it in
a third one.

## Main results

* `KnotContact.exists_isotopicB_hasMorseChords`
-/

open Set Function MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace KnotContact

/-- The sum of a knot and a trigonometric field. -/
def perturbed (K : SpaceKnot) (c : (Fin 3 → Fin 3) → Space) (x : ℝ) : Space :=
  K 0 x + trigField c x

variable {K : SpaceKnot}

theorem contDiff_deriv_family {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → ℝ → V}
    (hf : ContDiff ℝ ∞ fun p : P × ℝ => f p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × ℝ => deriv (f p.1) p.2 := by
  have h : ContDiff ℝ ∞ (uncurry fun (p : P × ℝ) (x : ℝ) => f p.1 x) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv_apply contDiff_snd (contDiff_const (c := (1 : ℝ))) (by simp)

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → (Fin 3 → Fin 3) → Space}

theorem contDiff_perturbed {g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => perturbed K (f x) (g x) := by
  have h := (contDiff_trigField (V := Space)).comp (hf.prodMk hg)
  exact ((K.contDiff 0).comp hg).add h

theorem contDiff_chordEquations_perturbed {g : X → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => chordEquations (perturbed K (f x)) (g x) := by
  have h := contDiff_deriv_family (contDiff_perturbed (K := K) contDiff_fst contDiff_snd)
  have hd := (contDiff_perturbed (K := K) hf hg.fst).sub (contDiff_perturbed (K := K) hf hg.snd)
  exact (hd.inner ℝ (h.comp (hf.prodMk hg.fst))).prodMk (hd.inner ℝ (h.comp (hf.prodMk hg.snd))).neg

end

/-- The equations and the place of a third point change freely with the field. -/
theorem exists_variation {c : (Fin 3 → Fin 3) → Space} {s t r : ℝ} (hst : Real.cos (s - t) ≠ 1)
    (hsr : Real.cos (s - r) ≠ 1) (htr : Real.cos (t - r) ≠ 1)
    (h : perturbed K c s ≠ perturbed K c t) (v : ℝ × ℝ) (u : Space) :
    ∃ δ, ∀ ε : ℝ, chordEquations (perturbed K (c + ε • δ)) (s, t) =
      chordEquations (perturbed K c) (s, t) + ε • v ∧
      perturbed K (c + ε • δ) s = perturbed K c s ∧ perturbed K (c + ε • δ) t = perturbed K c t ∧
      perturbed K (c + ε • δ) r = perturbed K c r + ε • u := by
  set d := perturbed K c s - perturbed K c t with hd
  have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  obtain ⟨δ, hs, ht, hr, hs', ht'⟩ := exists_trigField_jet hst hsr htr u ((v.1 / ‖d‖ ^ 2) • d)
    (-(v.2 / ‖d‖ ^ 2) • d)
  have h1 (ε x : ℝ) : perturbed K (c + ε • δ) x = perturbed K c x + ε • trigField δ x := by
    rw [perturbed, trigField_add, trigField_smul, ← add_assoc, perturbed]
  have h2 (ε x : ℝ) : deriv (perturbed K (c + ε • δ)) x =
      deriv (perturbed K c) x + ε • deriv (trigField δ) x := by
    rw [funext (h1 ε)]
    exact (((contDiff_perturbed contDiff_const contDiff_id).differentiable
      (by simp) x).hasDerivAt.fun_add
        ((differentiable_trigField δ x).hasDerivAt.fun_const_smul ε)).deriv
  refine ⟨δ, fun ε => ⟨?_, by simp [h1, hs], by simp [h1, ht], by rw [h1, hr]⟩⟩
  simp only [chordEquations, h1, h2, hs, ht, hs', ht', smul_zero, add_zero, ← hd]
  ext
  · simp [inner_add_right, inner_smul_right, hd0]
  · simp [inner_add_right, inner_smul_right, hd0, add_comm]

/-- For almost every field all chords are nondegenerate. -/
theorem ae_chordDet_ne_zero (K : SpaceKnot) : ∀ᵐ c : (Fin 3 → Fin 3) → Space, ∀ s t,
    Real.cos (s - t) ≠ 1 → perturbed K c s ≠ perturbed K c t →
      chordEquations (perturbed K c) (s, t) = 0 → chordDet (perturbed K c) s t ≠ 0 := by
  let U : Set (((Fin 3 → Fin 3) → Space) × (ℝ × ℝ)) :=
    {z | Real.cos (z.2.1 - z.2.2) ≠ 1 ∧ perturbed K z.1 z.2.1 ≠ perturbed K z.1 z.2.2}
  have hU : IsOpen U := (isOpen_ne_fun (by fun_prop) continuous_const).and (isOpen_ne_fun
    (contDiff_perturbed (by fun_prop) (by fun_prop)).continuous
    (contDiff_perturbed (by fun_prop) (by fun_prop)).continuous)
  have hF := contDiff_chordEquations_perturbed (K := K) (X := ((Fin 3 → Fin 3) → Space) × (ℝ × ℝ))
    contDiff_fst contDiff_snd
  refine (ae_surjective_fderiv hU hF.contDiffOn fun z hz _ =>
    surjective_fderiv_of_line (hF.differentiable (by simp) z) fun v => ?_).mono
      fun c hc s t hst hne h0 => (surjective_fderiv_chordEquations
        ((contDiff_perturbed contDiff_const contDiff_id).of_le ENat.LEInfty.out)).1
          (hc (s, t) ⟨hst, hne⟩ h0)
  have h (r : ℝ) (hr : Real.cos r = 1) : Real.cos (2 * r) = 1 := by
    rw [Real.cos_two_mul, hr]
    norm_num
  obtain ⟨δ, hδ⟩ := exists_variation (r := (z.2.1 + z.2.2) / 2) hz.1
    (fun h1 => hz.1 (by rw [← h _ h1]; ring_nf)) (fun h1 => hz.1 (by
      rw [← h _ h1, ← Real.cos_neg]; ring_nf)) hz.2 v 0
  exact ⟨(δ, 0), fun ε => by simpa using (hδ ε).1⟩

/-- For almost every field no three points lie on a line that is normal to the curve at two. -/
theorem ae_not_collinear (K : SpaceKnot) : ∀ᵐ c : (Fin 3 → Fin 3) → Space, ∀ s t r l : ℝ,
    Real.cos (s - t) ≠ 1 → Real.cos (s - r) ≠ 1 → Real.cos (t - r) ≠ 1 →
      perturbed K c s ≠ perturbed K c t → chordEquations (perturbed K c) (s, t) = 0 →
      perturbed K c r - perturbed K c s ≠ l • (perturbed K c t - perturbed K c s) := by
  let U : Set (((Fin 3 → Fin 3) → Space) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    {z | Real.cos (z.2.1.1 - z.2.1.2) ≠ 1 ∧ Real.cos (z.2.1.1 - z.2.2.1) ≠ 1 ∧
      Real.cos (z.2.1.2 - z.2.2.1) ≠ 1 ∧ perturbed K z.1 z.2.1.1 ≠ perturbed K z.1 z.2.1.2}
  let F (z : ((Fin 3 → Fin 3) → Space) × ((ℝ × ℝ) × (ℝ × ℝ))) : (ℝ × ℝ) × Space :=
    (chordEquations (perturbed K z.1) z.2.1, perturbed K z.1 z.2.2.1 - perturbed K z.1 z.2.1.1 -
      z.2.2.2 • (perturbed K z.1 z.2.1.2 - perturbed K z.1 z.2.1.1))
  have hU : IsOpen U := (isOpen_ne_fun (by fun_prop) continuous_const).and
    ((isOpen_ne_fun (by fun_prop) continuous_const).and
      ((isOpen_ne_fun (by fun_prop) continuous_const).and (isOpen_ne_fun
        (contDiff_perturbed (by fun_prop) (by fun_prop)).continuous
        (contDiff_perturbed (by fun_prop) (by fun_prop)).continuous)))
  have hF : ContDiff ℝ ∞ F := by
    have h {g : ((Fin 3 → Fin 3) → Space) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hg : ContDiff ℝ ∞ g) :=
      contDiff_perturbed (K := K) contDiff_fst hg
    exact (contDiff_chordEquations_perturbed contDiff_fst contDiff_snd.fst).prodMk
      (((h contDiff_snd.snd.fst).sub (h contDiff_snd.fst.fst)).sub (contDiff_snd.snd.snd.smul
        ((h contDiff_snd.fst.snd).sub (h contDiff_snd.fst.fst))))
  refine (ae_ne_zero hU hF.contDiffOn (fun z hz _ =>
    surjective_fderiv_of_line (hF.differentiable (by simp) z) fun v => ?_) (by simp)).mono
      fun c hc s t r l hst hsr htr hne h0 hl => hc ((s, t), (r, l)) ⟨hst, hsr, htr, hne⟩
        (Prod.ext h0 (sub_eq_zero.2 hl))
  obtain ⟨δ, hδ⟩ := exists_variation hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 v.1 v.2
  refine ⟨(δ, 0), fun ε => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hδ ε
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  rw [h2, h3, h4]
  exact Prod.ext h1 (by simp; abel)

theorem eventually_norm_trigField_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (0 : (Fin 3 → Fin 3) → Space), ∀ x,
      ‖trigField c x‖ ≤ ε ∧ ‖deriv (trigField c) x‖ ≤ ε := by
  have h0 : trigField (0 : (Fin 3 → Fin 3) → Space) = fun _ => 0 := by
    funext x
    simp [trigField]
  have h := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
    (x₀ := (0 : (Fin 3 → Fin 3) → Space))
    (P := fun c x => ‖trigField c x‖ < ε ∧ ‖deriv (trigField c) x‖ < ε) fun x _ =>
      (contDiff_trigField.continuous.norm.continuousAt.eventually_lt_const (by simpa [h0])).and
        ((contDiff_deriv_family contDiff_trigField).continuous.norm.continuousAt.eventually_lt_const
          (by simpa [h0]))
  refine h.mono fun c hc x => ?_
  obtain ⟨n, hn⟩ := Knot.Perturbation.exists_int_sub_mul_mem_Ico Real.two_pi_pos x
  rw [← (periodic_trigField c).sub_int_mul_eq n,
    ← (Knot.Perturbation.periodic_deriv (periodic_trigField c)).sub_int_mul_eq n]
  exact (hc _ (Ico_subset_Icc_self hn)).imp le_of_lt le_of_lt

theorem cos_sub_ne_one (K : SpaceKnot) {s t : ℝ} (h : K 0 s ≠ K 0 t) : Real.cos (s - t) ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
  refine h ?_
  rw [← (K.periodic 0).sub_int_mul_eq n, hn, sub_sub_cancel]

/-- **Every knot is isotopic to one with nondegenerate chords and simple lines.** -/
theorem exists_isotopicB_hasMorseChords (K : SpaceKnot) :
    ∃ K' : SpaceKnot, K'.IsotopicB K ∧ HasMorseChords K' ∧
      HasSimpleLines (unitConormal K') := by
  obtain ⟨ε, hε, h⟩ := K.exists_pos_forall_isotopic_add
  obtain ⟨c, ⟨h1, h2⟩, hc⟩ := (Measure.dense_of_ae
    ((ae_chordDet_ne_zero K).and (ae_not_collinear K))).inter_nhds_nonempty
      (eventually_norm_trigField_le hε)
  obtain ⟨K', hK', hi⟩ := h (fun _ => trigField c) (fun _ => contDiff_trigField_right c)
    (fun _ => periodic_trigField c) (fun _ x => (hc x).1) fun _ x => (hc x).2
  have he : perturbed K c = K' 0 := funext fun x => (hK' 0 x).symm
  rw [he] at h1 h2
  refine ⟨K', hi.symm, hasMorseChords_iff.2 fun s t hst =>
    h1 s t (cos_sub_ne_one K' hst) hst, ?_⟩
  rintro x ⟨s, hs, hx, hs'⟩ σ τ hσ hτ ⟨t, ht, -, ht'⟩ ⟨r, hr, -, -⟩
  change K' 0 t = x.1 + σ • x.2 at ht
  change K' 0 r = x.1 + τ • x.2 at hr
  change ⟪x.2, _⟫ = 0 at ht'
  have hx0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
  by_contra hne
  have hst : K' 0 s ≠ K' 0 t := fun h => by simp [hs, ht, hσ.ne', hx0] at h
  have hsr : K' 0 s ≠ K' 0 r := fun h => by simp [hs, hr, hτ.ne', hx0] at h
  have htr : K' 0 t ≠ K' 0 r := fun h => by
    rw [ht, hr, add_right_inj] at h
    exact hne (smul_left_injective ℝ hx0 h)
  refine h2 s t r (τ / σ) (cos_sub_ne_one K' hst) (cos_sub_ne_one K' hsr) (cos_sub_ne_one K' htr)
    hst ?_ ?_
  · simp [chordEquations, hs, ht, hs', ht', inner_smul_left]
  · simp [hs, ht, hr, smul_smul, hσ.ne']

end KnotContact
