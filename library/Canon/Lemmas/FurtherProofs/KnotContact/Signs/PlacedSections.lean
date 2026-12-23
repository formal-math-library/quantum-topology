/-
Sections of a problem with one end, put in at a real point at small scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LocalSections
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Affine

/-!
# Sections of pieces in their places

A section of a piece that vanishes far out is a section of the problem into which the piece is put,
and at small scales the equations of the other parts do not see it.

## Main results

* `KnotContact.dbarOperator_comp_insertedCoord`: the image of a section in its place.
* `KnotContact.DiscProblem.eventually_comp_insertedCoord_mem`: it is a section of the whole problem.
* `KnotContact.DiscProblem.eventually_form_comp_insertedCoord_eq_zero`: the equations.
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

variable {f : ℂ → Vec} {x ε : ℝ}

theorem insertedCoord_insertedPoint (x : ℝ) (hε : 0 < ε) (ζ : ℂ) :
    insertedCoord x ε (insertedPoint x ε ζ) = ζ := by
  rw [insertedCoord, insertedPoint, add_sub_cancel_left, inv_smul_smul₀ (by positivity)]

theorem insertedPoint_insertedCoord (x : ℝ) (hε : 0 < ε) (z : ℂ) :
    insertedPoint x ε (insertedCoord x ε z) = z := by
  rw [insertedCoord, insertedPoint, smul_inv_smul₀ (by positivity), add_sub_cancel]

theorem insertedCoord_eq_div (x ε : ℝ) :
    insertedCoord x ε = fun z => (z - x) / ((ε ^ 2 : ℝ) : ℂ) := by
  ext z
  rw [insertedCoord, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- A smooth map in its place is smooth. -/
theorem contDiffOn_comp_insertedCoord (hf : ContDiffOn ℝ ∞ f upperHalf) (x ε : ℝ) :
    ContDiffOn ℝ ∞ (f ∘ insertedCoord x ε) upperHalf :=
  hf.comp ((contDiff_id.sub contDiff_const).const_smul _).contDiffOn fun _ => insertedCoord_mem

/-- **The image of a section in its place.** -/
theorem dbarOperator_comp_insertedCoord (hf : ContDiffOn ℝ ∞ f upperHalf) (x : ℝ) (hε : 0 < ε)
    (B : ℂ → Vec →L[ℝ] Vec) (z : ℂ) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (insertedPotential x ε B) (f ∘ insertedCoord x ε) z =
      (ε ^ 2)⁻¹ • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B f (insertedCoord x ε z) := by
  have h2 : 0 < ε ^ 2 := by positivity
  by_cases hz : z ∈ upperHalf
  · have hz' : insertedCoord x ε z ∈ upperHalf := insertedCoord_mem hz
    have h := (((hf _ hz').differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
      (insertedCoord_eq_div x ε ▸ ScaledHalfPlane.hasFDerivWithinAt_affine (ε ^ 2) x upperHalf z)
      fun _ => insertedCoord_mem).fderivWithin (uniqueDiffOn_upperHalf z hz)
    rw [dbarOperator, dbarOperator, puncturedHalf_elim0, if_pos hz, if_pos hz', h,
      insertedPotential]
    simp [smul_comm (Complex.I)]
  · have hz' : insertedCoord x ε z ∉ upperHalf := fun h =>
      hz (insertedPoint_insertedCoord x hε z ▸ insertedPoint_mem h)
    rw [dbarOperator, dbarOperator, puncturedHalf_elim0, if_neg hz, if_neg hz', smul_zero]

/-- At small scales a map that vanishes far out is not seen off the point where it is put in. -/
theorem eventually_comp_insertedCoord_eq_zero (hf : f =ᶠ[cobounded ℂ] 0) {p : ℝ → ℂ} {z : ℂ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 z)) (hz : z ≠ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (insertedCoord x ε (p ε)) = 0 := by
  refine Tendsto.eventually (f := fun ε => insertedCoord x ε (p ε)) ?_ hf
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with ε hε using pow_pos (mem_Ioi.1 hε) 2
  have h2 := h1.atTop_mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) (hp.sub_const (x : ℂ)).norm
  refine h2.congr fun ε => ?_
  rw [insertedCoord, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, sq_abs]

/-- A map that vanishes far out does so in its place. -/
theorem comp_insertedCoord_mem_localMaps (hf : f =ᶠ[cobounded ℂ] 0) (x : ℝ) (hε : 0 < ε) :
    f ∘ insertedCoord x ε ∈ localMaps (Fin.elim0 : Fin 0 → ℝ) := by
  refine ⟨fun i => i.elim0, Tendsto.eventually (f := insertedCoord x ε) ?_ hf⟩
  rw [Metric.cobounded_eq_cocompact]
  exact ((Homeomorph.subRight (x : ℂ)).trans (Homeomorph.smulOfNeZero (ε ^ 2)⁻¹
    (by positivity))).isClosedEmbedding.tendsto_cocompact

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
  {Z : Fin P.arity → EndProblem} {r : Vec}

/-- Near a puncture the boundary condition is that of the piece. -/
theorem filled_frame_eq (h : IsApart P.puncture (fun _ => ε) ε) {i : Fin P.arity} {s : ℝ}
    (hs : ‖s - P.puncture i‖ ≤ ε) :
    (P.filled top Q Z ε).frame s = (Z i).frame (insertedCoord (P.puncture i) ε s).re :=
  h.patched_eq_piece (f := P.frame) (g := top.frame)
    (F := fun i s => (Z i).frame (insertedCoord (P.puncture i) ε s).re) hs

/-- Near a puncture the term of order zero is that of the piece. -/
theorem filled_potential_eq (h : IsApart P.puncture (fun _ => ε) ε) {i : Fin P.arity} {z : ℂ}
    (hz : ‖z - P.puncture i‖ ≤ ε) : (P.filled top Q Z ε).potential z =
      insertedPotential (P.puncture i) ε (Z i).potential z :=
  h.ofReal.patched_eq_piece (f := P.potential) (g := top.potential)
    (F := fun i => insertedPotential (P.puncture i) ε (Z i).potential) hz

/-- **A section of a piece in its place** is a section of the whole problem. -/
theorem eventually_comp_insertedCoord_mem (hx : Function.Injective P.puncture) (i : Fin P.arity)
    (hf : f ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (Z i).frame r) (h : f =ᶠ[cobounded ℂ] 0)
    (r' : Vec) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      f ∘ insertedCoord (P.puncture i) ε ∈
        discSections (Fin.elim0 : Fin 0 → ℝ) (P.filled top Q Z ε).frame r' ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.filled top Q Z ε).potential
          (f ∘ insertedCoord (P.puncture i) ε) = fun z => (ε ^ 2)⁻¹ •
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) (Z i).potential f
          (insertedCoord (P.puncture i) ε z) := by
  obtain ⟨ε₁, hε₁, hsep⟩ := exists_isApart hx
  obtain ⟨ρ, -, hρ⟩ := hasBasis_cobounded_norm.eventually_iff.1 h
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ε * ρ < 1 :=
    (by fun_prop : Continuous fun ε : ℝ => ε * ρ).continuousAt.eventually_lt_const (by simp)
  have hfs : ContDiffOn ℝ ∞ f upperHalf := puncturedHalf_elim0 ▸ hf.2.1
  filter_upwards [Ioo_mem_nhdsGT hε₁, nhdsWithin_le_nhds h1] with ε hε h1
  have h2 : 0 < ε := hε.1
  set x := P.puncture i with hxi
  have h3 (z : ℂ) (hz : ε < ‖z - x‖) : f (insertedCoord x ε z) = 0 := hρ (by
    rw [mem_ofPred_eq, insertedCoord, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, sq_abs,
      le_inv_mul_iff₀ (by positivity)]
    nlinarith)
  refine ⟨mem_discSections_of_mem_localMaps (comp_insertedCoord_mem_localMaps h _ h2)
    (fun z hz => hf.1 _ fun h => hz ?_) ?_ (fun s => ?_) r', funext fun z => ?_⟩
  · rw [puncturedHalf_elim0] at h ⊢
    exact insertedPoint_insertedCoord x h2 z ▸ insertedPoint_mem h
  · rw [puncturedHalf_elim0]
    exact contDiffOn_comp_insertedCoord hfs _ _
  · rcases le_or_gt ‖s - x‖ ε with h4 | h4
    · have h6 : insertedCoord x ε s = ((insertedCoord x ε s).re : ℂ) := by
        rw [insertedCoord_ofReal_re, insertedCoord, Complex.real_smul]
        push_cast
        rfl
      rw [filled_frame_eq (hsep ε hε) h4, Function.comp_apply, h6]
      exact hf.2.2.1 _ fun i => i.elim0
    · refine ⟨0, ?_⟩
      rw [map_zero, Function.comp_apply, h3 s (by rwa [← Complex.ofReal_sub, Complex.norm_real])]
  · have h4 : (P.filled top Q Z ε).potential z (f (insertedCoord x ε z)) =
        insertedPotential x ε (Z i).potential z (f (insertedCoord x ε z)) := by
      rcases le_or_gt ‖z - x‖ ε with h5 | h5
      · rw [filled_potential_eq (hsep ε hε) h5]
      · rw [h3 z h5, map_zero, map_zero]
    rw [← dbarOperator_comp_insertedCoord hfs _ h2]
    simp only [dbarOperator, Function.comp_apply, h4]

/-- The added equations do not see a section of a piece in its place, if those of the piece do not
see it. -/
theorem eventually_form_comp_insertedCoord_eq_zero (hx : Function.Injective P.puncture)
    (hQ : ∀ a, Q a ∈ discForms P.puncture)
    (hZ : ∀ k l, (Z k).form l ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (i : Fin P.arity)
    (h : f =ᶠ[cobounded ℂ] 0) (h0 : ∀ l, (Z i).form l f = 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ a, (P.filled top Q Z ε).form a (f ∘ insertedCoord (P.puncture i) ε) = 0 := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, Q a (f ∘ insertedCoord (P.puncture i) ε) = 0 := by
    obtain ⟨A, hA, hAx, hQA⟩ := exists_finite_of_mem_discForms (Q := fun ξ a => Q a ξ) hQ
    filter_upwards [(eventually_all_finite hA).2 fun z hz =>
      eventually_comp_insertedCoord_eq_zero h tendsto_const_nhds ((hAx hz).2 i)] with ε hε a
    exact (congrFun (hQA (f ∘ insertedCoord (P.puncture i) ε) 0 hε) a).trans
      (isLinearMap_of_mem_discForms (discForms_subset _ (hQ a))).map_zero
  have h2 (k : Fin P.arity) (hk : k ≠ i) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, (Z k).form l
      (fun ζ => f (insertedCoord (P.puncture i) ε (insertedPoint (P.puncture k) ε ζ))) = 0 := by
    obtain ⟨A, hA, -, hQA⟩ := exists_finite_of_mem_discForms (Q := fun ξ l => (Z k).form l ξ) (hZ k)
    have h3 (ζ : ℂ) : Tendsto (fun ε : ℝ => insertedPoint (P.puncture k) ε ζ) (𝓝[>] 0)
        (𝓝 (P.puncture k)) := by
      have h4 : Continuous fun ε : ℝ => insertedPoint (P.puncture k) ε ζ := by
        unfold insertedPoint
        fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [insertedPoint] using h4.tendsto 0)
    filter_upwards [(eventually_all_finite hA).2 fun ζ _ => eventually_comp_insertedCoord_eq_zero h
      (h3 ζ) fun h => hk (hx (Complex.ofReal_injective h))] with ε hε l
    exact (congrFun (hQA (fun ζ => f (insertedCoord (P.puncture i) ε
      (insertedPoint (P.puncture k) ε ζ))) 0 hε) l).trans
        (isLinearMap_of_mem_discForms (hZ k l)).map_zero
  filter_upwards [h1, eventually_all.2 fun k => eventually_imp_distrib_left.2 (h2 k),
    self_mem_nhdsWithin] with ε h1 h2 hε a
  induction a using Fin.addCases with
  | left a => rw [filled_form_left]; exact h1 a
  | right a =>
    rw [filled_form_right]
    generalize finSigmaFinEquiv.symm a = x
    obtain ⟨k, l⟩ := x
    obtain rfl | hk := eq_or_ne k i
    · simpa only [Function.comp_apply, insertedCoord_insertedPoint _ hε] using h0 l
    · exact h2 k hk l

end DiscProblem

end KnotContact

end
