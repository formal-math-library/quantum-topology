/-
The value of a reading of a diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.BallMap
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Order
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue
import Canon.Lemmas.Lasagna.GlTwo.Reading.Links

/-!
# Values of readings

The coned surface of a reading has its sections and its level at height `1` seen as the mirrors of
the links of the diagram, so at a parameter it gives a multilinear map between the homologies of
these mirrors in the sphere, constant along paths of parameters.

## Main definitions and results

* `Reading.ends`: the sections and the top of a reading in the sphere.
* `Reading.sphereValue`, `Reading.sphereValue_invariant`: the value.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna.GlTwo.Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

section Ends

variable [DecidableEq ι]

open Classical in
/-- How space sees an inner sphere at a point over the cap. -/
def inputView (i : ι) (q : P × ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  if h : (Ψ.centre i q.1).2 < q.2 then Ψ.sectionView i q.1 q.2 h
  else Diffeomorph.refl (𝓡 3) S3 ∞

omit [DecidableEq ι] in
theorem inputView_eq {i : ι} {q : P × ℝ} (h : (Ψ.centre i q.1).2 < q.2) :
    Ψ.inputView i q = Ψ.sectionView i q.1 q.2 h :=
  dif_pos h

omit [DecidableEq ι] in
/-- The inverse views move smoothly along paths. -/
theorem contMDiff_inputView_symm (i : ι) {γ : ℝ → P × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, (Ψ.centre i (γ t).1).2 < (γ t).2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => (Ψ.inputView i (γ q.1)).symm q.2 := by
  have hc := (Ψ.centre_contDiff' i).comp (contDiff_fst.comp hγ)
  have hsim := contMDiff_similarity_family_symm (v := fun t => (Ψ.centre i (γ t).1).1)
    (s := fun t => ((γ t).2 - (Ψ.centre i (γ t).1).2)⁻¹) (contDiff_fst.comp hc)
    (((contDiff_snd.comp hγ).sub (contDiff_snd.comp hc)).inv fun t => (sub_pos.2 (h t)).ne')
    (fun t => inv_pos.2 (sub_pos.2 (h t)))
  have hconj := (contMDiff_mirrorConj (g := fun p => (Ψ.input i p).symm)
    (Ψ.input_symm_contMDiff' i)).comp
    (f := fun q : ℝ × S3 => ((γ q.1).1, q.2))
    (((contDiff_fst.comp hγ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine (hsim.comp (contMDiff_fst.prodMk hconj)).congr fun q => ?_
  rw [Ψ.inputView_eq (h q.1)]
  rfl

/-- **The sections and the top of a reading in the sphere.** -/
def ends : Ψ.toConed.toCapped.SphereEnds 1 (fun i => mirrorRound (L i)) (mirrorRound T) where
  isLevel' p := Ψ.isLevel_empty p one_pos
  input := Ψ.inputView
  input_preserves' i q hq := by
    rw [Ψ.inputView_eq hq.1]
    exact Ψ.preserves_sectionView i _ _ _
  input_smooth' i _ hγ h := Ψ.contMDiff_inputView_symm i hγ fun t => (h t).1
  input_image' i q hq _ hM := by
    rw [Ψ.inputView_eq hq.1]
    exact Ψ.isImage_sectionView hq hM
  output p := mirrorConj (Ψ.output p)
  output_preserves' p := preserves_mirrorConj (Ψ.output_preserves' p)
  output_smooth' c hc := ((contMDiff_mirrorConj (g := fun p => (Ψ.output p).symm)
      Ψ.output_symm_contMDiff').comp (f := fun q : ℝ × S3 => (c q.1, q.2))
      ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).congr fun _ => rfl
  output_image' p _ hM := Ψ.isImage_output p one_pos hM

end Ends

variable [LinearOrder ι] [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ}

/-- **The value of a reading at a parameter.** -/
def sphereValue (p : P) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  Ψ.ends.sphereValue B Bp p (orderRank (ι := ι)) e

/-- **The value is constant along paths of parameters.** -/
theorem sphereValue_invariant {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) (e : ∑ i, d i = m) :
    Ψ.sphereValue B Bp (c 1) e = Ψ.sphereValue B Bp (c 0) e :=
  Ψ.ends.sphereValue_invariant B Bp hc hrest orderRank_injective e

/-- Any two parameters have one value. -/
theorem sphereValue_eq (p p' : P) (e : ∑ i, d i = m) :
    Ψ.sphereValue B Bp p e = Ψ.sphereValue B Bp p' e := by
  have h := Ψ.sphereValue_invariant B Bp (c := fun u => p + restProfile u • (p' - p))
    (contDiff_const.add (contDiff_restProfile.smul contDiff_const))
    ⟨1 / 8, by norm_num, fun u hu => ?_, fun u hu => ?_⟩ e
  · simpa [restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] using h.symm
  · simp [restProfile_of_le hu.le, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  · rw [restProfile_of_ge (show (7 / 8 : ℝ) ≤ u by linarith),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

end Lasagna.GlTwo.Reading

end
