/-
The annulus born, or dying, between two parallels does not depend on its picture.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.PictureIsotopy
import Canon.Lemmas.FoamCategories.Kirby.PairPictures

/-!
# Independence of the picture of a pair

The strands and the arc of a picture of a birth form rotated curves with ends that do not depend
on the picture.  So any two annuli born at the same places are isotopic, and so are any two dying
there.

## Main definitions

* `FoamCat.KirbyColour.pictureCurves`: the rotated curves of a picture of a birth.

## Main results

* `FoamCat.KirbyColour.IsPairBirth.isotopicB`, `FoamCat.KirbyColour.IsPairDeath.isotopicB`.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The curves of a picture of a birth: its strands and its arc. -/
def pictureCurves (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    {γ : Parallel m → ℝ → ℝ} {c : ℝ → ℝ × ℝ} (h : IsBirthPicture m i j γ c) :
    RotatedCurves T (Option (Parallel m)) where
  comp x := x.elim i Sigma.fst
  dir x := x.elim (parallelSign (j + 1)) fun a => parallelSign a.2
  place x := x.elim (fun u => (c u).1) γ
  time x := x.elim (fun u => (c u).2) fun _ => id
  dir_sq x := by cases x <;> exact parallelSign_mul_self _
  contDiff_place x := by
    cases x
    · exact contDiff_fst.comp h.2.2.2.2.1
    · exact (h.1 _).1
  contDiff_time x := by
    cases x
    · exact contDiff_snd.comp h.2.2.2.2.1
    · exact contDiff_id
  regular x u := by
    cases x
    · obtain ⟨-, -, -, -, hc, -, hd, -⟩ := h
      have hp := (hc.fst.differentiable (by simp) u).hasDerivAt.prodMk
        (hc.snd.differentiable (by simp) u).hasDerivAt
      refine or_iff_not_and_not.2 fun h0 => hd u ?_
      rw [show c = fun v => ((c v).1, (c v).2) from rfl, hp.deriv]
      exact Prod.ext (not_not.1 h0.1) (not_not.1 h0.2)
    · exact Or.inr (by simp)
  injective x y u v hcomp hp ht := by
    obtain ⟨-, -, -, hlt, -, hinj, -, -, -, hne⟩ := h
    rcases x with _ | a <;> rcases y with _ | b <;> simp only [Option.elim] at hcomp hp ht
    · exact ⟨rfl, hinj (Prod.ext hp ht)⟩
    · exact absurd (hp.trans (by rw [ht]; rfl)) (hne b hcomp.symm u)
    · exact absurd (hp.symm.trans (by rw [← ht]; rfl)) (hne a hcomp v)
    · obtain rfl : u = v := ht
      refine ⟨?_, rfl⟩
      rcases lt_trichotomy (a.2 : ℕ) b.2 with hl | hl | hl
      · exact absurd hp (hlt a b hcomp hl u).ne
      · exact congrArg some (Sigma.ext hcomp ((Fin.heq_ext_iff (congrArg m hcomp)).2 hl))
      · exact absurd hp.symm (hlt b a hcomp.symm hl u).ne
  proper x := by
    cases x
    · obtain ⟨-, -, -, -, -, -, -, -, ⟨R, hR, hl, hr⟩, -⟩ := h
      refine (tendsto_norm_cocompact_atTop (E := ℝ)).congr' ?_
      filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop R] with u hu
      rcases le_abs'.1 (show R ≤ |u| from hu) with hu | hu
      · simp [hl u hu]
      · simp [hr u hu]
    · exact tendsto_norm_cocompact_atTop (E := ℝ)

variable {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {γ : Parallel m → ℝ → ℝ}
  {c : ℝ → ℝ × ℝ} (h : IsBirthPicture m i j γ c)

/-- The curves of a picture sweep out its surface. -/
theorem carrier_pictureCurves :
    (pictureCurves T h).carrier = strandPart T γ ∪ arcPart T i c := by
  ext q
  constructor
  · rintro ⟨x, r, rfl⟩
    rcases x with _ | a
    · exact Or.inr ⟨r.2, _, rfl, rfl⟩
    · exact Or.inl ⟨a, _, rfl⟩
  · rintro (⟨a, t, h⟩ | ⟨u, t, h2, h1⟩)
    · refine ⟨some a, (parallelSign a.2 * t, q.2), Prod.ext ?_ rfl⟩
      simp [RotatedCurves.map, pictureCurves, ← mul_assoc, parallelSign_mul_self, h]
    · refine ⟨none, (parallelSign (j + 1) * t, u), Prod.ext ?_ h2.symm⟩
      simp [RotatedCurves.map, pictureCurves, ← mul_assoc, parallelSign_mul_self, h1]

/-- The ends of the curves of a picture of a birth. -/
theorem hasEnds_pictureCurves : (pictureCurves T h).HasEnds
    (fun x => x.elim (copyRadius j) fun a => copyRadius a.2)
    (fun x => x.elim (copyRadius (j + 1))
      fun a => copyRadius (if a.1 = i then skipPair j a.2 else a.2))
    (fun x => x.elim 1 fun _ => -1) (fun _ => 1) := by
  obtain ⟨hγ, h0, h1, hlt, hc, hinj, hd, hmem, ⟨R, hR, hl, hr⟩, hne⟩ := h
  rintro (_ | a)
  · refine ⟨one_mul 1, one_mul 1, ?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-R)] with u hu
      simp [pictureCurves, hl u hu]
      linarith
    · filter_upwards [eventually_ge_atTop R] with u hu
      simp [pictureCurves, hr u hu]
      linarith
  · refine ⟨by simp, one_mul 1, ?_, ?_⟩
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
      simp [pictureCurves, h0 a u hu]
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      simp [pictureCurves, h1 a u hu]
      linarith

omit h in
/-- Read backwards, the ends change sides. -/
theorem RotatedCurves.HasEnds.flip {X : Type} {C : RotatedCurves T X} {P₀ P₁ D₀ D₁ : X → ℝ}
    (hC : C.HasEnds P₀ P₁ D₀ D₁) :
    C.flip.HasEnds P₀ P₁ (fun x => -D₀ x) (fun x => -D₁ x) := fun x => by
  obtain ⟨h0, h1, hb, ht⟩ := hC x
  refine ⟨by rw [neg_mul_neg, h0], by rw [neg_mul_neg, h1], hb.mono fun u hu => ⟨hu.1, ?_⟩,
    ht.mono fun u hu => ⟨hu.1, ?_⟩⟩ <;>
  · simp only [RotatedCurves.flip]
    linarith [hu.2]

omit h in
/-- **Independence of the picture of a birth.** -/
theorem IsPairBirth.isotopicB
    {S S' : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hS' : IsPairBirth T m i j S') : S.IsotopicB S' := by
  obtain ⟨-, γ, c, hp, hc⟩ := hS
  obtain ⟨-, γ', c', hp', hc'⟩ := hS'
  exact isotopicB_of_hasEnds (pictureCurves T hp) (pictureCurves T hp') S S'
    (hc.trans (carrier_pictureCurves hp).symm) (hc'.trans (carrier_pictureCurves hp').symm) rfl
    (hasEnds_pictureCurves hp) (hasEnds_pictureCurves hp')

omit h in
/-- **Independence of the picture of a death.** -/
theorem IsPairDeath.isotopicB
    {S S' : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (hS : IsPairDeath T m i j S) (hS' : IsPairDeath T m i j S') : S.IsotopicB S' := by
  obtain ⟨-, γ, c, hp, hc⟩ := hS
  obtain ⟨-, γ', c', hp', hc'⟩ := hS'
  exact isotopicB_of_hasEnds (pictureCurves T hp).flip (pictureCurves T hp').flip S S'
    (hc.trans (by rw [RotatedCurves.carrier_flip, carrier_pictureCurves]))
    (hc'.trans (by rw [RotatedCurves.carrier_flip, carrier_pictureCurves])) rfl
    (hasEnds_pictureCurves hp).flip (hasEnds_pictureCurves hp').flip

end FoamCat.KirbyColour

end
