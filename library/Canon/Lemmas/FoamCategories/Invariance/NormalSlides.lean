/-
Blocks slide through two normalised crossings.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColourSlides
import Canon.Lemmas.FoamCategories.Invariance.HalfSlide
import Canon.Lemmas.FoamCategories.Invariance.InverseSlides
import Canon.Lemmas.FoamCategories.Invariance.SlideBraid
import Canon.Lemmas.FoamCategories.Invariance.SpareInverse

/-!
# Blocks slide through two normalised crossings

Where a label `n` stands right of a node, opposite crossings at it are inverse, as the half slide
holds.  At such weights, if the shift of the two crossings at the nodes `b`, `a` changes along
`E_a` by the degree of the slide, the blocks of the colour `a` slide through them onto those of
the colour `b`.

## Main results

* `FoamCat.crossingPairsCommute`: opposite crossings commute along letters right of them.
* `FoamCat.slideCrossings`: two crossings with a shift.
* `FoamCat.nonempty_slide_normalBlock`: the slide of a divided power.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- Opposite Rickard complexes commute along raising letters right of them. -/
theorem crossingPairsCommute : CrossingPairsCommute k n m :=
  fun _ _ inverse hij nu nu' hl => commutesAlong_killedCrossingPair hij inverse nu nu' hl

/-- Weights after both reflections move with the strand that slides. -/
theorem glReflect_glReflect_add_smul {a b : Fin (m - 1)} (hba : (glCartan m).cartan b a = -1)
    (hab : (glCartan m).cartan a b = -1) (c : ℤ) (nu : Fin m → ℤ) :
    glReflect a (glReflect b (nu + c • glRoot m a)) =
      glReflect a (glReflect b nu) + c • glRoot m b := by
  have haa := ((ReductiveDatum.gl m).coroot_root a a).trans ((glCartan m).cartan_diag a)
  have hba' := ((ReductiveDatum.gl m).coroot_root b a).trans hba
  have hab' := ((ReductiveDatum.gl m).coroot_root a b).trans hab
  simp only [glReflect, map_add, map_sub, map_zsmul, smul_eq_mul, haa, hba', hab']
  module

/-- The coroot after both reflections. -/
theorem coroot_glReflect_glReflect {a b : Fin (m - 1)} (hba : (glCartan m).cartan b a = -1)
    (nu : Fin m → ℤ) :
    (ReductiveDatum.gl m).coroot b (glReflect a (glReflect b nu)) =
      (ReductiveDatum.gl m).coroot a nu := by
  have hbb := ((ReductiveDatum.gl m).coroot_root b b).trans ((glCartan m).cartan_diag b)
  have hba' := ((ReductiveDatum.gl m).coroot_root b a).trans hba
  have hab' : (ReductiveDatum.gl m).coroot a (glRoot m b) = -1 := by
    rw [show (ReductiveDatum.gl m).coroot a (glRoot m b) = (glCartan m).cartan a b from
      (ReductiveDatum.gl m).coroot_root a b, ← hba]
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
      eq_comm, or_comm]
  simp only [glReflect, map_sub, map_zsmul, smul_eq_mul, hbb, hba', hab']
  ring

/-- The crossings at `b` and at `a`, shifted by `φ`. -/
abbrev slideCrossings (k : Type u) [Field k] (n : ℕ) (a b : Fin (m - 1))
    (φ : (Fin m → ℤ) → ℤ) (nu : Fin m → ℤ) :
    BoundedHomComplex (killedWeight (k := k) n nu)
      (killedWeight n (glReflect a (glReflect b nu))) :=
  killedShifted (hcompComplex (killedRickard n b nu (glReflect b nu) rfl false)
    (killedRickard n a (glReflect b nu) (glReflect a (glReflect b nu)) rfl false)) (φ nu)

variable (a b : Fin (m - 1)) (hab : (glCartan m).cartan a b = -1)
  (hba : (glCartan m).cartan b a = -1) (φ : (Fin m → ℤ) → ℤ)
  (hφ : ∀ nu nu' : Fin m → ℤ, wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu' →
    φ nu' + ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
      (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0)) = φ nu)
  (r : Fin m) (hra : (a : ℕ) + 1 < r) (hrb : (b : ℕ) + 1 < r)
include hab hba hφ hra hrb

/-- Two crossings left of a label `n` are invertible. -/
theorem exists_slideCrossings_inverse (nu : Fin m → ℤ) (hnu : nu r = n) :
    ∃ P' : BoundedHomComplex (killedWeight (k := k) n (glReflect a (glReflect b nu)))
        (killedWeight n nu),
      Nonempty (HomotopyEquiv (hcompComplex (slideCrossings k n a b φ nu) P').1
        (identityComplex _).1) ∧
      Nonempty (HomotopyEquiv (hcompComplex P' (slideCrossings k n a b φ nu)).1
        (identityComplex _).1) := by
  have := hab
  have := hba
  have := hφ
  set x := glReflect b nu with hx
  set y := glReflect a x with hy
  have hxr : x r = n := by
    rw [hx, glReflect, sub_eq_add_neg, ← neg_smul,
      add_zsmul_glRoot_apply_of_ne _ _ (by omega) (by omega), hnu]
  have hyr : y r = n := by
    rw [hy, glReflect, sub_eq_add_neg, ← neg_smul,
      add_zsmul_glRoot_apply_of_ne _ _ (by omega) (by omega), hxr]
  have pair : ∀ (i : Fin (m - 1)) (u v : Fin m → ℤ) (huv : glReflect i u = v)
      (hvu : glReflect i v = u) (inverse : Bool), u r = n → (i : ℕ) + 1 < r →
      Nonempty (HomotopyEquiv (hcompComplex (killedRickard (k := k) n i u v huv inverse)
        (killedRickard n i v u hvu (!inverse))).1 (identityComplex (killedWeight n u)).1) := by
    exact fun i u v huv hvu inverse hu hi =>
      nonempty_killedRickard_inverse crossingPairsCommute i inverse huv hvu r hi hu
  have hbx : glReflect b x = nu := glReflect_glReflect b nu
  have hay : glReflect a y = x := glReflect_glReflect a x
  set Rb := killedRickard (k := k) n b nu x rfl false
  set Ra := killedRickard (k := k) n a x y rfl false
  set Rb' := killedRickard (k := k) n b x nu hbx true
  set Ra' := killedRickard (k := k) n a y x hay true
  obtain ⟨b₁⟩ := pair b nu x rfl hbx false hnu hrb
  obtain ⟨b₂⟩ := pair b x nu hbx rfl true hxr hrb
  obtain ⟨a₁⟩ := pair a x y rfl hay false hxr hra
  obtain ⟨a₂⟩ := pair a y x hay rfl true hyr hra
  refine ⟨killedShifted (hcompComplex Ra' Rb') (-φ nu), ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_hcompComplex_killedShifted (hcompComplex Rb Ra) (hcompComplex Ra' Rb')
      (add_neg_cancel (φ nu))
    refine ⟨(HomotopyEquiv.ofIso e).trans ?_⟩
    refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
    refine (hcompComplexHomotopyEquiv (.refl _)
      (((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
        (hcompComplexHomotopyEquiv a₁ (.refl _))).trans
          (.ofIso (hcompComplexLeftUnitor _)))).trans b₁
  · obtain ⟨e⟩ := nonempty_hcompComplex_killedShifted (hcompComplex Ra' Rb') (hcompComplex Rb Ra)
      (neg_add_cancel (φ nu))
    refine ⟨(HomotopyEquiv.ofIso e).trans ?_⟩
    refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
    refine (hcompComplexHomotopyEquiv (.refl _)
      (((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
        (hcompComplexHomotopyEquiv b₂ (.refl _))).trans
          (.ofIso (hcompComplexLeftUnitor _)))).trans a₂

/-- Both letters of the colour `a` slide through normalised crossings. -/
theorem slidesLetters_slideCrossings :
    SlidesLetters a b (slideCrossings k n a b φ) {nu : Fin m → ℤ | nu r = n} := by
  refine slidesLetters_of_raising (exists_slideCrossings_inverse a b hab hba φ hφ r hra hrb) ?_
    (coroot_glReflect_glReflect hba) fun nu nu' _ hl hl' => ?_
  · intro e nu hnu
    show (nu + (e : ℤ) • glRoot m a) r = n
    rw [add_zsmul_glRoot_apply_of_ne _ _ (by omega) (by omega)]
    exact hnu
  set X := hcompComplex (killedRickard (k := k) n b nu' (glReflect b nu') rfl false)
    (killedRickard n a (glReflect b nu') (glReflect a (glReflect b nu')) rfl false)
  obtain ⟨e₁⟩ := nonempty_hcompComplex_killedShifted_right
    (singleComplex (killedWord (k := k) n [((1 : ℤˣ), a)] nu nu' hl 0)) X (φ nu')
  obtain ⟨e₂⟩ := nonempty_slide_of_halfSlide (k := k) (n := n) a b hab hba nu nu' hl hl'
  obtain ⟨e₃⟩ := nonempty_killedShifted_congr _ e₂ (φ nu')
  obtain ⟨e₄⟩ := nonempty_killedShifted_killedShifted (k := k) (n := n)
    (hcompComplex (hcompComplex (killedRickard n b nu (glReflect b nu) rfl false)
      (killedRickard n a (glReflect b nu) (glReflect a (glReflect b nu)) rfl false))
      (singleComplex (killedWord (k := k) n [((1 : ℤˣ), b)] (glReflect a (glReflect b nu))
        (glReflect a (glReflect b nu')) hl' 0)))
    ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
      (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0)) (φ nu')
  obtain ⟨e₅⟩ := nonempty_hcompComplex_killedShifted_left (k := k) (n := n)
    (hcompComplex (killedRickard n b nu (glReflect b nu) rfl false)
      (killedRickard n a (glReflect b nu) (glReflect a (glReflect b nu)) rfl false))
    (singleComplex (killedWord (k := k) n [((1 : ℤˣ), b)] (glReflect a (glReflect b nu))
        (glReflect a (glReflect b nu')) hl' 0)) (φ nu)
  refine ⟨(((e₁.trans e₃).trans e₄).trans (.ofIso (eqToIso ?_))).trans e₅.symm⟩
  rw [add_comm _ (φ nu'), hφ nu nu' hl]

/-- **A divided power slides through normalised crossings.** -/
theorem nonempty_slide_normalBlock (e : ℤˣ) (d : ℕ) (nu nu' : Fin m → ℤ) (hnu : nu r = n)
    (hw : nu + Udot.wtDiv (glRoot m) [(e, a, d)] = nu')
    (hw' : glReflect a (glReflect b nu) + Udot.wtDiv (glRoot m) [(e, b, d)] =
      glReflect a (glReflect b nu')) (s : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex ((toKilled (k := k) n nu nu').obj
        (glDivPowObj [(e, a, d)] nu nu' hw s))) (slideCrossings k n a b φ nu')).1
      (hcompComplex (slideCrossings k n a b φ nu)
        (singleComplex ((toKilled (k := k) n _ _).obj
          (glDivPowObj [(e, b, d)] (glReflect a (glReflect b nu)) (glReflect a (glReflect b nu'))
            hw' s)))).1) :=
  nonempty_slide_block (σ := fun nu => glReflect a (glReflect b nu))
    (slidesLetters_slideCrossings a b hab hba φ hφ r hra hrb)
    (fun e nu => glReflect_glReflect_add_smul hba hab (e : ℤ) nu)
    (fun e nu hnu => by
      show (nu + (e : ℤ) • glRoot m a) r = n
      rw [add_zsmul_glRoot_apply_of_ne _ _ (by omega) (by omega)]
      exact hnu)
    (exists_slideCrossings_inverse a b hab hba φ hφ r hra hrb) e d nu nu' hnu hw hw' s

end FoamCat

end
