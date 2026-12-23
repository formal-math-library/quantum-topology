/-
The composites of opposite Rickard complexes commute along raising letters.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarSlides
import Canon.Lemmas.FoamCategories.Invariance.HalfSlide
import Canon.Lemmas.FoamCategories.Invariance.InverseExtremal
import Canon.Lemmas.FoamCategories.Invariance.KilledReflectComplexes
import Canon.Lemmas.FoamCategories.Invariance.SlideBraid
import Canon.Lemmas.FoamCategories.Invariance.SlideOperators

/-!
# Opposite Rickard complexes commute along raising letters

A raising letter at a distant node passes both Rickard complexes.  At a neighbouring node it
passes the first at the price of a two-term complex, by a half slide, and the images of the half
slide under the mirror and the reflection carry that complex through the second back into the
letter.  The two prices agree, shifts included.

## Main results

* `FoamCat.commutesAlong_killedCrossingPair_of_far`,
  `FoamCat.commutesAlong_killedCrossingPair_of_adjacent`,
  `FoamCat.commutesAlong_killedCrossingPair`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- A raising letter adds its root. -/
theorem eq_add_glRoot {j : Fin (m - 1)} {nu nu' : Fin m → ℤ}
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu') : nu' = nu + glRoot m j := by
  rw [← hl]
  simp [act]

/-- A thin letter is the divided power of exponent one. -/
theorem nonempty_killedWord_letter (j : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] lam = mu)
    (hd : lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = mu) :
    Nonempty (killedWord (k := k) n [((1 : ℤˣ), j)] lam mu hl 0 ≅
      killedDividedPower k n [((1 : ℤˣ), j, 1)] lam mu hd) := by
  refine ⟨(toKilled n lam mu).mapIso (eqToIso ?_)⟩
  refine Eq.trans ?_ (KacMoody.U.dividedPower_eq_divPowObj (c := glBubble k m) (glCartan m)
    (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
    (glQ_isWeightedHomogeneous k) [((1 : ℤˣ), j, 1)] lam mu hd).symm
  refine Shifted.karoubi_ext (B := CategorifiedGl.Diagrams k m) (f := fun _ => homMk _ hl)
    (s := fun _ => 0) (t := fun _ => divShift (glCartan m) [((1 : ℤˣ), j, 1)] + 0)
    (by simp [divShift]) fun _ _ => ?_
  exact cell_congr (by simp [seqIdem, plainWord, blockIdem_one])

/-- The composite of the two Rickard complexes commutes along a raising letter of a distant
node. -/
theorem commutesAlong_killedCrossingPair_of_far {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 < j)
    (inverse : Bool) (nu nu' : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu') :
    CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
      (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0) := by
  have hd := isDistant_gl (k := k) (m := m) (i := i) (j := j) (Or.inl hij)
  have hw : nu + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = nu' := by
    rw [eq_add_glRoot hl]
    simp [Udot.wtDiv]
  have hw' : glReflect i nu + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = glReflect i nu' :=
    glReflect_add_wtDiv (k := k) (by simp [hd]) hw
  have hl' : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] (glReflect i nu) = glReflect i nu' := by
    rw [← hw']
    simp [act, Udot.wtDiv]
  have slide : ∀ (b : Bool) {a a' c c' : Fin m → ℤ} (h : glReflect i a = a')
      (h' : glReflect i c = c') (hc : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] a = c)
      (hc' : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] a' = c'),
      Nonempty (HomotopyEquiv
        (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] a c hc 0))
          (killedRickard n i c c' h' b)).1
        (hcompComplex (killedRickard n i a a' h b)
          (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] a' c' hc' 0))).1) := by
    intro b a a' c c' h h' hc hc'
    have e₁ : a + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = c := by
      rw [eq_add_glRoot hc]
      simp [Udot.wtDiv]
    have e₂ : a' + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = c' := by
      rw [eq_add_glRoot hc']
      simp [Udot.wtDiv]
    obtain ⟨f⟩ := nonempty_killedRickard_exchange (k := k) n hd b [((1 : ℤˣ), j, 1)] (by simp)
      h h' e₁ e₂
    have conv : ∀ {p q : Fin m → ℤ} (hp : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] p = q)
        (hp' : p + Udot.wtDiv (glRoot m) [((1 : ℤˣ), j, 1)] = q),
        Nonempty (HomotopyEquiv (killedComplex n _
          (isBounded_toKilled_single (k := k) n (glDividedPower [((1 : ℤˣ), j, 1)] p q hp'))).1
          (singleComplex (killedWord n [((1 : ℤˣ), j)] p q hp 0)).1) := fun {p q} hp hp' => by
      have : HasZeroObject (killedWeight (k := k) n p ⟶ killedWeight n q) :=
        hasZeroObject_of_hasFiniteBiproducts _
      obtain ⟨g⟩ := nonempty_killedWord_letter (k := k) (n := n) j p q hp hp'
      exact ⟨(HomotopyEquiv.ofIso ((HomologicalComplex.singleMapHomologicalComplex
        (toKilled n p q) (ComplexShape.up ℤ) 0).app _)).trans (singleComplexEquiv g.symm)⟩
    obtain ⟨x⟩ := conv hc e₁
    obtain ⟨x'⟩ := conv hc' e₂
    exact ⟨(hcompComplexHomotopyEquiv x.symm (.refl _)).trans ((HomotopyEquiv.ofIso f.symm).trans
      (hcompComplexHomotopyEquiv (.refl _) x'))⟩
  exact CommutesAlong.of_slides
    (slide inverse rfl rfl hl hl')
    (slide (!inverse) (glReflect_glReflect i nu) (glReflect_glReflect i nu') hl' hl)

/-- The reflection of a slide is a slide. -/
theorem nonempty_killedReflect_slide {a b c d : Fin m → ℤ}
    {K K' : BoundedHomComplex (killedWeight (k := k) n a) (killedWeight n b)}
    {L L' : BoundedHomComplex (killedWeight (k := k) n b) (killedWeight n d)}
    {M M' : BoundedHomComplex (killedWeight (k := k) n a) (killedWeight n c)}
    {N N' : BoundedHomComplex (killedWeight (k := k) n c) (killedWeight n d)}
    (h : Nonempty (HomotopyEquiv (hcompComplex K L).1 (hcompComplex M N).1))
    (eK : Nonempty (HomotopyEquiv (killedReflectComplex K).1 K'.1))
    (eL : Nonempty (HomotopyEquiv (killedReflectComplex L).1 L'.1))
    (eM : Nonempty (HomotopyEquiv (killedReflectComplex M).1 M'.1))
    (eN : Nonempty (HomotopyEquiv (killedReflectComplex N).1 N'.1)) :
    Nonempty (HomotopyEquiv (hcompComplex K' L').1 (hcompComplex M' N').1) := by
  obtain ⟨h⟩ := h
  obtain ⟨eK⟩ := eK
  obtain ⟨eL⟩ := eL
  obtain ⟨eM⟩ := eM
  obtain ⟨eN⟩ := eN
  obtain ⟨r₁⟩ := nonempty_killedReflect_hcompComplex K L
  obtain ⟨r₂⟩ := nonempty_killedReflect_hcompComplex M N
  exact ⟨(hcompComplexHomotopyEquiv eK.symm eL.symm).trans (((HomotopyEquiv.ofIso r₁).trans
    ((killedReflectHomotopyEquiv h).trans (HomotopyEquiv.ofIso r₂.symm))).trans
      (hcompComplexHomotopyEquiv eM eN))⟩

/-- The reflection fixes an unshifted word alone in degree `0`. -/
theorem nonempty_killedReflect_letter (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    Nonempty (HomotopyEquiv
      (killedReflectComplex (singleComplex (killedWord (k := k) n w lam mu hw 0))).1
      (singleComplex (killedWord (k := k) n w lam mu hw 0)).1) := by
  obtain ⟨a⟩ := nonempty_killedReflect_single (killedWord (k := k) n w lam mu hw 0)
  obtain ⟨b⟩ := nonempty_killedReflect_killedWord (k := k) (n := n) w lam mu hw (add_zero 0)
  exact ⟨(HomotopyEquiv.ofIso a).trans (singleComplexEquiv b)⟩

/-- The composite of the two Rickard complexes commutes along a raising letter of a neighbouring
node. -/
theorem commutesAlong_killedCrossingPair_of_adjacent {i j : Fin (m - 1)}
    (hij : (glCartan m).cartan i j = -1) (hji : (glCartan m).cartan j i = -1)
    (inverse : Bool) (nu nu' : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu') :
    CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
      (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0) := by
  have hP := nonempty_halfSlide (k := k) n i j hij hji
  have hroot : ∀ a b : Fin (m - 1), (ReductiveDatum.gl m).coroot a (glRoot m b) =
      (glCartan m).cartan a b := fun a b => (ReductiveDatum.gl m).coroot_root a b
  set t : ℤ := if (ReductiveDatum.gl m).coroot i nu ≤ 0 then 1 else 0 with ht
  have hl₀ : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] (topWeight n m - nu') =
      topWeight n m - nu := by
    rw [eq_add_glRoot hl]
    simp [act]
    abel
  have ht₀ : (if (ReductiveDatum.gl m).coroot i (topWeight n m - nu') ≤ 0 then (1 : ℤ) else 0) =
      1 - t := by
    rw [ht, eq_add_glRoot hl, map_sub, coroot_topWeight, map_add, hroot, hij]
    split_ifs <;> omega
  have hw := wordAct_halfSlide hij hl
  have hw' := wordAct_swap_pair i j (glReflect i nu) (glReflect i nu') hw
  have hQ := nonempty_halfSlide_mirror (k := k) (n := n) i j hij hji
    (x := glReflect i nu) (y := glReflect i nu') (x' := nu) (y' := nu')
    (by rw [glReflect_topWeight_sub, sub_sub_cancel])
    (by rw [glReflect_topWeight_sub, sub_sub_cancel]) (sub_sub_cancel _ _)
    (sub_sub_cancel _ _) (hP _ _ hl₀ (wordAct_halfSlide hij hl₀)) (glReflect_glReflect i nu)
    (glReflect_glReflect i nu') hl hw'
  rw [ht₀] at hQ
  have hRick : ∀ {p q : Fin m → ℤ} (h : glReflect i p = q),
      Nonempty (HomotopyEquiv (killedReflectComplex (killedRickard (k := k) n i p q h false)).1
        (killedRickard n i p q h true).1) := fun h =>
    (nonempty_killedReflect_killedRickard (k := k) i h).map HomotopyEquiv.ofIso
  cases inverse
  · refine CommutesAlong.of_slides (hP nu nu' hl hw) (nonempty_killedReflect_slide hQ
      ((nonempty_killedReflect_slideTwoTerm (k := k) (n := n) j i _ _ hij hji hw' hw
        (sub_add_cancel 1 t)).map HomotopyEquiv.ofIso)
      (hRick _) (hRick _) (nonempty_killedReflect_letter _ _ _ _))
  · refine CommutesAlong.of_slides (nonempty_killedReflect_slide (hP nu nu' hl hw)
      (nonempty_killedReflect_letter _ _ _ _) (hRick _) (hRick _)
      ((nonempty_killedReflect_slideTwoTerm (k := k) (n := n) i j _ _ hji hij hw hw'
        (add_sub_cancel t 1)).map HomotopyEquiv.ofIso)) hQ

/-- **The composite of the two Rickard complexes commutes along the raising letters right of its
node.** -/
theorem commutesAlong_killedCrossingPair {i j : Fin (m - 1)} (hij : (i : ℕ) < j) (inverse : Bool)
    (nu nu' : Fin m → ℤ) (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu') :
    CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
      (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0) := by
  rcases (Nat.succ_le_of_lt hij).lt_or_eq with h | h
  · exact commutesAlong_killedCrossingPair_of_far h inverse nu nu' hl
  · exact commutesAlong_killedCrossingPair_of_adjacent (glCartan_succ h).1 (glCartan_succ h).2
      inverse nu nu' hl

end FoamCat

end
