/-
The half slide read from right to left.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorSlide
import Canon.Lemmas.FoamCategories.Invariance.ThreeSlide

/-!
# The half slide with the strand on the other side

Reading `gl_m` from right to left turns a half slide `T_i E_j ≃ C T_i` into the half slide
`E_j T_i ≃ T_i C'`, with the roles of `i` and `j` in the two-term complex exchanged
(`FoamCat.nonempty_halfSlide_mirror`).

## Main results

* `FoamCat.nonempty_halfSlide_mirror`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ} (i j : Fin (m - 1))
  (hij : (glCartan m).cartan i j = -1) (hji : (glCartan m).cartan j i = -1) {t : ℤ}

/-- **The mirror image of a half slide.** -/
theorem nonempty_halfSlide_mirror {mu nu mu' nu' x y x' y' : Fin m → ℤ}
    (hx : topWeight n m - nu' = x) (hy : topWeight n m - mu' = y)
    (hx' : topWeight n m - nu = x') (hy' : topWeight n m - mu = y')
    {hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] mu = nu}
    {hr : glReflect i nu = nu'} {hr' : glReflect i mu = mu'}
    {hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu' = nu'}
    (hP : Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] mu nu hl 0))
        (killedRickard n i nu nu' hr false)).1
      (hcompComplex (killedRickard n i mu mu' hr' false)
        (slideTwoTerm k n i j mu' nu' hji hw t)).1))
    (hrx : glReflect i x = x') (hry : glReflect i y = y')
    (hl' : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] x' = y')
    (hw' : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] x = y) :
    Nonempty (HomotopyEquiv
      (hcompComplex (slideTwoTerm k n j i x y hij hw' t) (killedRickard n i y y' hry false)).1
      (hcompComplex (killedRickard n i x x' hrx false)
        (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] x' y' hl' 0))).1) := by
  subst hx hy hx' hy'
  obtain ⟨e⟩ := hP
  obtain ⟨a₁⟩ := nonempty_killedMirror_hcompComplex (n := n)
    (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] mu nu hl 0))
    (killedRickard n i nu nu' hr false)
  obtain ⟨a₂⟩ := nonempty_killedMirror_hcompComplex (n := n)
    (killedRickard (k := k) n i mu mu' hr' false) (slideTwoTerm k n i j mu' nu' hji hw t)
  obtain ⟨b₁⟩ := nonempty_killedMirror_killedRickard (k := k) (n := n) i hr hrx
  obtain ⟨b₂⟩ := nonempty_killedMirror_killedRickard (k := k) (n := n) i hr' hry
  obtain ⟨b₃⟩ := nonempty_killedMirror_slideTwoTerm (k := k) i j mu' nu' hji hij hw hw' t
  obtain ⟨b₄⟩ := nonempty_killedMirror_single
    (killedWord (k := k) n [((1 : ℤˣ), j)] mu nu hl 0)
  obtain ⟨b₅⟩ := nonempty_killedMirror_killedWord (k := k) (n := n) [((1 : ℤˣ), j)] mu nu hl 0
  refine ⟨?_⟩
  refine (hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso b₃.symm)
    (HomotopyEquiv.ofIso b₂.symm)).trans ?_
  refine (HomotopyEquiv.ofIso a₂.symm).trans ((killedMirrorHomotopyEquiv e).symm.trans ?_)
  refine (HomotopyEquiv.ofIso a₁).trans ?_
  exact hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso b₁)
    ((HomotopyEquiv.ofIso b₄).trans (singleComplexEquiv b₅))

end FoamCat

end
