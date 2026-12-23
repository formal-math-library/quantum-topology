/-
First lemmas: direct sums over longer and longer necks.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns

/-!
# Direct sums over longer and longer necks: first lemmas

## Main results

* `FurtherProofs.InstantonKnot.IsGlueingAlong.multipliesAlong_complexSigns`: complex signs
  multiply.
-/

open Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι}

section Whole

variable {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {E' F' E'' F'' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {P : ∀ i, Pieces (E i) (F i) (E' × E'') (F' × F'')} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
  {𝒟' : Set (E' →L[ℝ] F')} {𝒟'' : Set (E'' →L[ℝ] F'')}

/-- **Complex signs multiply.** -/
theorem IsGlueingAlong.multipliesAlong_complexSigns [∀ i, CompleteSpace (E i)]
    [∀ i, CompleteSpace (F i)] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E'']
    [CompleteSpace F''] {J : ∀ i, E i →L[ℝ] E i} {K : ∀ i, F i →L[ℝ] F i} {J' : E' →L[ℝ] E'}
    {K' : F' →L[ℝ] F'} {J'' : E'' →L[ℝ] E''} {K'' : F'' →L[ℝ] F''}
    (h : IsGlueingAlong l P 𝒟 𝒟' 𝒟'')
    (hP : ∀ᶠ i in l, (P i).IsComplex (J i) (K i) (J'.prodMap J'') (K'.prodMap K''))
    (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i)) (hK : ∀ i, K i ∘L K i = -.id ℝ (F i))
    (hJ' : J' ∘L J' = -.id ℝ E') (hK' : K' ∘L K' = -.id ℝ F') (hJ'' : J'' ∘L J'' = -.id ℝ E'')
    (hK'' : K'' ∘L K'' = -.id ℝ F'') (h𝒟 : ∀ i, ∀ T ∈ 𝒟 i, IsAlmostComplex (J i) (K i) T)
    (h𝒟' : ∀ T ∈ 𝒟', IsAlmostComplex J' K' T) (h𝒟'' : ∀ T ∈ 𝒟'', IsAlmostComplex J'' K'' T) :
    MultipliesAlong l P (fun _ => 1) 𝒟 (fun i => complexSigns (J i) (K i)) 𝒟' (complexSigns J' K')
      𝒟'' (complexSigns J'' K'') where
  toIsGlueingAlong := h
  orients i := (h.whole i).orients_complexSigns (hJ i) (hK i) (h𝒟 i)
  orients_first := h.first.orients_complexSigns hJ' hK' h𝒟'
  orients_second := h.second.orients_complexSigns hJ'' hK'' h𝒟''
  exists_eq _ _ _ _ _ _ h₁ h₂ i₁ i₂ := h.isExhausting.exists_complexSigns_eq hP hJ hK hJ' hK' hJ''
    hK'' h𝒟 h𝒟' h𝒟'' _ _ h₁ h₂ i₁ i₂

end Whole

end FurtherProofs.InstantonKnot
