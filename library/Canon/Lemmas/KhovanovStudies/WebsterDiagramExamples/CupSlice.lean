import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.Unique

/-!
# The diagram of one cup

Below the empty row every cup slice has a functor. For one letter and a strand of the fundamental
colour the labels of the two ends are `1`, `1` in either orientation, and the functor of the cup
sends the ground field to cohomology in homological degree `1` and internal degree `-D d_i`
between the red strands, and to none in the other homological degrees: the coevaluation and the
quantum cotrace have the same shift `(d_i)[-1]`.

## Main results

* `KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_cupSlice`: existence.
* `KhovanovStudies.WebsterDiagram.cohomology_cupSlice_fundamental`: the value at the ground field.
* `KhovanovStudies.WebsterDiagram.not_isDiagramFunctor_cupSlice_unshifted`: without the shift it is
  not the functor of the diagram.
-/

universe u v

open CategoryTheory Limits

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

/-- Below the empty row a cup slice of any colour and orientation has a functor. -/
theorem exists_isDiagramFunctor_cupSlice (w : List I) (r : Fin 2 → (I → ℕ) × Bool)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q w (.cup r 0 h (.nil r)) Φ := by
  let a : ℤ := D * twoRho C w (labels C w r (0 : Fin 1).castSucc)
  let t : ℤ := -(twoRhoCheck C w (labels C w r (0 : Fin 1).castSucc) : ℤ)
  refine ⟨emptyCup C D Q w (labels C w r) a t, .cup 0 h (.nil r)
    (emptyCup C D Q w (labels C w r) a t) (𝟭 _) _ ⟨fun ν => ⟨_,
      isDerivedTensor_emptyCupBlock C D Q w _ ν, ⟨eqToIso (emptyCup_comp_eval C D Q w _ a t ν)⟩⟩,
      fun _ hμ X => isZero_emptyCup C D Q w _ a t hμ X⟩
    (.nil r _ (Iso.refl _)) (Functor.rightUnitor _).symm⟩

omit [NeZero D] [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- For one letter the dual of the fundamental colour is itself, so both ends of a strand of that
colour have the label `1`, whichever way it runs. -/
theorem labels_fundamental [Subsingleton I] (i : I) {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1) : labels C [i] r = fundamentalEnds := by
  funext a x
  obtain rfl : x = i := Subsingleton.elim _ _
  have h1 : dualWeight C [x] (fun _ => 1) x = 1 := by
    simp [dualWeight, CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag x]
  fin_cases a <;> simp [labels, hr, fundamentalEnds, apply_ite (fun f : I → ℕ => f x), h1]

omit [Fintype I] [NeZero D] in
/-- The cohomology of the value of a cup with both labels `1` at the ground field. -/
theorem cohomology_of_isCup {i : I} {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds)
    {Φ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    (h : IsCup C D Q [i] ls (0 : Fin 1) Φ) :
    ¬IsZero ((cohomology C Q D ls (onePos ls i 1) 1 (-(D * C.d i : ℤ))).obj
        ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 1 → ∀ (j : ℤ) (s : StendhalTriple ls ({i} : Multiset I)),
        IsZero ((cohomology C Q D ls s p j).obj
          ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  subst hls
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  obtain ⟨f⟩ := nonempty_iso_shift_unitObj C D i Q hK
    (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))))
    (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ))
  have ha : (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) =
      (D * C.d i : ℤ) := by
    simp [twoRho, extremalSequence, fundamentalEnds]
  have ht : (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ)) =
      -1 := by
    simp [twoRhoCheck, extremalSequence, fundamentalEnds]
  have g : (Φ.obj (unitObj C Q D _)) ((0 : Multiset I) + capContent C [i] fundamentalEnds
      (0 : Fin 1)) ≅ (scaledQuasiIso C Q D _ _).Q.obj
        (fundamentalComplex C D i Q (D * C.d i : ℤ) (-1)) :=
    e.app (unitObj C Q D _) ≪≫ f ≪≫ eqToIso (by rw [ha, ht])
  exact ⟨fun hz => not_isZero_cohomology_shift_fundamental C D i Q _ _ 1 (by norm_num)
    (hz.of_iso ((cohomology C Q D fundamentalEnds _ 1 _).mapIso g).symm),
    fun p hp j s => (isZero_cohomology_shift_fundamental C D i Q _ _ p j (by omega) s).of_iso
      ((cohomology C Q D fundamentalEnds _ p j).mapIso g)⟩

/-- The functor of a fundamental cup, clockwise or counterclockwise, takes the ground field to
cohomology in homological degree `1` only, and there in internal degree `-D d_i` between the red
strands. -/
theorem cohomology_cupSlice_fundamental [Subsingleton I] (i : I) {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1))) ⥤ Cat C Q D (labels C [i] r)}
    (hΦ : IsDiagramFunctor C D Q [i] (.cup r 0 h (.nil r)) Φ) :
    ¬IsZero ((cohomology C Q D (labels C [i] r) (onePos _ i 1) 1 (-(D * C.d i : ℤ))).obj
        ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 1 → ∀ (j : ℤ) (s : StendhalTriple (labels C [i] r) ({i} : Multiset I)),
        IsZero ((cohomology C Q D (labels C [i] r) s p j).obj
          ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := factors_of_isDiagramFunctor hΦ
  obtain ⟨e₂⟩ := factors_of_isDiagramFunctor h₂
  obtain ⟨hne, hzero⟩ := cohomology_of_isCup C D Q (labels_fundamental C i hr) h₁
  have g := (Pi.eval _ ({i} : Multiset I)).mapIso
    ((e ≪≫ Functor.isoWhiskerLeft Φ₁ e₂ ≪≫ Φ₁.rightUnitor).app (unitObj C Q D _))
  exact ⟨fun hz => hne (hz.of_iso ((cohomology C Q D _ _ 1 _).mapIso g).symm),
    fun p hp j s => (hzero p hp j s).of_iso ((cohomology C Q D _ s p j).mapIso g)⟩

omit [Fintype I] [NeZero D] in
/-- Without the shift the tensor product with the bimodule takes the ground field to nothing in
homological degree `1`. -/
theorem isZero_cohomology_emptyCup_unshifted {i : I} {ls : Fin 2 → I → ℕ}
    (hls : ls = fundamentalEnds) (j : ℤ) (s : StendhalTriple ls ({i} : Multiset I)) :
    IsZero ((cohomology C Q D ls s 1 j).obj
      (((emptyCup C D Q [i] ls 0 0).obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  subst hls
  have e := (eqToIso (emptyCup_comp_eval C D Q [i] fundamentalEnds 0 0 0)).app (unitObj C Q D _)
  obtain ⟨f⟩ := nonempty_iso_shift_unitObj C D i Q
    (isDerivedTensor_emptyCupBlock C D Q [i] fundamentalEnds 0) 0 0
  exact (isZero_cohomology_shift_fundamental C D i Q 0 0 1 j (by norm_num) s).of_iso
    ((cohomology C Q D fundamentalEnds s 1 j).mapIso (e ≪≫ f))

omit [Fintype I] [NeZero D] in
/-- A functor of the cup is not the tensor product with the bimodule without the shift. -/
theorem isEmpty_iso_emptyCup_unshifted {i : I} {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds)
    {Φ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    (h : IsCup C D Q [i] ls (0 : Fin 1) Φ) : IsEmpty (emptyCup C D Q [i] ls 0 0 ≅ Φ) :=
  ⟨fun e => (cohomology_of_isCup C D Q hls h).1
    ((isZero_cohomology_emptyCup_unshifted C D Q hls _ _).of_iso
      ((cohomology C Q D ls _ 1 _).mapIso
        ((Pi.eval _ ({i} : Multiset I)).mapIso (e.app (unitObj C Q D _))).symm))⟩

/-- The tensor product with the bimodule without the shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]` is not the
functor of a fundamental cup. -/
theorem not_isDiagramFunctor_cupSlice_unshifted [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ¬IsDiagramFunctor C D Q [i] (.cup r 0 h (.nil r))
      (emptyCup C D Q [i] (labels C [i] r) 0 0) := by
  intro hΦ
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := factors_of_isDiagramFunctor hΦ
  obtain ⟨e₂⟩ := factors_of_isDiagramFunctor h₂
  exact (isEmpty_iso_emptyCup_unshifted C D Q (labels_fundamental C i hr) h₁).false
    (e ≪≫ Functor.isoWhiskerLeft Φ₁ e₂ ≪≫ Φ₁.rightUnitor)

end KhovanovStudies.WebsterDiagram
