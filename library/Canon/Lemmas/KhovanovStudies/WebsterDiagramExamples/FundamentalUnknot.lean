import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Value
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Existence
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.CupSlice
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknotResolution

/-!
# The unknot of the fundamental colour

For one letter the diagram of a cup under a cap with the colour `1` has a functor, in either
orientation, and every functor of it sends the ground field to cohomology of dimension one in the
bidegrees `(1, -D d_i)` and `(-1, D d_i)` and to none in the others. The cup gives the simple
module between the two red strands, moved by the shift `(d_i)[-1]`; its resolution has that
projective in the homological degrees `0` and `-2`, and the cap sees these two terms only.

## Main results

* `KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_fundamentalUnknot`: existence.
* `KhovanovStudies.WebsterDiagram.finrank_cohomology_fundamentalUnknot`: the value at the ground
  field, by bidegree.
-/

universe u

open CategoryTheory Limits MulOpposite

open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster (IsProjectiveCplx projObj bimoduleCorner gradingShiftPieceIso
  finiteBimoduleShiftIso)
open StendhalTriple (onePos)
open TensorProductAlgebra (idem)

section Pieces

variable {I k : Type u} {C : CartanDatum I} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {D : ℕ} [Fact (IsParameterPolynomials C Q)] {l l' : ℕ} {ls : Fin l → I → ℕ}
  {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- Shifting a module shifts the pieces of its tensor product with a bimodule. -/
theorem finrank_piece_tensorWith_gradingShift
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (s : StendhalTriple ls' ν') (c j : ℤ) (M : Mod C Q D ls ν) :
    Module.finrank k ((piece C Q D ls' s j).obj
        ((tensorWith P).obj ((gradingShift C Q D ls ν c).obj M))) =
      Module.finrank k ((piece C Q D ls' s (j - c)).obj ((tensorWith P).obj M)) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = -b := ⟨-c, (neg_neg c).symm⟩
  rw [sub_neg_eq_add]
  exact ((piece C Q D ls' s j).mapIso
    ((finiteBimoduleShiftIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P (-b)).app M) ≪≫
    (gradingShiftPieceIso C Q D ls' s b j).app
      ((tensorWith P).obj M)).toLinearEquiv.finrank_eq

end Pieces

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The crossing to the left has the degree `D d_i`. -/
theorem blockWord_left_mem_grading :
    WebsterCapValue.blockWord Q i 0 2 1 ∈ TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q fundamentalEnds ({i} : Multiset I) (D * C.d i) := by
  obtain ⟨-, h1, h2⟩ := WebsterCapValue.lamSum_fundamentalEnds (I := I) i
  have h := StendhalAlgebra.word_mem_grading Q (fundamentalEnds (I := I)) i (form C D)
    (symmetrizer C D) 0 (show 2 ≤ 2 from le_rfl) (show 1 ≤ 2 by norm_num)
  rw [show TensorProductAlgebra.lamSum (fundamentalEnds (I := I)) i 2 = 2 from h2,
    show TensorProductAlgebra.lamSum (fundamentalEnds (I := I)) i 1 = 1 from h1] at h
  have h' := TensorProductAlgebra.mk_mem_grading Q fundamentalEnds (form C D) (symmetrizer C D) h
  convert h' using 2
  simp [symmetrizer]

omit [Fintype I] in
/-- The bimodule of the cap with two fundamental ends at a position is a line in degree `0`
between the ends and zero elsewhere. -/
theorem finrank_corner_fundamental {ls : Fin 2 → I → ℕ}
    (hls : ls = WebsterCapBeside.allOnes 0) {p : ℕ} (hp : p ≤ 2)
    {t : StendhalTriple ls ((0 : Multiset I) + capContent C [i] ls (0 : Fin 1))}
    (ht : HEq t (onePos (WebsterCapBeside.allOnes (I := I) 0) i p))
    (s : StendhalTriple (ls ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) (j : ℤ) :
    Module.finrank k (bimoduleCorner (capBimodule C Q D [i] ls (0 : Fin 1) 0) t s j) =
      if p = 1 ∧ j = 0 then 1 else 0 := by
  subst hls
  obtain rfl := eq_of_heq ht
  exact WebsterCapBeside.finrank_bimoduleCorner C D Q i (0 : Fin 1) hp s j

omit [Fintype I] [DecidableEq I] in
/-- Two fundamental ends are two red strands of weight `1`. -/
theorem fundamentalEnds_eq_allOnes : (fundamentalEnds : Fin 2 → I → ℕ) =
    WebsterCapBeside.allOnes 0 := by
  funext a x
  fin_cases a <;> rfl

/-- The position `n` of the black strand below a cap with two fundamental ends. -/
abbrev endsPos (n : ℕ) : StendhalTriple (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
  onePos fundamentalEnds i n

omit [Fintype I] in
/-- The complex of the tensor products of the ground field with the bimodule of the cup has a
resolution by the projectives of the two positions. -/
theorem exists_cup_resolution :
    haveI := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
    ∃ R, ∃ φ : R ⟶ (termwise (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0))
        (isDegreeBounded_tensorWith C Q D _)).obj (emptyUnit C D Q fundamentalEnds),
      scaledQuasiIso C Q D _ _ φ ∧ IsProjectiveCplx R ∧
      R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)) ∧
      R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj
        (projObj C Q D (endsPos C i 2)) ∧
      R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
        (projObj C Q D (middleTriple C i)) ∧
      ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p) := by
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  let K := (termwise (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0))
    (isDegreeBounded_tensorWith C Q D _)).obj (emptyUnit C D Q (fundamentalEnds (I := I)))
  have hK : ∀ p, p ≠ 0 → IsZero (K.obj.X p) := fun p hp => by
    refine (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).map_isZero ?_
    show IsZero (if p = 0 then TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q _
      else GradedModuleCatB.fdZero k _)
    rw [if_neg hp]
    exact WebsterDerived.isZero_fdZero
  have key : ∀ M, K.obj.X 0 = M → (∃ x : M.obj, x ∈ M.obj.deg 0 ∧
      (endsTwoStep C Q i).e • x = x ∧ x ≠ 0 ∧ (endsTwoStep C Q i).a • x = 0 ∧
        ∀ n, ∃ y : EndsBottom C Q i, y • x = n) →
      ∃ R, ∃ φ : R ⟶ K, scaledQuasiIso C Q D _ _ φ ∧ IsProjectiveCplx R ∧
        R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)) ∧
        R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj
          (projObj C Q D (endsPos C i 2)) ∧
        R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
          (projObj C Q D (middleTriple C i)) ∧
        ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p) := by
    rintro M rfl ⟨x, hx, hex, hx0, hax, hspan⟩
    exact exists_simple_resolution (endsTwoStep C Q i) rfl rfl
      (blockWord_right_mem_grading C D Q i) (blockWord_left_mem_grading C D Q i) hK hx hex hx0
      hax hspan
  exact key _ (congrArg (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
    ((fun q hq => if_pos hq :
      ∀ q : ℤ, q = 0 → (emptyUnit C D Q (fundamentalEnds (I := I))).obj.X q =
      TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q
        (fundamentalEnds ∘ gapSkip (0 : Fin 1))) 0 rfl))
    (exists_cupTensor_generator C D Q i)

omit [Fintype I] in
/-- The resolution shifted by `(a)[t]` after the bimodule of the cap has one line in each of the
homological degrees `-t` and `-t - 2`, and differentials zero on the pieces. -/
theorem finrank_cohomology_tensorWith_resolution
    {R : Cplx C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))} {d : ℤ}
    (hR0 : R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)))
    (hR1 : R.obj.X (-1) = (gradingShift C Q D _ _ d).obj
      (projObj C Q D (endsPos C i 2)))
    (hR2 : R.obj.X (-2) = (gradingShift C Q D _ _ (d + d)).obj
      (projObj C Q D (middleTriple C i)))
    (hRz : ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p)) (a t : ℤ)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    (p j : ℤ) :
    haveI := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
    Module.finrank k ((cohomology C Q D _ s p j).obj ((scaledQuasiIso C Q D _ _).Q.obj
      ((termwise (tensorWith (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0))
        (isDegreeBounded_tensorWith C Q D _)).obj ((shiftComplex C Q D _ _ a t).obj R)))) =
      if p = -t ∧ j = -a ∨ p = -t - 2 ∧ j = d + d - a then 1 else 0 := by
  have := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  let P := capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  let Y := (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj
    ((shiftComplex C Q D _ _ a t).obj R)
  have hval : ∀ (q q' c : ℤ) (n : ℕ), n ≤ 2 → q + t = q' →
      R.obj.X q' = (gradingShift C Q D _ _ c).obj (projObj C Q D (endsPos C i n)) →
      Module.finrank k ((piece C Q D _ s j).obj (Y.obj.X q)) =
        if n = 1 ∧ j + a - c = 0 then 1 else 0 := fun q q' c n hn hq hX => by
    subst hq
    refine ((congrArg (fun M => Module.finrank k ((piece C Q D _ s j).obj ((tensorWith P).obj
      ((gradingShift C Q D _ _ (-a)).obj M)))) hX).trans
      ((finrank_piece_tensorWith_gradingShift P s (-a) j _).trans
      ((finrank_piece_tensorWith_gradingShift P s c (j - -a) _).trans
      ((FloerLinks.Webster.finrank_piece_tensorWith_projObj P (endsPos C i n) s _).trans
      (finrank_corner_fundamental C D Q i fundamentalEnds_eq_allOnes hn
        (congr_arg_heq (fun ls => onePos ls i n) fundamentalEnds_eq_allOnes) s _))))).trans ?_
    rw [sub_neg_eq_add]
  have hzero : ∀ q : ℤ, q ≠ -t → q ≠ -t - 2 → IsZero ((piece C Q D _ s j).obj (Y.obj.X q)) := by
    intro q hq1 hq2
    by_cases hq0 : q = -t - 1
    · have : Module.Finite k ((piece C Q D _ s j).obj (Y.obj.X q)) :=
        FloerLinks.Webster.finite_pieceSubspace s j _
      have h := hval q (-1) _ 2 le_rfl (by omega) hR1
      rw [if_neg (by simp)] at h
      exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1 h)
    · exact (piece C Q D _ s j).map_isZero ((tensorWith P).map_isZero
        ((gradingShift C Q D _ _ (-a)).map_isZero
          (hRz (q + t) (by omega) (by omega) (by omega))))
  have hd : ∀ q b, (((piece C Q D _ s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      Y.obj).d q b = 0 := fun q b => by
    by_cases hqb : q + 1 = b
    · subst hqb
      by_cases h : q = -t ∨ q = -t - 2
      · exact (hzero (q + 1) (by omega) (by omega)).eq_of_tgt _ _
      · exact (hzero q (by omega) (by omega)).eq_of_src _ _
    · exact HomologicalComplex.shape _ _ _ hqb
  rw [show Module.finrank k ((cohomology C Q D _ s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj Y)) = Module.finrank k ((piece C Q D _ s j).obj
        (Y.obj.X p)) from LinearEquiv.finrank_eq (Iso.toLinearEquiv
      (ShortComplex.HomologyData.ofZeros ((((piece C Q D _ s j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y.obj).sc p) (hd _ _) (hd _ _)).left.homologyIso)]
  by_cases hp1 : p = -t
  · refine (hval p 0 0 1 one_le_two (by omega) hR0).trans (if_congr ?_ rfl rfl)
    omega
  by_cases hp2 : p = -t - 2
  · refine (hval p (-2) _ 1 one_le_two (by omega) hR2).trans (if_congr ?_ rfl rfl)
    omega
  rw [if_neg (by omega)]
  have := ModuleCat.isZero_iff_subsingleton.1 (hzero p hp1 hp2)
  exact Module.finrank_zero_of_subsingleton

omit [Fintype I] in
/-- The value of a cup with both labels `1` at the ground field is the shifted tensor product. -/
theorem nonempty_iso_cup_value
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) :
    Nonempty ((Φ.obj (unitObj C Q D _)) ((0 : Multiset I) + capContent C [i] fundamentalEnds
        (0 : Fin 1)) ≅ (scaledQuasiIso C Q D _ _).Q.obj
          (fundamentalComplex C D i Q (D * C.d i : ℤ) (-1))) := by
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
  exact ⟨e.app (unitObj C Q D _) ≪≫ f ≪≫ eqToIso (by rw [ha, ht])⟩

omit [Fintype I] in
/-- The shifted resolution computes the shifted tensor product. -/
theorem exists_shifted_resolution (a t : ℤ) :
    ∃ R, IsProjectiveCplx R ∧
      R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)) ∧
      R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj (projObj C Q D (endsPos C i 2)) ∧
      R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
        (projObj C Q D (middleTriple C i)) ∧
      (∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p)) ∧
      Nonempty ((scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t) ≅
        (scaledQuasiIso C Q D _ _).Q.obj ((shiftComplex C Q D _ _ a t).obj R)) := by
  obtain ⟨R, φ, hφ, hR, hR0, hR1, hR2, hRz⟩ := exists_cup_resolution C D Q i
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  have : IsIso ((scaledQuasiIso C Q D _ _).Q.map ((shiftComplex C Q D _ _ a t).map φ)) :=
    Localization.inverts (scaledQuasiIso C Q D _ _).Q (scaledQuasiIso C Q D _ _) _
      (shiftComplex_map_mem_scaledQuasiIso C Q D _ _ _ _ φ hφ)
  exact ⟨R, hR, hR0, hR1, hR2, hRz,
    ⟨(asIso ((scaledQuasiIso C Q D _ _).Q.map ((shiftComplex C Q D _ _ a t).map φ))).symm⟩⟩

omit [Fintype I] in
/-- The value of a cup and a cap with both labels `1` at the ground field, by bidegree. -/
theorem finrank_cohomology_of_isCup_isCap {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds)
    {Φ₁ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (0 : Fin 1))}
    (h₁ : IsCup C D Q [i] ls (0 : Fin 1) Φ₁) (h₂ : IsCap C D Q [i] ls (0 : Fin 1) Φ₂)
    (s : StendhalTriple (ls ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((Φ₂.obj (Φ₁.obj (unitObj C Q D _))) (0 : Multiset I))) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 := by
  subst hls
  have := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨e₁⟩ := nonempty_iso_cup_value C D Q i h₁
  obtain ⟨R, hR, hR0, hR1, hR2, hRz, ⟨e₂⟩⟩ :=
    exists_shifted_resolution C D Q i (D * C.d i : ℤ) (-1)
  obtain ⟨L, hL, ⟨e'⟩⟩ := h₂ 0
  have hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    WebsterCapValue.hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  obtain ⟨f'⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor hres
    (capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0) hL
    (hR.shiftComplex (D * C.d i : ℤ) (-1))
  let G := e'.app (Φ₁.obj (unitObj C Q D _)) ≪≫ L.mapIso (e₁ ≪≫ e₂) ≪≫ f'
  exact (((cohomology C Q D _ s p j).mapIso G).toLinearEquiv.finrank_eq).trans
    ((finrank_cohomology_tensorWith_resolution C D Q i hR0 hR1 hR2 hRz _ _ s p j).trans
      (if_congr (by omega) rfl rfl))

omit [Fintype I] in
/-- A cap with both labels `1` has a functor. -/
theorem exists_isCap_fundamentalEnds {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds) :
    ∃ Φ, IsCap C D Q [i] ls (0 : Fin 1) Φ := by
  subst hls
  exact WebsterCapValue.exists_isCap_of_hasUpperResolutions C D Q [i] fundamentalEnds
    (WebsterCapValue.hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i)

variable [NeZero D] [Subsingleton I]

/-- The diagram of the unknot of the fundamental colour, in either orientation, has a functor. -/
theorem exists_isDiagramFunctor_fundamentalUnknot {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ := by
  obtain ⟨Φ₂, h₂⟩ := exists_isCap_fundamentalEnds C D Q i (labels_fundamental C i hr)
  let a : ℤ := D * twoRho C [i] (labels C [i] r (0 : Fin 1).castSucc)
  let t : ℤ := -(twoRhoCheck C [i] (labels C [i] r (0 : Fin 1).castSucc) : ℤ)
  exact ⟨emptyCup C D Q [i] (labels C [i] r) a t ⋙ Φ₂, .cup 0 h _
    (emptyCup C D Q [i] (labels C [i] r) a t) Φ₂ _
    ⟨fun ν => ⟨_, isDerivedTensor_emptyCupBlock C D Q [i] _ ν,
      ⟨eqToIso (emptyCup_comp_eval C D Q [i] _ a t ν)⟩⟩,
      fun _ hμ X => isZero_emptyCup C D Q [i] _ a t hμ X⟩
    (.cap 0 h _ Φ₂ (𝟭 _) Φ₂ h₂ (.nil _ _ (Iso.refl _)) Φ₂.rightUnitor.symm) (Iso.refl _)⟩

/-- **The unknot of the fundamental colour.** Every functor of its diagram takes the ground field
to cohomology of dimension one in the bidegrees `(1, -D d_i)` and `(-1, D d_i)`, in units of
`1 / D`, and to none in the others. -/
theorem finrank_cohomology_fundamentalUnknot {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1))) ⥤
      Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1)))}
    (hΦ : IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ)
    (s : StendhalTriple (labels C [i] (r ∘ gapSkip (0 : Fin 1))) (0 : Multiset I)) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 := by
  obtain ⟨Φ₁, Φ', h₁, h', ⟨e⟩⟩ := factors_of_isDiagramFunctor hΦ
  obtain ⟨Φ₂, Φ₃, h₂, h₃, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
  obtain ⟨e₃⟩ := factors_of_isDiagramFunctor h₃
  have key := finrank_cohomology_of_isCup_isCap C D Q i (labels_fundamental C i hr) h₁ h₂ s p j
  have g := (Pi.eval _ (0 : Multiset I)).mapIso
    ((e ≪≫ Functor.isoWhiskerLeft Φ₁ (e' ≪≫ Functor.isoWhiskerLeft Φ₂ e₃ ≪≫
      Φ₂.rightUnitor)).app (unitObj C Q D _))
  exact (((cohomology C Q D _ s p j).mapIso g).toLinearEquiv.finrank_eq).trans key

end KhovanovStudies.WebsterDiagram
