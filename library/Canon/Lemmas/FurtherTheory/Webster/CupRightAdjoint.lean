import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Blocks
import Canon.Lemmas.KhovanovStudies.WebsterCupValue
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot

/-!
# Right adjoints of a cup

There are no maps of negative degree from a module to itself. So a right adjoint of a cup sends the
value of the cup at the ground field to an object without cohomology in negative degrees. With two
ends labelled `1` the cap sends it to lines in the degrees `1` and `-1`, so the cap is not the right
adjoint with the shift `[-1]`.

## Main results

* `FurtherTheory.WebsterCups.isZero_cohomology_rightAdjoint`: a right adjoint after the cup.
* `FurtherTheory.WebsterCups.isEmpty_iso_shift_rightAdjoint`: the cap is another functor.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FurtherTheory.WebsterCups

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (HasUpperResolutions insertFactor insertFactorEval regularAt)
open KhovanovStudies.WebsterCrossingAdjoint (homFromInsert isZero_insertFactor)

section General

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- If the maps from the shifted regular module to an object are all equal, the cohomology in that
bidegree is zero. -/
theorem isZero_cohomology_of_map_eq {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (X : ScaledDerivedCategory C Q D ls ν) (s : StendhalTriple ls ν) (i j : ℤ)
    (h : ∀ f g : (scaledQuasiIso C Q D ls ν).Q.obj (regularAt C Q D ls ν i j) ⟶ X, f = g) :
    IsZero ((cohomology C Q D ls s i j).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  let P := ((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj
  suffices hP : P.ExactAt i from hP.isZero_homology
  rw [HomologicalComplex.exactAt_iff' P (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := FloerLinks.Webster.exists_d_eq_of_map_eq K i j h (ofVector x.1) x.2.1
    fun i' => by
      by_cases hi' : i + 1 = i'
      · subst hi'
        exact congrArg Subtype.val hx
      · rw [K.obj.shape i i' hi']
        rfl
  refine ⟨(pieceπ C Q D ls s j).app (K.obj.X (i - 1)) y, ?_⟩
  have h₁ := congrArg (fun q => q.hom y) ((pieceπ C Q D ls s j).naturality (K.obj.d (i - 1) i))
  have h₂ : ((pieceπ C Q D ls s j).app (K.obj.X i)).hom x.1 = x := congrArg
    (fun η : piece C Q D ls s j ⟶ piece C Q D ls s j => (η.app (K.obj.X i)).hom x)
    (pieceι_pieceπ C Q D ls s j)
  exact h₁.symm.trans ((congrArg ((pieceπ C Q D ls s j).app (K.obj.X i)).hom hy).trans h₂)

variable [DecidableEq I] {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

/-- A cup tensors the terms of a complex without black strands with its bimodule, in homological
degrees raised by `2ρ^∨(μ)`. -/
theorem exists_cplx_of_isCup {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) {X : Cat C Q D (lamPlus ∘ gapSkip j)}
    {L : Cplx C Q D (lamPlus ∘ gapSkip j) 0} (e : X 0 ≅ (scaledQuasiIso C Q D _ _).Q.obj L) :
    ∃ L' : Cplx C Q D lamPlus (0 + capContent C w lamPlus j),
      (∀ i : ℤ, IsZero (L.obj.X (i - twoRhoCheck C w (lamPlus j.castSucc))) →
        IsZero (L'.obj.X i)) ∧
      Nonempty (Φ.obj X (0 + capContent C w lamPlus j) ≅
        (scaledQuasiIso C Q D _ _).Q.obj L') := by
  have := finite_cupBimodule C D Q w lamPlus j 0
  obtain ⟨K, hK, ⟨eΦ⟩⟩ := h.1 0
  obtain ⟨eK⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (cupBimodule C Q D w lamPlus j 0) (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 hK L
  let S := shift C Q D lamPlus (0 + capContent C w lamPlus j)
    (D * twoRho C w (lamPlus j.castSucc)) (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))
  exact ⟨(shiftComplex C Q D lamPlus _ (D * twoRho C w (lamPlus j.castSucc))
      (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))).obj
        ((termwise (tensorWith (cupBimodule C Q D w lamPlus j 0))
          (isDegreeBounded_tensorWith C Q D _)).obj L),
    fun i hi => (gradingShift C Q D lamPlus _ _).map_isZero
      ((tensorWith (cupBimodule C Q D w lamPlus j 0)).map_isZero hi),
    ⟨eΦ.app X ≪≫ S.mapIso (K.mapIso e ≪≫ eK)⟩⟩

/-- **A right adjoint of a cup sends the value of the cup at the ground field to an object without
cohomology in negative degrees.** -/
theorem isZero_cohomology_rightAdjoint
    (hres : HasUpperResolutions C Q D lamPlus (0 + capContent C w lamPlus j))
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus} (h : IsCup C D Q w lamPlus j Φ)
    {R : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)} (a : Φ ⊣ R)
    (s : StendhalTriple (lamPlus ∘ gapSkip j) (0 : Multiset I)) {p : ℤ} (hp : p < 0) (d : ℤ) :
    IsZero ((cohomology C Q D _ s p d).obj (R.obj (Φ.obj (unitObj C Q D _)) 0)) := by
  classical
  refine isZero_cohomology_of_map_eq _ s p d fun f g => ?_
  let c := zeroObj C Q D (lamPlus ∘ gapSkip j)
  have hc : ∀ ν, IsZero (c ν) := isZero_zeroObj C Q D _
  let L := regularAt C Q D (lamPlus ∘ gapSkip j) 0 p d
  refine (homFromInsert c hc 0 ((scaledQuasiIso C Q D _ _).Q.obj L) _).symm.injective
    ((a.homEquiv _ _).symm.injective (funext fun μ => ?_))
  by_cases hμ : μ = 0 + capContent C w lamPlus j
  · subst hμ
    obtain ⟨L₁, h₁, ⟨e₁⟩⟩ := exists_cplx_of_isCup h (X := (insertFactor c 0).obj
      ((scaledQuasiIso C Q D _ _).Q.obj L)) (L := L) ((insertFactorEval c (0 : Multiset I)).app _)
    obtain ⟨L₂, h₂, ⟨e₂⟩⟩ := exists_cplx_of_isCup h (X := unitObj C Q D _)
      (L := KhovanovStudies.WebsterCupValue.rowUnit C D Q lamPlus j) (eqToIso (by
        rw [unitObj, dif_pos rfl]
        rfl))
    have key := FloerLinks.Webster.map_eq_of_isZero hres
      (p + twoRhoCheck C w (lamPlus j.castSucc)) (L := L₁) (K := L₂)
      (fun i hi => h₁ i (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)))
      fun i hi => h₂ i (by
        show IsZero (if i - (twoRhoCheck C w (lamPlus j.castSucc) : ℤ) = 0 then _
          else GradedModuleCatB.fdZero k _)
        rw [if_neg (by omega)]
        exact KhovanovStudies.WebsterDerived.isZero_fdZero)
    rw [← cancel_epi e₁.inv, ← cancel_mono e₂.hom]
    exact key _ _
  · refine IsZero.eq_of_src ?_ _ _
    by_cases hle : capContent C w lamPlus j ≤ μ
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w lamPlus j :=
        ⟨_, (tsub_add_cancel_of_le hle).symm⟩
      obtain ⟨K, hK, ⟨e⟩⟩ := h.1 ν
      exact (isZero_shift C Q D _ _ _ _ (isZero_of_isDerivedTensor hK
        (isZero_insertFactor c hc 0 _ fun h0 => hμ (h0 ▸ rfl)))).of_iso (e.app _)
    · exact h.2 μ hle _

end General

section Fundamental

variable {I k : Type u} [DecidableEq I] {C : CartanDatum I} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- **For two ends labelled `1` the cap is not a right adjoint of the cup with the shift
`(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`**, here `(d_i)[-1]`. -/
theorem isEmpty_iso_shift_rightAdjoint {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D (fundamentalEnds (I := I))}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    {Ψ R : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ) (a : Φ ⊣ R) :
    IsEmpty (Ψ ≅ R ⋙ shiftAll C Q D _ (D * C.d i) (-1)) := by
  refine ⟨fun e => ?_⟩
  let s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) :=
    ⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  let X := Φ.obj (unitObj C Q D _)
  have hres : HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  obtain ⟨e'⟩ := FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ s (D * C.d i) (-1) (-1)
    (D * C.d i) (R.obj X 0)
  have h₀ : IsZero ((cohomology C Q D _ s (-1) (D * C.d i)).obj (Ψ.obj X (0 : Multiset I))) :=
    ((isZero_cohomology_rightAdjoint hres hΦ a s (by norm_num) _).of_iso e').of_iso
      ((cohomology C Q D _ s (-1) (D * C.d i)).mapIso
        ((Pi.eval _ (0 : Multiset I)).mapIso (e.app X)))
  have h₁ := KhovanovStudies.WebsterDiagram.finrank_cohomology_of_isCup_isCap C D Q i rfl hΦ hΨ s (-1)
    (D * C.d i)
  have := ModuleCat.subsingleton_of_isZero h₀
  rw [if_pos (Or.inr ⟨rfl, rfl⟩), Module.finrank_zero_of_subsingleton] at h₁
  exact zero_ne_one h₁

end Fundamental

end FurtherTheory.WebsterCups
