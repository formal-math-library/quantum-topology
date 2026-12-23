/-
The evaluation: the value of a cap with two fundamental ends on the middle projective.
-/
import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Lemmas.FoamCategories.Webster.TrivialCapValue
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.TwoEndBlock
import Canon.Lemmas.KhovanovStudies.WebsterDerived.ProjectiveValue

/-!
# The value of a cap with two fundamental ends

A cap joining two ends of weight `1` at `i` sends the projective module of the arrangement with
the strand between the ends to an object with cohomology in homological degree `0` only, nonzero
there in internal degree `0`, as Webster's evaluation does. So a cap followed by a shift of the
homological degree, in particular by the shift of the cup, is not a cap.

## Main results

* `KhovanovStudies.WebsterCapValue.cohomology_isCap_fundamental`
* `KhovanovStudies.WebsterCapValue.not_isCap_comp_shiftAll`
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterCapValue

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (projObj bimoduleCorner)
open KhovanovStudies.WebsterDerived (projComplex)
open TensorProductAlgebra (idem)

section Generic

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)

/-- An element of degree `0` fixed by `1 ⊗ b` gives one fixed by `b` on the left and by `1` on
the right of the module read as a bimodule with the sides exchanged. -/
theorem exists_mem_bimoduleOfLeftSwap (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) (b : B)
    {p : N} (hp0 : p ∈ N.deg 0) (hb : ((1 : A) ⊗ₜ[k] b) • p = p) (hp : p ≠ 0) :
    ∃ q : (bimoduleOfLeftSwap φ hφ N).carrier,
      q ∈ (bimoduleOfLeftSwap φ hφ N).deg 0 ∧ b • q = q ∧ op (1 : A) • q = q ∧ q ≠ 0 := by
  let c : B ⊗[k] A ≃ₐ[k] A ⊗[k] B := Algebra.TensorProduct.comm k B A
  let N' := GradedModuleCatB.restrictObj c.toAlgHom.toRingHom.toNonUnitalRingHom
    (fun _ _ ha => Submodule.comm_mem_tensorGrading ha) N
  let q : N' := ⟨p, by
    show c 1 • p = p
    rw [map_one, one_smul]⟩
  have h1 : ∀ z : (bimoduleOfLeftSwap φ hφ N).carrier, op (1 : A) • z = z := fun z =>
    one_smul Aᵐᵒᵖ z
  exact ⟨q, hp0, Subtype.ext hb, h1 q, fun h => hp (congrArg Subtype.val h)⟩

end Generic

section Corner

variable {I : Type u} {C : CartanDatum I} {k : Type u} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- A corner of the bimodule that is not zero gives cohomology in homological degree `0`. -/
theorem not_isZero_cohomology_of_bimoduleCorner
    (h : FloerLinks.Webster.HasUpperResolutions C Q D ls ν) (hK : IsDerivedTensor P K)
    (t : StendhalTriple ls ν) (s : StendhalTriple ls' ν') (j : ℤ)
    (hL : scaledComplexes C Q D ls ν (projComplex C Q D t 0))
    {x : bimoduleCorner P t s j} (hx : x ≠ 0) :
    ¬IsZero ((cohomology C Q D ls' s 0 j).obj (K.obj
      ((scaledQuasiIso C Q D ls ν).Q.obj ⟨projComplex C Q D t 0, hL⟩))) := fun hz => by
  have := ModuleCat.isZero_iff_subsingleton.1 hz
  have h0 := WebsterDerived.finrank_cohomology_derivedTensor_projObj h hK t s 0 j hL
  rw [Module.finrank_zero_of_subsingleton] at h0
  let _ : Module k P.carrier :=
    Module.compHom P.carrier (algebraMap k (TensorProductAlgebra Q ls ν))
  have : Module.Finite k P.carrier := ‹Module.Finite k (RestrictScalars k _ P.carrier)›
  let S : Submodule k P.carrier := bimoduleCorner P t s j
  have hS : Module.finrank k S = 0 := h0.symm
  exact hx (Subtype.ext ((Submodule.eq_bot_iff S).1 (Submodule.finrank_eq_zero.1 hS) x.1 x.2))

end Corner

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

omit [Fintype I] [DecidableEq I] in
/-- The projective module of the middle position, as a complex, lies in `C↑`. -/
theorem scaledComplexes_middle : scaledComplexes C Q D (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))
    (projComplex C Q D (middleTriple C i) 0) :=
  FloerLinks.Webster.scaledComplexes_of_isZero _ 0 1 fun p hp => by
    show IsZero (if p = 0 then projObj C Q D (middleTriple C i) else GradedModuleCatB.fdZero k _)
    rw [if_neg (by omega)]
    exact WebsterDerived.isZero_fdZero

/-- The projective module of the middle position, in homological degree `0`. -/
abbrev middleProjective : ScaledDerivedCategory C Q D (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
  (scaledQuasiIso C Q D _ _).Q.obj
    ⟨projComplex C Q D (middleTriple C i) 0, scaledComplexes_middle C D Q i⟩

omit [Fintype I] in
/-- Some object of `𝒱^λ` has this projective module in that block. -/
theorem exists_obj_eq_middleProjective :
    ∃ X : Cat C Q D (fundamentalEnds (I := I)),
      X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
        middleProjective C D Q i := by
  classical
  exact ⟨Function.update (zeroObj C Q D _) _ (middleProjective C D Q i),
    Function.update_self _ _ _⟩

omit [Fintype I] in
/-- The bimodule of the cap has a nonzero element of degree `0` at the middle position. -/
theorem exists_ne_zero_corner
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ∃ x : bimoduleCorner (capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
      (middleTriple C i) s 0, x ≠ 0 := by
  obtain ⟨p, hp0, hb, hp⟩ := exists_middle C D i Q
  obtain ⟨q, hq0, hqb, hq1, hq⟩ := exists_mem_bimoduleOfLeftSwap
    (TensorProductAlgebra.flipHom Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)))
    (unop_flipHom_mem C Q D) (coevaluationBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)
    (idem Q fundamentalEnds (middleTriple C i)) hp0 hb hp
  refine ⟨⟨q, hq0, hqb, ?_⟩, fun h => hq (congrArg Subtype.val h)⟩
  show op (idem Q _ s) • q = q
  rw [idem_eq_one]
  exact hq1

omit [Fintype I] in
/-- **The evaluation.**  A cap with two fundamental ends sends the projective module of the
middle position to cohomology in homological degree `0` alone, nonzero in internal degree `0`. -/
theorem cohomology_isCap_fundamental
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {X : Cat C Q D (fundamentalEnds (I := I))}
    (hX : X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
      middleProjective C D Q i)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj X) (0 : Multiset I))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)))
      (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0).carrier) :=
    finite_capBimodule C D Q [i] fundamentalEnds (0 : Fin 1) 0
  have hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  let g : (Φ.obj X) (0 : Multiset I) ≅ K.obj (middleProjective C D Q i) :=
    e.app X ≪≫ eqToIso (congrArg K.obj hX)
  obtain ⟨x, hx⟩ := exists_ne_zero_corner C D Q i s
  exact ⟨fun hz => not_isZero_cohomology_of_bimoduleCorner hres hK (middleTriple C i) s 0
      (scaledComplexes_middle C D Q i) hx (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g).symm),
    fun p hp j => (WebsterDerived.isZero_cohomology_derivedTensor_projObj hres hK
      (middleTriple C i) s hp j (scaledComplexes_middle C D Q i)).of_iso
        ((cohomology C Q D _ s p j).mapIso g)⟩

omit [Fintype I] in
/-- **A cap is not shifted.**  A cap followed by a shift `(a)[t]`, `t ≠ 0`, is not a cap: so the
shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]` of the cup is on the cup alone. -/
theorem not_isCap_comp_shiftAll
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) (a : ℤ) {t : ℤ} (ht : t ≠ 0) :
    ¬IsCap C D Q [i] fundamentalEnds (0 : Fin 1) (Φ ⋙ shiftAll C Q D _ a t) := by
  intro h'
  obtain ⟨X, hX⟩ := exists_obj_eq_middleProjective C D Q i
  obtain ⟨s⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
  obtain ⟨e⟩ := FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ s a t 0 0
    ((Φ.obj X) (0 : Multiset I))
  exact (cohomology_isCap_fundamental C D Q i h' hX s).1
    (((cohomology_isCap_fundamental C D Q i h hX s).2 _ (by omega) _).of_iso e)

end KhovanovStudies.WebsterCapValue
