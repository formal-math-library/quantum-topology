/-
The evaluation has internal degree zero.
-/
import Canon.Lemmas.FloerLinks.Webster.EmptyRowCohomology
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Evaluation

/-!
# The evaluation has bidegree `(0, 0)`

The bimodule of a cap with two fundamental ends is a line at the middle position, of degree `0`.
So the value of the cap at the projective module of that position has cohomology in bidegree
`(0, 0)` alone, and a cap followed by a shift `(a)[t]` other than `(0)[0]` is not a cap.

## Main results

* `KhovanovStudies.WebsterCapValue.isZero_cohomology_isCap_fundamental`
* `KhovanovStudies.WebsterCapValue.not_isCap_comp_shiftAll_of_ne`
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

namespace TwoStep

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] (T : TwoStep k A)

/-- The corner of the idempotent without a loop is a line. -/
theorem exists_smul_e (x : A) : ∃ r : k, T.e * x * T.e = r • T.e := by
  obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans x
  have hea : T.e * T.a = 0 := by rw [← T.f_a, ← mul_assoc, T.e_f, zero_mul]
  have hbe : T.b * T.e = 0 := by rw [← T.b_f, mul_assoc, T.f_e, mul_zero]
  refine ⟨α, ?_⟩
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, T.e_e, hea, T.e_b, hbe, T.e_f,
    ← mul_assoc, zero_mul, smul_zero, add_zero]

end TwoStep

/-- Over scalars on the left a corner that is a line stays one. -/
theorem exists_smul_one_tmul {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (hA : Function.Surjective (algebraMap k A)) {e : B}
    (he : ∀ b : B, ∃ r : k, e * b * e = r • e) (v : A ⊗[k] B) :
    ∃ r : k, ((1 : A) ⊗ₜ[k] e) * v * ((1 : A) ⊗ₜ[k] e) = r • ((1 : A) ⊗ₜ[k] e) := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [mul_zero, zero_mul, zero_smul]⟩
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hA a
    obtain ⟨r, hr⟩ := he b
    refine ⟨c * r, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, hr, TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', smul_smul, mul_comm c r]
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨r', hr'⟩ := hb
    exact ⟨r + r', by rw [mul_add, add_mul, hr, hr', add_smul]⟩

/-- A line of degree `0` at an idempotent leaves nothing of another degree in the corner. -/
theorem mul_mul_eq_zero_of_line {k T : Type*} [Field k] [Ring T] [Algebra k T]
    (𝒯 : ℤ → Submodule k T) [GradedAlgebra 𝒯] {g : T} (hg : g ∈ 𝒯 0)
    (hline : ∀ v : T, ∃ r : k, g * v * g = r • g) {j : ℤ} (hj : j ≠ 0) {w : T} (hw : w ∈ 𝒯 j) :
    g * w * g = 0 := by
  obtain ⟨r, hr⟩ := hline w
  have h1 : g * w * g ∈ 𝒯 j := by
    have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hg hw) hg
    rwa [zero_add, add_zero] at this
  by_contra hne
  exact hj (DirectSum.degree_eq_of_mem_mem 𝒯 h1 (hr ▸ Submodule.smul_mem _ r hg) hne)

/-- A class at an idempotent congruent to `1` is that of the corner. -/
theorem smul_mkQ_eq_zero {T : Type*} [Ring T] (S : Submodule T T) {g w : T}
    (hg : 1 - g ∈ S) (hw : g * w * g = 0) : g • S.mkQ w = 0 := by
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  have := S.smul_mem (g * w) hg
  rwa [smul_eq_mul, mul_sub, mul_one, hw, sub_zero] at this

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The algebra on whose quotient the bimodule of the cap with two fundamental ends lives. -/
abbrev EndsAlgebra := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
    (0 : Multiset I) ⊗[k] TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))

omit [Fintype I] in
/-- The generator of the bimodule lies at the middle position. -/
theorem one_sub_middle_mem_span :
    (1 : EndsAlgebra C Q i) - (1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘
        gapSkip (0 : Fin 1)) (0 : Multiset I)) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i) ∈
      (Submodule.span (EndsAlgebra C Q i)
        (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set (EndsAlgebra C Q i))) := by
  let T := EndsAlgebra C Q i
  let z : T := 1 - (1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘
        gapSkip (0 : Fin 1)) (0 : Multiset I)) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i)
  obtain ⟨t⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
  let x₀ : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I) :=
    ⟨(t, 0), fun m => m.elim0⟩
  have hsub := subsingleton_capPlace (I := I) fundamentalEnds
  have hG : (∑ᶠ y : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I),
      capTensor C Q [i] 1 y 1 : T) =
      (1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I)) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i) := by
    refine (finsum_eq_single _ x₀ fun y hy => absurd (Subsingleton.elim y x₀) hy).trans ?_
    rw [capTensor, idem_eq_one, one_mul, mul_one]
    refine congrArg _ ((congrArg _ (capIdem_fundamental C i Q x₀)).trans ?_)
    exact TensorProductAlgebra.flip_idem Q _ _
  have hrel : IsCapRelation C Q D [i] (lamPlus := fundamentalEnds) (j := (0 : Fin 1)) z := by
    show IsCapRelation C Q D [i] (lamPlus := fundamentalEnds) (j := (0 : Fin 1)) (1 - _)
    rw [← hG]
    exact IsCapRelation.unit
  have hz : z ∈ capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I) 0 :=
    Submodule.sub_mem _ SetLike.GradedOne.one_mem
      (tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
        (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _)))
  exact Submodule.subset_span ⟨z, hrel, 0, (GradedModule.component_of_mem _ hz).symm⟩

omit [Fintype I] in
/-- The bimodule of the cap at the middle position is concentrated in degree `0`. -/
theorem eq_zero_of_mem_corner
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    {j : ℤ} (hj : j ≠ 0)
    (x : bimoduleCorner (capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
      (middleTriple C i) s j) : x = 0 := by
  let T := EndsAlgebra C Q i
  let A := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)
  let B := TensorProductAlgebra Q (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))
  let e : B := idem Q fundamentalEnds (middleTriple C i)
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set T)
  obtain ⟨p, hp⟩ := x
  obtain ⟨hdeg, hleft, -⟩ := hp
  obtain ⟨q, rfl⟩ : ∃ q, q = p := ⟨p, rfl⟩
  have hp' : ((1 : A) ⊗ₜ[k] e) • (q.1 : coevaluationBimodule C Q D [i]
      (fundamentalEnds (I := I)) (0 : Fin 1) 0) = q.1 := congrArg Subtype.val hleft
  obtain ⟨z, hz, hzq⟩ := hdeg
  have hb : boxShift C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) = 0 :=
    Nat.mul_zero (C.d i)
  have hz' : z ∈ (GradedModuleCatB.regular (capGrading C Q D [i] (fundamentalEnds (I := I))
      (0 : Fin 1) (0 : Multiset I))).deg
        (j - -(D * (boxShift C [i]
          ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℕ) : ℤ)) := hz
  rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero] at hz'
  let g : T := (1 : A) ⊗ₜ[k] e
  have hg : g ∈ capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I) 0 :=
    tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
      (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _))
  have hline : ∀ v : T, ∃ r : k, g * v * g = r • g :=
    exists_smul_one_tmul (TensorProductAlgebra.algebraMap_zero_bijective Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))).2 ((twoStep Q i).exists_smul_e)
  have hzero : g * (show T from z) * g = 0 :=
    mul_mul_eq_zero_of_line (capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I))
      hg hline hj hz'
  refine Subtype.ext (Subtype.ext ?_)
  refine hp'.symm.trans ?_
  refine (congrArg (fun y : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I))
    (0 : Fin 1) 0 => g • y) hzq.symm).trans ?_
  exact smul_mkQ_eq_zero S (one_sub_middle_mem_span C D Q i) hzero

omit [Fintype I] in
/-- The evaluation is concentrated in internal degree `0`: a cap with two fundamental ends sends
the projective module of the middle position to nothing in another internal degree. -/
theorem isZero_cohomology_isCap_fundamental
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {X : Cat C Q D (fundamentalEnds (I := I))}
    (hX : X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
      middleProjective C D Q i)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    {p j : ℤ} (hpj : p ≠ 0 ∨ j ≠ 0) :
    IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj X) (0 : Multiset I))) := by
  by_cases hp : p = 0
  swap
  · exact (cohomology_isCap_fundamental C D Q i h hX s).2 p hp j
  subst hp
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)))
      (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0).carrier) :=
    finite_capBimodule C D Q [i] fundamentalEnds (0 : Fin 1) 0
  have hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  refine IsZero.of_iso ?_
    ((cohomology C Q D _ s 0 j).mapIso (e.app X ≪≫ eqToIso (congrArg K.obj hX)))
  refine (ModuleCat.isZero_iff_subsingleton).2 ?_
  have : Subsingleton (bimoduleCorner (capBimodule C Q D [i] (fundamentalEnds (I := I))
      (0 : Fin 1) 0) (middleTriple C i) s j) :=
    ⟨fun x y => (eq_zero_of_mem_corner C D Q i s (hpj.resolve_left (by simp)) x).trans
      (eq_zero_of_mem_corner C D Q i s (hpj.resolve_left (by simp)) y).symm⟩
  have h0 := WebsterDerived.finrank_cohomology_derivedTensor_projObj hres hK (middleTriple C i)
    s 0 j (scaledComplexes_middle C D Q i)
  rw [Module.finrank_zero_of_subsingleton (M := bimoduleCorner _ _ _ _)] at h0
  have := FloerLinks.Webster.finite_cohomology C Q D _ s 0 j (K.obj (middleProjective C D Q i))
  exact Module.finrank_zero_iff.1 h0

omit [Fintype I] in
/-- **A cap carries no grading shift.**  A cap followed by a shift `(a)[t]` other than `(0)[0]` is
not a cap, so neither is one with the internal shift of the cup alone. -/
theorem not_isCap_comp_shiftAll_of_ne
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {a t : ℤ} (hat : a ≠ 0 ∨ t ≠ 0) :
    ¬IsCap C D Q [i] fundamentalEnds (0 : Fin 1) (Φ ⋙ shiftAll C Q D _ a t) := by
  intro h'
  obtain ⟨X, hX⟩ := exists_obj_eq_middleProjective C D Q i
  obtain ⟨s⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
  obtain ⟨e⟩ := FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ s a t 0 0
    ((Φ.obj X) (0 : Multiset I))
  exact (cohomology_isCap_fundamental C D Q i h' hX s).1
    ((isZero_cohomology_isCap_fundamental C D Q i h hX s (by omega)).of_iso e)

end KhovanovStudies.WebsterCapValue
