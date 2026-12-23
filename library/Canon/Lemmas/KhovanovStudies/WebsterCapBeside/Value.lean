/-
The value of a cap with red strands beside it on the projective modules of one black strand.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Block
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Line

/-!
# The value of a cap with red strands beside it

A cap that joins two ends of weight `1` at `i`, with any number of red strands of weight `1` on
either side, sends the projective module of the black strand between the ends to a line in
bidegree `(0, 0)` above the straight strands, and that of any other position to zero.

## Main results

* `KhovanovStudies.WebsterCapBeside.finrank_bimoduleCorner`
* `KhovanovStudies.WebsterCapBeside.finrank_cohomology_isCap`
* `KhovanovStudies.WebsterCapBeside.exists_isDerivedTensor_capBimodule`
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterCapBeside

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (projObj bimoduleCorner HasUpperResolutions)
open KhovanovStudies.WebsterDerived (projComplex)
open StendhalTriple (onePos)
open TensorProductAlgebra (idem)

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)
  {l : ℕ} (j : Fin (l + 1))

/-- The strands below the cap with `p` red ones on the left of the black one. -/
abbrev position (p : ℕ) :
    StendhalTriple (allOnes (I := I) l) ((0 : Multiset I) + capContent C [i] (allOnes l) j) :=
  onePos (allOnes l) i p

omit [Fintype I] in
/-- The bimodule of the cap is a line in degree `0`, at the position between the two ends. -/
theorem finrank_bimoduleCorner {p : ℕ} (hp : p ≤ l + 2)
    (s : StendhalTriple (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I)) (d : ℤ) :
    Module.finrank k (bimoduleCorner (capBimodule C Q D [i] (allOnes l) j 0)
      (position C i j p) s d) = if p = (j : ℕ) + 1 ∧ d = 0 then 1 else 0 := by
  let T := CapAlgebra Q i j C
  let A := TensorProductAlgebra Q (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I)
  let S : Submodule T T := Submodule.span T (capKilled C Q D [i] (allOnes l) j 0 : Set T)
  let ψ := value Q i j C
  let g : T := (1 : A) ⊗ₜ[k] idem Q (allOnes l) (position C i j p)
  have hg : ψ g = if p = (j : ℕ) + 1 then 1 else 0 := by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact (positionCharacter_idem Q _ i _ _ _ _).trans
      (if_congr (Iff.of_eq (congrArg (· = (j : ℕ) + 1) (StendhalTriple.pos_onePos hp))) rfl rfl)
  have hclass : ∀ z : T, S.mkQ z = S.mkQ (ψ z • (1 : T)) := fun z =>
    (Submodule.Quotient.eq S).2 (sub_value_smul_one_mem Q i j C D z)
  let cls : bimoduleCorner (capBimodule C Q D [i] (allOnes l) j 0) (position C i j p) s d →
      T ⧸ S := fun x => x.1.1
  have hzero : ∀ x, cls x = 0 → x = 0 := fun x hx => Subtype.ext (Subtype.ext hx)
  have hfix : ∀ x, g • cls x = cls x := fun x => congrArg Subtype.val x.2.2.1
  have hform : ∀ x, ∃ r : k, cls x = S.mkQ (r • (1 : T)) ∧
      ((p ≠ (j : ℕ) + 1 ∨ d ≠ 0) → r = 0) := fun x => by
    obtain ⟨z, hz, hzx⟩ := x.2.1
    have hz' : z ∈ (GradedModuleCatB.regular (capGrading C Q D [i] (allOnes (I := I) l) j
        (0 : Multiset I))).deg
          (d - -(D * (boxShift C [i] (allOnes (I := I) l j.castSucc) : ℕ) : ℤ)) := hz
    rw [show boxShift C [i] (allOnes (I := I) l j.castSucc) = 0 from Nat.mul_zero (C.d i),
      Nat.cast_zero, mul_zero, neg_zero, sub_zero] at hz'
    refine ⟨ψ (g * (show T from z)), ?_, fun hne => ?_⟩
    · refine ((hfix x).symm.trans ?_).trans (hclass (g * (show T from z)))
      exact congrArg (fun y : T ⧸ S => g • y) hzx.symm
    · rw [map_mul, hg]
      by_cases h : p = (j : ℕ) + 1
      · exact mul_eq_zero_of_right _
          (value_of_mem_capGrading Q i j C D (hne.resolve_left (not_not.2 h)) hz')
      · rw [if_neg h, zero_mul]
  by_cases hpd : p = (j : ℕ) + 1 ∧ d = 0
  swap
  · rw [if_neg hpd]
    have : Subsingleton (bimoduleCorner (capBimodule C Q D [i] (allOnes (I := I) l) j 0)
        (position C i j p) s d) := by
      refine ⟨fun x y => ?_⟩
      have hall : ∀ x : bimoduleCorner (capBimodule C Q D [i] (allOnes (I := I) l) j 0)
          (position C i j p) s d, x = 0 := fun x => by
        obtain ⟨r, hr, hr0⟩ := hform x
        refine hzero x (hr.trans ?_)
        rw [hr0 (not_and_or.1 hpd), zero_smul, map_zero]
      rw [hall x, hall y]
    exact Module.finrank_zero_of_subsingleton
  rw [if_pos hpd]
  obtain ⟨rfl, rfl⟩ := hpd
  have hg1 : ψ g = 1 := hg.trans (if_pos rfl)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : bimoduleCorner (capBimodule C Q D [i] (allOnes (I := I) l) j 0)
      (position C i j ((j : ℕ) + 1)) s 0, x₀ ≠ 0 := by
    have hne : S.mkQ g ≠ 0 := fun h => one_ne_zero (hg1.symm.trans
      (value_eq_zero_of_mem_span Q i j C D ((Submodule.Quotient.mk_eq_zero S).1 h)))
    have hgg : g • S.mkQ g = S.mkQ g := by
      rw [← map_smul, smul_eq_mul]
      exact congrArg S.mkQ ((map_mul (incl Q i j C) _ _).symm.trans
        (congrArg (incl Q i j C) (TensorProductAlgebra.idem_mul_idem Q _ _)))
    have hdeg : S.mkQ g ∈
        (coevaluationBimodule C Q D [i] (allOnes (I := I) l) j 0).deg 0 := by
      refine ⟨g, ?_, rfl⟩
      show g ∈ (GradedModuleCatB.regular (capGrading C Q D [i] (allOnes l) j (0 : Multiset I))).deg
        (0 - -(D * (boxShift C [i] (allOnes (I := I) l j.castSucc) : ℕ) : ℤ))
      rw [show boxShift C [i] (allOnes (I := I) l j.castSucc) = 0 from Nat.mul_zero (C.d i),
        Nat.cast_zero, mul_zero, neg_zero, sub_zero]
      exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
        (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _))
    obtain ⟨q, hq0, hqb, hq1, hq⟩ := WebsterCapValue.exists_mem_bimoduleOfLeftSwap
      (TensorProductAlgebra.flipHom Q (allOnes (I := I) l ∘ gapSkip j)) (unop_flipHom_mem C Q D)
      (coevaluationBimodule C Q D [i] (allOnes l) j 0) (idem Q (allOnes l) (position C i j _))
      hdeg hgg hne
    refine ⟨⟨q, hq0, hqb, ?_⟩, fun h => hq (congrArg Subtype.val h)⟩
    show op (idem Q _ s) • q = q
    rw [TensorProductAlgebra.idem_eq_one_zero]
    exact hq1
  refine le_antisymm ?_ ?_
  · obtain ⟨r₀, hr₀, -⟩ := hform x₀
    have hr₀' : r₀ ≠ 0 := fun h0 => hx₀ (hzero x₀ (hr₀.trans (by rw [h0, zero_smul, map_zero])))
    refine finrank_le_one x₀ fun x => ?_
    obtain ⟨r, hr, -⟩ := hform x
    refine ⟨r * r₀⁻¹, Subtype.ext (Subtype.ext ?_)⟩
    have hsmul : cls ((r * r₀⁻¹) • x₀) = ((1 : A) ⊗ₜ[k] algebraMap k
        (TensorProductAlgebra Q (allOnes (I := I) l)
          ((0 : Multiset I) + capContent C [i] (allOnes l) j)) (r * r₀⁻¹) : T) • cls x₀ := rfl
    show cls ((r * r₀⁻¹) • x₀) = cls x
    rw [hsmul, hr₀, hr, ← map_smul]
    exact congrArg S.mkQ (WebsterCapValue.tmul_algebraMap_mul r hr₀')
  · let P := capBimodule C Q D [i] (allOnes (I := I) l) j 0
    let B := TensorProductAlgebra Q (allOnes (I := I) l)
      ((0 : Multiset I) + capContent C [i] (allOnes l) j)
    let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k B)
    have : Module.Finite k P.carrier := finite_capBimodule C D Q [i] (allOnes (I := I) l) j 0
    let W : Submodule k P.carrier := bimoduleCorner P (position C i j ((j : ℕ) + 1)) s 0
    show 1 ≤ Module.finrank k W
    refine Nat.one_le_iff_ne_zero.2 fun h => hx₀ (Subtype.ext ?_)
    exact (Submodule.eq_bot_iff W).1 (Submodule.finrank_eq_zero.1 h) x₀.1 x₀.2

omit [Fintype I] [DecidableEq I] in
/-- The projective module of a position, as a complex, lies in `C↑`. -/
theorem scaledComplexes_position (p : ℕ) : scaledComplexes C Q D (allOnes (I := I) l)
    ((0 : Multiset I) + capContent C [i] (allOnes l) j)
    (projComplex C Q D (position C i j p) 0) :=
  FloerLinks.Webster.scaledComplexes_of_isZero _ 0 1 fun n hn => by
    show IsZero (if n = 0 then projObj C Q D (position C i j p) else GradedModuleCatB.fdZero k _)
    rw [if_neg (by omega)]
    exact WebsterDerived.isZero_fdZero

/-- The projective module of a position, in homological degree `0`. -/
abbrev positionProjective (p : ℕ) : ScaledDerivedCategory C Q D (allOnes (I := I) l)
    ((0 : Multiset I) + capContent C [i] (allOnes l) j) :=
  (scaledQuasiIso C Q D _ _).Q.obj
    ⟨projComplex C Q D (position C i j p) 0, scaledComplexes_position C D Q i j p⟩

omit [Fintype I] in
/-- Some object of `𝒱^λ` has this projective module in that block. -/
theorem exists_obj_eq_positionProjective (p : ℕ) :
    ∃ X : Cat C Q D (allOnes (I := I) l),
      X ((0 : Multiset I) + capContent C [i] (allOnes l) j) = positionProjective C D Q i j p := by
  classical
  exact ⟨Function.update (zeroObj C Q D _) _ (positionProjective C D Q i j p),
    Function.update_self _ _ _⟩

omit [Fintype I] [DecidableEq I] in
/-- The block below the cap has resolutions in `C↑`. -/
theorem hasUpperResolutions_allOnes [NeZero D] :
    HasUpperResolutions C Q D (allOnes (I := I) l)
      ((0 : Multiset I) + capContent C [i] (allOnes l) j) :=
  WebsterDerived.hasUpperResolutions_oneBlack (C := C) (D := D) i (one_le_allOnes l i)

omit [Fintype I] in
/-- The derived tensor product with the bimodule of the cap exists in that block. -/
theorem exists_isDerivedTensor_capBimodule [NeZero D] :
    ∃ K, IsDerivedTensor (capBimodule C Q D [i] (allOnes (I := I) l) j 0) K := by
  have := finite_capBimodule C D Q [i] (allOnes (I := I) l) j 0
  obtain ⟨K, hK⟩ := FloerLinks.Webster.exists_isLeftDerived C Q D
    (hasUpperResolutions_allOnes C D Q i j)
    (tensorWith (capBimodule C Q D [i] (allOnes (I := I) l) j 0))
    (isDegreeBounded_tensorWith C Q D _)
  exact ⟨K, this, hK⟩

omit [Fintype I] in
/-- **The value of a cap with red strands beside it.** In bidegree `(n, d)` it has dimension `1`
on the projective module of the position between the ends if `n = d = 0`, and `0` otherwise. -/
theorem finrank_cohomology_isCap [NeZero D]
    {Φ : Cat C Q D (allOnes (I := I) l) ⥤ Cat C Q D (allOnes l ∘ gapSkip j)}
    (h : IsCap C D Q [i] (allOnes l) j Φ) {p : ℕ} (hp : p ≤ l + 2)
    {X : Cat C Q D (allOnes (I := I) l)}
    (hX : X ((0 : Multiset I) + capContent C [i] (allOnes l) j) = positionProjective C D Q i j p)
    (s : StendhalTriple (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I)) (n d : ℤ) :
    Module.finrank k ((cohomology C Q D _ s n d).obj ((Φ.obj X) (0 : Multiset I))) =
      if n = 0 ∧ p = (j : ℕ) + 1 ∧ d = 0 then 1 else 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  have := finite_capBimodule C D Q [i] (allOnes (I := I) l) j 0
  have hres := hasUpperResolutions_allOnes C D Q i j
  let f : (Φ.obj X) (0 : Multiset I) ≅ K.obj (positionProjective C D Q i j p) :=
    e.app X ≪≫ eqToIso (congrArg K.obj hX)
  rw [((cohomology C Q D _ s n d).mapIso f).toLinearEquiv.finrank_eq]
  by_cases hn : n = 0
  · subst hn
    rw [WebsterDerived.finrank_cohomology_derivedTensor_projObj hres hK (position C i j p) s 0 d
      (scaledComplexes_position C D Q i j p), finrank_bimoduleCorner C D Q i j hp s d]
    exact if_congr (and_iff_right rfl).symm rfl rfl
  · rw [if_neg fun h => hn h.1]
    have := ModuleCat.isZero_iff_subsingleton.1
      (WebsterDerived.isZero_cohomology_derivedTensor_projObj hres hK (position C i j p) s hn d
        (scaledComplexes_position C D Q i j p))
    exact Module.finrank_zero_of_subsingleton

omit [Fintype I] in
/-- The other positions are sent to objects without cohomology. -/
theorem isZero_cohomology_isCap_of_ne [NeZero D]
    {Φ : Cat C Q D (allOnes (I := I) l) ⥤ Cat C Q D (allOnes l ∘ gapSkip j)}
    (h : IsCap C D Q [i] (allOnes l) j Φ) {p : ℕ} (hp : p ≤ l + 2) (hpj : p ≠ (j : ℕ) + 1)
    {X : Cat C Q D (allOnes (I := I) l)}
    (hX : X ((0 : Multiset I) + capContent C [i] (allOnes l) j) = positionProjective C D Q i j p)
    (s : StendhalTriple (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I)) (n d : ℤ) :
    IsZero ((cohomology C Q D _ s n d).obj ((Φ.obj X) (0 : Multiset I))) := by
  have := FloerLinks.Webster.finite_cohomology C Q D _ s n d ((Φ.obj X) (0 : Multiset I))
  refine ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1 ?_)
  exact (finrank_cohomology_isCap C D Q i j h hp hX s n d).trans (if_neg fun h' => hpj h'.2.1)

end KhovanovStudies.WebsterCapBeside

end
