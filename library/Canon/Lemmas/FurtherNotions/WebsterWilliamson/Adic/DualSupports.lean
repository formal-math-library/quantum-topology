import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.GenericStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.StalkWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RankOneWeights
import Canon.Lemmas.WeightDuality.LocalDuality

/-!
# The dual complex near a general point of a closed substack

Outside an open substack `U`, the dual of a complex has the stalks of the dual of its sections with
support in the closed complement of `U`. If the cohomology sheaves of these sections are pure near a
general point of the complement, for every irreducible one, then the weights of the dual complex are
known at all points.

## Main results

* `FurtherNotions.WebsterWilliamson.HasPureSupport.hasStalkWeights_dualHomology`: the weights of the
  dual complex.
* `FurtherNotions.WebsterWilliamson.HasPureSupport.exists_hasDualBounds`: its degrees and weights near a
  general point, if a shift of the complex is perverse.
-/

open CategoryTheory DerivedCategory Functor Limits Opposite Pretriangulated WebsterWilliamson
open QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {P : GeometricPoint S F} {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ)

variable (K : Plus (WeilSystem S F (IntegerRing E)))

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- At the points of an open part, the stalks of the dual are those of the dual of the restriction
to it. -/
theorem nonempty_dualStalk_extendedPart_iso {V : OpenPart S} (hP : P.point ∈ V.1 F) :
    Nonempty ((dualStalk φ n).obj (op K) ≅ (dualStalk φ n).obj
      (op ((extendedPart F (IntegerRing E) V).rightDerivedFunctorPlus.obj K))) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F V (IntegerRing E))
  let τ := derivedMap adj.counit ≫ (rightDerivedIdIso _).hom
  have h := isLocalisation_extension adj (Adjunction.ofIsLeftAdjoint (Weil.restriction F V _))
  let _ := (extendedPart F (IntegerRing E) V).rightDerivedPlusCommShift
  have := (extendedPart F (IntegerRing E) V).isTriangulated_rightDerivedFunctorPlus
  have := isIso_systemStalk_map_of_restriction φ hP
    (isIso_restriction_dualHomology_map (h.isIso_map_left K) (ℓ := ℓ) (j := n))
  have h' : IsIso ((dualStalk φ n).map (τ.app K).op) := inferInstanceAs
    (IsIso ((productRep _ ⋙ extendRep _ _ _).map ((systemStalk φ).map
      ((Weil.dualHomology S F (IntegerRing E) ℓ n).map (τ.app K).op))))
  exact ⟨@asIso _ _ _ _ _ h'⟩

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The sections with support outside `U` have no stalks in `U`. -/
theorem isZero_memberStalk_supportCohomology {U : OpenPart S} (hP : P.point ∈ U.1 F)
    (V : OpenPart S) (m : ℕᵒᵖ) :
    IsZero ((memberStalk P.toPoint m).obj ((supportCohomology U V n).obj K)) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U (IntegerRing E))
  let adj' := Adjunction.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E))
  let W := (Plus.homologyFunctor _ n).obj ((supportPart F _ U).rightDerivedFunctorPlus.obj K)
  have e {V : OpenPart S} (hP : P.point ∈ V.1 F) : (memberStalk P.toPoint m).obj
      ((extendedPart F _ V).obj W) ≅ (memberStalk P.toPoint m).obj W :=
    ((Endofunctor.Algebra.forget _).mapIso
      ((extendedStalkIso _ (n := 0) (.refl P.toPoint) hP).app W)).app m
  by_cases hV : P.point ∈ V.1 F
  · have h := isZero_extension_of_directImage adj adj' ((isLocalisation_directImage adj adj').2.2 K)
    exact ((memberStalk P.toPoint m).map_isZero (((Plus.homologyFunctor _ n).map_isZero h).of_iso
      ((homologyExtendedIso F _ U n).symm.app _))).of_iso (e hV ≪≫ (e hP).symm)
  · exact isZero_sheafFiber_leftAdjoint hV ((Weil.restriction F V _).obj W) m

variable {K}

/-- The eigenvalues on the stalks of the sections with support in a closed substack. -/
theorem HasPureSupport.exists_hasEigenvaluesIn {v : ℤ} (h : HasPureSupport S F E v K)
    {U : OpenPart S} (hU : Adic.IsIrreducibleComplement U) : ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧
      ∀ P : GeometricPoint S F, P.point ∈ V.1 F → ∀ {s : ℕ}
        (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ j,
          HasEigenvaluesIn {α | IsWeilNumber (Nat.card k ^ s) (v + j) α}
            ((extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj ((systemStalk φ ⋙ productRep _).obj
              ((Plus.homologyFunctor _ j).obj
                ((supportPart F _ U).rightDerivedFunctorPlus.obj K)))) := by
  have := flat_algebraicClosure (E := E)
  obtain ⟨V, hV, h, -⟩ := h U hU
  refine ⟨V, hV, fun P hP s φ hs j ↦ ?_⟩
  refine ObjectProperty.prop_of_iso _ ((productRep _ ⋙ extendRep _ _ _).mapIso
    ((extendedStalkIso _ φ hP).app _)) (hasEigenvaluesIn_productRep fun α hα ↦ ?_)
  obtain ⟨_, rfl, h⟩ := (h j).2.1.exists_isWeilNumber φ hs hα
  exact h

/-- A property holds for all points, if it holds near a general point of every irreducible closed
substack. -/
theorem forall_geometricPoint (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {Q : GeometricPoint S F → Prop} (h : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U →
      ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
        Q P) (P : GeometricPoint S F) : Q P := by
  obtain ⟨U, hU, hU'⟩ := OpenPart.exists_union {V : OpenPart S | ∀ P : GeometricPoint S F,
    P.point ∈ V.1 F → Q P}
  replace hU' (P : GeometricPoint S F) (hP : P.point ∈ U.1 F) : Q P :=
    have ⟨_, hV, h⟩ := hU' F P.point hP
    hV P h
  by_cases hUT : U.1 = ⊤
  · exact hU' P (hUT ▸ trivial)
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top S
  obtain ⟨U', V₁, hI, h₁, -, h₃, h₄⟩ := exists_isIrreducibleComplement hS (U := U) (V := V₀)
    fun h ↦ hUT (top_le_iff.1 (hV₀ ▸ h))
  obtain ⟨V₂, hV₂, h⟩ := h U' hI
  obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hI h₃ hV₂
  refine (hVU ((hU V fun P hP ↦ ?_).trans h₁)).elim
  by_cases hPU : P.point ∈ U'.1 F
  · exact hU' P (h₄ _ _ _ ⟨hV _ _ _ hP, hPU⟩)
  · exact h P (hV' _ _ _ hP) hPU

/-- The eigenvalues of an operator that a polynomial kills. -/
theorem _root_.WebsterWilliamson.IsKilledBy.hasEigenvaluesIn {K : Type} [Field K] {A : Set K}
    {X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (h : IsKilledBy A X) :
    HasEigenvaluesIn A X := fun α v hv _ h₂ ↦ by
  obtain ⟨p, -, hp, h⟩ := h
  exact hp α ((smul_eq_zero.1 ((Module.End.aeval_apply_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 h₂, hv⟩).symm.trans congr($h v))).resolve_right hv)

/-- The weights of two numbers whose product is a power of `q`. -/
theorem isWeilNumber_of_mul_eq {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {q : ℕ}
    (hq : 0 < q) {a b : ℤ} {c : ℕ} {α β : K} (h : IsWeilNumber q a α) (hαβ : α * β = q ^ c)
    (hab : a + b = 2 * c) : IsWeilNumber q b β := by
  have hα : α ≠ 0 := left_ne_zero_of_mul
    (hαβ.trans_ne (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')))
  have h₁ := isWeilNumber_pow_mul hq (isWeilNumber_inv h) c
  rw [← hαβ, mul_right_comm, mul_inv_cancel₀ hα, one_mul] at h₁
  rwa [← hab, neg_add_cancel_left] at h₁

variable [S.IsAlgebraic] [NeZero (ℓ : k)] {L : (Weil.latticeComplex S F E).FullSubcategory}

/-- The stalks of the sections of a lattice with support in a closed substack. -/
theorem nonempty_largeSupport_iso (U : OpenPart S) (j : ℤ) :
    Nonempty ((largeSupport E U ⋙ largeCohomology φ j).obj
        ((toLarge S F E).obj ((Weil.ofLattice S F E).obj L)) ≅
      (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj ((systemStalk φ ⋙ productRep _).obj
        ((Plus.homologyFunctor _ j).obj
          ((supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj L.obj)))) := by
  let T := ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Plus (WeilSystem S F (IntegerRing E))) ⋙ Idempotents.toKaroubi _
  have e₁ : T ⋙ largeSupport E U ≅ (supportPart F _ U).rightDerivedFunctorPlus ⋙ T :=
    ScalarExtension.ofKaroubiIso _ _
  have e₂ : T ⋙ largeCohomology φ j ≅ (Plus.homologyFunctor _ j ⋙ systemStalk φ ⋙ productRep _) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ := homologyStalkIso E φ j
  exact ⟨(largeSupport E U ⋙ largeCohomology φ j).mapIso ((toLargeIso S F E).app L) ≪≫
    (largeCohomology φ j).mapIso (e₁.app L.obj) ≪≫ e₂.app _⟩

variable [Fact S.HasSmoothSpace]

/-- Outside `U`, the stalks of the dual are those of the dual of the sections with support outside
`U`. -/
theorem nonempty_dualStalk_supportPart_iso (hK : Weil.latticeComplex S F E K) {U : OpenPart S}
    (hP : P.point ∉ U.1 F) : Nonempty ((dualStalk φ n).obj (op K) ≅ (dualStalk φ n).obj
      (op ((supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj K))) := by
  let R := Weil.restriction F U (IntegerRing E)
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (Adjunction.ofIsRightAdjoint R)
    (Adjunction.ofIsLeftAdjoint R)).1 K
  obtain ⟨i⟩ := Weil.nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E) (ℓ := ℓ)
    (a := -1) (b := n + 1) (j := n) (by lia)
  have h (j : ℤ) := WeightDuality.isZero_dualStalk_directImage hK hP φ j
  have h₁ : IsZero ((dualStalk φ n).obj (op (((R ⋙ R.rightAdjoint).rightDerivedFunctorPlus.obj
      K)⟦(-1 : ℤ)⟧))) := (h (n + 1)).of_iso
    (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso (i.app (op _)))
  have := isIso_map_of_isZero (dualStalk φ n).rightOp hδ h₁.op (h n).op
  exact ⟨@asIso _ _ _ _ _ ((isIso_op_iff _).1 this)⟩

/-- Near a general point of an irreducible closed substack, the eigenvalues on the stalks of the
dual are those of the sections with support in it. -/
theorem HasPureSupport.exists_isKilledBy {v : ℤ} (h : HasPureSupport S F E v K)
    (hK : Weil.latticeComplex S F E K) {U : OpenPart S} {c : ℕ}
    (hU : Adic.IsIrreducibleComplement U) (hc : HasDualStalks F E U c) :
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
      ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ)
        {B : Set (AlgebraicClosure ℚ_[ℓ])},
        HasEigenvaluesIn B ((extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj
          ((systemStalk φ ⋙ productRep _).obj ((Plus.homologyFunctor _ (2 * c - n)).obj
            ((supportPart F _ U).rightDerivedFunctorPlus.obj K)))) →
        IsKilledBy {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ c}
          ((dualStalk φ n).obj (op K)) := by
  obtain ⟨V₀, hV₀, h, b, hb⟩ := h U hU
  let L := (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj K
  let M := (extendedPart F (IntegerRing E) V₀).rightDerivedFunctorPlus.obj L
  let i (j : ℤ) : (Plus.homologyFunctor _ j).obj M ≅ (supportCohomology U V₀ j).obj K :=
    (homologyExtendedIso F _ V₀ j).app L
  have hM : M.IsLE b := by
    rw [← Plus.isLE_ι_obj_iff, isLE_iff]
    exact fun j hj ↦ (hb j hj).of_iso (i j)
  obtain ⟨V₁, hV₁, h₁⟩ := hc.exists_isKilledBy hU hM
    (fun j ↦ ObjectProperty.prop_of_iso _ (i j).symm (h j).1)
    (fun j P ↦ ObjectProperty.prop_of_iso (IsNearlyAdic _)
      ((stalkSystem P.toPoint).mapIso (i j).symm) ((h j).2.2 P))
    (fun j P hP m ↦ (isZero_memberStalk_supportCohomology j K hP V₀ m).of_iso
      ((memberStalk P.toPoint m).mapIso (i j)))
  obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hV₀ hV₁
  refine ⟨V, hVU, fun P hP hPU s φ n B hB ↦ ?_⟩
  obtain ⟨e₁⟩ := nonempty_dualStalk_supportPart_iso φ n hK hPU
  obtain ⟨e₂⟩ := nonempty_dualStalk_extendedPart_iso φ n L (hV _ _ _ hP)
  refine ObjectProperty.prop_of_iso _ (e₁ ≪≫ e₂).symm (h₁ P (hV' _ _ _ hP) hPU φ n ?_)
  exact ObjectProperty.prop_of_iso _ ((productRep _ ⋙ extendRep _ _ _).mapIso
    ((extendedStalkIso _ φ (hV _ _ _ hP)).symm.app _ ≪≫ (systemStalk φ).mapIso (i _).symm)) hB

/-- **The weights of the dual complex.** -/
theorem HasPureSupport.hasStalkWeights_dualHomology
    (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c) {v : ℤ}
    (h : HasPureSupport S F E v K) (hK : Weil.latticeComplex S F E K) (n : ℤ) :
    HasStalkWeights ((Weil.dualHomology S F _ ℓ n).obj (op K)) {n - v} := by
  have := flat_algebraicClosure (E := E)
  have key := forall_geometricPoint hS (Q := fun P : GeometricPoint S F ↦ ∀ (s : ℕ)
    (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → HasEigenvaluesIn
      {α | IsWeilNumber (Nat.card k ^ s) (n - v) α} ((dualStalk φ n).obj (op K))) fun U hU ↦ by
    obtain ⟨c, hc⟩ := hG U hU
    obtain ⟨V₁, hV₁, h₁⟩ := h.exists_isKilledBy hK hU hc
    obtain ⟨V₂, hV₂, h₂⟩ := h.exists_hasEigenvaluesIn hU
    obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₂
    refine ⟨V, hVU, fun P hP hPU s φ hs α x hx h₃ h₄ ↦ ?_⟩
    obtain ⟨β, hβ, h⟩ := (h₁ P (hV _ _ _ hP) hPU φ n (h₂ P (hV' _ _ _ hP) φ hs _)).hasEigenvaluesIn
      α x hx h₃ h₄
    exact isWeilNumber_of_mul_eq (pow_pos Nat.card_pos s) hβ h (by lia)
  exact hasStalkWeights_iff.2 fun P s φ hs α hα ↦ ⟨_, rfl, mem_of_hasEigenvaluesIn_productRep
    (key P s φ hs) (withEigenvalue_frobeniusStalk_iff.2 hα)⟩

/-- The degrees and weights of the dual of a complex with a perverse shift, near a general point of
an irreducible closed substack. -/
theorem HasPureSupport.exists_hasDualBounds {v : ℤ} (h : HasPureSupport S F E v L.obj)
    {X : Weil.RationalComplex S F E} (i : X ≅ (Weil.ofLattice S F E).obj L) {d : ℤ}
    (hd : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧))
    {U : OpenPart S} {m c : ℕ} (hU : Adic.IsIrreducibleComplement U) (hm : Adic.IsComplementDim U m)
    (hc : HasDualStalks F E U c) : ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F,
      P.point ∈ V.1 F → P.point ∉ U.1 F →
        HasDualBounds P (2 * c + m - d) v X := by
  obtain ⟨V₁, hV₁, h₁⟩ := h.exists_isKilledBy L.property hU hc
  obtain ⟨V₂, hV₂, h₂⟩ := h.exists_hasEigenvaluesIn hU
  obtain ⟨V₃, hV₃, h₃⟩ := exists_isZero_largeSupport hU hm hd
  obtain ⟨V₄, hV₄, hV₄', hVU₄⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₂
  obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hVU₄ hV₃
  refine ⟨V, hVU, fun P hP hPU ↦ ⟨fun φ j hj ↦ ?_, fun {s} φ hs j ↦ ?_⟩⟩
  · obtain ⟨i'⟩ := nonempty_largeSupport_iso φ (L := L) U (2 * c - j)
    have h₄ : IsZero ((largeSupport E U ⋙ largeCohomology φ (2 * c - j)).obj
        ((toLarge S F E).obj X)) := h₃ V U hV' le_rfl inf_le_right P hP φ (by lia)
    obtain ⟨p, hp, hp', h₀⟩ := h₁ P (hV₄ _ _ _ (hV _ _ _ hP)) hPU φ j (B := ∅) fun α x hx _ _ ↦
      hx (eq_zero_of_isZero (T := 𝟭 _) ((h₄.of_iso ((largeSupport E U ⋙
        largeCohomology φ (2 * c - j)).mapIso ((toLarge S F E).mapIso i.symm))).of_iso i'.symm) x)
    exact prop_largeDual (A := IsZero) (.ofIso i) φ
      (IsKilledBy.isZero ⟨p, hp, fun α hα ↦ (hp' α hα).elim fun _ h ↦ h.1, h₀⟩)
  · obtain ⟨p, hp, hp', h₀⟩ := h₁ P (hV₄ _ _ _ (hV _ _ _ hP)) hPU φ j
      (h₂ P (hV₄' _ _ _ (hV _ _ _ hP)) φ hs _)
    refine prop_largeDual (.ofIso i) φ ⟨p, hp, fun α hα ↦ ?_, h₀⟩
    obtain ⟨β, hβ, h⟩ := hp' α hα
    exact ⟨_, le_rfl, isWeilNumber_of_mul_eq (pow_pos Nat.card_pos s) hβ h (by lia)⟩

end FurtherNotions.WebsterWilliamson
