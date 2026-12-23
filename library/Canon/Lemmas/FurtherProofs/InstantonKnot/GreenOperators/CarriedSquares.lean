/-
Signs of operators beside ends which are carried along a path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquarePartners

/-!
# Signs along carried ends

Along a path, isomorphisms of the values carry the ends of two coupled operators, which are partners
at the beginning.  A square of complex structures leads from those along the path to those which
the isomorphisms carry from its beginning.  So the ends stay partners, and signs which agree with
complex ones are compared along the path.

## Main definitions

* `FurtherProofs.InstantonKnot.CarriesEnds`: isomorphisms carry ends along a path.
* `FurtherProofs.InstantonKnot.HasCopiesSquare`: a square of complex structures.

## Main result

* `FurtherProofs.InstantonKnot.AreCopiesSigns.agreeAlong_of_carriesEnds`: **partners which are
  carried** along a path, and the signs at both of its ends.
-/

open MeasureTheory Set WithLp
open ContinuousLinearMap (adjoint)
open private termTime CarriesEnd.hasCommutator_pairEquiv from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs
open private IsCopiesStructure.eq from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquareSigns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H H' S S' S₁ S₁' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [CompleteSpace S₁] [NormedAddCommGroup S₁'] [InnerProductSpace ℝ S₁'] [CompleteSpace S₁']
  {R : PathOperator H} {R' : PathOperator H'} {G : PathOperator S} {G' : PathOperator S'}
  {G₁ : PathOperator S₁} {G₁' : PathOperator S₁'} {a b κ : ℝ}

omit [CompleteSpace H] [CompleteSpace S] [CompleteSpace S₁] in
private theorem hasCommutator_pairEquiv_symm {A : S ≃L[ℝ] S₁} {c : S₁ →L[ℝ] S}
    (h : HasCommutator G₁ G A.symm c) : HasCommutator (greenSum R G₁) (greenSum R G)
      (pairEquiv (.refl ℝ H) A).symm (blockTerm 0 0 0 c) := by
  have h1 : ((pairEquiv (.refl ℝ H) A).symm : WithLp 2 (H × S₁) →L[ℝ] WithLp 2 (H × S)) =
    pairEquiv (.refl ℝ H) A.symm := rfl
  rw [h1]
  exact CarriesEnd.hasCommutator_pairEquiv h

/-- Ends which are carried stay partners, if the complex structures are carried, too. -/
private theorem arePartnerPaths_of_carriesEnd (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hR' : IsStatic a R') (hG : IsStatic b G) (hG' : IsStatic b G') (hG₁ : IsStatic b G₁)
    (hG₁' : IsStatic b G₁') {U : unitInterval → S ≃L[ℝ] S₁} {U' : unitInterval → S' ≃L[ℝ] S₁'}
    {s : MovedEnd H S} {s' : MovedEnd H' S'} {t : MovedEnd H S₁} {t' : MovedEnd H' S₁'}
    (h : CarriesEnd G G₁ U s t) (h' : CarriesEnd G' G₁' U' s' t')
    {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'}
    {J₁ C₁ : Copies H S₁ H' S₁' →L[ℝ] Copies H S₁ H' S₁'} (hJ : IsCopiesStructure R G R' G' J C)
    (hJ₁ : IsCopiesStructure R G₁ R' G₁' J₁ C₁)
    (hJU : J₁ ∘L copiesEquiv H H' (U 1) (U' 1) = copiesEquiv H H' (U 1) (U' 1) ∘L J)
    (hp : ArePartnerPaths (greenSum R G) (greenSum R' G') J C (s.path κ) (s'.path κ)) :
    ArePartnerPaths (greenSum R G₁) (greenSum R' G₁') J₁ C₁ (t.path κ) (t'.path κ) := by
  have h1 : termTime 1 = 1 := projIcc_of_right_le zero_le_one (by simp)
  refine hp.of_hasCommutator (hJ.isComplexFor ha hb hR hG hR' hG')
    (hJ₁.isComplexFor ha hb hR hG₁ hR' hG₁')
    (injective_greenSum (hR.injective ha) (hG.injective hb))
    (injective_greenSum (hR'.injective ha) (hG'.injective hb))
    (injective_greenSum (hR.injective ha) (hG₁.injective hb))
    (injective_greenSum (hR'.injective ha) (hG₁'.injective hb))
    (denseRange_greenSum (hR.denseRange ha) (hG.denseRange hb))
    (denseRange_greenSum (hR'.denseRange ha) (hG'.denseRange hb))
    (denseRange_greenSum (hR.denseRange ha) (hG₁.denseRange hb))
    (denseRange_greenSum (hR'.denseRange ha) (hG₁'.denseRange hb))
    (A := fun z => pairEquiv (.refl ℝ H) (U (termTime z)))
    (A' := fun z => pairEquiv (.refl ℝ H') (U' (termTime z)))
    (fun z => CarriesEnd.hasCommutator_pairEquiv (h.takesOperator _).hasCommutator)
    (fun z => hasCommutator_pairEquiv_symm (h.takesOperator _).hasCommutator_symm)
    (fun z => CarriesEnd.hasCommutator_pairEquiv (h'.takesOperator _).hasCommutator)
    (fun z => hasCommutator_pairEquiv_symm (h'.takesOperator _).hasCommutator_symm) ?_
    (t.path κ).continuous (t'.path κ).continuous (h.path_comp_add κ) (h'.path_comp_add κ)
  simpa only [h1] using hJU

section Family

variable {K K' : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {W : Type*}
  [TopologicalSpace W] {T T' : W → Type u} [∀ w, NormedAddCommGroup (T w)]
  [∀ w, InnerProductSpace ℝ (T w)] [∀ w, CompleteSpace (T w)] [∀ w, NormedAddCommGroup (T' w)]
  [∀ w, InnerProductSpace ℝ (T' w)] [∀ w, CompleteSpace (T' w)] {A : ∀ w, T w ≃L[ℝ] K}
  {A' : ∀ w, T' w ≃L[ℝ] K'} {F : ∀ w, PathOperator (T w)} {F' : ∀ w, PathOperator (T' w)}
  {ℓ : unitInterval → W}

variable (A F ℓ) in
/-- The isomorphisms `V v θ` **carry the end** `e 0` to the ends `e v` along the path `ℓ`, and they
move strongly. -/
structure CarriesEnds (V : ∀ v, unitInterval → T (ℓ 0) ≃L[ℝ] T (ℓ v))
    (e : ∀ v, MovedEnd H (T (ℓ v))) : Prop where
  carriesEnd (v : unitInterval) : CarriesEnd (F (ℓ 0)) (F (ℓ v)) (V v) (e 0) (e v)
  continuous_apply (x : T (ℓ 0)) : Continuous fun v => A (ℓ v) (V v 1 x)
  continuous_symm (k : K) : Continuous fun v => (V v 1).symm ((A (ℓ v)).symm k)
  continuous_terms : Continuous fun y : unitInterval × unitInterval =>
    (A (ℓ y.1)).arrowCongr (A (ℓ y.1)) (adjoint ((e y.1).terms y.2))

omit [CompleteSpace K] [TopologicalSpace W] in
/-- The limits before the terms move. -/
private theorem CarriesEnds.continuous_start {V : ∀ v, unitInterval → T (ℓ 0) ≃L[ℝ] T (ℓ v)}
    {e : ∀ v, MovedEnd H (T (ℓ v))} (h : CarriesEnds A F ℓ V e) (κ : ℝ) :
    Continuous fun v => (pairEquiv (.refl ℝ H) (A (ℓ v))).arrowCongr
      (pairEquiv (.refl ℝ H) (A (ℓ v))) ((e v).path κ 0) := by
  have h1 (v : unitInterval) : (pairEquiv (.refl ℝ H) (A (ℓ v))).arrowCongr
      (pairEquiv (.refl ℝ H) (A (ℓ v))) ((e v).path κ 0) =
      termSum (e 0).β₁ ((A (ℓ v)).arrowCongr (A (ℓ v)) (adjoint ((e v).terms 0))) := by
    rw [Path.source, Path.source, (h.carriesEnd v).β₁_eq]
    rfl
  simp only [h1]
  exact continuous_termSum continuous_const
    (h.continuous_terms.comp (f := fun v : unitInterval => (v, 0)) (by fun_prop))

variable {σ : ℝ} {hσ : σ * σ = 1}
  {J C : ∀ w, Copies H (T w) H' (T' w) →L[ℝ] Copies H (T w) H' (T' w)}
  {f : ∀ w, (unitInterval → Copies H (T w) H' (T' w) →L[ℝ] Copies H (T w) H' (T' w)) →
    BorderFunction (SquarePaths (Copies H (T w) H' (T' w)))
      (SquarePaths (Copies H (T w) H' (T' w)))}

variable (R R' A A' F F' ℓ J) in
/-- **A square of complex structures** on both copies along the path `ℓ`.  On one side they are
those of `J`, and on the opposite side the isomorphisms `V` and `V'` carry them from the beginning
of the path. -/
def HasCopiesSquare (V : ∀ v, T (ℓ 0) ≃L[ℝ] T (ℓ v)) (V' : ∀ v, T' (ℓ 0) ≃L[ℝ] T' (ℓ v)) : Prop :=
  ∃ J₁ C₁ : ∀ y : unitInterval × unitInterval, Copies H (T (ℓ y.1)) H' (T' (ℓ y.1)) →L[ℝ]
      Copies H (T (ℓ y.1)) H' (T' (ℓ y.1)),
    AreCopiesStructures (fun y => A (ℓ y.1)) (fun y => A' (ℓ y.1)) R (fun y => F (ℓ y.1)) R'
      (fun y => F' (ℓ y.1)) J₁ C₁ ∧
    (∀ v, J₁ (v, 0) = J (ℓ v)) ∧ (∀ s, J₁ (0, s) = J (ℓ 0)) ∧ (∀ s, J₁ (1, s) = J (ℓ 1)) ∧
    ∀ v, J₁ (v, 1) ∘L copiesEquiv H H' (V v) (V' v) = copiesEquiv H H' (V v) (V' v) ∘L J (ℓ 0)

/-- **Partners which are carried** along a path are partners at its end, and signs which agree with
complex ones agree along it. -/
theorem AreCopiesSigns.agreeAlong_of_carriesEnds (hf : AreCopiesSigns A A' hσ R F R' F' J C f)
    (hJ : AreCopiesStructures A A' R F R' F' J C) (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hF : ∀ w, IsStatic b (F w)) (hR' : IsStatic a R') (hF' : ∀ w, IsStatic b (F' w))
    (hFc : Continuous fun w => operatorEquiv (A w) (F w))
    (hFc' : Continuous fun w => operatorEquiv (A' w) (F' w)) (hℓ : Continuous ℓ)
    {V : ∀ v, unitInterval → T (ℓ 0) ≃L[ℝ] T (ℓ v)}
    {V' : ∀ v, unitInterval → T' (ℓ 0) ≃L[ℝ] T' (ℓ v)} {e : ∀ v, MovedEnd H (T (ℓ v))}
    {e' : ∀ v, MovedEnd H' (T' (ℓ v))} (h : CarriesEnds A F ℓ V e) (h' : CarriesEnds A' F' ℓ V' e')
    (hV : HasCopiesSquare R R' A A' F F' ℓ J (fun v => V v 1) fun v => V' v 1)
    (hp : ArePartnerPaths (greenSum R (F (ℓ 0))) (greenSum R' (F' (ℓ 0))) (J (ℓ 0)) (C (ℓ 0))
      ((e 0).path κ) ((e' 0).path κ)) :
    ArePartnerPaths (greenSum R (F (ℓ 1))) (greenSum R' (F' (ℓ 1))) (J (ℓ 1)) (C (ℓ 1))
        ((e 1).path κ) ((e' 1).path κ) ∧
      AgreeAlong (fun v => copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) σ
        (fun v => copiesGreen R (F (ℓ v)) R' (F' (ℓ v)))
        (fun v => termSum (termSum (e 0).β₁ (adjoint (e v).start))
          (termSum (e' 0).β₁ (adjoint (e' v).start)))
        (f (ℓ 0) (besidePath (J (ℓ 0)) (C (ℓ 0)) ((e 0).path κ) ((e' 0).path κ)))
        (f (ℓ 1) (besidePath (J (ℓ 1)) (C (ℓ 1)) ((e 1).path κ) ((e' 1).path κ))) := by
  obtain ⟨J₁, C₁, h₁, hJ₁, h₁₀, h₁₁, hV⟩ := hV
  have h2 (v) := arePartnerPaths_of_carriesEnd ha hb hR hR' (hF _) (hF' _) (hF _) (hF' _)
    (h.carriesEnd v) (h'.carriesEnd v) (hJ.isCopiesStructure (ℓ 0)) (h₁.isCopiesStructure (v, 1))
    (hV v) hp
  have h3 := hf.agreeAlong_besidePath_of_square hJ ha hb hR hF hR' hF' hFc hFc' hℓ h₁ hJ₁ h₁₀ h₁₁ h2
    (CarriesEnd.continuous_path (A := fun v => A (ℓ v)) h.carriesEnd h.continuous_apply
      h.continuous_symm h.continuous_terms κ) (h.continuous_start κ)
    (CarriesEnd.continuous_path (A := fun v => A' (ℓ v)) h'.carriesEnd h'.continuous_apply
      h'.continuous_symm h'.continuous_terms κ) (h'.continuous_start κ)
  have h4 (v) : termSum ((e v).path κ 0) ((e' v).path κ 0) =
      termSum (termSum (e 0).β₁ (adjoint (e v).start))
        (termSum (e' 0).β₁ (adjoint (e' v).start)) := by
    rw [Path.source, Path.source, (h.carriesEnd v).β₁_eq, (h'.carriesEnd v).β₁_eq]
  refine ⟨?_, by simpa only [h4] using h3⟩
  have h5 := h2 1
  rwa [h₁₁, IsCopiesStructure.eq (h₁.isCopiesStructure (1, 1)) (hJ.isCopiesStructure (ℓ 1)) (h₁₁ 1)
    ha hb hR (hF _) hR' (hF' _)] at h5

end Family

end FurtherProofs.InstantonKnot
