/-
Regular solutions with insertions on a twisted space on which the group acts through an
automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Comparison

/-!
# Regular solutions with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries regular solutions of the equation with insertions to regular solutions with the
same signs.

## Main results

* `FurtherProofs.PropertyP.IsLabelTurn.isRegularInsertion_iff`: regular solutions.
* `FurtherProofs.PropertyP.IsLabelTurn.insertionSign_eq`: their signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Border

variable {E F E₁ F₁ V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {L : V →L[ℝ] V}
  (hL : L.IsInvertible) (T : E ≃L[ℝ] E₁) (S : F ≃L[ℝ] F₁)

include hL

/-- An operator with conditions, carried over by isomorphisms. -/
private theorem isInvertible_border_turn_iff :
    (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (L ∘L l ∘L T.symm.toContinuousLinearMap) (L ∘L m)).IsInvertible ↔
        (border D l m).IsInvertible := by
  obtain ⟨L, rfl⟩ := hL
  have h1 : border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (L.toContinuousLinearMap ∘L l ∘L T.symm.toContinuousLinearMap)
        (L.toContinuousLinearMap ∘L m) =
        (S.prodCongr L).toContinuousLinearMap ∘L border D l m ∘L
          (T.symm.prodCongr (.refl ℝ W)).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => by simp
  rw [h1, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

/-- Its sign. -/
private theorem complexSign_border_turn [CompleteSpace E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁}
    {K : W →L[ℝ] W} {K' : V →L[ℝ] V} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hK : K ∘L K = -.id ℝ W) (hK' : K' ∘L K' = -.id ℝ V)
    (hT : IsComplexIso J J₁ T.toContinuousLinearMap)
    (hS : IsComplexIso J' J₁' S.toContinuousLinearMap) (hD : IsAlmostComplex J J' D)
    (h : (border D l m).IsInvertible) (hdet : 0 < LinearMap.det L.toLinearMap) :
    complexSign (J₁.prodMap K) (J₁'.prodMap K')
      (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
        (L ∘L l ∘L T.symm.toContinuousLinearMap) (L ∘L m)) =
          complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  have h1 : (border D (L ∘L l) (L ∘L m)).IsInvertible :=
    (isInvertible_border_turn_iff hL (.refl ℝ E) (.refl ℝ F)).2 h
  have h2 : border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (L ∘L l ∘L T.symm.toContinuousLinearMap) (L ∘L m) =
        S.toContinuousLinearMap.prodMap (.id ℝ _) ∘L border D (L ∘L l) (L ∘L m) ∘L
          T.symm.toContinuousLinearMap.prodMap (.id ℝ _) := rfl
  have h3 := hT.inverse
  rw [ContinuousLinearMap.inverse_equiv] at h3
  rw [h2, complexSign_comp (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    (hS.prodMap (isComplexIso_id _)) (h3.prodMap (isComplexIso_id _)) h1 (hD.border _ _ _ _),
    complexSign_border_comp hJ hJ' hK hK' h hD hL, sign_pos hdet]
  simp

end Border

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε)
  {T : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn ≃L[ℝ]
    TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn}
  (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume X.frame] fun x =>
    (twistForm id w (J.1.1 x).1, fun i => twistForm id w ((J.1.1 x).2 i)))
  {S : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame) ≃L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (X.relabel σ).frame)}
  (hS : ∀ F, (S F).1 =ᵐ[frameVolume X.frame] fun x => twistForm id w (F.1 x))

omit h in
private theorem twistForm_formLeft (s : ℍ[ℝ]) (a : FormSpace) :
    twistForm id w (formLeft s a) = formLeft s (twistForm id w a) := mapForm_formLeft _ s a

include hT in
/-- The complex structures on forms of class `L²_1` correspond. -/
theorem isComplexIso_turnJets : IsComplexIso (leftJets X.isTwist X.isComplexField)
    (leftJets (X.relabel σ).isTwist (X.relabel σ).isComplexField) T.toContinuousLinearMap := by
  refine ⟨⟨T, rfl⟩, ContinuousLinearMap.ext fun J => Subtype.ext
    (injective_jetValue (X.relabel σ).isLocalFrameOn (Lp.ext ?_))⟩
  refine (SeibergWitten.coeFn_jetValue _ _).trans (Filter.EventuallyEq.trans ?_
    (SeibergWitten.coeFn_jetValue _ _).symm)
  filter_upwards [hT (leftJets X.isTwist X.isComplexField J), hT J,
    coeFn_twistedJetMul X.isLocalFrameOn X.isTwist X.isComplexField.isBoundedField
      (X.isComplexField.isTwistedField pairTwist) J,
    coeFn_twistedJetMul (X.relabel σ).isLocalFrameOn (X.relabel σ).isTwist
      (X.relabel σ).isComplexField.isBoundedField
      ((X.relabel σ).isComplexField.isTwistedField pairTwist) (T J)] with x h1 h2 h3 h4
  have h5 : ((T (leftJets X.isTwist X.isComplexField J)).1.1 x).1 = twistForm id w
    ((leftJets X.isTwist X.isComplexField J).1.1 x).1 := congrArg Prod.fst h1
  have h6 : ((leftJets X.isTwist X.isComplexField J).1.1 x).1 =
    formLeft (X.complexField x) (J.1.1 x).1 := congrArg Prod.fst h3
  have h7 : ((leftJets (X.relabel σ).isTwist (X.relabel σ).isComplexField (T J)).1.1 x).1 =
    formLeft (X.complexField x) ((T J).1.1 x).1 := congrArg Prod.fst h4
  have h8 : ((T J).1.1 x).1 = twistForm id w (J.1.1 x).1 := congrArg Prod.fst h2
  rw [h8, ← twistForm_formLeft, ← h6, ← h5] at h7
  exact h7.symm

include hS in
/-- The complex structures on forms of class `L²` correspond. -/
theorem isComplexIso_turnLp : IsComplexIso (leftLp pairTwist X.isComplexField)
    (leftLp pairTwist (X.relabel σ).isComplexField) S.toContinuousLinearMap := by
  refine ⟨⟨S, rfl⟩, ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [hS (leftLp pairTwist X.isComplexField F), hS F,
    coeFn_twistedField X.isComplexField.isBoundedField.memLp_top
      (X.isComplexField.isTwistedField pairTwist) F,
    coeFn_twistedField (X.relabel σ).isComplexField.isBoundedField.memLp_top
      ((X.relabel σ).isComplexField.isTwistedField pairTwist) (S F)] with x h1 h2 h3 h4
  refine h1.trans ((congrArg (twistForm id w) h3).trans ?_)
  exact (twistForm_formLeft _ _).trans ((congrArg (formLeft _) h2.symm).trans h4.symm)

include h hT

/-- The values of forms in a region correspond. -/
theorem hasValueOn_iff {J : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}
    {O : Set X} {a : X → FormSpace} :
    HasValueOn (T J) O (fun x => twistForm id w (a x)) ↔ HasValueOn J O a := by
  have h1 := Function.LeftInverse.injective h.twistForm_inv_twistForm
  refine and_congr ⟨fun h2 => ?_, fun h2 => (twistForm id w).continuous.comp_continuousOn h2⟩
    (Filter.eventually_congr (ae_restrict_of_ae ((hT J).mono fun (x : X) hx => ?_)))
  · refine ((twistForm id w⁻¹).continuous.comp_continuousOn h2).congr fun x _ => ?_
    exact (h.twistForm_inv_twistForm _).symm
  · exact (iff_of_eq (congrArg (fun v => v.1 = _) hx)).trans h1.eq_iff

variable {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {ι κ Φ : Type*} [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ Φ}
  (hC : C.IsAdmissible P) {A : Fin 4 → X → ℍ[ℝ]} (hA : IsConnection (𝓡 4) pairTwist A) {x : ι → X}
  {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}
  {l : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ] ι → ℍ[ℝ] × Φ}

include hS hC hA

/-- **The linearised equations and conditions** correspond. -/
theorem isInsertionLinearization_iff : IsInsertionLinearization (P.relabel h) (C.relabel h)
    (turned w A) x (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (conditionTurn Φ (fun _ => w) (fun _ => w⁻¹) ∘L l ∘L T.symm.toContinuousLinearMap) ↔
        IsInsertionLinearization P C A x D l := by
  have h0 := h.isLinearization_iff (P := P) (A := A) hT hS (D := D)
  have h1 : ∀ J, (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) (T J) = S (D J) :=
    fun J => congrArg (fun K => S (D K)) (T.symm_apply_apply J)
  set L := conditionTurn Φ (fun _ : ι => w) fun _ => w⁻¹
  have h2 : ∀ J, (L ∘L l ∘L T.symm.toContinuousLinearMap) (T J) = L (l J) := fun J =>
    congrArg (fun K => L (l K)) (T.symm_apply_apply J)
  have h3 : Function.Injective L :=
    (isInvertible_conditionTurn (fun _ => h.ne_zero) fun _ => inv_ne_zero h.ne_zero).injective
  have h5 : ∀ a : X → FormSpace, (C.relabel h).derivForm pairTwist (turned w A)
      (components fun x => twistForm id w (a x)) x = L (C.derivForm pairTwist A (components a) x) :=
    fun a => Insertions.derivForm_relabel h hA hC x (components a)
  constructor
  · refine fun h4 => ⟨h0.1 h4.isLinearization, fun {J a} hJ ha => h3 ?_⟩
    rw [← h2, h4.eq_derivForm (J := T J) (w := fun x => twistForm id w (a x))
      (by rw [h1, hJ, map_zero]) fun i => (h.hasValueOn_iff hT).2 (ha i)]
    exact h5 a
  · refine fun h4 => ⟨h0.2 h4.isLinearization, fun {J' a'} hJ' ha => ?_⟩
    obtain ⟨J, rfl⟩ := T.surjective J'
    obtain ⟨a, rfl⟩ : ∃ a : X → FormSpace, (fun x => twistForm id w (a x)) = a' :=
      ⟨fun x => twistForm id w⁻¹ (a' x), funext fun x => h.twistForm_twistForm_inv _⟩
    rw [h1] at hJ'
    rw [h2, h4.eq_derivForm (S.injective (hJ'.trans (map_zero S).symm)) fun i =>
      (h.hasValueOn_iff hT).1 (ha i)]
    exact (h5 a).symm

omit hT hS hC hA [Fintype κ] in
private theorem isInvertible_turn :
    (conditionTurn Φ (fun _ : ι => w) fun _ => w⁻¹).IsInvertible :=
  isInvertible_conditionTurn (fun _ => h.ne_zero) fun _ => inv_ne_zero h.ne_zero

omit h hT hS hC hA [Fintype κ] in
/-- Operators on the forms of the second space. -/
private theorem exists_turn_eq {L : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ} (hL : L.IsInvertible)
    (p : (TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (X.relabel σ).frame)) ×
        (TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn →L[ℝ]
          ι → ℍ[ℝ] × Φ)) : ∃ D l, (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap,
            L ∘L l ∘L T.symm.toContinuousLinearMap) = p := by
  obtain ⟨L, rfl⟩ := hL
  exact ⟨S.symm.toContinuousLinearMap ∘L p.1 ∘L T.toContinuousLinearMap,
    L.symm.toContinuousLinearMap ∘L p.2 ∘L T.toContinuousLinearMap,
    Prod.ext (by ext J : 1; simp) (by ext J : 1; simp)⟩

/-- **Regular solutions** correspond. -/
theorem isRegularInsertion_iff [Fintype ι] :
    IsRegularInsertion (X.relabel σ).isLocalFrameOn (P.relabel h) (C.relabel h) (turned w A) x ↔
      IsRegularInsertion X.isLocalFrameOn P C A x := by
  have hL := h.isInvertible_turn (ι := ι) (Φ := Φ)
  have h1 := Insertions.derivPoints_relabel h hA hC x
  constructor
  · rintro ⟨p, h2, h3⟩
    obtain ⟨D, l, rfl⟩ := exists_turn_eq (T := T) (S := S) hL p
    rw [h1] at h3
    exact ⟨(D, l), (h.isInsertionLinearization_iff hT hS hC hA).1 h2,
      (isInvertible_border_turn_iff hL T S).1 h3⟩
  · rintro ⟨⟨D, l⟩, h2, h3⟩
    refine ⟨(_, _), (h.isInsertionLinearization_iff hT hS hC hA).2 h2, ?_⟩
    rw [h1]
    exact (isInvertible_border_turn_iff hL T S).2 h3

/-- **The signs** are the same. -/
theorem insertionSign_eq [Fintype ι] [FiniteDimensional ℂ Φ] (hP : P.HasCompactDomain)
    (hb : ∃ K, ∀ i x, ‖A i x‖ ≤ K) :
    insertionSign (P.relabel h) (C.relabel h) (turned w A) x (X.relabel σ).isTwist
      (X.relabel σ).isComplexField = insertionSign P C A x X.isTwist X.isComplexField := by
  have h0 := h.isRegularInsertion_iff hT hS hC hA (x := x)
  by_cases hreg : IsRegularInsertion X.isLocalFrameOn P C A x
  swap
  · refine (dif_neg (mt h0.1 hreg)).trans ?_
    rw [PropertyP.insertionSign, dif_neg hreg]
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  have hm := memLp_top_deformationPotential (he := X.isLocalFrameOn)
    (fun i => (hA i).1.continuous) hN hb.choose_spec
  have hL := h.isInvertible_turn (ι := ι) (Φ := Φ)
  refine (dif_pos (h0.2 hreg)).trans ?_
  have h1 := (h0.2 hreg).choose_spec
  generalize (h0.2 hreg).choose = p at h1 ⊢
  obtain ⟨D, l, rfl⟩ := exists_turn_eq (T := T) (S := S) hL p
  have h2 := (h.isInsertionLinearization_iff hT hS hC hA).1 h1.1
  have hd := X.denseRange_smoothJet
  have hD := (h2.isLinearization.hasDeformationPart hP X.isTwist hA hm hK₀ hd).isAlmostComplex
    X.isTwist (fun i => (hA i).1.continuous) X.isComplexField
  have h3 := h1.2
  rw [Insertions.derivPoints_relabel h hA hC x] at h3 ⊢
  have h4 := (isInvertible_border_turn_iff hL T S).1 h3
  rw [complexSign_border_turn hL T S (leftJets_comp_self X.isTwist X.isComplexField)
    (leftLp_comp_self pairTwist X.isComplexField) (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ)
    (isComplexIso_turnJets hT) (isComplexIso_turnLp hS) hD h4 (det_conditionTurn_pos
      (fun _ => h.norm_eq_one) fun _ => by rw [norm_inv, h.norm_eq_one, inv_one]),
    PropertyP.insertionSign_eq X.isTwist hA hm hK₀ hd hC X.isComplexField h2 h4 hD]

end IsLabelTurn

end FurtherProofs.PropertyP
