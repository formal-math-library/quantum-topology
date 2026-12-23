/-
The limits of the linearised equations at connections on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Connections and their limits

A bounded connection with given classes of limits at the ends of a four-manifold has a gauge
transform which tends to given critical connections.  So signs for the classes of operators with
given limits, which gauge transformations carry along, give orientations of the linearised equations
at all connections.

## Main definitions

* `FurtherProofs.InstantonKnot.Orientation.ofSubtype`: an orientation at the points with corners
  of invertible operators.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Field`: bounded connections, on which gauge
  transformations act.
* `FurtherProofs.InstantonKnot.QuaternionBundle.jetAction`: the action on one-forms.
* `FurtherProofs.InstantonKnot.Family.signs`: the orientations of the linearised equations.

## Main results

* `FurtherProofs.InstantonKnot.Family.operator_smul`: the linearised equation at a transform.
* `FurtherProofs.InstantonKnot.Family.belongsTo`: the linearised equations belong to the classes
  with limits.
* `FurtherProofs.InstantonKnot.Family.isInvariant_signs`: gauge transformations keep the signs.
* `FurtherProofs.InstantonKnot.Family.isGivenBy_signs`: the signs of connections with limits.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Subtype

variable {Z E F : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] {D : Z → E →L[ℝ] F} {P : Z → Prop}

open Classical in
/-- **An orientation at the points with the property `P`** is one at all points, if all corners of
invertible operators are at points with this property. -/
def Orientation.ofSubtype (o : Orientation fun z : {z // P z} => D z)
    (h : ∀ {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)},
      corner S = D z → S.IsInvertible → P z) : Orientation D where
  sign z _ _ S := if hz : P z then o.sign ⟨z, hz⟩ S else 0
  sign_eq_one_or {z _ _ S} hS hi := by
    rw [dif_pos (h hS hi)]
    exact o.sign_eq_one_or hS hi
  sign_eq_mul_relSign {z _ _ _ _ S S'} hS hS' hi hi' := by
    rw [dif_pos (h hS hi), dif_pos (h hS hi)]
    exact o.sign_eq_mul_relSign hS hS' hi hi'
  eventually_sign_eq {z p q S} hS hi := by
    have h1 := o.eventually_sign_eq (z := ⟨z, h hS hi⟩) hS hi
    have h2 := ((Topology.IsInducing.subtypeVal (t := {z | P z})).prodMap .id).nhds_eq_comap
      (⟨z, h hS hi⟩, S)
    filter_upwards [eventually_comap.1 (h1.filter_mono h2.ge), hi.eventually_nhds.prod_inr_nhds z]
      with x h3 hi' hc
    rw [dif_pos (h hc hi'), dif_pos (h hS hi)]
    exact h3 (⟨x.1, h hc hi'⟩, x.2) rfl hc

theorem Orientation.sign_ofSubtype (o : Orientation fun z : {z // P z} => D z)
    (h : ∀ {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)},
      corner S = D z → S.IsInvertible → P z) {z : Z} (hz : P z) {p q : ℕ}
    (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    (o.ofSubtype h).sign z S = o.sign ⟨z, hz⟩ S := dif_pos hz

variable {ι E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂]
  {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂} {P₁ : Z₁ → Prop} {P₂ : Z₂ → Prop} {l : Filter ι}
  {U : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}

/-- **Orientations are compatible with glueing** if they are at the points with corners of
invertible operators. -/
theorem Orientation.IsGlued.of_subtype [CompleteSpace F] (hU : IsExhausting l U)
    (h : ∀ {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)},
      corner S = D z → S.IsInvertible → P z)
    (h₁ : ∀ {z : Z₁} {p q : ℕ} {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)},
      corner S = D₁ z → S.IsInvertible → P₁ z)
    (h₂ : ∀ {z : Z₂} {p q : ℕ} {S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)},
      corner S = D₂ z → S.IsInvertible → P₂ z) {c : ℤ} {o : Orientation D} {o₁ : Orientation D₁}
    {o₂ : Orientation D₂} (ho : IsGlued l U (fun _ _ _ => c)
      (fun _ => o.comap (continuous_subtype_val (p := P)))
      (o₁.comap (continuous_subtype_val (p := P₁))) (o₂.comap (continuous_subtype_val (p := P₂)))) :
    IsGlued l U (fun _ _ _ => c) (fun _ => o) o₁ o₂ := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε, hε, e⟩ := ho ⟨z₁, h₁ hS₁ i₁⟩ ⟨z₂, h₂ hS₂ i₂⟩ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε', hε', e'⟩ := hU.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [e, e'] with i e e' z hz
  refine e ⟨z, h (Pieces.corner_glued ..) (e' _ ?_)⟩ (hz.mono (min_le_left _ _))
  rw [corner_together, hS₁, hS₂]
  exact hz.mono (min_le_right _ _)

end Subtype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}

namespace QuaternionBundle

variable (F : QuaternionBundle T)

/-- Bounded connections. -/
abbrev Field : Type _ := {A : M → FormSpace // F.theory.IsField A}

variable {F}

/-- **Gauge transformations act on bounded connections.** -/
instance : MulAction F.boundedGaugeGroup F.Field where
  smul g A := ⟨F.gaugeTransform (g⁻¹).1.1 A.1, isField_gaugeTransform _ A.2⟩
  one_smul A := Subtype.ext <| by
    show F.gaugeTransform ((1 : F.boundedGaugeGroup)⁻¹).1.1 A.1 = A.1
    rw [inv_one]
    exact gaugeTransform_one _
  mul_smul g h A := Subtype.ext <| by
    show F.gaugeTransform ((g * h)⁻¹).1.1 A.1 =
      F.gaugeTransform (g⁻¹).1.1 (F.gaugeTransform (h⁻¹).1.1 A.1)
    rw [mul_inv_rev, ← gaugeTransform_mul (h⁻¹).1.2 (g⁻¹).1.2]
    rfl

theorem coe_smul (g : F.boundedGaugeGroup) (A : F.Field) :
    (g • A).1 = F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A.1 := rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [BoundarylessManifold I M] [T2Space M] in
/-- **Bounded connections at finite distance** are near each other. -/
theorem isNear_of_sectionDist_lt {A B : F.Field} (h : T.sectionDist A.1 B.1 < ⊤) :
    T.IsNear A.1 B.1 := by
  obtain ⟨hm, h1⟩ := iInf_lt_iff.1 h
  obtain ⟨a, ha⟩ := A.2.2
  obtain ⟨b, hb⟩ := B.2.2
  exact ⟨⟨hm, (le_max_left _ _).trans_lt h1⟩, a + b, fun x =>
    (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))⟩

variable (F) in
/-- The action of gauge transformations on square integrable forms. -/
def lpAction : F.boundedGaugeGroup →* Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume where
  toFun g := (conjugateLp g.1).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [coeFn_conjugateLp (1 : F.boundedGaugeGroup).1 f] with x hx
    refine hx.trans (toForm.injective ?_)
    rw [toForm_conjugate]
    refine PiLp.ext fun i => ?_
    simp only [PropertyP.twistForm_apply]
    exact (congrArg (_ * ·) inv_one).trans ((mul_one _).trans (one_mul _))
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [coeFn_conjugateLp (g * h).1 f, coeFn_conjugateLp g.1 (conjugateLp h.1 f),
      coeFn_conjugateLp h.1 f] with x h1 h2 h3
    refine h1.trans (Eq.trans (toForm.injective ?_) ((congrArg _ h3.symm).trans h2.symm))
    rw [toForm_conjugate, toForm_conjugate, toForm_conjugate]
    exact PiLp.ext fun i => by simp [PropertyP.twistForm_apply, mul_assoc]

variable [SigmaCompactSpace M]

variable (F) in
/-- **The action of gauge transformations** on one-forms of class `L²_1`. -/
def jetAction : F.boundedGaugeGroup →* F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets where
  toFun g := conjugateJets g
  map_one' := ContinuousLinearEquiv.ext <| funext fun K => F.imaginaryForms.injective_jetValue <|
    (jetValue_conjugateJets 1 K).trans (DFunLike.congr_fun F.lpAction.map_one _)
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun K =>
    F.imaginaryForms.injective_jetValue <| (jetValue_conjugateJets (g * h) K).trans <|
      (DFunLike.congr_fun (F.lpAction.map_mul g h) _).trans
        ((jetValue_conjugateJets g _).trans (congrArg _ (jetValue_conjugateJets h K))).symm

end QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (P : Family F Λ)

namespace Family

/-- **The linearised equation at a transform.** -/
theorem operator_smul {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) (l : Λ)
    (g : F.boundedGaugeGroup) (A : F.Field) : P.operator l (g • A).1 =
      (F.lpAction g).toContinuousLinearMap ∘L P.operator l A.1 ∘L
        (F.jetAction g).symm.toContinuousLinearMap := by
  obtain ⟨L, hL, -⟩ := P.exists_operator_eq l A.2 hC
  have h1 := hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const)) A.2 g
  refine (h1.fieldOperator_eq (g • A).2).trans ?_
  rw [operator, hL.fieldOperator_eq A.2]
  rfl

end Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {x : ∀ k, (N k).CriticalClass} {A A' : F.Field}
  {B : ∀ k, {B // (N k).term.IsCritical B}}

omit [SigmaCompactSpace M] in
/-- **A bounded connection with limits has a transform** which tends to critical connections. -/
theorem exists_smul_mem_near [Finite κ] (h : A.1 ∈ W.withLimits x) :
    ∃ (g : F.boundedGaugeGroup) (B : ∀ k, {B // (N k).term.IsCritical B}),
      (g • A).1 ∈ W.near B := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, hx⟩ := h
  obtain ⟨K, hK⟩ := W.exists_norm_le hA₀ hx
  obtain ⟨K', hK'⟩ := hn.exists_norm_le
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup A.2 ⟨A.2.1.gaugeTransform hu, K' + K, fun x =>
    (norm_le_norm_sub_add _ (A₀ x)).trans (add_le_add (hK' x) (hK x))⟩ ⟨u, hu, rfl⟩
  choose B hB hxB using hx
  refine ⟨g⁻¹, B, A₀, R, hA₀, ?_, hxB⟩
  have h1 : (g⁻¹ • A).1 = F.gaugeTransform u A.1 :=
    (congrArg (F.gaugeTransform · A.1) (funext fun x => inv_inv (g.1.1 x))).trans hg
  rwa [h1]

omit [SigmaCompactSpace M] in
/-- Connections at finite distance tend to the same critical connections. -/
theorem smul_mem_near {g : F.boundedGaugeGroup} (h : (g • A).1 ∈ W.near B)
    (h' : T.sectionDist A'.1 A.1 < ⊤) : (g • A').1 ∈ W.near B := by
  obtain ⟨A₀, R, hA₀, hn, hB⟩ := h
  exact ⟨A₀, R, hA₀, (isNear_gaugeTransform (isNear_of_sectionDist_lt h') (g⁻¹).1.2).trans hn, hB⟩

end QuaternionBundle.Ends

section

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

variable {K : Set (Λ × (M → FormSpace))}

/-- The parameter is continuous. -/
theorem continuous_parameter : Continuous fun z : T.FieldSpace K => z.1.1 :=
  LipschitzWith.continuous (K := 1) fun z w => by
    rw [ENNReal.coe_one, one_mul]
    exact le_max_left _ _

/-- Fields near each other are at finite distance. -/
theorem eventually_sectionDist_lt (y : T.FieldSpace K) :
    ∀ᶠ z in 𝓝 y, T.sectionDist z.1.2 y.1.2 < ⊤ := by
  filter_upwards [Metric.eball_mem_nhds y one_pos] with z hz
  exact (le_max_right _ _).trans_lt (lt_trans hz ENNReal.one_lt_top)

end

namespace Family

variable [J.Boundaryless] [Finite κ] (W : F.Ends N ε) {Z : Type*} [TopologicalSpace Z] {f : Λ → Z}
  {𝒟 : (∀ k, {B // (N k).term.IsCritical B}) → Z →
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}

omit [TopologicalSpace Z] in
private theorem operator_smul_mem
    (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l)) {l : Λ}
    {g : F.boundedGaugeGroup} {A : F.Field} {B : ∀ k, {B // (N k).term.IsCritical B}}
    (h : (g • A).1 ∈ W.near B) : (F.lpAction g).toContinuousLinearMap ∘L P.operator l A.1 ∘L
      (F.jetAction g).symm.toContinuousLinearMap ∈ 𝒟 B (f l) := by
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  rw [← P.operator_smul (F.imaginaryForms.isEmbedded hS)]
  exact h𝒟 l B _ h

/-- **The linearised equations at bounded connections** belong to the classes of operators with
limits, if this is true for connections which tend to critical connections at the ends. -/
theorem belongsTo (hf : Continuous f)
    (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l))
    (x : ∀ k, (N k).CriticalClass) :
    BelongsTo F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) 𝒟
      (fun y : {y : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x} //
        F.theory.IsField y.1.2} => P.operator y.1.1.1 y.1.1.2)
      (fun y => ⟨y.1.1.2, y.2⟩) fun y => f y.1.1.1 where
  continuous := hf.comp (continuous_parameter.comp continuous_subtype_val)
  exists_smul_mem y := W.exists_smul_mem_near (A := ⟨y.1.1.2, y.2⟩) y.1.2
  mem {y g B} hy := P.operator_smul_mem W h𝒟 (A := ⟨y.1.1.2, y.2⟩) hy
  eventually_smul_mem {y g B} hy := by
    filter_upwards [(continuous_subtype_val.tendsto y).eventually (eventually_sectionDist_lt y.1)]
      with z hz
    exact W.smul_mem_near hy hz

variable {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {σ : (∀ k, {B // (N k).term.IsCritical B}) → Z →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (h : AreGaugeSigns F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) D 𝒟 σ)
  (hf : Continuous f)
  (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l))

/-- **The orientations of the linearised equations** by signs of the classes of operators with
limits. -/
def signs (x : ∀ k, (N k).CriticalClass) : P.Signs (W.withLimits x) :=
  (h.orientation (P.belongsTo W hf h𝒟 x)).ofSubtype fun hc hi => P.isField_of_isInvertible hc hi

theorem sign_signs {x : ∀ k, (N k).CriticalClass}
    {z : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x}}
    (hz : F.theory.IsField z.1.2) {p q : ℕ} (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) : (P.signs W h hf h𝒟 x).sign z S =
        (h.orientation (P.belongsTo W hf h𝒟 x)).sign ⟨z, hz⟩ S :=
  dif_pos hz

/-- Gauge transformations keep these orientations. -/
theorem isInvariant_signs (x : ∀ k, (N k).CriticalClass) : (P.signs W h hf h𝒟 x).IsInvariant := by
  intro g z z' hz hz' p q L hL hi
  have hz'' : F.theory.IsField z'.1.2 := by
    rw [hz']
    exact QuaternionBundle.isField_gaugeTransform (g⁻¹) hz
  have h1 := h.sign_smul (P.belongsTo W hf h𝒟 x) (y := ⟨z, hz⟩) (y' := ⟨z', hz''⟩)
    (Subtype.ext (congrArg Prod.snd hz')) (congrArg (fun w => f w.1) hz') hL hi
  exact (P.sign_signs W h hf h𝒟 hz'' _).trans (h1.trans (P.sign_signs W h hf h𝒟 hz L).symm)

/-- The signs at connections which tend to given critical connections. -/
theorem isGivenBy_signs (U : Set Λ) (B : ∀ k, {B // (N k).term.IsCritical B}) :
    ((W.nearSigns (P.signs W h hf h𝒟) U B).comap (continuous_subtype_val
      (p := fun y => F.theory.IsField y.1.2))).IsGivenBy
        (fun y => 𝒟 B (f y.1.1.1)) fun y => σ B (f y.1.1.1) := by
  let e (y : {y : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B} //
      F.theory.IsField y.1.2}) :
      {y : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits fun k => ⟦B k⟧} //
        F.theory.IsField y.1.2} := ⟨⟨y.1.1, W.near_subset B y.1.2.2⟩, y.2⟩
  have he : Continuous e := Isometry.continuous fun _ _ => rfl
  have h1 := h.isGivenBy (P.belongsTo W hf h𝒟 fun k => ⟦B k⟧) he fun y => y.1.2.2
  refine ⟨h1.mem, fun {y p q S} hS hi => ?_⟩
  have h2 := h1.sign_eq hS hi
  have h3 := P.sign_signs W h hf h𝒟 (z := (e y).1) y.2 S
  exact h3.trans h2

end Family

end FurtherProofs.InstantonKnot
