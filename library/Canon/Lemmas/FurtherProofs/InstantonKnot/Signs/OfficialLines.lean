/-
Signs in normal form over the cylinder are the official signs of trajectories.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TwistedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AuxiliaryBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PositiveTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallWeights
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DeterminantLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Isomorphisms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TimeChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Weights

/-!
# Official signs from signs in normal form

The sign of a trajectory in the instanton complex compares four framings.  If signs of the equations
over the cylinder are in normal form, then it is the product of the signs of the linearised equation
along the trajectory and of the framings of both generators.  So the signs of the linearised
equations are official, up to one sign for each generator.

## Main result

* `FurtherProofs.InstantonKnot.FloerSlice.exists_hasOfficialSigns`
-/

open scoped Manifold Topology BoundedContinuousFunction Quaternion
open Set MeasureTheory InstantonWeb
open InstantonFloer.Admissible hiding switchTime
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem Orientation.isUnit_one_pow_mul_sign {E F Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z]
    {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z} {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (h : corner S = D z) (hS : S.IsInvertible)
    (k : ℕ) : IsUnit (1 ^ k * o.sign z S) := by
  rw [one_pow, one_mul]
  exact IsUnit.of_mul_eq_one _ (o.sign_mul_self h hS)

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : {B // N.term.IsCritical B}}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

private theorem pathForm_mem_near (hE : Module.finrank ℝ E = 3)
    (h : N.term.IsTrajectory X.1 Y.1 a) : pathForm a ∈ N.cylinder.near (limitPair X Y) := by
  obtain ⟨A, hA, h₁, h₂, -⟩ := N.cylinder.exists_operator_mem_limitLines (Λ := Unit) (.inr 0) X Y
  have h₁' (t) (y) (ht : t < -1) : A (t, y) = liftForm (X.1 y) := h₁ t y ((one_mul t).trans_lt ht)
  have h₂' (t) (y) (ht : 1 < t) : A (t, y) = liftForm (Y.1 y) :=
    h₂ t y (ht.trans_eq (one_mul t).symm)
  obtain ⟨B, R, hB, h3, h4⟩ := mem_near_of_forall hA.1 h₁' h₂'
  exact ⟨B, R, hB, (h.isNear hE hA.1 (R := 2) (fun t ht y => h₁' t y (by linarith))
    fun t ht y => h₂' t y (by linarith)).trans h3, h4⟩

private theorem operator_mem_lines {v : N.UnitForm} (hE : Module.finrank ℝ E = 3)
    (h : N.term.IsTrajectory X.1 Y.1 a) {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t : ℝ, IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds t)) 0 0 (c t))
    (h1 : N.line c ∈ N.lines (-1) (Label.weightedTerm 0 (.inl Y : Label v))
      (Label.weightedTerm 0 (.inl X : Label v))) :
    N.operator (pathForm a) ∈ N.lines (-1) (Label.term (.inl Y : Label v))
      (Label.term (.inl X : Label v)) := by
  rw [Label.weightedTerm_zero, Label.weightedTerm_zero] at h1
  exact mem_of_eq_of_mem (operator_eq_line h hE hc) h1

end SliceDatum

namespace FloerSlice

open SliceDatum

variable {N : FloerSlice} {d : OrientationData N.data}

section Glued

variable {X Y : {B // N.datum.term.IsCritical B}}
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X.1 Y.1 a)
  {x y : N.data.CriticalClass} {τ : FrameZeroForm N.data.atlas}

/-- The borders join with the product of the signs. -/
private theorem eventually_hasSignAt_of_hasSign :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {σ : N.LabelSigns}, σ.IsNormalAt δ → ∀ {κ κ' : ComplexTerm N.unitForm},
      IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ κ.1 →
      IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) 1 δ κ'.1 →
      ∀ {c₁ c₂ c₃ c₄ : ℝ →ᵇ N.datum.ZeroTerm},
        IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 0) δ c₁ →
        IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 1) δ c₂ →
        IsPathTerm (fun _ => X.2.1) (fun t => switchTime t) δ c₃ →
        IsPathTerm (fun _ => Y.2.1) (fun t => switchTime t) δ c₄ →
      ∀ {e f g g' : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
        {s₁ s₂ s₃ s₄ : ℤ},
        σ.HasSign δ c₁ (.inl Y) (.inl X) e s₁ → σ.HasSign δ c₂ (.inr κ') (.inr κ) f s₂ →
        σ.HasSign δ c₃ (.inl X) (.inr κ) g s₃ → σ.HasSign δ c₄ (.inl Y) (.inr κ') g' s₄ →
        IsTestBorder N.reference.bundle e → IsTestBorder N.reference.bundle f →
        IsTestBorder N.reference.bundle g → IsTestBorder N.reference.bundle g' → e.m = 0 →
        Even f.m → Even f.n → HasSignAt X Y a δ e f g g' (s₁ * s₃ * (s₂ * s₄)) := by
  refine (eventually_hasSignAt N.isSlowSpace h).mono fun δ h1 => ?_
  intro σ hσ κ κ' hκ hκ' c₁ c₂ c₃ c₄ h₁ h₂ h₃ h₄ e f g g' s₁ s₂ s₃ s₄ he hf hg hg' he' hf' hx hy
    hem hfm hfn
  have h2 := h1 he.1 (areLineSigns_carried (by norm_num) hσ.isInvertible hσ.isNormalLine)
    (x := .inl X) (x' := .inr κ) (y := .inl Y) (y' := .inr κ') (isDeformedTerm_limitTerm X.2.1 δ) hκ
      (isDeformedTerm_limitTerm Y.2.1 δ) hκ' h₁ h₂ h₃ h₄ he.2 hf.2 hg.2 hg'.2 he' hf' hx hy hfm hfn
  rwa [hem, zero_mul, pow_zero, one_mul] at h2

/-- **Complex framings** have the sign one for signs in normal form. -/
private theorem eventually_hasSign_complex
    {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (hf : IsComplexFraming N.reference.bundle (pathOperator N.orientation.field
      N.data.perturbation N.reference.spin (fun t => N.connection (a t)) fun _ => 1)
        (fun u t => N.orientation.field.pairI (u t)) f) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {σ : N.LabelSigns}, σ.IsNormalAt δ →
      ∀ {κ κ' : ComplexTerm N.unitForm},
        IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ κ.1 →
        IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) 1 δ κ'.1 →
      ∀ {c : ℝ →ᵇ N.datum.ZeroTerm},
        IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 1) δ c →
          σ.HasSign δ c (.inr κ') (.inr κ) f 1 := by
  refine (exists_isSlidingFamily h).elim fun K hK => ?_
  have h0 := hK.2.isComplexFraming_iff N.orientation.field ⊥ 0 (b := f)
  rw [Official.switchedOperator_bot_zero] at h0
  refine ((eventually_hasSign_of_isComplexFraming N.isSlowSpace h (h0.1 hf).2).and
    self_mem_nhdsWithin).mono fun δ h1 => ?_
  intro σ hσ κ κ' hκ hκ' c hc
  have h2 : IsMultiple 1 (N.datum.lines (-1) κ'.1 κ.1)
      (complexSigns N.unitForm.jetStructure N.unitForm.lpStructure) (σ (.inr κ') (.inr κ)) :=
    (hσ.isNormalLine.eq_given (mem_range_self κ') (mem_range_self κ)).symm (one_mul 1)
  have h3 : N.datum.line c ∈ N.datum.lines (-1) κ'.1 κ.1 := line_mem_lines h (p := ⊥) hc hκ' hκ
  exact ⟨h1.2, hasSign_of_isMultiple (h1.1 h1.2 hc) h2 h3⟩

/-- **The sign of a trajectory** is the product of the signs of the linearised equation and of both
generators. -/
private theorem eventually_hasSignAt_of_hasGeneratorSign (hd : Official.IsOnBundle d N.reference)
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep x).form - N.reference.form))
    {β : FrameOneForm N.data.atlas} (hτ : d.IsEnd x y τ β)
    (hY : Y.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (β - N.reference.form))
    {e f g g' : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (he : IsTestBorder N.reference.bundle e) (hem : e.m = 0)
    (hf : IsComplexFraming N.reference.bundle (pathOperator N.orientation.field
      N.data.perturbation N.reference.spin (fun t => N.connection (a t)) fun _ => 1)
        (fun u t => N.orientation.field.pairI (u t)) f)
    (hg : IsTestBorder N.reference.bundle g) (hg' : IsTestBorder N.reference.bundle g') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {σ : N.LabelSigns}, σ.IsNormalAt δ → ∀ {c : ℝ →ᵇ N.datum.ZeroTerm},
      IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 0) δ c → ∀ {s r r' : ℤ},
        σ.HasSign δ c (.inl Y) (.inl X) e s → HasGeneratorSign d σ δ x g r →
          HasGeneratorSign d σ δ y g' r' → HasSignAt X Y a δ e f g
            (g'.transport (InstantonFloer.Admissible.conjugate τ)
              (InstantonFloer.Admissible.conjugate fun i z => star (τ i z))) (s * r * r') := by
  refine ((eventually_hasSignAt_of_hasSign h).and ((eventually_hasSign_complex h hf).and
    ((eventually_exists_complexTerm N.unitForm X.2.1).and
      (eventually_exists_complexTerm N.unitForm Y.2.1)))).mono fun δ h3 => ?_
  intro σ hσ c hc s r r' hs hr hr'
  refine h3.2.2.1.elim fun κ hκ => h3.2.2.2.elim fun κ' hκ' => ?_
  refine (exists_isPathTerm h δ).2.elim fun c₂ hc₂ => (exists_isPathTerm_const X δ).elim
    fun c₃ hc₃ => (exists_isPathTerm_const Y δ).elim fun c₄ hc₄ => ?_
  have h4 := h3.1 hσ hκ hκ' hc hc₂ hc₃ hc₄ hs (h3.2.1 hσ hκ hκ' hc₂) (hr.hasSign hX hκ hc₃)
    (hr'.hasSign_transport hσ hd hτ hY hκ' hc₄) he hf.1 hg
      (Official.isTestBorder_transport_conjugate (hd.isEnd hτ).2.2.1 hg') hem hf.isFraming.2.1
        hf.isFraming.2.2
  rwa [one_mul] at h4

include h in
/-- Signs for arbitrarily small weights are signs of the transport which defines the sign of a
trajectory. -/
private theorem isTransportSign_of_frequently_hasSignAt
    {e f g g' : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (he : IsTestBorder N.reference.bundle e) (hf : IsTestBorder N.reference.bundle f)
    (hg : IsTestBorder N.reference.bundle g) (hg' : IsTestBorder N.reference.bundle g') {s : ℤ}
    (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), HasSignAt X Y a δ e f g g' s) :
    IsTransportSign N.reference.bundle
      (fun T r => pathOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun t => N.connection (a (InstantonFloer.Admissible.switchTime T r t)))
          fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (fun T => (e.transport (shift T) (shift (-T))).append (g.transport (shift (-T)) (shift T)))
      (fun T => (f.transport (shift (-T)) (shift T)).append (g'.transport (shift T) (shift (-T))))
      s := by
  refine (exists_isSlidingFamily h).elim fun K hK => ?_
  have h0 (T : ℝ) {g : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
      (hg : IsTestBorder N.reference.bundle g) : IsTestBorder N.reference.bundle
        (g.transport (shift (-(2 * T))) (shift (2 * T))) := by
    have h1 := Official.isTestBorder_shift hg (-(2 * T))
    rwa [neg_neg] at h1
  refine (Official.isTransportSign_switchTime_iff
    (C := fun q => N.connection (withEnds X.1 Y.1 a q)) he hf hg hg').2 ?_
  exact hK.2.isTransportSign_of_frequently (p := fun T x => 2 * T * (1 - x))
    (q := fun T x => 2 * T * x) (fun T => by fun_prop) (fun T => by fun_prop)
    (fun T => Official.isTestBorder_join (Official.isTestBorder_shift he 0) (h0 T hg))
    (fun T => Official.isTestBorder_join (h0 T hf) (Official.isTestBorder_shift hg' 0)) hs

end Glued

/-- **The sign of the linearised equation** along a trajectory is that of its limits. -/
private theorem sign_eq_of_isTrajectory {X Y : {B // N.datum.term.IsCritical B}}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X.1 Y.1 a)
    {σ ς : N.LabelSigns} {o : N.datum.Signs} (hN : N.IsNormal o σ)
    (hς : IsMultiple 1 (N.datum.lines (-1) (Label.term (.inl Y : Label N.unitForm))
      (Label.term (.inl X : Label N.unitForm))) (σ (.inl Y) (.inl X)) (ς (.inl Y) (.inl X)))
    (ha : pathForm a ∈ N.datum.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧)) {k : ℕ}
    {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm a))
    (hS' : S.IsInvertible) :
    (o (limits ⟦X⟧ ⟦Y⟧)).sign ⟨((), pathForm a), ha⟩ S = ς (.inl Y) (.inl X) S := by
  have h0 : pathForm a ∈ N.datum.cylinder.near (fun | .inl _ => X | .inr _ => Y) :=
    pathForm_mem_near (by simp) h
  refine (exists_isPathTerm h 0).1.elim fun c hc => ?_
  have h2 := operator_mem_lines (v := N.unitForm) (by simp) h hc (line_mem_lines h (p := ⊤) hc
    (isDeformedTerm_limitTerm Y.2.1 0) (isDeformedTerm_limitTerm X.2.1 0))
  exact (hN.sign_eq X Y ha h0 hS hS').trans
    ((one_mul _).symm.trans (hς S (mem_of_eq_of_mem hS h2) hS').symm)

/-- The signs `ς` continue the signs `σ` to small weights, and the signs of the framings `φ` of the
generators are `ρ`. -/
private structure AreContinued (d : OrientationData N.data) (σ : N.LabelSigns)
    (φ : N.datum.CriticalClass → Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas))
    (ρ : N.datum.CriticalClass → ℤˣ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (ς : Icc 0 δ₀ → N.LabelSigns) :
    Prop where
  isNormal (δ : Icc 0 δ₀) : (ς δ).IsNormalAt δ
  isMultiple (s t : Label N.unitForm) : IsMultiple 1 (N.datum.lines (-1) s.term t.term) (σ s t)
    (ς ⟨0, left_mem_Icc.2 hδ₀.le⟩ s t)
  orientsMoving (s t : Label N.unitForm) : ∃ D, OrientsMoving D (fun δ : Icc 0 δ₀ =>
    N.datum.lines (-1) (s.weightedTerm δ) (t.weightedTerm δ)) fun δ => ς δ s t
  isGivenBy (s : N.datum.CriticalClass) : (d.orientation (N.classEquiv s)).IsGivenBy (φ s)
  hasGeneratorSign : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (h : δ ∈ Icc 0 δ₀) s,
    HasGeneratorSign d (ς ⟨δ, h⟩) δ (N.classEquiv s) (φ s) (ρ s)

private theorem isUnit_sign {N : SliceDatum (𝓡 3)} (o : N.Signs) {s t : N.CriticalClass}
    {A : ℝ × N.Slice → FormSpace} (hA : A ∈ N.cylinder.withLimits (limits s t)) {k : ℕ}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A))
    (hS' : S.IsInvertible) : IsUnit (1 ^ k * (o (limits s t)).sign ⟨((), A), hA⟩ S) :=
  Orientation.isUnit_one_pow_mul_sign (o (limits s t)) (z := ⟨((), A), hA⟩) hS hS' k

private theorem one_pow_mul_eq (x : ℤ) (u v : ℤˣ) (k : ℕ) :
    1 ^ k * ((u * v : ℤˣ) * x) = x * u * v := by
  rw [one_pow, one_mul, Units.val_mul, mul_comm, mul_assoc]

variable (hd : Official.IsOnBundle d N.reference) (hξ : d.field = N.orientation.field)

include hd hξ

private theorem exists_areContinued {σ : N.LabelSigns} {o : N.datum.Signs} (h : N.IsNormal o σ) :
    ∃ φ ρ, ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (ς : Icc 0 δ₀ → N.LabelSigns), AreContinued d σ φ ρ hδ₀ ς := by
  obtain ⟨δ₀, hδ₀, h0⟩ := exists_forall_isInvertible_line (N := N.datum) N.isRegular N.unitForm
  obtain ⟨ς, hς, hς₁, hς₂⟩ := exists_weightedSigns (by norm_num) hδ₀.le h0 h.isNormalLine
  have h1 (δ : Icc 0 δ₀) : LabelSigns.IsNormalAt (ς δ) δ := ⟨h0 δ δ.2, hς δ⟩
  choose φ hφ using fun s => (d.orientation (N.classEquiv s)).exists_isGivenBy
  obtain ⟨ρ, hρ⟩ := exists_frequently_hasGeneratorSign hd hξ hφ h1
  exact ⟨φ, ρ, δ₀, hδ₀, ς, h1, hς₁, hς₂, hφ, hρ⟩

section Trajectory

variable {σ : N.LabelSigns}
  {φ : N.datum.CriticalClass → Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
  {ρ : N.datum.CriticalClass → ℤˣ} {δ₀ : ℝ} {hδ₀ : 0 < δ₀}
  {ς : Icc 0 δ₀ → N.LabelSigns} (hς : AreContinued d σ φ ρ hδ₀ ς)
  {o : N.datum.Signs} (hN : N.IsNormal o σ) {X : {B // N.datum.term.IsCritical B}}
  (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv ⟦X⟧)).form - N.reference.form))
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : ℕ}
  {b : Fin k → ℝ × N.datum.Slice → ImaginaryForm 4}
  {J : Fin k → N.datum.bundle.cylinder.imaginaryForms.jets}
  (hJ : ∀ j, N.datum.bundle.cylinder.imaginaryForms.IsJet (J j).1 (b j))
  {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin k → ℝ)}
  (hS : corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm a))
  (hS' : S.IsInvertible) (hSJ : ∀ j, (S (J j, 0)).1 = 0)
  (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det)

include hd hξ hς hX hJ hS hS' hSJ hdet

/-- The sign of a trajectory by signs which are continued to small weights. -/
private theorem isFrameSign_of_areContinued {Y : {B // N.datum.term.IsCritical B}}
    (h : N.datum.term.IsTrajectory X.1 Y.1 a) {τ : FrameZeroForm N.data.atlas}
    {β : FrameOneForm N.data.atlas} (hτ : d.IsEnd (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) τ β)
    (hB : IsFlowLine N.data.metric N.data.perturbation (d.rep (N.classEquiv ⟦X⟧)).spin
      (d.rep (N.classEquiv ⟦X⟧)).form β fun r => N.connection (a r))
    (hY : Y.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (β - N.reference.form)) {s : ℤ} (hs : IsUnit s)
    (h0 : s = ς ⟨0, left_mem_Icc.2 hδ₀.le⟩ (.inl Y) (.inl X) S * ρ ⟦X⟧ * ρ ⟦Y⟧) :
    d.IsFrameSign (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) (fun r => N.connection (a r))
      (fun j => N.pairPath fun p => toForm (b j p)) s := by
  obtain ⟨hv, e, hem, he, hev⟩ := exists_isFraming_isPositiveOn h hJ hS hS' hSJ hdet
  obtain ⟨f, hf⟩ := exists_isComplexFraming h
  obtain ⟨K, -, hK⟩ := exists_isSlidingFamily h
  have e1 := Official.switchedOperator_top_zero N.orientation.field N.data.perturbation
    N.reference.spin fun q => N.connection (withEnds X.1 Y.1 a q)
  have h1 := eventually_hasSign_of_det_pos N.isSlowSpace h hδ₀ (hς.orientsMoving (.inl Y) (.inl X))
    hJ hS hS' hSJ hdet hem (e1 ▸ ((hK.isFraming_iff ⊤ 0).1 (e1.symm ▸ he)).2) hev
  have hg := hς.isGivenBy ⟦X⟧
  have hg' := hς.isGivenBy ⟦Y⟧
  have h2 := eventually_hasSignAt_of_hasGeneratorSign h hd hX hτ hY he.1 hem hf
    (hd.isFraming hξ hg).2.1 (hd.isFraming hξ hg').2.1
  have h3 : ∃ᶠ δ in 𝓝[>] (0 : ℝ), HasSignAt X Y a δ e f (φ ⟦X⟧)
      ((φ ⟦Y⟧).transport (InstantonFloer.Admissible.conjugate τ)
        (InstantonFloer.Admissible.conjugate fun i z => star (τ i z))) s := by
    refine (hς.hasGeneratorSign.and_eventually (h1.and (h2.and (Ioc_mem_nhdsGT hδ₀)))).mono
      fun δ h4 => ?_
    have h5 : δ ∈ Icc 0 δ₀ := Ioc_subset_Icc_self h4.2.2.2
    refine (exists_isPathTerm h δ).1.elim fun c hc => ?_
    rw [h0]
    exact h4.2.2.1 (hς.isNormal ⟨δ, h5⟩) hc ⟨h4.2.2.2.1, h4.2.1 h4.2.2.2.1 h5 hc⟩ (h4.1 h5 _)
      (h4.1 h5 _)
  obtain ⟨α, hα, hx⟩ := hd (N.classEquiv ⟦X⟧)
  have hv' (j) := hK.eventually_extend_eq_zero ⊤ 0
    (Official.mem_weightedSections_of_mem_cylinderSections (hv j).1) (e1.symm ▸ (hv j).2)
  rw [e1] at hv'
  exact Official.isFrameSign_of_rep_eq hx hξ hs hτ hB
    (fun j => ⟨(hv j).1, (hv j).2, hv' j⟩) he hem hev hg hg' hf
    (isTransportSign_of_frequently_hasSignAt h he.1 hf.1 (hd.isFraming hξ hg).2.1
      (Official.isTestBorder_transport_conjugate (hd.isEnd hτ).2.2.1 (hd.isFraming hξ hg').2.1) h3)

include hN

/-- The official sign of a trajectory from signs in normal form. -/
private theorem isFrameSign_of_isNormal {t : N.datum.CriticalClass}
    (ha' : pathForm a ∈ N.datum.cylinder.withLimits (limits ⟦X⟧ t))
    (ha : (fun r => N.connection (a r)) ∈ d.trajectories (N.classEquiv ⟦X⟧) (N.classEquiv t) k) :
    d.IsFrameSign (N.classEquiv ⟦X⟧) (N.classEquiv t) (fun r => N.connection (a r))
      (fun j => N.pairPath fun p => toForm (b j p))
      (1 ^ k * (twist (N := N.datum) ρ o (limits ⟦X⟧ t)).sign ⟨((), pathForm a), ha'⟩ S) := by
  obtain ⟨τ, β, hτ, hB, -⟩ := id ha
  obtain ⟨Y, rfl, hY, h⟩ := exists_isTrajectory hd hX ha
    ((N.datum.family Unit).isField_of_isInvertible hS hS').1 (hd.isEnd hτ).2.1 hB
  refine isFrameSign_of_areContinued hd hξ hς hX hJ hS hS' hSJ hdet h hτ hB hY
    (isUnit_sign _ ha' hS hS') ?_
  have h1 : (twist (N := N.datum) ρ o (limits ⟦X⟧ ⟦Y⟧)).sign ⟨((), pathForm a), ha'⟩ S =
      (ρ ⟦X⟧ * ρ ⟦Y⟧ : ℤˣ) * (o (limits ⟦X⟧ ⟦Y⟧)).sign ⟨((), pathForm a), ha'⟩ S := rfl
  rw [h1, one_pow_mul_eq, sign_eq_of_isTrajectory h hN (hς.isMultiple _ _) ha' hS hS']

end Trajectory

/-- **The official signs** are those of the linearised equations in normal form, up to one sign for
each generator. -/
theorem exists_hasOfficialSigns {σ : N.LabelSigns} {o : N.datum.Signs} (h : N.IsNormal o σ) :
    ∃ ρ : N.datum.CriticalClass → ℤˣ, N.HasOfficialSigns 1 d (twist (N := N.datum) ρ o) := by
  obtain ⟨φ, ρ, δ₀, hδ₀, ς, hς⟩ := exists_areContinued hd hξ h
  refine ⟨ρ, hd, ?_⟩
  intro s t k a ha ha' b J hJ S hS hS' hSJ hdet
  obtain ⟨X, rfl, hX⟩ := exists_representative hd s
  exact isFrameSign_of_isNormal hd hξ hς h hX hJ hS hS' hSJ hdet ha' ha

end FloerSlice

end FurtherProofs.InstantonKnot
