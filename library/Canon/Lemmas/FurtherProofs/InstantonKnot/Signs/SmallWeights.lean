/-
The signs of the framings of generators for small weights.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Representatives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BundleSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GeneratorSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedLabels
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators

/-!
# Signs of the generators for small weights

The framings which orient the generators of the instanton complex are borders of equations over the
cylinder with a small weight.  If signs for these equations are in normal form, then the framing of
a generator has a sign, and gauge transformations keep it.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.LabelSigns.IsNormalAt σ δ`: signs in normal form for the
  limits with the weight `exp (δ t)`.
* `FurtherProofs.InstantonKnot.FloerSlice.HasGeneratorSign d σ δ x f r`: the framing `f` of the
  generator `x` has the sign `r`.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_frequently_hasGeneratorSign`: **one choice of
  signs** fits arbitrarily small weights.
* `FurtherProofs.InstantonKnot.FloerSlice.HasGeneratorSign.hasSign_transport`: the sign at another
  connection of the class.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Carried

variable {E F G H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {W : WeakSpaces U G H}
  {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {K : E →L[ℝ] F} {L : G →L[ℝ] H} {𝒟 : Set (E →L[ℝ] F)}
  {σ σ' : BorderFunction E F} {f : Border X X} {s : ℤ}

private theorem mem_carriedClass (h : ∀ x, b (K x) = L (a x)) (hK : K ∈ 𝒟) :
    L ∈ carriedClass a b 𝒟 := by
  have h1 : b.symm.toContinuousLinearMap ∘L L ∘L a.toContinuousLinearMap = K :=
    ContinuousLinearMap.ext fun x => b.symm_apply_eq.2 (h x).symm
  rwa [carriedClass, mem_ofPred_eq, h1]

private theorem WeakSpaces.HasSign.mul_self_of_carried (hf : W.HasSign L (σ.carried a b) f s)
    (h : ∀ x, b (K x) = L (a x)) (hσ : Orients 𝒟 σ) (hK : K ∈ 𝒟) : s * s = 1 := by
  obtain ⟨R, hR, rfl⟩ := hf
  exact hσ.mul_self (corner_carried_symm_mem (hR.corner_eq ▸ mem_carriedClass h hK))
    (isInvertible_carried hR.isInvertible)

private theorem WeakSpaces.HasSign.of_isMultiple_carried (hf : W.HasSign L (σ.carried a b) f s)
    (h : ∀ x, b (K x) = L (a x)) (hσ : IsMultiple 1 𝒟 σ σ') (hK : K ∈ 𝒟) :
    W.HasSign L (σ'.carried a b) f s :=
  one_mul s ▸ hf.of_isMultiple (mem_carriedClass h hK) fun _ _ _ hS i =>
    hσ _ (corner_carried_symm_mem hS) (isInvertible_carried i)

end Carried

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {c : ℝ →ᵇ N.ZeroTerm}
  {𝒟 : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  {σ σ' : BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {W : WeakSpaces U N.bundle.imaginaryPairs.cylinder.jets
    (Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume)}
  {f : Border X X} {s : ℤ}

/-- The signs of borders are one or minus one. -/
theorem mul_self_of_hasSign (hf : W.HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c)
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) f s) (hσ : Orients 𝒟 σ)
    (hc : N.line c ∈ 𝒟) : s * s = 1 :=
  hf.mul_self_of_carried (toPairs_line c) hσ hc

/-- The sign of a border for equal signs of the operators. -/
theorem hasSign_of_isMultiple (hf : W.HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c)
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) f s) (hσ : IsMultiple 1 𝒟 σ σ')
    (hc : N.line c ∈ 𝒟) : W.HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c)
      (σ'.carried N.bundle.toPairJets (toPairs N.frame)) f s :=
  hf.of_isMultiple_carried (toPairs_line c) hσ hc

/-- **The complex linear limit of a connection** is regular for small weights. -/
theorem eventually_exists_complexTerm (v : N.UnitForm) {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.bundle.IsConnection B) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ κ : ComplexTerm v, IsDeformedTerm v (N.term.hessian hB) 1 δ κ.1 := by
  obtain ⟨β, hβ, h⟩ := exists_complexTerm v hB
  filter_upwards [h] with δ hδ
  refine ⟨⟨_, hδ⟩, fun u => ?_⟩
  change β u - δ • (u : Completion (SmoothSection N.bundle.imaginaryPairs)) = _
  rw [hβ, ← Completion.coe_smul, ← Completion.coe_sub]
  congr 1
  simp only [UnitForm.deform, one_smul, add_sub_cancel, LinearMap.sub_apply]
  exact sub_right_comm _ _ _

end SliceDatum

namespace FloerSlice

open SliceDatum

variable (N : FloerSlice)

/-- The Hessian of the reference connection has a resolvent. -/
theorem solvableOperator :
    SolvableOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1) :=
  (isDirac_neg (QuaternionBundle.exists_isDirac_hessian
    N.datum.bundle.isConnection_zero.1).choose_spec.choose_spec).solvableOperator

/-- **The sections of the orientation operators** are the slow paths. -/
theorem isSlowSpace : IsSlowSpace N.solvableOperator (Official.sectionPath N.data.metric
    N.data.isOriented (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0 := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have h := isDirac_neg (QuaternionBundle.exists_isDirac_hessian
    N.datum.bundle.isConnection_zero.1).choose_spec.choose_spec
  exact Official.isPathSpace_weightedSections N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection h

/-- Signs of equations over the cylinder for each pair of limits. -/
abbrev LabelSigns : Type := Label N.unitForm → Label N.unitForm →
    BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)

variable {N}

/-- The signs `σ` are in normal form for the limits with the weight `exp (δ t)`, which are
regular. -/
structure LabelSigns.IsNormalAt (σ : N.LabelSigns) (δ : ℝ) : Prop where
  isInvertible (s : Label N.unitForm) : (N.datum.line (.const ℝ (s.weightedTerm δ))).IsInvertible
  isNormalLine : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.datum.cuts (-1) (by norm_num) a)
    (fun s t : Label N.unitForm => N.datum.lines (-1) (s.weightedTerm δ) (t.weightedTerm δ))
    N.datum.conjugateJets N.datum.conjugateLp (range .inr)
    (fun _ _ => complexSigns N.unitForm.jetStructure N.unitForm.lpStructure) σ

/-- A border of the equation with the terms `c` and the weight `exp (δ t)` has the sign `s` for the
limits `x`, late, and `y`, early. -/
structure LabelSigns.HasSign (σ : N.LabelSigns) (δ : ℝ) (c : ℝ →ᵇ N.datum.ZeroTerm)
    (x y : Label N.unitForm) (f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas))
    (s : ℤ) : Prop where
  pos : 0 < δ
  hasSign : (N.isSlowSpace.fasterSpaces pos).HasSign
    (N.datum.bundle.imaginaryPairs.evolution pairSymbol c)
      ((σ x y).carried N.datum.bundle.toPairJets (toPairs N.datum.frame)) f s

/-- The terms `c` are those of the connections `B`, deformed by `r`, with the weight
`exp (δ t)`. -/
def IsPathTerm {B : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ t, N.datum.bundle.IsConnection (B t)) (r : ℝ → ℝ) (δ : ℝ) (c : ℝ →ᵇ N.datum.ZeroTerm) :
    Prop :=
  ∀ t, IsDeformedTerm N.unitForm (N.datum.term.hessian (hB t)) (r t) δ (c t)

private theorem IsPathTerm.of_eq {B B' : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {hB : ∀ t, N.datum.bundle.IsConnection (B t)} {hB' : ∀ t, N.datum.bundle.IsConnection (B' t)}
    {r r' : ℝ → ℝ} {δ : ℝ} {c : ℝ →ᵇ N.datum.ZeroTerm} (h : IsPathTerm hB r δ c)
    (hBB' : B = B') (hr : r = r') : IsPathTerm hB' r' δ c := by
  subst hBB' hr
  exact h

/-- The terms along a trajectory, of the linearised equation and of the complex linear one. -/
theorem exists_isPathTerm {X Y : {B // N.datum.term.IsCritical B}}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X.1 Y.1 a)
    (δ : ℝ) :
    (∃ c : ℝ →ᵇ N.datum.ZeroTerm,
      IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 0) δ c) ∧
      ∃ c : ℝ →ᵇ N.datum.ZeroTerm,
        IsPathTerm (fun t => h.isConnection_withEnds t) (fun _ => 1) δ c := by
  have h1 : (fun t : ℝ => withEnds X.1 Y.1 a ((t : EReal) + 0)) =
      fun t : ℝ => withEnds X.1 Y.1 a t := funext fun t => by rw [add_zero]
  obtain ⟨c, hc⟩ := exists_isDeformedTerm h ⊤ 0 δ
  obtain ⟨c', hc'⟩ := exists_isDeformedTerm h ⊥ 0 δ
  exact ⟨⟨c, IsPathTerm.of_eq hc h1 (funext fun t => congrArg switchTime (EReal.coe_add_top t))⟩,
    c', IsPathTerm.of_eq hc' h1 (funext fun t => congrArg switchTime (EReal.add_bot t))⟩

/-- The terms of the framing of a critical connection. -/
theorem exists_isPathTerm_const (X : {B // N.datum.term.IsCritical B}) (δ : ℝ) :
    ∃ c : ℝ →ᵇ N.datum.ZeroTerm, IsPathTerm (fun _ => X.2.1) (fun t => switchTime t) δ c := by
  obtain ⟨c, hc⟩ := exists_isDeformedTerm X.2.isTrajectory 0 0 δ
  refine ⟨c, IsPathTerm.of_eq hc (funext fun t => ?_) (funext fun t => by rw [add_zero])⟩
  rw [add_zero]
  rfl

/-- The framing `f` of the generator `x` has the sign `r` for the signs `σ` with the weight
`exp (δ t)`. -/
def HasGeneratorSign (d : OrientationData N.data) (σ : N.LabelSigns) (δ : ℝ)
    (x : N.data.CriticalClass)
    (f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)) (r : ℤ) : Prop :=
  ∃ (X : {B // N.datum.term.IsCritical B}) (κ : ComplexTerm N.unitForm)
      (c : ℝ →ᵇ N.datum.ZeroTerm), X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep x).form - N.reference.form) ∧
    IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ κ.1 ∧
    IsPathTerm (fun _ => X.2.1) (fun t => switchTime t) δ c ∧
    σ.HasSign δ c (.inl X) (.inr κ) f r

variable {d : OrientationData N.data} {σ : N.LabelSigns} {δ : ℝ} {x y : N.data.CriticalClass}
  {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)} {r : ℤ}

/-- The sign of a generator at its representative. -/
theorem HasGeneratorSign.hasSign (h : HasGeneratorSign d σ δ x f r)
    {X : {B // N.datum.term.IsCritical B}} (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) ((d.rep x).form - N.reference.form))
    {κ : ComplexTerm N.unitForm}
    (hκ : IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ κ.1)
    {c : ℝ →ᵇ N.datum.ZeroTerm} (hc : IsPathTerm (fun _ => X.2.1) (fun t => switchTime t) δ c) :
    σ.HasSign δ c (.inl X) (.inr κ) f r := by
  obtain ⟨X', κ', c', hX', hκ', hc', h⟩ := h
  obtain rfl : X' = X := Subtype.ext (hX'.trans hX.symm)
  obtain rfl : κ' = κ := Subtype.ext (hκ'.eq hκ)
  obtain rfl : c' = c := BoundedContinuousFunction.ext fun t => (hc' t).eq (hc t)
  exact h

/-- **The sign of a generator** at the end of a trajectory. -/
theorem HasGeneratorSign.hasSign_transport (h : HasGeneratorSign d σ δ y f r) (hσ : σ.IsNormalAt δ)
    (hd : Official.IsOnBundle d N.reference) {τ : FrameZeroForm N.data.atlas}
    {β : FrameOneForm N.data.atlas} (hτ : d.IsEnd x y τ β) {Y : {B // N.datum.term.IsCritical B}}
    (hY : Y.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (β - N.reference.form)) {κ : ComplexTerm N.unitForm}
    (hκ : IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) 1 δ κ.1)
    {c : ℝ →ᵇ N.datum.ZeroTerm} (hc : IsPathTerm (fun _ => Y.2.1) (fun t => switchTime t) δ c) :
    σ.HasSign δ c (.inl Y) (.inr κ) (f.transport (InstantonFloer.Admissible.conjugate τ)
      (InstantonFloer.Admissible.conjugate fun i r => star (τ i r))) r := by
  obtain ⟨X, κ', c', hX, hκ', hc', hδ, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd.isEnd hτ
  exact ⟨hδ, hasSign_transport_conjugate h3 h5 h1 h2 h4 hX hY N.isSlowSpace hδ hσ.isNormalLine hc'
    hc hκ' hκ (isDeformedTerm_limitTerm X.2.1 δ) hκ' h⟩

private theorem LabelSigns.IsNormalAt.exists_hasGeneratorSign (hσ : σ.IsNormalAt δ)
    {X : {B // N.datum.term.IsCritical B}} (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) ((d.rep x).form - N.reference.form))
    {κ : ComplexTerm N.unitForm}
    (hκ : IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ κ.1)
    {c : ℝ →ᵇ N.datum.ZeroTerm} (hc : IsPathTerm (fun _ => X.2.1) (fun t => switchTime t) δ c)
    (hr : σ.HasSign δ c (.inl X) (.inr κ) f r) :
    ∃ r : ℤˣ, HasGeneratorSign d σ δ x f r := by
  have h2 : r * r = 1 := mul_self_of_hasSign hr.hasSign
    (hσ.isNormalLine.orients (.inl X) (.inr κ))
      (IsDeformedTerm.line_mem_lines hc (isDeformedTerm_limitTerm X.2.1 δ) hκ)
  exact ⟨⟨r, r, h2, h2⟩, X, κ, c, hX, hκ, hc, hr⟩

private theorem eventually_exists_hasGeneratorSign (hd : Official.IsOnBundle d N.reference)
    (hξ : d.field = N.orientation.field) (s : N.datum.CriticalClass)
    (hf : (d.orientation (N.classEquiv s)).IsGivenBy f) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ σ : N.LabelSigns, σ.IsNormalAt δ → ∃ r : ℤˣ,
        HasGeneratorSign d σ δ (N.classEquiv s) f r := by
  obtain ⟨X, -, hX⟩ := exists_representative hd s
  obtain ⟨hα, h⟩ := hd.isFraming hξ hf
  rw [Official.isFraming_endOperator_iff (I := 𝓡 3) N.data.isOriented
    (fun i => (N.data.isPositive i).1) _ hα] at h
  have h0 := eventually_exists_hasSign N.isSlowSpace hα hX h.2
  refine (h0.and ((eventually_exists_complexTerm N.unitForm X.2.1).and
    self_mem_nhdsWithin)).mono fun δ h σ hσ => ?_
  refine h.2.1.elim fun κ hκ => (exists_isPathTerm_const X δ).elim fun c hc => ?_
  exact (h.1 h.2.2 hc ((σ (.inl X) (.inr κ)).carried N.datum.bundle.toPairJets
    (toPairs N.datum.frame))).elim fun r hr => hσ.exists_hasGeneratorSign hX hκ hc ⟨h.2.2, hr⟩

/-- **One choice of signs for the generators** fits arbitrarily small weights. -/
theorem exists_frequently_hasGeneratorSign (hd : Official.IsOnBundle d N.reference)
    (hξ : d.field = N.orientation.field) {φ : N.datum.CriticalClass →
      Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (hφ : ∀ s, (d.orientation (N.classEquiv s)).IsGivenBy (φ s)) {δ₀ : ℝ}
    {ς : Icc 0 δ₀ → N.LabelSigns} (hς : ∀ δ : Icc 0 δ₀, (ς δ).IsNormalAt δ) :
    ∃ ρ : N.datum.CriticalClass → ℤˣ, ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (h : δ ∈ Icc 0 δ₀) s,
      HasGeneratorSign d (ς ⟨δ, h⟩) δ (N.classEquiv s) (φ s) (ρ s) := by
  have : Finite N.datum.CriticalClass := N.datum.term.finite_criticalClass N.isRegular
  refine frequently_exists.1 (Eventually.frequently ?_)
  refine (eventually_all.2 fun s =>
    eventually_exists_hasGeneratorSign hd hξ s (hφ s)).mono fun δ h => ?_
  by_cases hδ : δ ∈ Icc 0 δ₀
  · choose ρ hρ using fun s => h s (ς ⟨δ, hδ⟩) (hς ⟨δ, hδ⟩)
    exact ⟨ρ, fun _ => hρ⟩
  · exact ⟨1, fun h => absurd h hδ⟩

end FloerSlice

end FurtherProofs.InstantonKnot
