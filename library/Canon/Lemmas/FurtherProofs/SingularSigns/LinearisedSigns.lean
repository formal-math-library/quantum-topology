/-
The official signs of regular solutions over a cobordism of links.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ParameterBasis
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionSigns

/-!
# Signs of regular solutions over a cobordism

Over a cobordism of links with an arc an isolated solution has an official sign.  The solution is a
regular one over the orbifold of the cobordism, and the two-form of the cobordism orients the
linearised equations there.  The official sign is that of the linearised equation, times the signs
of the framings of the limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.hasTransportSign_iff_sgn`: **the
  official sign**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FloerAnalysis.Orientation (Realisation)
open InstantonKnot (ImaginaryForm frameSign readPath)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {f₁ f₀ : Form → ℝ} {u₁ u₀ : Fin 3 → ℍ[ℝ] → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {D₁ : N₁.NormalSigns}
  {D₀ : N₀.NormalSigns} {ε₁ ε₀ : ℝ} {ς₁ ς₀} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {w : F.TwoForm}
  {J : Gram4} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {l : Λ} {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)}

/-- A point has one orientation. -/
theorem frameSign_of_isEmpty {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {k : ℕ} [IsEmpty (Fin k)] (b : Basis (Fin k) ℝ L) :
    frameSign b = 1 := by
  simp [frameSign]

/-- **The official sign of a regular solution** over a cobordism is that of its linearised equation
for the orientations which belong to the two-form of the cobordism. -/
theorem QuaternionBundle.Ends.IsOrientedBy.hasTransportSign_iff_sgn [Subsingleton Λ]
    (ho : QuaternionBundle.Ends.IsOrientedBy W (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀)
      (fun _ => 0) w o)
    (hP : P.IsCylindrical W) (hl : P.metric l = 1)
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular) (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W
      (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w)
    (hς₁ : SliceDatum.AreContinuedSigns D₁.signs ε₁ ς₁)
    (hς₀ : SliceDatum.AreContinuedSigns D₀.signs ε₀ ς₀)
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ D₁.unitForm ς₁ σ₁)
    (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ D₀.unitForm ς₀ σ₀) {Q : ℝ → Form → Form}
    (hQ : IsPathTermOf F V R A₀ r Q (P.term l))
    (hPt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → P.term l A x = P.term l A' x) {β₁ β₀ : Form}
    {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}} {A : PairPath}
    {a : X → FormSpace} (hβ₁ : β₁ ∈ criticalSet V₁ G₁ M₁ f₁) (hβ₀ : β₀ ∈ criticalSet V₀ G₀ M₀ f₀)
    (hX₁ : X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
    (hX₀ : X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))
    (ha : a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀))
    (haf : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hra : (P.problem fun _ _ => ()).IsRegular (l, a)) {b₁ b₀ : Border PairPath PairPath} {τ : ℤ}
    (hb₁ : (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁)
    (hb₀ : (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀) :
    HasTransportSign V G Q J (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A τ ↔
      τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * (o (fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)).sgn (l, a)
        ((P.problem fun _ _ => ()).linearization (l, a)) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  have hL' : F.IsDiracOver (fun x => (r x).1) (P.operator l a) :=
    Family.exists_operator_eq_diracOperator hC hl hPt haf
  have hL := h.isReadAs_operator hC (Q := P.comp (f := fun _ : Unit => l) contDiff_const) hl hQ
    haf hA
  rw [(P.agreesAt_comp contDiff_const ()).coincidesAt.operator_eq hC] at hL
  obtain ⟨L, hLL, hi⟩ := hra
  have hLf := hLL.fieldOperator_eq haf
  let b : Border PairPath PairPath := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hb : b.m = 0 ∧ b.n = 0 := ⟨rfl, rfl⟩
  obtain ⟨S, hS⟩ := Realisation.exists_isExtension (R := 𝒮.realisation 0) (b := classBorder b)
    (fun j => j.elim0) (fun i => i.elim0) (P.operator l a)
  let B : Basis (Fin 0) ℝ Λ := .empty Λ
  have h5 {x x' : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass}
      (hx : x = x') (ha : a ∈ QuaternionBundle.Ends.withLimits W x) : S.IsInvertible ∧
        (o x').sgn (l, a) L = (o x).sign ⟨(l, a), ha⟩ S := by
    subst hx
    have h6 : (o x).sgn (l, a) L = (o x).signOf ⟨(l, a), ha⟩ L := dif_pos ha
    obtain ⟨h7, h8⟩ := (o x).signOf_eq_frameSign_mul (z := ⟨(l, a), ha⟩) B hi (S := S)
      hS.corner_eq (fun x => DFunLike.congr_fun hLf.symm x) fun j => j.elim0
    rw [h6, h8, frameSign_of_isEmpty, one_mul]
    exact ⟨h7, rfl⟩
  obtain ⟨i, h6⟩ := h5 (x' := fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)
    (funext fun k => by rcases k with k | k <;> rfl) (QuaternionBundle.Ends.near_subset W _ ha)
  have h7 := ho.hasTransportSign_iff hP hl hr h h₁ h₀ hk₁ hk₀ hN₁ hN₀ hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀
    hβ₁ hβ₀ hX₁ hX₀ ha hL hL' 𝒮 (b := b) ⟨fun j => j.elim0, fun i => i.elim0⟩ hS i hb₁ hb₀ (τ := τ)
  simp only [Border.append_of_level_zero_left hb, Border.productSign_of_level_zero hb, one_mul]
    at h7
  rw [hLL.linearization_eq, h6]
  exact h7

end FurtherProofs.Orbifold
