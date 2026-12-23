/-
The official signs of solutions over a cobordism, and of connections between given limits.
-/
import Canon.Lemmas.InstantonFloer.CobordismIndex
import Canon.Lemmas.InstantonFloer.FramingSigns
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismTransport
import Canon.Lemmas.FurtherProofs.SingularSigns.Oriented

/-!
# Signs of solutions over a cobordism

The official sign of a connection over a cobordism of links with an arc compares framings of its
limits by transport to a complex linear operator.  Over the orbifold of the cobordism it is a
product of signs: those of the two framings and, for an isolated solution, that of its linearised
equation.

## Main definition

* `SingularInstanton.SobolevData.IsWeightedBorder`: borders whose vectors decay.

## Main results

* `FurtherProofs.Orbifold.hasTransportSign_iff_of_isExtension`: **the sign of a solution**.
* `FurtherProofs.Orbifold.exists_framingSigns`: signs of the framings of a connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm OrientsMoving complexSigns corner)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r}

variable [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {β₁ : N₁.ZeroTerm}
  {β₀ : N₀.ZeroTerm} {δ : F.WeightSigns}

/-- The vectors of the border `b` are square integrable for all small weights, and its functions
integrate against smooth sections with compact support. -/
def _root_.SingularInstanton.SobolevData.IsWeightedBorder (S : SobolevData)
    (b : Border PairPath PairPath) : Prop :=
  (∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), toClass (b.ψ j) ∈ S.values ε) ∧
    ∀ i, (fun u => b.Q u i) ∈ S.testForms

/-- **The sign of a border without a weight** is its sign for all small weights. -/
theorem BordismSpaces.hasSign_of_hasSign_zero (h : IsCobordism V G A₀ R F r)
    (hLW : L ∈ W.operators β₁ β₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hδ : ∃ K, OrientsMoving K (fun ε : Icc (0 : ℝ) ε₀ =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b) {s : ℤ}
    (hs : (𝒮.realisation 0).HasSign L (δ 0) (classBorder b) s) :
    𝒮.HasSign hr.isExponent L δ b s := by
  have h0 (j : Fin b.m) : toClass (b.ψ j) ∈ 𝒮.values 0 := hs.elim fun _ h => h.1.mem j
  rw [← QuaternionBundle.withWeight_zero hr.isExponent L] at hs
  refine QuaternionBundle.Cobordism.eventually_hasSign hr hLW hε₀ hδ (𝒮.surjective_emb 0)
    (g := fun j => (𝒮.realisation 0).tgt ⟨_, h0 j⟩) (fun j => ?_)
    (fun k => isBoundedFunction h (hb.2 k)) hs
  have h1 : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), toClass (b.ψ j) ∈ 𝒮.values ε := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact ⟨h0 j, (hb.1 j).mono fun ε hε => (𝒮.coe_values ε).ge hε⟩
  filter_upwards [h1] with ε hε
  refine ⟨hε, ?_⟩
  filter_upwards [𝒮.toForm_tgt ε ⟨_, hε⟩, 𝒮.toForm_tgt 0 ⟨_, h0 j⟩] with x e1 e2
  refine InstantonKnot.toForm.injective (e1.trans ?_)
  rw [map_smul, e2, zero_mul, Real.exp_zero, one_smul]

variable {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁} {𝒮₀ : WeightedSpaces N₀ V₀ G₀}
  {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {w : F.TwoForm} {J : Gram4}
  {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {P : ℝ → Form → Form} {A : PairPath}
  (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
  (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) (hw : w.IsOf V G R r J)
  (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
  (hL : IsReadAs F V G R r (cobordismOperator V G P A) L)
  (hL' : F.IsDiracOver (fun x => (r x).1) L) (hLW : L ∈ W.operators β₁ β₀)
  (hδ : W.AreSmallSigns w v₁ v₀ β₁ β₀ σ₁ σ₀ δ)
  (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (N₁.line (.const ℝ (v₁.complexPart β₁ - ε • .id ℝ _))).IsInvertible ∧
    (N₀.line (.const ℝ (v₀.complexPart β₀ - ε • .id ℝ _))).IsInvertible)
include h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ hv

include hr in
/-- **The official sign of a solution** over a cobordism, with further unknowns and equations, is
that of its linearised equation for the signs over the four-orbifold. -/
theorem hasTransportSign_iff_of_isExtension {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hδ₀ : ∃ K, OrientsMoving K (fun ε : Icc (0 : ℝ) ε₀ =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b)
    {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
    (hS : (𝒮.realisation 0).IsExtension L (classBorder b) S) (i : S.IsInvertible)
    {b₁ b₀ : Border PairPath PairPath} {s₁ s₀ τ : ℤ}
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁) (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀)
    (hs₁ : 𝒮₁.HasSign (v₁.switch β₁) σ₁ b₁ s₁) (hs₀ : 𝒮₀.HasSign (v₀.switch β₀) σ₀ b₀ s₀)
    (hu₁ : IsUnit s₁) (hu₀ : IsUnit s₀) :
    HasTransportSign V G P J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
      τ = b.productSign b₁ * (s₁ * s₀ * δ 0 S) := by
  have h1 := BordismSpaces.hasSign_of_hasSign_zero hr h hLW hε₀ hδ₀ hb ⟨S, hS, i, rfl⟩
  obtain ⟨K, hK⟩ := hδ₀
  have h2 : corner S ∈ W.operators (β₁ - (0 : ℝ) • .id ℝ _) (β₀ - (0 : ℝ) • .id ℝ _) := by
    have e : corner S = L := ContinuousLinearMap.ext fun x =>
      (hS.fst_eq x 0).trans (by simp)
    simpa [e] using hLW
  have h3 : IsUnit (δ 0 S) := .of_mul_eq_one _
    (((hK.orients ⟨0, left_mem_Icc.2 hε₀.le⟩).mul_eq_sign h2 h2 i i).trans
      (InstantonKnot.sign_self S))
  rw [hasTransportSign_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ hv hb.2 hb₁ hb₀ h1 hs₁
    hs₀ ((h3.mul hu₁).mul hu₀), mul_comm (s₁ * s₀), mul_assoc]

omit h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ hv in
/-- Two systems of signs of framings differ by one common sign. -/
private theorem WeightedSpaces.IsLine.exists_eq_mul {D : PairPath → PairPath}
    (hD : 𝒮₁.IsLine D (v₁.switch β₁)) (hσ : N₁.AreSmallSigns (v₁.complexPart β₁) β₁ σ₁)
    {ς : Border PairPath PairPath → ℤ} (hς : (cylinderData V₁ G₁).HasFramingSigns D ς) :
    ∃ e : ℤ, IsUnit e ∧ ∀ b, (cylinderData V₁ G₁).IsFraming D b → ∃ s, IsUnit s ∧
      𝒮₁.HasSign (v₁.switch β₁) σ₁ b s ∧ ς b = e * s := by
  have hl := SliceDatum.tendsto_switch v₁ β₁
  obtain ⟨u, hu⟩ := hD.exists_isFraming hσ hl.1 hl.2
  obtain ⟨s₀, hs₀, h1⟩ := hD.exists_hasSign hσ hl.1 hl.2 hu
  refine ⟨ς u * s₀, (hς.isUnit hu).mul hs₀, fun b hb => ?_⟩
  obtain ⟨s, hs, h2⟩ := hD.exists_hasSign hσ hl.1 hl.2 hb
  refine ⟨s, hs, h2, ?_⟩
  have h3 := (hς.hasRelSign hu hb).unique (hD.hasRelSign hσ hl.1 hl.2 hu.1 hb.1 h1 h2)
  linear_combination ς u * h3 - ς b * Int.isUnit_mul_self (hς.isUnit hu)

/-- **Signs of the framings of a connection over a cobordism**, which compare the signs of the
framings of its limits. -/
theorem exists_framingSigns
    (hD : 𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) L) {D₁ D₀ : PairPath → PairPath}
    (hD₁ : 𝒮₁.IsLine D₁ (v₁.switch β₁)) (hD₀ : 𝒮₀.IsLine D₀ (v₀.switch β₀))
    (hσ₁ : N₁.AreSmallSigns (v₁.complexPart β₁) β₁ σ₁)
    (hσ₀ : N₀.AreSmallSigns (v₀.complexPart β₀) β₀ σ₀) {ς₁ ς₀ : Border PairPath PairPath → ℤ}
    (hς₁ : (cylinderData V₁ G₁).HasFramingSigns D₁ ς₁)
    (hς₀ : (cylinderData V₀ G₀).HasFramingSigns D₀ ς₀) :
    ∃ ρ : Border PairPath PairPath → ℤ,
      (cobordismSpaces V G).HasFramingSigns (cobordismOperator V G P A) ρ ∧
      (∀ {s : ℤ}, IsUnit s →
        ∃ b, (cobordismSpaces V G).IsFraming (cobordismOperator V G P A) b ∧ ρ b = s) ∧
      ∀ {b b₁ b₀ : Border PairPath PairPath} {τ : ℤ},
        (cobordismSpaces V G).IsFraming (cobordismOperator V G P A) b →
        (cylinderData V₁ G₁).IsFraming D₁ b₁ → (cylinderData V₀ G₀).IsFraming D₀ b₀ →
        (HasTransportSign V G P J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
          τ = b.productSign b₁ * (ς₁ b₁ * ς₀ b₀ * ρ b)) := by
  have hδ' : W.AreWeightSigns β₁ β₀ δ := by
    obtain ⟨ε₀, hε₀, -, hδ⟩ := hδ
    refine ⟨?_, ε₀, hε₀, hδ⟩
    filter_upwards [hσ₁.eventually_isInvertible, hσ₀.eventually_isInvertible] with ε h1 h2
    exact ⟨h1.2, h2.2⟩
  obtain ⟨e₁, he₁, k₁⟩ := hD₁.exists_eq_mul hσ₁ hς₁
  obtain ⟨e₀, he₀, k₀⟩ := hD₀.exists_eq_mul hσ₀ hς₀
  have e2 := Int.isUnit_mul_self (he₁.mul he₀)
  choose! ρ hρ hρ' using fun b => hD.exists_hasSign hr h hLW hδ' (b := b)
  refine ⟨fun b => e₁ * e₀ * ρ b, ⟨fun hb => (he₁.mul he₀).mul (hρ _ hb), fun {b b'} hb hb' => ?_⟩,
    fun {s} hs => ?_, fun {b b₁ b₀ τ} hb hb₁ hb₀ => ?_⟩
  · have h1 := hD.hasRelSign hr h hLW hδ' hb.1 hb'.1 (hρ' _ hb) (hρ' _ hb')
    have h2 : e₁ * e₀ * ρ b * (e₁ * e₀ * ρ b') = ρ b * ρ b' := by
      linear_combination ρ b * ρ b' * e2
    rwa [h2]
  · obtain ⟨b, hb, h1⟩ := hD.exists_isFraming hr h hL' hLW hδ' ((he₁.mul he₀).mul hs)
    refine ⟨b, hb, ?_⟩
    have h2 := (hD.hasRelSign hr h hLW hδ' hb.1 hb.1 (hρ' b hb) h1).unique
      (hD.hasRelSign hr h hLW hδ' hb.1 hb.1 (hρ' b hb) (hρ' b hb))
    show e₁ * e₀ * ρ b = s
    rw [← (hρ b hb).mul_left_cancel h2]
    linear_combination s * e2
  · obtain ⟨s₁, hs₁, h1, h2⟩ := k₁ b₁ hb₁
    obtain ⟨s₀, hs₀, h3, h4⟩ := k₀ b₀ hb₀
    rw [hasTransportSign_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ hv hb.1.2 hb₁.1 hb₀.1
      (hρ' b hb) h1 h3 (((hρ b hb).mul hs₁).mul hs₀), h2, h4]
    refine Eq.congr_right (congrArg (b.productSign b₁ * ·) ?_)
    linear_combination -s₁ * s₀ * ρ b * e2

end FurtherProofs.Orbifold
