/-
The signs of isolated solutions over a family of cobordisms of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.OrbitSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyMap

/-!
# Signs of isolated solutions over a family

The map of a family of metrics on a cobordism of links counts the orbits of isolated solutions for
all parameters.  They are the gauge classes of regular solutions over an orbifold, whose signs give
those of the orbits.

## Main result

* `FurtherProofs.Orbifold.exists_hasFamilySigns`: **the signs**.
-/

open scoped Quaternion
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open TranslationFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family F Λ} {C₁ C₀ : Type}
  {n : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]}
  {G J : (Fin n → ℝ) → Gram4} {P : (Fin n → ℝ) → ℝ → Form → Form} {A₀ : (Fin n → ℝ) → PairPath}
  {χ : Fin n → ℍ[ℝ] → ℝ} {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {J₁ : TangentField Γ₁.link} {a₀ : AuxData Γ₀ M₀} {J₀ : TangentField Γ₀.link}
  {cls₁ : Form → C₁} {cls₀ : Form → C₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}

/-- **The signs of a family of cobordisms**, from signs of the regular solutions over an orbifold.
Here `ρ τ a A` tells that the connection `a` over the orbifold is `A` over the complement of surface
and sheet at the parameter `τ`. -/
theorem exists_hasFamilySigns {e : parameterSpace K ≃ Λ}
    {ρ : parameterSpace K → (X → FormSpace) → PairPath → Prop} {𝒦 : C₁ → C₀ → Set (X → FormSpace)}
    {σ : C₁ → C₀ → Λ × (X → FormSpace) → ℤ}
    (hs : ∀ {β₁ β₀ τ A o₁ o₀ τ₁ τ₀ δ}, IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A →
      o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁ →
      o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀ → τ₁ ∈ o₁.1 → τ₀ ∈ o₀.1 →
      (HasSign K hK W G P A₀ χ a₁ J₁ a₀ J₀
        (complexOrientation K hK W G P A₀ J a₁ J₁ a₀ J₀ τ₁ τ₀ τ) β₁ β₀ o₁ o₀ τ A δ ↔
        HasProductSign (W τ) (G τ) (P τ)
          (orthogonalStructure (J τ) (G τ) (lower K hK τ) (upper K hK τ) J₁.toFun J₀.toFun) A
          {border K hK W G P χ τ A} o₁.2 o₀.2 (pointWeight (K.erase (K.min' hK)).card * δ)))
    (hσ : ∀ s t, (Q.problem fun _ _ => ()).IsCounted {z | z.2 ∈ 𝒦 s t} (σ s t))
    (hu : ∀ s t, ∀ z ∈ (Q.problem fun _ _ => ()).solutions {z | z.2 ∈ 𝒦 s t},
      (Q.problem fun _ _ => ()).IsRegular z → IsUnit (σ s t z))
    (h𝒦 : ∀ {a b s t s' t'}, F.IsGaugeEquivalent a b → a ∈ 𝒦 s t → b ∈ 𝒦 s' t' → s = s' ∧ t = t')
    (hA : ∀ τ {a}, F.theory.IsField a → ∃ A, ρ τ a A)
    (hρ : ∀ {τ a b A B}, F.theory.IsField a → F.theory.IsField b → ρ τ a A → ρ τ b B →
      (cobordismGaugeOrbit (W τ) A = cobordismGaugeOrbit (W τ) B ↔ F.IsGaugeEquivalent a b))
    (h₁ : ∀ {τ β₁ β₀ A}, IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A → ∃ a, ρ τ a A ∧
      (e τ, a) ∈ (Q.problem fun _ _ => ()).solutions {z | z.2 ∈ 𝒦 (cls₁ β₁) (cls₀ β₀)} ∧
      (Q.problem fun _ _ => ()).IsRegular (e τ, a))
    (h₀ : ∀ {s t τ a}, (e τ, a) ∈ (Q.problem fun _ _ => ()).solutions {z | z.2 ∈ 𝒦 s t} →
      (Q.problem fun _ _ => ()).IsRegular (e τ, a) → ∃ b A, F.IsGaugeEquivalent a b ∧
        F.theory.IsField b ∧ ρ τ b A ∧ ∃ β₁ β₀, cls₁ β₁ = s ∧ cls₀ β₀ = t ∧
          IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A)
    (hT : ∀ {τ β₁ β₀ A a b₁ b₀ δ}, IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A → ρ τ a A →
      (e τ, a) ∈ (Q.problem fun _ _ => ()).solutions {z | z.2 ∈ 𝒦 (cls₁ β₁) (cls₀ β₀)} →
      (Q.problem fun _ _ => ()).IsRegular (e τ, a) →
      (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
        a₁.perturbation (unitField a₁.metric J₁.toFun) β₁) b₁ →
      (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
        a₀.perturbation (unitField a₀.metric J₀.toFun) β₀) b₀ →
      (HasTransportSign (W τ) (G τ) (P τ)
        (orthogonalStructure (J τ) (G τ) (lower K hK τ) (upper K hK τ) J₁.toFun J₀.toFun)
        (fun T => (border K hK W G P χ τ A).append (b₁.transport (shift (-T)) (shift T))) b₀ A δ ↔
        δ = (border K hK W G P χ τ A).productSign b₁ * (pointWeight (K.erase (K.min' hK)).card *
          (σ₁ β₁ b₁ * σ₀ β₀ b₀ * σ (cls₁ β₁) (cls₀ β₀) (e τ, a))))) :
    ∃ ε, HasFamilySigns hK W G P A₀ J χ a₁ J₁ a₀ J₀ cls₁ cls₀ σ₁ σ₀ ε fun s t =>
      (Q.problem fun _ _ => ()).count {z | z.2 ∈ 𝒦 s t} (σ s t) := by
  have h1 (z : Λ × (X → FormSpace)) : ∃ A, F.theory.IsField z.2 → ρ (e.symm z.1) z.2 A := by
    by_cases hz : F.theory.IsField z.2
    · exact (hA (e.symm z.1) hz).imp fun A hA _ => hA
    · exact ⟨0, fun h => absurd h hz⟩
  choose A₁ hA₁ using h1
  let O (z : Λ × (X → FormSpace)) : parameterSpace K × Set PairPath :=
    (e.symm z.1, cobordismGaugeOrbit (W (e.symm z.1)) (A₁ z))
  -- the name of a class in terms of any connection that it gives
  have hO {τ a b A} (ha : F.theory.IsField a) (hb : F.theory.IsField b) (hA : ρ τ b A)
      (hab : F.IsGaugeEquivalent a b) : O (e τ, a) = (τ, cobordismGaugeOrbit (W τ) A) := by
    have h1 := hA₁ (e τ, a) ha
    simp only [O, e.symm_apply_apply] at h1 ⊢
    exact congrArg _ ((hρ ha hb h1 hA).2 hab)
  obtain ⟨ε, hε⟩ := Problem.exists_classSigns (ι := C₁ × C₀) (e := O) (fun i => hσ i.1 i.2)
    fun i z hz k w hw => by
      obtain ⟨l, a⟩ := z
      obtain ⟨m, b⟩ := w
      obtain ⟨τ, rfl⟩ := e.surjective l
      obtain ⟨τ', rfl⟩ := e.surjective m
      have ha := hz.1.isField
      have hb := hw.1.isField
      obtain ⟨A, haA⟩ := hA τ ha
      obtain ⟨B, hbB⟩ := hA τ' hb
      have h1 : O (e τ, a) = O (e τ', b) ↔ e τ = e τ' ∧ F.IsGaugeEquivalent a b := by
        rw [hO ha ha haA (.refl a), hO hb hb hbB (.refl b), Prod.ext_iff, e.injective.eq_iff]
        refine and_congr_right fun h => ?_
        obtain rfl : τ = τ' := h
        exact hρ ha hb haA hbB
      exact ⟨h1, fun h2 => Prod.ext_iff.2 (h𝒦 (h1.1 h2).2 hz.2 hw.2)⟩
  have h2 (s : C₁) (t : C₀) : {O | ∃ β₁ β₀, IsFamilyPoint hK W G P A₀ χ a₁ a₀ β₁ β₀ O ∧
      cls₁ β₁ = s ∧ cls₀ β₀ = t} = O '' {z ∈ (Q.problem fun _ _ => ()).solutions
        {z | z.2 ∈ 𝒦 s t} | (Q.problem fun _ _ => ()).IsRegular z} := by
    ext ⟨τ, B⟩
    constructor
    · rintro ⟨β₁, β₀, ⟨A, hA', hB⟩, rfl, rfl⟩
      obtain rfl : B = cobordismGaugeOrbit (W τ) A := hB
      obtain ⟨a, haA, hz, hr⟩ := h₁ hA'
      exact ⟨_, ⟨hz, hr⟩, hO hz.1.isField hz.1.isField haA (.refl a)⟩
    · rintro ⟨⟨l, a⟩, ⟨hz, hr⟩, h2⟩
      obtain ⟨τ, rfl⟩ := e.surjective l
      obtain ⟨b, A, hab, hb, hbA, β₁, β₀, rfl, rfl, hA'⟩ := h₀ hz hr
      rw [← h2, hO hz.1.isField hb hbA hab]
      exact ⟨β₁, β₀, ⟨A, hA', rfl⟩, rfl, rfl⟩
  refine ⟨ε, hs, fun s t => h2 s t ▸ (hε (s, t)).2.1, fun {β₁ β₀ B} hB => ?_,
    fun {β₁ β₀ τ A b₁ b₀ δ} hA' hb₁ hb₀ => ?_, fun s t => h2 s t ▸ (hε (s, t)).2.2⟩
  · obtain ⟨z, ⟨hz, hr⟩, rfl⟩ := (h2 (cls₁ β₁) (cls₀ β₀)).subset ⟨β₁, β₀, hB, rfl, rfl⟩
    exact (hε (cls₁ β₁, cls₀ β₀)).1 z hz hr ▸ hu _ _ z hz hr
  · obtain ⟨a, haA, hz, hr⟩ := h₁ hA'
    rw [hT hA' haA hz hr hb₁ hb₀, ← hO hz.1.isField hz.1.isField haA (.refl a),
      (hε (cls₁ β₁, cls₀ β₀)).1 _ hz hr]

end FurtherProofs.Orbifold
