/-
The official signs of isolated solutions over families of cobordisms of links.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ParameterBasis
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyRegular
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionSigns

/-!
# Signs of isolated solutions over families of cobordisms

The official sign of an isolated solution over a family of cobordisms with translated pieces is
that of the linearised equation of a family over the orbifold of one of the cobordisms, in the
orientation of the translations.

## Main result

* `FurtherProofs.Orbifold.IsFamilyReading.hasTransportSign_iff`: **the sign.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton TranslationFamily MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FloerAnalysis.Orientation (Realisation)
open InstantonKnot (ImaginaryForm frameSign frameSign_mul_self readPath)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4}
  {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {f₁ f₀ : Form → ℝ} {u₁ u₀ : Fin 3 → ℍ[ℝ] → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {D₁ : N₁.NormalSigns}
  {D₀ : N₀.NormalSigns} {ε₁ ε₀ : ℝ} {ς₁ ς₀} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {w : F.TwoForm}
  {J : Gram4} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {n : ℕ}
  {K : Finset (Fin n)} {hK : K.Nonempty} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath} {P : (Fin n → ℝ) → ℝ → Form → Form}
  {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ}
  {θ : Λ → X → ℝ} {o : ∀ x, Q.Signs (QuaternionBundle.Ends.withLimits Z x)}

/-- The values in the direction of one of the further unknowns. -/
private theorem fst_single {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 A B}
    {L : A →L[ℝ] B} {b : Border U T} {S : A × (Fin b.m → ℝ) →L[ℝ] B × (Fin b.n → ℝ)}
    (h : R.IsExtension L b S) (j : Fin b.m) :
    (S (0, Pi.single j 1)).1 = R.tgt ⟨b.ψ j, h.mem j⟩ := by
  rw [h.fst_eq, map_zero, zero_add]
  simp [Pi.single_apply]

/-- The linearised equations at the parameter `τ` are Dirac operators. -/
theorem IsFamilyReading.isDiracOver_operator (hQ : IsFamilyReading W G P χ τ r e Q θ)
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) {κ : Type*} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
    {ς : κ → ℝ} (Z : F.Ends N ς) {a : X → FormSpace} (ha : F.theory.IsField a) :
    F.IsDiracOver (fun x => (r x).1) (Q.operator (e τ) a) := by
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  exact Family.exists_operator_eq_diracOperator hC hQ.metric_eq (hQ.term_congr h) ha

omit [T2Space X] in
/-- **The border of an isolated solution** by the derivatives along the parameters makes its
linearised operator invertible.  The sign of the operator with this border is that of the linearised
equation of the family. -/
theorem IsFamilyReading.exists_isExtension {A : PairPath} {a : X → FormSpace}
    {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}}
    (ha : a ∈ QuaternionBundle.Ends.near Z (fun | .inl _ => X₁ | .inr _ => X₀))
    (haf : F.theory.IsField a) (hra : (Q.problem fun _ _ => ()).IsRegular (e τ, a))
    {𝒮 : BordismSpaces F (W τ) (G τ) R r}
    (hv : ∀ v, (∀ᶠ ε in 𝓝[>] (0 : ℝ), toClass (variationField K W G P χ τ A v) ∈ 𝒮.values ε) ∧
      ∃ hv : toClass (variationField K W G P χ τ A v) ∈ 𝒮.values 0,
        ∀ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
          (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L →
            ∃ J, (L (e v, 0)).1 = (𝒮.realisation 0).tgt ⟨_, hv⟩ + Q.operator (e τ) a J)
    {B : Basis (Fin (K.erase (K.min' hK)).card) ℝ Λ} (hB : ∀ j, B j = e (direction K hK j))
    (o : ∀ x, Q.Signs (QuaternionBundle.Ends.withLimits Z x)) :
    (cobordismSpaces (W τ) (G τ)).IsWeightedBorder (border K hK W G P χ τ A) ∧
      ∃ S, (𝒮.realisation 0).IsExtension (Q.operator (e τ) a)
          (classBorder (border K hK W G P χ τ A)) S ∧ S.IsInvertible ∧
        frameSign B * (o (fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)).sgn (e τ, a)
            ((Q.problem fun _ _ => ()).linearization (e τ, a)) =
          (QuaternionBundle.Ends.nearSigns Z o univ
            (fun | .inl _ => X₁ | .inr _ => X₀)).sign ⟨(e τ, a), mem_univ _, ha⟩ S := by
  obtain ⟨L, hLL, hi⟩ := hra
  obtain ⟨S, hS⟩ := Realisation.exists_isExtension (R := 𝒮.realisation 0)
    (b := classBorder (border K hK W G P χ τ A)) (fun j => (hv (direction K hK j)).2.1)
    (fun i => i.elim0) (Q.operator (e τ) a)
  have hLf := hLL.fieldOperator_eq haf
  have h2 (j : Fin (K.erase (K.min' hK)).card) : ∃ J, (L (B j, 0)).1 =
      (S (0, Pi.single j 1)).1 + Q.operator (e τ) a J := by
    obtain ⟨-, h3, h4⟩ := hv (direction K hK j)
    obtain ⟨J, hJ⟩ := h4 L hLL
    exact ⟨J, (hB j).symm ▸ hJ.trans (congrArg (· + _) (fst_single hS j).symm)⟩
  have h5 {x x' : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass}
      (hx : x = x') (ha : a ∈ QuaternionBundle.Ends.withLimits Z x) : S.IsInvertible ∧
        frameSign B * (o x').sgn (e τ, a) L = (o x).sign ⟨(e τ, a), ha⟩ S := by
    subst hx
    have h6 : (o x).sgn (e τ, a) L = (o x).signOf ⟨(e τ, a), ha⟩ L := dif_pos ha
    obtain ⟨h7, h8⟩ := (o x).signOf_eq_frameSign_mul (z := ⟨(e τ, a), ha⟩) B hi (S := S)
      hS.corner_eq (fun x => DFunLike.congr_fun hLf.symm x) h2
    rw [h6, h8, ← mul_assoc, frameSign_mul_self, one_mul]
    exact ⟨h7, rfl⟩
  obtain ⟨i, h6⟩ := h5 (x' := fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)
    (funext fun k => by rcases k with k | k <;> rfl) (QuaternionBundle.Ends.near_subset Z _ ha)
  exact ⟨⟨fun j => (hv (direction K hK j)).1.mono fun ε hε => 𝒮.coe_values ε ▸ hε,
    fun i => i.elim0⟩, S, hS, i, hLL.linearization_eq ▸ h6⟩

/-- **The official sign of an isolated solution** over a family of cobordisms is that of the
linearised equation of the family over the orbifold. -/
theorem IsFamilyReading.hasTransportSign_iff (hQ : IsFamilyReading W G P χ τ r e Q θ)
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
    (ho : QuaternionBundle.Ends.IsOrientedBy Z (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀)
      (fun _ => 0) w o) (hZ : Q.IsCylindrical Z)
    (hr : QuaternionBundle.Ends.IsClock Z (fun x => (r x).1) c)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (W τ) R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (W τ) R r V₀ R₀ r₀ (c (.inr 0)))
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular) (hw : w.IsOf (W τ) (G τ) R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds Z
      (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w)
    (hς₁ : SliceDatum.AreContinuedSigns D₁.signs ε₁ ς₁)
    (hς₀ : SliceDatum.AreContinuedSigns D₀.signs ε₀ ς₀)
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ D₁.unitForm ς₁ σ₁)
    (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ D₀.unitForm ς₀ σ₀)
    (hP : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ))) {β₁ β₀ : Form}
    {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}} {A : PairPath}
    {a : X → FormSpace} (hβ₁ : β₁ ∈ criticalSet V₁ G₁ M₁ f₁)
    (hβ₀ : β₀ ∈ criticalSet V₀ G₀ M₀ f₀) (hX₁ : X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
    (hX₀ : X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))
    (ha : a ∈ QuaternionBundle.Ends.near Z (fun | .inl _ => X₁ | .inr _ => X₀))
    (haf : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
    (hra : (Q.problem fun _ _ => ()).IsRegular (e τ, a)) {𝒮 : BordismSpaces F (W τ) (G τ) R r}
    (hv : ∀ v, (∀ᶠ ε in 𝓝[>] (0 : ℝ), toClass (variationField K W G P χ τ A v) ∈ 𝒮.values ε) ∧
      ∃ hv : toClass (variationField K W G P χ τ A v) ∈ 𝒮.values 0,
        ∀ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
          (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L →
            ∃ J, (L (e v, 0)).1 = (𝒮.realisation 0).tgt ⟨_, hv⟩ + Q.operator (e τ) a J)
    {B : Basis (Fin (K.erase (K.min' hK)).card) ℝ Λ} (hB : ∀ j, B j = e (direction K hK j))
    {b₁ b₀ : Border PairPath PairPath} {δ : ℤ}
    (hb₁ : (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁)
    (hb₀ : (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀) :
    HasTransportSign (W τ) (G τ) (P τ) J
        (fun T => (border K hK W G P χ τ A).append (b₁.transport (shift (-T)) (shift T))) b₀ A δ ↔
      δ = (border K hK W G P χ τ A).productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ *
        (frameSign B * (o (fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)).sgn (e τ, a)
          ((Q.problem fun _ _ => ()).linearization (e τ, a)))) := by
  obtain ⟨hb, S, hS, i, h1⟩ := IsFamilyReading.exists_isExtension ha haf hra hv hB o
  rw [h1]
  exact ho.hasTransportSign_iff hZ hQ.metric_eq hr h h₁ h₀ hk₁ hk₀ hN₁ hN₀ hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀
    hσ₁ hσ₀ hβ₁ hβ₀ hX₁ hX₀ ha (hQ.isReadAs_operator h hP hA Z haf)
      (hQ.isDiracOver_operator h Z haf) 𝒮 hb hS i hb₁ hb₀

end FurtherProofs.Orbifold
