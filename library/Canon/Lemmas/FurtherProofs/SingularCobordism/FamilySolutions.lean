/-
Solutions over a family of cobordisms of links as solutions over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.FamilyOrientation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.MetricSurface
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialSolutions

/-!
# Solutions over a family of cobordisms

At each parameter of a family of cobordisms of links the product `ℝ × S³` is an orbifold with the
cone angle `π` along a surface.  The solutions at this parameter are the solutions of the perturbed
equation of anti-self-duality over the orbifold with limits on the two ends.

## Main results

* `SingularInstanton.TranslationFamily.IsSolution.exists_isSolution`: solutions at a parameter are
  solutions over the orbifold.
* `FurtherProofs.Orbifold.IsCobordism.exists_isSolution`: solutions over the orbifold are
  solutions at the parameter, after a gauge transformation.
-/

open scoped Manifold Quaternion
open Set SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- On its two ends a cobordism with singular bundle data is the cylinder over the link there. -/
theorem _root_.SingularInstanton.IsSingularCobordism.eq_of_end {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {W : ℝ → Set ℍ[ℝ]} {G : Gram4}
    {P : ℝ → Form → Form} {A₀ : PairPath} {S : Set (ℝ × ℍ[ℝ])} {s₁ s₀ : ℝ}
    (h : IsSingularCobordism W G P A₀ S s₁ s₀ a₁ a₀) :
    (∀ t ≤ s₁, W t = Γ₁.complement ∧ ∀ x ∈ Γ₁.complement,
      (A₀ t).1 x = 0 ∧ ∀ k, (A₀ t).2 k x = M₁ k x) ∧
    ∀ t ≥ s₀, W t = Γ₀.complement ∧ ∀ x ∈ Γ₀.complement,
      (A₀ t).1 x = 0 ∧ ∀ k, (A₀ t).2 k x = M₀ k x := by
  obtain ⟨B, f₁, f₀, ⟨-, rfl⟩, -, -, h⟩ := h
  exact ⟨fun t ht => ⟨((h t).1 ht).sliceComplement_eq, fun x hx => (((h t).1 ht).2.2 x hx).1.2⟩,
    fun t ht => ⟨((h t).2.1 ht).sliceComplement_eq, fun x hx => (((h t).2.1 ht).2.2 x hx).1.2⟩⟩

open TranslationFamily (lower upper) in
/-- The connection between two connections of the ends, on the ends. -/
theorem reference_eq {n : ℕ} (K : Finset (Fin n)) (hK : K.Nonempty)
    (A₀ : (Fin n → ℝ) → PairPath) (τ : Fin n → ℝ) (M₁ M₀ β₁ β₀ : Form) :
    (∀ t < lower K hK τ - 1,
        TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ t = A₀ τ t + (0, β₁ - M₁)) ∧
      ∀ t > upper K hK τ + 1,
        TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ t = A₀ τ t + (0, β₀ - M₀) := by
  have h : lower K hK τ < upper K hK τ := by
    obtain ⟨i, hi⟩ := hK
    exact ((K.inf'_le τ hi).trans (K.le_sup' τ hi)).trans_lt (lt_add_one _)
  constructor <;> intro t ht <;> rw [TranslationFamily.reference]
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ lower K hK τ - t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - upper K hK τ ≤ 0 by linarith)]
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ t - upper K hK τ by linarith),
      Real.smoothTransition.zero_of_nonpos (show lower K hK τ - t ≤ 0 by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4} {r : X → ℝ × ℍ[ℝ]}
  {N₁ N₀ : SliceDatum (𝓡 3)} [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {R₁ R₀ : Gram} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {c₁ c₀ : ℝ} {n : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4} {P : (Fin n → ℝ) → ℝ → Form → Form}
  {A₀ : (Fin n → ℝ) → PairPath} {τ : Fin n → ℝ} {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form}
  (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
  (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (TranslationFamily.lower K hK τ)
    (TranslationFamily.upper K hK τ) a₁ a₀)
  (hX : ∀ u : PairPath, (∀ μ, IsSmoothOver (W τ) (component u μ)) →
    (IsOrbifoldForm S (W τ) (G τ) (A₀ τ) u ↔
      ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r u x))
  (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (W τ) R r Γ₁.complement R₁ r₁ c₁)
  (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (W τ) R r Γ₀.complement R₀ r₀ c₀)
  (hc₁ : c₁ ≤ TranslationFamily.lower K hK τ) (hc₀ : TranslationFamily.upper K hK τ ≤ c₀)
  (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
  (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
include h hS hX h₁ h₀ hk₁ hk₀ hc₁ hc₀ hf₁ hf₀

/-- **Solutions at a parameter** of a family of cobordisms are solutions over the orbifold with the
same limits. -/
theorem _root_.SingularInstanton.TranslationFamily.IsSolution.exists_isSolution {β₁ β₀ : Form}
    {A : PairPath} (hA : TranslationFamily.IsSolution K hK W G P A₀ a₁ a₀ τ β₁ β₀ A)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ∃ a, F.theory.IsField a ∧
      (∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x) ∧
      (∀ Q, IsPathTermOf F (W τ) R (A₀ τ) r (P τ) Q → F.values.IsSmooth (Q a) →
        F.IsSolution Q a) ∧
      ∃ (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}),
        X₁.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁) ∧
        X₀.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀) ∧
        a ∈ QuaternionBundle.Ends.near Z (fun | .inl _ => X₁ | .inr _ => X₀) := by
  obtain ⟨⟨S', -, ⟨-, -, -, -, ⟨hS', -, -, hG'⟩, -⟩, hu⟩, hs, ⟨-, hd, -⟩, he⟩ := hA
  obtain ⟨hm₁, hm₀⟩ := hS.eq_of_end
  obtain ⟨-, -, -, -, ⟨hSS, -, -, hG⟩, -⟩ := hS
  obtain rfl : S' = S := (hG'.subset hG hS'.1).antisymm (hG.subset hG' hSS.1)
  have hs' (μ : Fin 4) : IsSmoothOver (W τ) (component (A - A₀ τ) μ) := by
    have h1 : IsSmoothOver (W τ) (component (fun t => restrict (W τ t) (A t)) μ) :=
      μ.cases hs.1 hs.2.1
    refine (h1.sub (h.isSmoothOver μ)).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ W τ p.1) => ?_
    exact μ.cases (sub_left_inj.2 (indicator_of_mem hp (A p.1).1).symm) fun k =>
      sub_left_inj.2 (indicator_of_mem hp ((A p.1).2 k)).symm
  obtain ⟨a, ha, hA⟩ := (hX _ hs').1 hu
  have hβ₁' := (h₁.isCritical_toForm_iff hf₁ hβ₁.1).2 hβ₁.2
  have hβ₀' := (h₀.isCritical_toForm_iff hf₀ hβ₀.1).2 hβ₀.2
  replace hm₁ (t : ℝ) (ht : t < c₁) (x : ℍ[ℝ]) (hx : x ∈ Γ₁.complement) :=
    (hm₁ t (ht.le.trans hc₁)).2 x hx
  replace hm₀ (t : ℝ) (ht : t > c₀) (x : ℍ[ℝ]) (hx : x ∈ Γ₀.complement) :=
    (hm₀ t (hc₀.trans (le_of_lt ht))).2 x hx
  obtain ⟨e₁, e₀⟩ := reference_eq K hK A₀ τ M₁ M₀ β₁ β₀
  obtain ⟨h1, h2⟩ := h.mem_near_of_isDecaying hk₁ hk₀ hm₁ hm₀ ha hA hβ₁' hβ₀'
    (fun t ht x hx => by simp [e₁ t (by linarith), hm₁ t (by linarith) x hx])
    (fun t ht x hx => by simp [e₀ t (by linarith), hm₀ t (by linarith) x hx]) hd
  exact ⟨a, h1, hA, fun Q hQ hQs => (h.isSolution_iff ha hA hs' hQ hQs).2 he, ⟨_, hβ₁'⟩, ⟨_, hβ₀'⟩,
    rfl, rfl, h2⟩

variable [T2Space X] [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]

/-- **Solutions over the orbifold** are solutions at a parameter of a family of cobordisms, after a
gauge transformation. -/
theorem IsCobordism.exists_isSolution (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    {Q : Perturbation F} (hQ : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) Q.toFun)
    (hQ' : QuaternionBundle.Ends.PreservesDecay Z Q)
    (hR : ∀ β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁,
      ∀ β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀, IsOrbifoldForm S (W τ) (G τ) (A₀ τ)
        (TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ - A₀ τ))
    {a : X → FormSpace} (ha : F.IsSolution Q.toFun a)
    {x₁ : Fin 1 → N₁.CriticalClass} {x₀ : Fin 1 → N₀.CriticalClass} (hx : a ∈ Z.between x₁ x₀) :
    ∃ g ∈ F.gaugeGroup, ∃ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
      ∃ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, ∃ hβ₁ hβ₀,
        x₁ 0 = ⟦⟨toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁), hβ₁⟩⟧ ∧
        x₀ 0 = ⟦⟨toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀), hβ₀⟩⟧ ∧
        TranslationFamily.IsSolution K hK W G P A₀ a₁ a₀ τ β₁ β₀
          (A₀ τ + ofPath (W τ) R r (F.gaugeTransform g a)) := by
  obtain ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hβ₁', hβ₀', e₁, e₀, h1⟩ := h.exists_mem_cobordismSections h₁ h₀
    hk₁ hk₀ hf₁ hf₀ hN₁ hN₀ hQ hQ' ha hx
  have hs := Perturbation.isSolution_gaugeTransform ha hg
  have h2 := h.isSmoothSection_ofPath hs.isConnection
  obtain ⟨b, hb, hbr⟩ := (hX _ (isSmoothOver_between h.isReading.isOpen hβ₁.1 hβ₀.1 (fun _ => rfl)
    (fun t ht => (hS.eq_of_end.1 t (le_of_lt ht)).1) fun t ht =>
      (hS.eq_of_end.2 t (le_of_lt ht)).1)).1 (hR β₁ hβ₁.1 β₀ hβ₀.1)
  obtain ⟨h3, h4⟩ := reference_eq K hK A₀ τ M₁ M₀ β₁ β₀
  refine ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hβ₁', hβ₀', e₁, e₀, ⟨S, P', hS, ?_⟩,
    h.isSmoothSection_add_ofPath hs.isConnection, h1 _ b hb hbr (fun t ht => h3 t (by linarith))
      fun t ht => h4 t (by linarith), h.equation_ofPath hQ (Q.isSmooth hs.isConnection) hs⟩
  rw [add_sub_cancel_left]
  exact (hX _ fun μ => μ.cases h2.1 h2.2.1).2 ⟨_, hs.isConnection, fun x hx =>
    (h.readPath_ofPath hx).symm⟩

end FurtherProofs.Orbifold
