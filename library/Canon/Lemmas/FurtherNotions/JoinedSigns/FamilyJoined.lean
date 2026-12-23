/-
The signs of isolated solutions over a family of cobordisms, for orientations of their limits.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.ComplexOrientations
import Canon.Lemmas.FurtherNotions.JoinedSigns.FamilyBase
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilySigns

/-!
# Signs of isolated solutions over a family and orientations of their limits

An isolated solution over a family of cobordisms with translated pieces is a regular solution over
the orbifold of one of the cobordisms.  It has exactly one sign for each I-orientation of this
cobordism.  For the orientation that an almost complex structure gives the sign compares the
orientations of the two limits.

## Main results

* `FurtherProofs.Orbifold.IsFamilyReading.existsUnique_hasSign`: **there is exactly one sign.**
* `FurtherProofs.Orbifold.IsFamilyReading.hasSign_iff`: **the sign for an almost complex
  structure.**
-/

open scoped Manifold Quaternion Topology Matrix
open Set SingularInstanton TranslationFamily MeasureTheory Filter Module
open Metric (sphere)
open FurtherProofs.InstantonKnot (ImaginaryForm IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4}
  {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {M₁ M₀ : Form}
  {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {c : Fin 1 ⊕ Fin 1 → ℝ} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {w : F.TwoForm} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {n n₁ n₀ : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G J : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric} {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}
  {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form} {τ₁ τ₀ : Border PairPath PairPath}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)} {β₁ β₀ : Form}
  {A : PairPath} {a : X → FormSpace} {δ : ℤ}

variable (hQ : IsFamilyReading W G P χ τ r e Q θ) (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
  (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower K hK τ) (upper K hK τ) a₁ a₀)
  (hX : ∀ u : PairPath, (∀ μ, IsSmoothOver (W τ) (component u μ)) →
    (IsOrbifoldForm S (W τ) (G τ) (A₀ τ) u ↔
      ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r u x))
  (hP : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ))) (hZ : Q.IsCylindrical Z)
  (hr : QuaternionBundle.Ends.IsClock Z (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
  (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁) (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (W τ) R r Γ₁.complement R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (W τ) R r Γ₀.complement R₀ r₀ (c (.inr 0)))
  (hb : IsOrbifoldForm S (W τ) (G τ) (A₀ τ) (baseConnection K hK A₀ a₁ a₀ τ - A₀ τ))
  -- the solution
  (hA : IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A) (ha : F.theory.IsField a)
  (hAa : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
  (hl : QuaternionBundle.Ends.HasLimits Z
    (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
  (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
  (hB : (cobordismSpaces (W τ) (G τ)).IsWeightedBorder (border K hK W G P χ τ A))
  {𝒮 : BordismSpaces F (W τ) (G τ) R r}
  {L : F.imaginaryForms.jets × (Fin (classBorder (border K hK W G P χ τ A)).m → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder (border K hK W G P χ τ A)).n → ℝ)}
  (hL : (𝒮.realisation 0).IsExtension (Q.operator (e τ) a)
    (classBorder (border K hK W G P χ τ A)) L) (i : L.IsInvertible)
  (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
  (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
include hQ h hS hX hP hZ hr hc h₁ h₀ hk₁ hk₀ hb hA ha hAa hl hN₁ hN₀ hB hL i ho₁ ho₀

/-- **An isolated solution has exactly one sign**, for an I-orientation of the cobordism and
orientations of its limits. -/
theorem IsFamilyReading.existsUnique_hasSign {μ : Set (Border PairPath PairPath)}
    (hμ : μ ∈ orientations K hK W G P A₀ a₁ a₀ τ) :
    ∃! δ, HasSign K hK W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A δ := by
  obtain ⟨a', ha', hAa', hl'⟩ := h.exists_isField_reference hS hX h₁.isSphere h₀.isSphere hc hk₁ hk₀
    a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 hb
  obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
  obtain ⟨s, h1, h2⟩ := existsUnique_hasJoinedSign hr hc h h₁ h₀ hk₁ hk₀ hZ hQ.metric_eq
    (fun ha hA => hQ.isReadAs_operator h hP hA Z ha) (fun ha => hQ.isDiracOver_operator h Z ha)
    hβ₁.1 hβ₀.1 ha ha' hAa hAa' hl hl'
    (SliceDatum.isInvertible_limitLine hN₁
      ⟨_, (h₁.isSphere.isCritical_toForm_iff h₁.isTermOf hβ₁.1).2 hβ₁.2⟩)
    (SliceDatum.isInvertible_limitLine hN₀
      ⟨_, (h₀.isSphere.isCritical_toForm_iff h₀.isTermOf hβ₀.1).2 hβ₀.2⟩) hB hL i ho₁ ho₀ hμ
  have hd : pointWeight (K.erase (K.min' hK)).card * pointWeight (K.erase (K.min' hK)).card = 1 :=
    Int.isUnit_mul_self ((isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _))
  refine ⟨pointWeight (K.erase (K.min' hK)).card * s, ⟨hA, hμ, ⟨ho₁, ho₀⟩, ?_⟩, fun t ht => ?_⟩
  · rwa [← mul_assoc, hd, one_mul]
  · rw [← h2 _ ht.2.2.2, ← mul_assoc, hd, one_mul]

/-- **The official sign of an isolated solution** over a family of cobordisms, for the orientation
that an almost complex structure gives, compares the orientations of the two limits. -/
theorem IsFamilyReading.hasSign_iff
    (hJ : IsOrientation (J τ) S (lower K hK τ) (upper K hK τ) J₁ J₀)
    (hO : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J τ t x)ᵀ * G τ t x * J τ t x = G τ t x)
    (hw : w.IsOf (W τ) (G τ) R r (J τ))
    (hwv : QuaternionBundle.Ends.IsAtEnds Z (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hτ₁ : τ₁ ∈ o₁.1) (hτ₀ : τ₀ ∈ o₀.1) :
    HasSign K hK W G P A₀ χ a₁ J₁ a₀ J₀
        (complexOrientation K hK W G P A₀ J a₁ J₁ a₀ J₀ τ₁ τ₀ τ) β₁ β₀ o₁ o₀ τ A δ ↔
      HasProductSign (W τ) (G τ) (P τ)
        (orthogonalStructure (J τ) (G τ) (lower K hK τ) (upper K hK τ) J₁.toFun J₀.toFun) A
        {border K hK W G P χ τ A} o₁.2 o₀.2 (pointWeight (K.erase (K.min' hK)).card * δ) := by
  obtain ⟨a', ha', hAa', hl'⟩ := h.exists_isField_reference hS hX h₁.isSphere h₀.isSphere hc hk₁ hk₀
    a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 hb
  have hR {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
      (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x) :=
    hQ.isReadAs_operator h hP hA Z ha
  have hD {a : X → FormSpace} (ha : F.theory.IsField a) := hQ.isDiracOver_operator h Z ha
  obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
  have hμ := complexOrientation_eq (P := P) (b₁ := τ₁) (b₀ := τ₀) hS hJ hO
  rw [hS.hasProductSign_iff hJ hO]
  refine Iff.trans ⟨fun h => h.2.2.2, fun h' => ⟨hA, ?_, ⟨ho₁, ho₀⟩, h'⟩⟩
    (hasJoinedSign_setOf_iff hr h h₁ h₀ hk₁ hk₀ hw hwv hZ hQ.metric_eq hR hD ha' hAa' hl' hc hβ₁.1
      hβ₀.1 ha hAa hl
      (SliceDatum.isInvertible_limitLine hN₁
        ⟨_, (h₁.isSphere.isCritical_toForm_iff h₁.isTermOf hβ₁.1).2 hβ₁.2⟩)
      (SliceDatum.isInvertible_limitLine hN₀
        ⟨_, (h₀.isSphere.isCritical_toForm_iff h₀.isTermOf hβ₀.1).2 hβ₀.2⟩)
      hB hL i ho₁ ho₀ hτ₁ hτ₀ hμ)
  exact (setOf_hasProductSign_mem hr h h₁ h₀ hk₁ hk₀ hw hwv hZ hQ.metric_eq hR hD ha' hAa' hl' ho₁.1
    ho₀.1 hτ₁ hτ₀ hμ).1

end FurtherProofs.Orbifold
