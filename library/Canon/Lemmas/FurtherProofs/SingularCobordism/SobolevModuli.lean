/-
The moduli spaces of instantons over a cobordism of links are sets of gauge classes of solutions of
class `L²_k`.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevInstantons
import Canon.Lemmas.FurtherProofs.SingularSigns.OnePiece

/-!
# The moduli spaces over a cobordism and solutions of class `L²_k`

The moduli space `M(W, S, P; β₁, β₀)` over a cobordism of links is the set of the gauge classes of
solutions of class `L²_k` of the perturbed equation of anti-self-duality, with limits in the gauge
classes of `β₁` and `β₀`.  The linearised equation at each of them is Fredholm, so it is the union
of the spaces `M(W, S, P; β₁, β₀)_d` of index `d`.  For `k ≥ 3` these are the spaces formed with
smooth solutions.

## Main results

* `SingularInstanton.CobordismData.IsInstanton.exists_hasIndex`: every solution has an index.
* `SingularInstanton.CobordismData.bijOn_moduliSpace`: the moduli spaces are those of the solutions
  of class `L²_k`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (readPath)

set_option maxSynthPendingDepth 3

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} [T2Space X] {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {W : F.Ends N ς}

/-- The linearised equation at a connection with limits has an index. -/
private theorem IsCobordism.exists_hasIndex (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) (hN : ∀ k, (N k).term.IsRegular) {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W) {P : ℝ → Form → Form}
    (hP : IsPathTermOf F V R A₀ r P (Q.term ()))
    (hQt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {x : ∀ k, (N k).CriticalClass} (hx : a ∈ W.withLimits x) :
    ∃ d, HasIndex V G P A d := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator hC hQ hQt ha
  have h1 := h.isReadAs_operator hC hQ hP ha hA
  rw [e] at h1
  have hO := 𝒮.isOperator h hr hB h1
  rw [← e] at hO
  have hF := QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hQW hN (l := ())
    (fun x => by rw [hQ]; exact .one) ha hx
  exact ⟨_, (hO.hasIndex_iff hF).2 rfl⟩

end Operators

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData

open FurtherProofs FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

private local instance
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    MeasurableSpace (ConeManifold D) := borel _

private local instance
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {c : CobordismData S a₁ a₀} {β₁ β₀ : Form} {A : PairPath}

section Solution

variable (hA : c.IsInstanton β₁ β₀ A) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hA hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀

/-- **Every solution has an index**: the linearised equation with gauge fixing at a solution over a
cobordism between tame auxiliary data is Fredholm. -/
theorem IsInstanton.exists_hasIndex : ∃ d, HasIndex c.complement c.metric c.perturbation A d := by
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨N₁, -, hN₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) ha₁
  obtain ⟨N₀, -, hN₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) ha₀
  obtain ⟨P₁, -, hP₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) hs₁
  obtain ⟨P₀, -, hP₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) hs₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀
    hM₁ hM₀ h₁ h₀ N₁ N₀
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  have : ConnectedSpace (sliceDatum N₁).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  have : ConnectedSpace (sliceDatum N₀).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  have hf₁ := h₁'.isTermOf hN₁
  have hf₀ := h₀'.isTermOf hN₀
  obtain ⟨Q, hQ, hQW, hQP, hQt, -⟩ := hF.exists_family h₁' h₀' hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) hf₁ hf₀ (h₁'.isTermOf hP₁)
    (h₀'.isTermOf hP₀)
  obtain ⟨a, ha, hAa, -, X₁, X₀, -, -, hx⟩ :=
    hA.exists_isSolution hD hF h₁' h₀' hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
  have hN (k) : (Sum.elim (fun _ : Fin 1 => sliceDatum N₁) (fun _ : Fin 1 => sliceDatum N₀) k
      ).term.IsRegular := by
    rcases k with k | k
    · exact h₁'.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h₀'.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : ConnectedSpace (ConeManifold D) :=
    inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => sliceDatum N₁) (fun _ : Fin 1 => sliceDatum N₀) k).Slice := by
    rcases k with k | k <;> assumption
  exact hF.exists_hasIndex (hF.isClock hk₁ hk₀) hN hQ hQW hQP hQt ha hAa
    (QuaternionBundle.Ends.near_subset Z _ hx)

end Solution

/-- **The moduli spaces over a cobordism are those of the solutions of class `L²_k`**, for `k ≥ 3`
and tame perturbations: the map that takes a gauge class of smooth solutions to the gauge class of
connections of class `L²_k` in which it lies is a bijection from the union over all `d` of the
spaces `M(W, S, P; β₁, β₀)_d` onto the set of the gauge classes of solutions of class `L²_k` with
limits in the gauge classes of `β₁` and `β₀`. -/
theorem bijOn_moduliSpace (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) (β₁ β₀ : Form) {k : ℕ} (hk : 3 ≤ k) :
    BijOn (fun O => ⋃ A ∈ O, sobolevGaugeOrbit c.complement A) (⋃ d, c.moduliSpace β₁ β₀ d)
      (⋃ B₁ ∈ a₁.gaugeClass β₁, ⋃ B₀ ∈ a₀.gaugeClass β₀,
        sobolevGaugeOrbit c.complement '' c.sobolevSolutions B₁ B₀ k) := by
  have hS {A A' : PairPath} := sobolevGaugeOrbit_eq_iff (A := A) (A' := A') c.isOpen_complement
    fun _ _ hx => hx.1
  have hC {A A' : PairPath} := cobordismGaugeOrbit_eq_iff (A := A) (A' := A') c.isOpen_complement
    fun _ _ hx => hx.1
  have key (A : PairPath) : ⋃ A' ∈ cobordismGaugeOrbit c.complement A,
      sobolevGaugeOrbit c.complement A' = sobolevGaugeOrbit c.complement A :=
    (iUnion₂_subset fun A' h =>
      (hS.2 (cobordismGaugeOrbit_subset_sobolevGaugeOrbit _ _ h)).symm.subset).antisymm
        (subset_biUnion_of_mem (u := sobolevGaugeOrbit c.complement) (hC.1 rfl))
  refine ⟨fun O hO => ?_, fun O hO O' hO' e => ?_, fun O hO => ?_⟩
  · obtain ⟨d, B₁, h₁, B₀, h₀, A, rfl, hA, -⟩ := mem_iUnion.1 hO
    refine mem_iUnion₂.2 ⟨B₁, h₁, mem_iUnion₂.2 ⟨B₀, h₀, ?_⟩⟩
    rw [(c.image_sobolevSolutions hs₁ hs₀ ha₁ ha₀ h₁.2.1 h₀.2.1 hk).1]
    exact ⟨A, hA, (key A).symm⟩
  · obtain ⟨d, B₁, h₁, B₀, h₀, A, rfl, hA, -⟩ := mem_iUnion.1 hO
    obtain ⟨d', B₁', h₁', B₀', h₀', A', rfl, hA', -⟩ := mem_iUnion.1 hO'
    exact hC.2 ((hA.mem_sobolevGaugeOrbit_iff hA' h₁.2.1 h₀.2.1 h₁'.2.1 h₀'.2.1).1
      (hS.1 ((key A).symm.trans (e.trans (key A')))))
  · obtain ⟨B₁, h₁, hO⟩ := mem_iUnion₂.1 hO
    obtain ⟨B₀, h₀, hO⟩ := mem_iUnion₂.1 hO
    rw [(c.image_sobolevSolutions hs₁ hs₀ ha₁ ha₀ h₁.2.1 h₀.2.1 hk).1] at hO
    obtain ⟨A, hA, rfl⟩ := hO
    obtain ⟨d, hd⟩ := hA.exists_hasIndex hs₁ hs₀ ha₁ ha₀ h₁.2.1 h₀.2.1
    exact ⟨_, mem_iUnion.2 ⟨d, B₁, h₁, B₀, h₀, A, rfl, hA, hd⟩, key A⟩

end SingularInstanton.CobordismData
