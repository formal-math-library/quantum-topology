/-
Isolated points of a family of one piece are isolated solutions over a cobordism of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularCobordism.MetricSurface
import Canon.Lemmas.FurtherProofs.SingularCobordism.Transverse
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyRegular
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits

/-!
# Families of one piece

At each solution over a cobordism of links with an arc all square integrable functions are values of
the linearised equation with gauge fixing.  So this equation is onto if its self-dual part is onto.
Hence the regular solutions over a family of one piece are regular over the cobordism, and isolated
points are isolated solutions.

## Main results

* `SingularInstanton.CobordismData.IsInstanton.surjOn_of_forall_exists`: **the self-dual part**
  decides whether the linearised equation is onto.
* `SingularInstanton.TranslationFamily.IsSolution.isInstanton`: **solutions**.
* `SingularInstanton.TranslationFamily.IsRegular.surjOn_of_isTame`: **regular solutions**, and
  isolated ones.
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
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} [T2Space X] [ConnectedSpace X] {κ : Type*} [Fintype κ]
  [Nonempty κ] {N : κ → SliceDatum (𝓡 3)} [∀ k, Nonempty (N k).Slice] {ς c : κ → ℝ} {W : F.Ends N ς}

/-- **The self-dual part decides** whether the linearised equation at a solution is onto.  Then the
index is not negative, and for index zero it is a bijection. -/
theorem IsCobordism.surjOn_of_forall_exists (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) (hN : ∀ k, (N k).term.IsRegular) {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W) {P : ℝ → Form → Form}
    (hP : IsPathTermOf F V R A₀ r P (Q.term ()))
    (hQt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    {A : PairPath} {a : X → FormSpace} (ha : (Q.problem fun _ _ => ()).IsSolution ((), a))
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {x : ∀ k, (N k).CriticalClass} (hx : a ∈ W.withLimits x)
    (hs : ∀ w ∈ (cobordismSpaces V G).values 0,
      ∃ u ∈ (cobordismSpaces V G).domain (cobordismOperator V G P A) 0, ∀ᵐ p ∂cylinderMeasure,
        ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0 u p).2 = (w p).2) :
    SurjOn ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0)
        ((cobordismSpaces V G).domain (cobordismOperator V G P A) 0)
        ((cobordismSpaces V G).values 0) ∧
      ∀ d, HasIndex V G P A d → 0 ≤ d ∧
        (d = 0 → BijOn ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0)
          ((cobordismSpaces V G).domain (cobordismOperator V G P A) 0)
          ((cobordismSpaces V G).values 0)) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator hC hQ hQt ha.isField
  have h1 := h.isReadAs_operator hC hQ hP ha.isField hA
  rw [e] at h1
  have hO := 𝒮.isOperator h hr hB h1
  rw [← e] at hO
  have hR := hO.realises 0
  rw [QuaternionBundle.withWeight_zero hr.isExponent] at hR
  have hl (x : X) : (Q.metric ()).toFun x = 1 := by rw [hQ]; rfl
  have hF := QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hQW hN (l := ())
    (fun x => by rw [hQ]; exact .one) ha.isField hx
  suffices h2 : Function.Surjective (Q.operator () a) by
    refine ⟨hO.surjOn h2, fun d hd => ?_⟩
    have h3 := (LinearMap.index_of_surjective h2).symm.trans ((hO.hasIndex_iff hF).1 hd)
    refine ⟨h3 ▸ Nat.cast_nonneg _, fun h4 => (hO.bijOn_iff hF).2 ?_⟩
    have := hF.finite_ker
    exact ⟨.ofBijective _ (Submodule.finrank_eq_zero.1 (mod_cast h3.trans h4))
      (LinearMap.range_eq_top.2 h2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  refine fun y => (𝒮.realisation 0).denseRange_tgt.induction_on
    (p := fun y => y ∈ range (Q.operator () a)) y hF.closedComplemented_range.isClosed fun f => ?_
  obtain ⟨u, hu, huf⟩ := hs f ((𝒮.coe_values 0).subset f.2)
  rw [hO.domain_eq] at hu
  set w := (cobordismSpaces V G).extend (cobordismOperator V G P A) 0 u
  have h3 : ∀ᵐ p ∂cylinderMeasure, ((f - w : SectionClass) p).2 = 0 := by
    filter_upwards [huf, AEEqFun.coeFn_sub (f : SectionClass) w] with p h4 h5
    rw [h5, Pi.sub_apply, Prod.snd_sub, h4, sub_self]
  obtain ⟨J, hJ⟩ := Family.exists_operator_eq_of_scalarPart hQW hl hN ha hx
    (y := (𝒮.realisation 0).tgt (f - ⟨_, hR.mapsTo ⟨u, hu⟩⟩)) <| by
      filter_upwards [𝒮.toForm_tgt 0 (f - ⟨_, hR.mapsTo ⟨u, hu⟩⟩),
        h.isVolume.quasiMeasurePreserving.ae h3] with x h4 h5
      rw [h4, map_smul]
      exact congrArg _ (scalarPart_readValue fun a => congrFun h5 a)
  refine ⟨J + (𝒮.realisation 0).emb ⟨u, hu⟩, ?_⟩
  rw [map_add, hJ, hR.comm, ← map_add]
  exact congrArg _ (by abel)

end Operators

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

section Tame

variable (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀

/-- **The self-dual part decides** whether the linearised equation at a solution over a cobordism
between tame auxiliary data is onto.  Then the index is not negative, and for index zero the
solution is isolated. -/
theorem _root_.SingularInstanton.CobordismData.IsInstanton.surjOn_of_forall_exists
    (hA : c.IsInstanton β₁ β₀ A)
    (hs : ∀ w ∈ (cobordismSpaces c.complement c.metric).values 0,
      ∃ u ∈ (cobordismSpaces c.complement c.metric).domain
          (cobordismOperator c.complement c.metric c.perturbation A) 0,
        ∀ᵐ p ∂cylinderMeasure, ((cobordismSpaces c.complement c.metric).extend
          (cobordismOperator c.complement c.metric c.perturbation A) 0 u p).2 = (w p).2) :
    SurjOn ((cobordismSpaces c.complement c.metric).extend
        (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).domain
          (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).values 0) ∧
      ∀ d, HasIndex c.complement c.metric c.perturbation A d → 0 ≤ d ∧ (d = 0 →
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) := by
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
  obtain ⟨B, -, hB, -⟩ := Q.exists_perturbation ()
  obtain ⟨a, ha, hAa, hs', X₁, X₀, -, -, hx⟩ :=
    hA.exists_isSolution hD hF h₁' h₀' hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
  have hs' := hs' _ hQP (hB ▸ B.isSmooth ha.1)
  have hz : (Q.problem fun _ _ => ()).IsSolution ((), a) := by
    refine ⟨ha, funext fun x => ?_, rfl⟩
    rw [← hB] at hs'
    refine Eq.trans ?_ (congrFun (Perturbation.isSolution_iff.1 hs').2 x)
    show F.theory.equation (Q.metric ()) a x + Q.term () a x = _
    rw [QuaternionBundle.equation_of_eq_one (fun x => by rw [hQ]; rfl) (ha.1.1.isSmoothAt x), ← hB]
    rfl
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
  have h := hF.surjOn_of_forall_exists (hF.isClock hk₁ hk₀) hN hQ hQW hQP hQt hz hAa
    (QuaternionBundle.Ends.near_subset Z _ hx) hs
  exact h.imp_right fun h d hd => (h d hd).imp_right fun h h0 => ⟨hA.2, h h0⟩

end Tame

section Family

open TranslationFamily

variable {n : ℕ} {i : Fin n} {hI : ({i} : Finset (Fin n)).Nonempty}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {A₀ : (Fin n → ℝ) → PairPath} {χ : Fin n → ℍ[ℝ] → ℝ}
  {τ : parameterSpace {i}}

/-- The only normalised translation of one piece is zero. -/
private theorem coe_eq_zero (τ : parameterSpace {i}) : (τ : Fin n → ℝ) = 0 := by
  have h := τ.2.2
  rw [Finset.sum_eq_single i (fun j _ hj => τ.2.1 j (by simpa using hj)) (by simp)] at h
  funext j
  by_cases hj : j = i
  · exact hj ▸ h
  · exact τ.2.1 j (by simpa using hj)

/-- **Solutions over a family of one piece** are solutions over the cobordism with the same data. -/
theorem _root_.SingularInstanton.TranslationFamily.IsSolution.isInstanton
    (h : IsSolution {i} hI W G P A₀ a₁ a₀ τ β₁ β₀ A) (hW : W τ = c.complement)
    (hG : G τ = c.metric) (hP : P τ = c.perturbation) (hA₀ : A₀ τ = c.model) :
    c.IsInstanton β₁ β₀ A := by
  obtain ⟨⟨T, -, ⟨-, -, -, -, ⟨hT, -, -, hm⟩, -⟩, hu⟩, -, hd, he⟩ := h
  have hr : TranslationFamily.reference {i} hI A₀ τ M₁ M₀ β₁ β₀ =
      SingularInstanton.reference c.model M₁ M₀ β₁ β₀ := by
    funext t
    simp [TranslationFamily.reference, SingularInstanton.reference, lower, upper, coe_eq_zero τ,
      ← hA₀]
  rw [hG] at hm
  rw [hr, hW, hG, hP, hA₀] at hd
  rw [(hm.subset c.isOrbifoldMetricAlong hT.1).antisymm
    (c.isOrbifoldMetricAlong.subset hm c.isSurface.1), hW, hG, hA₀] at hu
  rw [hW, hG, hP] at he
  exact ⟨hu, hd, he⟩

/-- **Regular solutions over a family of one piece**: over the cobordism with the same data, between
tame auxiliary data, the linearised equation is onto.  So the dimension is not negative, and
isolated points are isolated solutions. -/
theorem _root_.SingularInstanton.TranslationFamily.IsRegular.surjOn_of_isTame
    (h : IsRegular {i} hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A) (hW : W τ = c.complement)
    (hG : G τ = c.metric) (hP : P τ = c.perturbation) (hA₀ : A₀ τ = c.model)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    SurjOn ((cobordismSpaces c.complement c.metric).extend
        (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).domain
          (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).values 0) ∧
      ∀ d, HasDimension {i} W G P τ A d → 0 ≤ d ∧ (d = 0 →
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) := by
  have h1 := h.2.2.2.2
  rw [hW, hG, hP] at h1
  refine ((h.2.1.isInstanton hW hG hP hA₀).surjOn_of_forall_exists hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀
    fun w hw => ?_).imp_right fun h2 d hd => h2 d ?_
  · obtain ⟨u, hu, v, huv⟩ := h1 w hw
    refine ⟨u, hu, huv.mono fun p hp => hp ▸ ?_⟩
    have hv : v = 0 := Subtype.ext (coe_eq_zero v)
    have h2 : (valueAt (variationField {i} W G P χ τ A v) p).2 = 0 := funext fun k => by
      simp [hv, valueAt, variationField, SingularInstanton.restrict]
    rw [h2, add_zero]
  · have : Subsingleton (parameterSpace {i}) :=
      ⟨fun v w => Subtype.ext ((coe_eq_zero v).trans (coe_eq_zero w).symm)⟩
    rw [HasDimension, Module.finrank_zero_of_subsingleton, hW, hG, hP] at hd
    simpa using hd

/-- `SingularInstanton.TranslationFamily.IsRegular.surjOn_of_isTame` for a model connection that is
flat near the surface and the sheet. -/
theorem _root_.SingularInstanton.TranslationFamily.IsRegular.surjOn
    (h : IsRegular {i} hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A) (hW : W τ = c.complement)
    (hG : G τ = c.metric) (hP : P τ = c.perturbation) (hA₀ : A₀ τ = c.model)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (_he : ∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ)
    (_hf : ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
      curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    SurjOn ((cobordismSpaces c.complement c.metric).extend
        (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).domain
          (cobordismOperator c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).values 0) ∧
      ∀ d, HasDimension {i} W G P τ A d → 0 ≤ d ∧ (d = 0 →
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) :=
  h.surjOn_of_isTame hW hG hP hA₀ hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀

end Family

end FurtherProofs.Orbifold
