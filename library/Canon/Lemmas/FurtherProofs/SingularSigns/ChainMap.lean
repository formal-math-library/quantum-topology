/-
The map of a cobordism of links commutes with the differentials.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalExists
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CobordismCounts
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularSigns.CoherentNumbers
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# The chain map of a cobordism

The map of a cobordism between two links with an arc commutes with the differentials, if the data
are regular and the surface has no closed component.

## Main results

* `SingularInstanton.CobordismData.exists_hasFieldSigns_mul`: **the numbers of solutions**.
* `SingularInstanton.CobordismData.exists_hasSolutionSigns_of_isTame`: **the signs**.
* `SingularInstanton.CobordismData.isChainHom_of_isTame`: **the chain map**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)

set_option maxSynthPendingDepth 3

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

private local instance : MeasurableSpace (ConeManifold D) := borel _

private local instance : BorelSpace (ConeManifold D) := ⟨rfl⟩

section Numbers

variable {Z : Set (ℝ × ℍ[ℝ])}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {K₁ K₀ : FloerSlice} {R₁ R₀ : Gram} {R : Gram4} {M₁ M₀ : Form} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {j : AlmostComplexStructure Z J₁ J₀} {cls₁ : Form → K₁.Generator}
  {cls₀ : Form → K₀.Generator} {σ₀₁ σ₀₀ : Border PairPath PairPath → ℤ}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}

/-- **The numbers of isolated solutions** over a cobordism commute with the differentials, if
solutions of small dimension have limits without bubbles. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasFieldSigns_mul
    [CompactSpace (OrbifoldSpace.Cover (𝓡 3) K₁.datum.Slice)]
    [CompactSpace (OrbifoldSpace.Cover (𝓡 3) K₀.datum.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => K₁.datum) fun _ : Fin 1 => K₀.datum}
    {r₁ : K₁.datum.Slice → ℍ[ℝ]} {r₀ : K₀.datum.Slice → ℍ[ℝ]} {S₁ : SliceTerm K₁.datum.bundle}
    {S₀ : SliceTerm K₀.datum.bundle}
    {J' : Gram4} (hJ : j.IsOrthogonalPart c J') (hc : c.IsTransverse)
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ K₁.datum.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ K₀.datum.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation K₁.datum.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation K₀.datum.term)
    (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)
    {Q : Family F Unit} (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
    (hQP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
    (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    (hL : Q.HasInnerLimits W univ 4)
    (hK₁ : K₁.IsComplexOf Γ₁.complement a₁.metric R₁ M₁ r₁ a₁.perturbation
      (unitField a₁.metric J₁.toFun) a₁.basepoint cls₁ σ₀₁ σ₁)
    (hK₀ : K₀.IsComplexOf Γ₀.complement a₀.metric R₀ M₀ r₀ a₀.perturbation
      (unitField a₀.metric J₀.toFun) a₀.basepoint cls₀ σ₀₀ σ₀) :
    ∃ (n : Matrix K₁.Generator K₀.Generator ℤ) (ε : Set PairPath → ℤ),
      HasFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀
        (fun β b => (-lineSign) ^ (K₁.degree (cls₁ β)).val * σ₁ β b)
        (fun β b => (-lineSign) ^ (K₀.degree (cls₀ β)).val * σ₀ β b) ε n ∧
      K₁.differential * n = n * K₀.differential := by
  have : Nonempty
      (Sum.elim (fun _ : Fin 1 => K₁.datum) (fun _ : Fin 1 => K₀.datum) (.inl 0)).Slice :=
    inferInstanceAs (Nonempty K₁.datum.Slice)
  obtain ⟨o, ho, hn⟩ := QuaternionBundle.Cobordism.exists_isCoherent_differential_mul
    modelWithCornersSelf_prod (W := W) (P := Q) (by norm_num) hL
    (fun _ => QuaternionBundle.Ends.exists_time_pos_of_isClopen W (.inl 0)) hQW
    fun x => c.isRegularTo hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁ hS₀ hQ hQW hQP hQt x 1
  obtain ⟨D₁, hD₁, hσ₁⟩ := hK₁.exists_isFramedBy
  obtain ⟨D₀, hD₀, hσ₀⟩ := hK₀.exists_isFramedBy
  obtain ⟨e, ε, hε⟩ := c.exists_hasFieldSigns_of_isCoherent hJ hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁
    hS₀ K₁.isMorse K₀.isMorse hK₁.cls_eq hK₀.cls_eq K₁.hasParity_cylinder K₀.hasParity_cylinder
    hD₁.isNormal hD₀.isNormal hσ₁ hσ₀ hQ hQW hQP hQt hL ho
  exact ⟨_, ε, hε, (Matrix.mul_smul _ (e : ℤ) _).trans
    ((congrArg ((e : ℤ) • ·) hn).trans (Matrix.smul_mul (e : ℤ) _ _).symm)⟩

/-- `SingularInstanton.CobordismData.exists_hasFieldSigns_mul` for slices which are those of the
complexes of the ends. -/
private theorem exists_hasSolutionSigns_mul {N₁ N₀ : SliceDatum (𝓡 3)} [ConnectedSpace N₁.Slice]
    [ConnectedSpace N₀.Slice] [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
    [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {r₁ : N₁.Slice → ℍ[ℝ]}
    {r₀ : N₀.Slice → ℍ[ℝ]} {S₁ : SliceTerm N₁.bundle} {S₀ : SliceTerm N₀.bundle}
    {J' : Gram4} (hJ : j.IsOrthogonalPart c J') (hc : c.IsTransverse)
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
    (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)
    {Q : Family F Unit} (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
    (hQP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
    (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    (hL : Q.HasInnerLimits W univ 4)
    {s₁ : K₁.datum.Slice → ℍ[ℝ]} {s₀ : K₀.datum.Slice → ℍ[ℝ]}
    (e₁ : (⟨K₁.datum, s₁⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) = ⟨N₁, r₁⟩)
    (e₀ : (⟨K₀.datum, s₀⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) = ⟨N₀, r₀⟩)
    (hK₁ : K₁.IsComplexOf Γ₁.complement a₁.metric R₁ M₁ s₁ a₁.perturbation
      (unitField a₁.metric J₁.toFun) a₁.basepoint cls₁ σ₀₁ σ₁)
    (hK₀ : K₀.IsComplexOf Γ₀.complement a₀.metric R₀ M₀ s₀ a₀.perturbation
      (unitField a₀.metric J₀.toFun) a₀.basepoint cls₀ σ₀₀ σ₀) :
    ∃ (n : Matrix K₁.Generator K₀.Generator ℤ) (ε : Set PairPath → ℤ),
      HasSolutionSigns c j cls₁ cls₀ (fun β b => (-lineSign) ^ (K₁.degree (cls₁ β)).val * σ₁ β b)
        (fun β b => (-lineSign) ^ (K₀.degree (cls₀ β)).val * σ₀ β b) ε n ∧
      K₁.differential * n = n * K₀.differential := by
  cases e₁
  cases e₀
  obtain ⟨n, ε, h1, h2⟩ := c.exists_hasFieldSigns_mul hJ hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁ hS₀ hQ
    hQW hQP hQt hL hK₁ hK₀
  exact ⟨n, ε, h1.toHasSolutionSigns, h2⟩

end Numbers

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

section Main

variable (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (j : AlmostComplexStructure S J₁ J₀) (hT : IsClosedPart S ∅)
  (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
include hs₁ hs₀ ha₁ ha₀

/-- **Signs** of critical points, base points and isolated solutions, for regular data over a
surface without closed component.  With them the map of the cobordism commutes with the
differentials. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasSolutionSigns_of_isTame
    (hc₁ : (criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation).Nonempty)
    (hc₀ : (criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation).Nonempty) :
    ∃ (C₁ C₀ : Type) (_ : Finite C₁) (_ : Finite C₀) (cls₁ : Form → C₁) (cls₀ : Form → C₀)
      (σ₀₁ σ₀₀ ρ : Border PairPath PairPath → ℤ) (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ)
      (ε : Set PairPath → ℤ) (n : C₁ → C₀ → ℤ),
      IsOriented Γ₁.complement a₁.metric M₁ a₁.perturbation (unitField a₁.metric J₁.toFun)
        a₁.basepoint cls₁ σ₀₁ σ₁ ∧
      IsOriented Γ₀.complement a₀.metric M₀ a₀.perturbation (unitField a₀.metric J₀.toFun)
        a₀.basepoint cls₀ σ₀₀ σ₀ ∧
      HasBaseSigns c j σ₀₁ σ₀₀ ρ ∧ HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε n ∧
      ∀ τ₁ τ₀, IsChainHom (floerDifferential a₁ J₁) (floerDifferential a₀ J₀)
        (cobordismChainMap c j hT hreg τ₁ τ₀) := by
  obtain ⟨J', hJ⟩ := j.exists_isOrthogonalPart c
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨N₁, hN₁', hN₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) ha₁
  obtain ⟨N₀, hN₀', hN₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) ha₀
  obtain ⟨P₁, -, hP₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) hs₁
  obtain ⟨P₀, -, hP₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) hs₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀
    hM₁ hM₀ h₁ h₀ N₁ N₀
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  obtain ⟨K₁, s₁, e₁, hK₁⟩ := h₁'.exists_isComplexOf a₁ hζ₁ hN₁' (h₁'.isTermOf hN₁) J₁
  obtain ⟨K₀, s₀, e₀, hK₀⟩ := h₀'.exists_isComplexOf a₀ hζ₀ hN₀' (h₀'.isTermOf hN₀) J₀
  obtain ⟨cls₁, σ₀₁, σ₁, hK₁⟩ := hK₁ hc₁
  obtain ⟨cls₀, σ₀₀, σ₀, hK₀⟩ := hK₀ hc₀
  have : ConnectedSpace (sliceDatum N₁).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  have : ConnectedSpace (sliceDatum N₀).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  obtain ⟨Q, hQ, hQW, hQP, hQt, -, -⟩ := hF.exists_family h₁' h₀' hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀)
    (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀)
  have hc := hreg c (c.bundles_empty.ge rfl)
  obtain ⟨n, ε, hn, hd⟩ := exists_hasSolutionSigns_mul (c := c) hJ hc hD hF h₁' h₀' hk₁ hk₀
    (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀) (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀) hQ hQW hQP hQt
    (c.hasInnerLimits hc hD hF h₁' h₀' hk₁ hk₀ (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀)
      (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀) hQ hQW hQP hQt
      (hD.meetStrata c.isSurface.1 hT)) e₁ e₀ hK₁ hK₀
  obtain ⟨ρ, hρ⟩ := c.exists_hasBaseSigns_of_isTame hs₁ hs₀ ha₁ ha₀ j hJ
    ⟨hK₁.isOriented.isUnit_base, hK₁.isOriented.hasRelSign_base⟩
    ⟨hK₀.isOriented.isUnit_base, hK₀.isOriented.hasRelSign_base⟩
  obtain ⟨f₁, hf₁, hf₁'⟩ := hK₁.exists_equiv ha₁
  obtain ⟨f₀, hf₀, hf₀'⟩ := hK₀.exists_equiv ha₀
  refine ⟨_, _, inferInstance, inferInstance, _, _, _, _, _, _, _, _, _, hK₁.isOriented,
    hK₀.isOriented, hρ, hn, fun τ₁ τ₀ x => f₀.injective ?_⟩
  have h2 := hn.cobordismChainMap_apply hρ hK₁.isOriented hK₀.isOriented hf₁ hf₀ ha₁ ha₀ hT hreg
    τ₁ τ₀
  rw [hf₀', h2, h2, hf₁', map_zsmul]
  exact congrArg _ (FloerSlice.isChainHom_ofMatrix hd (f₁ x))

/-- **The map of a cobordism** between links with tame auxiliary data commutes with the
differentials, if the data are regular and the surface has no closed component. -/
theorem _root_.SingularInstanton.CobordismData.isChainHom_of_isTame
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) :
    IsChainHom (floerDifferential a₁ J₁) (floerDifferential a₀ J₀)
      (cobordismChainMap c j hT hreg τ₁ τ₀) := by
  by_cases hc₁ : (criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation).Nonempty
  swap
  · have : Subsingleton (FloerChain a₁ J₁) := subsingleton_chain (by rwa [a₁.tame_eq ha₁])
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  by_cases hc₀ : (criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation).Nonempty
  swap
  · have : Subsingleton (FloerChain a₀ J₀) := subsingleton_chain (by rwa [a₀.tame_eq ha₀])
    exact fun x => Subsingleton.elim _ _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    c.exists_hasSolutionSigns_of_isTame hs₁ hs₀ ha₁ ha₀ j hT hreg hc₁ hc₀
  exact h τ₁ τ₀

end Main

/-- `SingularInstanton.CobordismData.isChainHom_of_isTame` for a model connection that is flat near
the surface and the sheet, and an almost complex structure with a given orthogonal part. -/
theorem _root_.SingularInstanton.CobordismData.isChainHom_cobordismChainMap
    (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (_he : ∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ)
    (_hf : ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
      curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0)
    (j : AlmostComplexStructure S J₁ J₀) (hT : IsClosedPart S ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) {J' : Gram4} (_hJ : j.IsOrthogonalPart c J')
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) :
    IsChainHom (floerDifferential a₁ J₁) (floerDifferential a₀ J₀)
      (cobordismChainMap c j hT hreg τ₁ τ₀) :=
  c.isChainHom_of_isTame hs₁ hs₀ ha₁ ha₀ j hT hreg τ₁ τ₀

end FurtherProofs.Orbifold
