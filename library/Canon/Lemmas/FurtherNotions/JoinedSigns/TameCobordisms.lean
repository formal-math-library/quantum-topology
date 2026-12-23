/-
The signs of solutions over a cobordism of links with an arc with tame auxiliary data.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.CobordismSigns
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm

/-!
# Signs of solutions between links with tame auxiliary data

An isolated solution over a cobordism between links with tame auxiliary data has exactly one sign,
for an I-orientation of the cobordism and orientations of its limits.  The surface need not be
orientable.  An almost complex structure gives the same sign.

## Main results

* `SingularInstanton.CobordismData.exists_isReadOver`: **tame data** are read over an orbifold.
* `SingularInstanton.CobordismData.existsUnique_isCobordismSign_of_isTame`: **the sign of an
  isolated solution.**
* `SingularInstanton.CobordismData.hasProductSigns_of_isTame`: the sign for an almost complex
  structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold
open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])} {β₁ β₀ : Form} {A : PairPath} {μ : Set (Border PairPath PairPath)}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

variable (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hs₁ hs₀ ha₁ ha₀

/-- **A cobordism between links with tame auxiliary data** is read over an orbifold. -/
theorem exists_isReadOver (J₁ : TangentField Γ₁.link) (J₀ : TangentField Γ₀.link) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (_ : MeasurableSpace (ConeManifold D))
      (_ : BorelSpace (ConeManifold D)) (N₁ N₀ : SliceDatum (𝓡 3))
      (_ : CompactSpace (Cover (𝓡 3) N₁.Slice)) (_ : CompactSpace (Cover (𝓡 3) N₀.Slice))
      (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (R : Gram4) (R₁ R₀ : Gram)
      (r₁ : N₁.Slice → ℍ[ℝ]) (r₀ : N₀.Slice → ℍ[ℝ]) (v₁ : N₁.UnitForm) (v₀ : N₀.UnitForm)
      (𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric)
      (𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric) (Q : Family F Unit),
        c.IsReadOver J₁ J₀ W R R₁ R₀ r₁ r₀ v₁ v₀ 𝒮₁ 𝒮₀ Q := by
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
  borelize (ConeManifold D)
  have k₁ : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix (sliceDatum N₁).bundle
      fun x : ConeSphere hζ₁.simpleFunction => x.1 := h₁'
  have k₀ : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix (sliceDatum N₀).bundle
      fun x : ConeSphere hζ₀.simpleFunction => x.1 := h₀'
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  obtain ⟨v₁, hv₁⟩ := h₁'.exists_unitForm (N := N₁) hζ₁ J₁
  obtain ⟨v₀, hv₀⟩ := h₀'.exists_unitForm (N := N₀) hζ₀ J₀
  obtain ⟨𝒮₁, h𝒮₁⟩ := k₁.exists_weightedSpaces
  obtain ⟨𝒮₀, h𝒮₀⟩ := k₀.exists_weightedSpaces
  obtain ⟨Q, hQ, hQc, hQp, hQt, -⟩ := hF.exists_family k₁ k₀ hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀)
    (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀)
  exact ⟨D, T, F, _, ‹_›, sliceDatum N₁, sliceDatum N₀, inferInstance, inferInstance, Z, R, _, _, _,
    _, v₁, v₀, 𝒮₁, 𝒮₀, Q, hD, hF, ⟨k₁, h₁'.isTermOf hN₁, hv₁, h𝒮₁⟩,
      ⟨k₀, h₀'.isTermOf hN₀, hv₀, h𝒮₀⟩, hk₁, hk₀, hQ, hQc, hQp, hQt⟩

/-- **The sign of an isolated solution** over a cobordism between links with tame auxiliary data
exists and is unique, for an I-orientation of the cobordism and orientations of the limits. -/
theorem existsUnique_isCobordismSign_of_isTame
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A)
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A)
    (hμ : μ ∈ c.orientations)
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀) :
    ∃! σ, IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  obtain ⟨σ, h1, h2⟩ := (h.joinedSigns hβ₁ hβ₀ hA hA' hμ ho₁ ho₀).1
  exact ⟨σ, ⟨⟨hβ₁, hβ₀⟩, ⟨hA, hA'⟩, hμ, ho₁, ho₀, h1⟩, fun σ' h => h2 σ' h.2.2.2.2.2⟩

/-- `SingularInstanton.CobordismData.existsUnique_isCobordismSign_of_isTame` for a model connection
that is flat near the surface and the sheet. -/
theorem existsUnique_isCobordismSign
    (_he : ∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ)
    (_hf : ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
      curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A)
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A)
    (hμ : μ ∈ c.orientations)
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀) :
    ∃! σ, IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ :=
  c.existsUnique_isCobordismSign_of_isTame hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ hA hA' hμ ho₁ ho₀

/-- **The signs of solutions for an almost complex structure** are products. -/
theorem hasProductSigns_of_isTame {j : AlmostComplexStructure S J₁ J₀} {J : Gram4}
    (hJ : j.IsOrthogonalPart c J) : HasProductSigns c j := by
  obtain ⟨D, _, F, _, _, _, _, _, _, W, R, _, _, _, _, v₁, v₀, _, _, _, h⟩ :=
    c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  obtain ⟨w, hw, hwv, -⟩ := h.isStructureOf.exists_twoForm h.isCobordism (fun t x hx => hx.2.1)
    hJ.toIsOrbifoldComplex hJ.isometry zero_le_one h.isReadAt_incoming h.isReadAt_outgoing
    (fun t ht x hx => c.metric_of_nonpos ht.le hx) (fun t ht x hx => c.metric_of_one_le ht.le hx)
    h.incoming.toFun_eq h.outgoing.toFun_eq
    (fun t ht x hx u => hJ.ends₁ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
    (fun t ht x hx u => hJ.ends₀ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
  have h1 {A : PairPath} {o o₁ o₀ : Set (Border PairPath PairPath)} {s : ℤ} :
      c.HasProductSign j A o o₁ o₀ s ↔ SingularInstanton.HasProductSign c.complement c.metric
        c.perturbation J A o o₁ o₀ s :=
    forall₂_congr fun b _ => forall₂_congr fun b₁ _ => forall₂_congr fun b₀ _ =>
      hJ.hasTransportSign_iff
  intro _ _ _ _ _ _ _
  simp only [h1]
  refine and_congr_right fun hβ => and_congr_right fun hA => and_congr_right fun hμ =>
    and_congr_right fun ho₁ => and_congr_right fun ho₀ => ?_
  exact (h.joinedSigns hβ.1 hβ.2 hA.1 hA.2 hμ ho₁ ho₀).2 hw hwv

end SingularInstanton.CobordismData
