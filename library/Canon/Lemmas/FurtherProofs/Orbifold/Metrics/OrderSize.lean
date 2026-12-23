/-
Covariant derivatives of all orders for two Riemannian metrics on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FieldSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# Covariant derivatives of all orders for two metrics on an orbifold

Let a Riemannian metric be changed on a compact set.  The covariant derivatives of one-forms and of
the values of the deformation operator, up to a given order, for one metric are bounded by those for
the other one.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_orderSize_le_components`: one-forms.
* `FurtherProofs.Orbifold.MetricBundle.exists_orderSize_values_le`: values.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot.MetricBundle (exists_orderSize_withFrame_le orderSize_congr_of_eventuallyEq)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {K : Set X}

/-- Sizes which bound each other over compact sets and agree off a compact set. -/
private theorem exists_forall_le {𝒜 : Type*} {p : 𝒜 → Prop} {P Q : 𝒜 → X → ℝ≥0∞}
    (h : ∀ L : Set (Cover I X), IsCompact L →
      ∃ C : ℝ≥0, ∀ a, p a → ∀ y ∈ L, P a (proj y) ≤ C * Q a (proj y)) (hK : IsCompact K)
    (h' : ∀ a, p a → ∀ x ∉ K, P a x = Q a x) : ∃ C : ℝ≥0, ∀ a, p a → ∀ x, P a x ≤ C * Q a x := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC⟩ := h L hL
  refine ⟨1 + C, fun a ha x => ?_⟩
  rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
  by_cases hx : x ∈ K
  · obtain ⟨y, hy, rfl⟩ := hKL hx
    exact (hC a ha y (interior_subset hy)).trans le_add_self
  · exact (h' a ha x hx).trans_le le_self_add

variable [I.Boundaryless] [T2Space X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (hK : IsCompact K)
include hK

/-- **The covariant derivatives of a one-form** for the first metric are bounded by those for the
second one. -/
theorem exists_orderSize_le_components {n : ℕ} {T : MetricFrame I X n} {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) (m : ℕ) (F : MetricBundle T V) : ∃ C : ℝ≥0, ∀ a,
      F.forms.IsSmooth a → ∀ x,
        F.forms.orderSize m a x ≤ C * (F.stretch G).forms.orderSize m (G.components a) x := by
  have hU : IsOpen (proj ⁻¹' Kᶜ : Set (Cover I X)) :=
    hK.isClosed.isOpen_compl.preimage continuous_proj
  refine exists_forall_le (I := I) (fun L hL => ?_) hK fun a ha x hx => ?_
  · have h1 (a : Cover I X → PiLp 2 fun _ : Fin n => V) :
        (fun y => G.cover.inv.componentMap V y (G.cover.components a y)) = a := by
      simp only [G.cover.inv.componentMap_apply, G.cover.components_inv]
    obtain ⟨C, hC⟩ := exists_orderSize_withFrame_le (T := (T.stretch G).cover) (e := T.cover.frame)
      (he := T.cover.isLocalFrameOn) (F := (F.stretch G).forms.cover) (F' := F.forms.cover)
      (Y := G.cover.inv.componentMap V) (fun a ha => by
        simp only [G.cover.inv.componentMap_apply]
        refine (F.cover.isSmooth_components G.cover).1 ?_
        rwa [G.cover.components_components_inv]) hL m
    refine ⟨C, fun a ha y hy => ?_⟩
    have ha' := (F.isSmooth_components G).2 ha
    rw [ha.orderSize_proj, ha'.orderSize_proj]
    have h2 := hC _ ha' y hy
    rw [G.components_comp_proj] at h2 ⊢
    simp only [h1] at h2
    exact h2
  · have ha' := (F.isSmooth_components G).2 ha
    have hx' : lift x ∈ (proj ⁻¹' Kᶜ : Set (Cover I X)) := by rwa [mem_preimage, proj_lift]
    rw [ha.orderSize_eq, ha'.orderSize_eq]
    have h1 := F.cover.isIdentification_stretch (G := G.cover) hU fun y hy => h _ hy
    refine (orderSize_congr_of_eventuallyEq m ?_).trans
      (h1.forms.orderSize_comp m hx' (InstantonKnot.MetricBundle.isSmooth_iff.1 ha' _))
    filter_upwards [hU.mem_nhds hx'] with y hy
    refine PiLp.ext fun i => ?_
    show a (proj y) i = G.components a (proj y) i
    rw [G.components_apply, h _ hy]
    simp [Matrix.one_apply]

/-- **The covariant derivatives of the values** of the deformation operator for the second metric
are bounded by those for the first one. -/
theorem exists_orderSize_values_le {T : MetricFrame I X 4} {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) (m : ℕ) (F : MetricBundle T V) : ∃ C : ℝ≥0, ∀ b,
      F.values.IsSmooth b → ∀ x,
        (F.stretch G).values.orderSize m b x ≤ C * F.values.orderSize m b x := by
  have hU : IsOpen (proj ⁻¹' Kᶜ : Set (Cover I X)) :=
    hK.isClosed.isOpen_compl.preimage continuous_proj
  refine exists_forall_le (I := I) (fun L hL => ?_) hK fun b hb x hx => ?_
  · obtain ⟨C, hC⟩ := exists_orderSize_withFrame_le (T := T.cover) (e := (T.stretch G).cover.frame)
      (he := (T.stretch G).cover.isLocalFrameOn) (F := F.values.cover)
      (F' := (F.stretch G).values.cover) (Y := fun _ => ContinuousLinearMap.id ℝ _)
      (fun _ hb => hb) hL m
    refine ⟨C, fun b hb y hy => ?_⟩
    rw [hb.orderSize_proj, IsSmooth.orderSize_proj (F := (F.stretch G).values) hb]
    exact hC _ hb y hy
  · have hx' : lift x ∈ (proj ⁻¹' Kᶜ : Set (Cover I X)) := by rwa [mem_preimage, proj_lift]
    rw [hb.orderSize_eq, IsSmooth.orderSize_eq (F := (F.stretch G).values) hb]
    have h1 := F.cover.isIdentification_stretch (G := G.cover) hU fun y hy => h _ hy
    exact (h1.values.orderSize_comp m hx' (InstantonKnot.MetricBundle.isSmooth_iff.1
      (show (F.stretch G).values.IsSmooth b from hb) _)).symm

end FurtherProofs.Orbifold.MetricBundle
