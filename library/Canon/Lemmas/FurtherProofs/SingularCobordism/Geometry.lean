/-
Cobordisms of links with arcs without perturbations, and their bundles.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Bundle
import Canon.Lemmas.FurtherProofs.SingularCobordism.Ends

/-!
# Cobordisms without perturbations

The geometry of a cobordism of links with an arc in the three-sphere is a surface and a sheet in
`ℝ × S³`, an orbifold metric and a model connection.  It has a bundle whose ends are the cylinders
over given bundles of the two links.

## Main definitions

* `FurtherProofs.Orbifold.IsCobordismBetween`: the geometry of a cobordism.
* `FurtherProofs.Orbifold.IsGeometry`: flat model connections.

## Main result

* `FurtherProofs.Orbifold.IsCobordismBetween.exists_cobordism`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

variable {n₁ n₀ : ℕ}

/-- **A cobordism without perturbations** from the link with arc `Γ₁` to `Γ₀`: the surface `S`, the
sheet `P`, the metric `G` and the model connection `A`. -/
structure IsCobordismBetween (Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁)
    (Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀) (G₁ G₀ : Gram)
    (M₁ M₀ : Form) (S P : Set (ℝ × ℍ[ℝ])) (G : Gram4) (A : PairPath) : Prop where
  isSurface : IsSurface S
  surface_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S)
    (· = {x | ∃ i θ, x = toQuaternion (Γ₁.link i θ)})
    (· = {x | ∃ i θ, x = toQuaternion (Γ₀.link i θ)})
  isSheet : IsSheet S P
  sheet_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' P)
    (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₁.arcCoe s)})
    (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₀.arcCoe s)})
  isOrbifoldMetricAlong : IsOrbifoldMetricAlong S G
  metric_ends : HoldsAtEnds G
    (fun G => ∀ x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ₁.link i θ)) → G x = productGram (G₁ x))
    (fun G => ∀ x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ₀.link i θ)) → G x = productGram (G₀ x))
  isSingularModelAlong : IsSingularModelAlong S P A
  model_ends : HoldsAtEnds A
    (fun A => ∀ x ∈ Γ₁.complement, A.1 x = 0 ∧ ∀ k, A.2 k x = M₁ k x)
    (fun A => ∀ x ∈ Γ₀.complement, A.1 x = 0 ∧ ∀ k, A.2 k x = M₀ k x)

/-- A cobordism without perturbations whose model connection is flat near the surface and the
sheet. -/
structure IsGeometry (Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁)
    (Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀) (G₁ G₀ : Gram)
    (M₁ M₀ : Form) (S P : Set (ℝ × ℍ[ℝ])) (G : Gram4) (A : PairPath) : Prop extends
    IsCobordismBetween Γ₁ Γ₀ G₁ G₀ M₁ M₀ S P G A where
  exists_equation : ∀ p ∈ P \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn P V ζ
  model_flat : ∀ p ∈ S ∪ P, ∀ᶠ q in 𝓝 p, q.2 ∈ sliceComplement S P q.1 → ∀ k,
    curvatureElectric A q.1 k q.2 = 0 ∧ curvatureForm (A q.1).2 k q.2 = 0

/-- At the times when the surface, the sheet, the metric and the model connection do not depend on
the time they are a collar. -/
theorem IsCollar.of_slices {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun) {g : ConeMetric ζ} {M : Form}
    {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4} {A : PairPath} {s : Set ℝ}
    (hS : ∀ t ∈ s, Prod.mk t ⁻¹' S = {x | ∃ i θ, x = toQuaternion (Γ.link i θ)})
    (hP : ∀ t ∈ s, Prod.mk t ⁻¹' P =
      {x | ∃ r ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe r)})
    (hG : ∀ t ∈ s, ∀ x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ.link i θ)) →
      G t x = productGram (g.gram x))
    (hA : ∀ t ∈ s, ∀ x ∈ Γ.complement, (A t).1 x = 0 ∧ ∀ k, (A t).2 k x = M k x) :
    IsCollar s S (sliceComplement S P) G A (fun t x => orthonormalMatrix (G t x)) g Γ.complement M
      g.frameMatrix where
  mem_iff {t x} ht hx := by
    rw [hζ.2.1 x hx]
    exact Set.ext_iff.1 (hS t ht) x
  gram_eq {t x} ht hx hζx := hG t ht x hx fun i θ h => hζx ((hζ.2.1 x hx).2 ⟨i, θ, h⟩)
  slice_eq {t} ht := by
    ext x
    have h1 : (t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ.link i θ) := Set.ext_iff.1 (hS t ht) x
    have h2 : (t, x) ∈ P ↔ ∃ r ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe r) :=
      Set.ext_iff.1 (hP t ht) x
    rw [sliceComplement, mem_ofPred_eq, h1, h2, ← not_or]
    rfl
  component_eq {t x} μ ht hx := by
    refine Fin.cases ?_ (fun k => ?_) μ
    · exact (hA t ht x hx).1
    · exact (hA t ht x hx).2 k
  frame_eq {t x} ht hx := by
    rw [hG t ht x hx.1 fun i θ h => hx.2 (.inl ⟨i, θ, h⟩), orthonormalMatrix_productGram]
    rfl

variable {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {S P : Set (ℝ × ℍ[ℝ])}
  {G : Gram4} {A : PairPath} {ζ₁ ζ₀ : SimpleFunction} {g₁ : ConeMetric ζ₁} {g₀ : ConeMetric ζ₀}
  {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ₁) 3} {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3}
  {F₁ : QuaternionBundle T₁} {F₀ : QuaternionBundle T₀}

/-- The data of a cobordism without the perturbations. -/
theorem _root_.SingularInstanton.CobordismData.isCobordismBetween {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} (c : CobordismData S a₁ a₀) {G₁ G₀ : Gram} (e₁ : G₁ = a₁.metric)
    (e₀ : G₀ = a₀.metric) :
    IsCobordismBetween Γ₁ Γ₀ G₁ G₀ M₁ M₀ S c.sheet c.metric c.model := by
  subst e₁ e₀
  exact ⟨c.isSurface, c.surface_ends, c.isSheet, c.sheet_ends, c.isOrbifoldMetricAlong,
    c.metric_ends, c.isSingularModelAlong, c.model_ends⟩

/-- **The bundle of a cobordism with given slices at its ends.** -/
theorem IsCobordismBetween.exists_cobordism
    (h : IsCobordismBetween Γ₁ Γ₀ g₁.gram g₀.gram M₁ M₀ S P G A)
    (hζ₁ : IsDefiningFunction Γ₁ ζ₁.toFun) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    (hM₁ : IsSingularModel Γ₁ M₁) (hM₀ : IsSingularModel Γ₀ M₀)
    (h₁ : IsSphere Γ₁.complement g₁.gram M₁ g₁.frameMatrix F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ g₀.frameMatrix F₀ fun x => x.1)
    (N₁ : letI := borel (ConeSphere ζ₁); haveI : BorelSpace (ConeSphere ζ₁) := ⟨rfl⟩; SliceTerm F₁)
    (N₀ : letI := borel (ConeSphere ζ₀); haveI : BorelSpace (ConeSphere ζ₀) := ⟨rfl⟩;
      SliceTerm F₀) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (R : Gram4)
      (Z : F.Cobordism (fun _ : Fin 1 => sliceDatum N₁) fun _ : Fin 1 => sliceDatum N₀),
      IsStructureOf D S G ∧ IsCobordism (sliceComplement S P) G A R F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      (∀ p : ℝ × ConeSphere ζ₁, p.1 < 0 →
        (Z.endAt (.inl 0)).map p = (p.1, (toConeSphere ζ₁).symm p.2)) ∧
      ∀ p : ℝ × ConeSphere ζ₀, 0 < p.1 →
        (Z.endAt (.inr 0)).map p = (1 + p.1, (toConeSphere ζ₀).symm p.2) := by
  obtain ⟨D, hD⟩ := h.isOrbifoldMetricAlong.exists_isStructureOf
  obtain ⟨T, F, hF⟩ := hD.exists_quaternionBundle h.isSheet h.isSingularModelAlong
    h.isOrbifoldMetricAlong.isCobordismFrame
  obtain ⟨T', F', Z, hF', hZ₁, hZ₀⟩ := hF.exists_cobordism zero_lt_one N₁ N₀ hD hζ₁ hζ₀ hM₁ hM₀
    h₁ h₀ (.of_slices hζ₁ (fun t ht => h.surface_ends.1 t (le_of_lt ht))
      (fun t ht => h.sheet_ends.1 t (le_of_lt ht)) (fun t ht => h.metric_ends.1 t (le_of_lt ht))
      fun t ht => h.model_ends.1 t (le_of_lt ht))
    (.of_slices hζ₀ (fun t ht => h.surface_ends.2 t (le_of_lt ht))
      (fun t ht => h.sheet_ends.2 t (le_of_lt ht)) (fun t ht => h.metric_ends.2 t (le_of_lt ht))
      fun t ht => h.model_ends.2 t (le_of_lt ht))
  exact ⟨D, T', F', _, Z, hD, hF', fun p hp => (hZ₁ p hp).trans (by rw [zero_add]), hZ₀⟩

/-- The orbifold of a cobordism is connected. -/
instance {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    ConnectedSpace (ConeManifold D) := by
  have h1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere h1 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    SigmaCompactSpace (ConeManifold D) :=
  inferInstanceAs (SigmaCompactSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

end FurtherProofs.Orbifold
