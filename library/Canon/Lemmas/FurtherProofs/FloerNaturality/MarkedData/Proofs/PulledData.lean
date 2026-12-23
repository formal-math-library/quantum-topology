/-
All data over a marked surface are carried along from the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedMulti

/-!
# Pulled back data

A marked surface carries the data of a diagram, or of a multi-diagram, to data with its complex
structure.  All data there arise in this way: those of the inverse marking are carried back to
them.

## Main results

* `FurtherProofs.FloerNaturality.exists_markedData_isPath_iff`: the paths of data of a diagram on
  a marked surface are those of carried data.
* `FurtherProofs.FloerNaturality.exists_markedMultiData_eq`: data of a multi-diagram on a marked
  surface are carried data.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

section Inverse

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The surface itself as a marked surface of a surface marked by it. -/
def inverseMarking (X : MarkedSurface S) : MarkedSurface X.Carrier where
  Carrier := S
  map := X.map.symm
  isOrientationPreservingOn := MOV.isOrientationPreservingOn_symm X.isOrientationPreservingOn

/-- A map composed with the marking and its inverse. -/
theorem inverseMarking_comp (X : MarkedSurface S) {T : Type*} (c : T → S) :
    (inverseMarking X).map ∘ X.map ∘ c = c :=
  funext fun t => X.map.symm_apply_apply (c t)

end Inverse

section Diagram

variable {D : PointedDiagram} (X : MarkedSurface D.Surface) (A' : AnalyticData (markedDiagram D X))

/-- Data on a marked surface, carried back to the surface. -/
def pulledData : AnalyticData D :=
  have hl : (fun i => (inverseMarking X).map ∘ X.map ∘ D.lower i) = D.lower :=
    funext fun i => inverseMarking_comp X (D.lower i)
  have hu : (fun i => (inverseMarking X).map ∘ X.map ∘ D.upper i) = D.upper :=
    funext fun i => inverseMarking_comp X (D.upper i)
  have hw : (inverseMarking X).map ∘ X.map ∘ D.w = D.w := inverseMarking_comp X D.w
  let A := markedData (D := markedDiagram D X) (inverseMarking X) A'
  { marked := A.marked
    nearDiagonal := A.nearDiagonal
    metric := A.metric
    isData := hl ▸ hu ▸ A.isData
    meetsEveryRegion := hl ▸ hu ▸ A.meetsEveryRegion
    disjoint_closure := hl ▸ hu ▸ A.disjoint_closure
    w_mem := hw ▸ A.w_mem }

/-- Carrying the open set back and forth changes nothing. -/
theorem nearDiagonal_pulledData :
    (markedData X (pulledData X A')).nearDiagonal = A'.nearDiagonal := by
  rw [nearDiagonal_markedData]
  refine (congrArg _ (nearDiagonal_markedData (D := markedDiagram D X) (inverseMarking X)
    A')).trans ?_
  exact (symmetricHomeomorph X.map).toEquiv.image_symm_image _

/-- The area form of the data on the marked surface is the image of that of the data carried
back. -/
theorem inner_metric_pulledData (x : D.Surface) (v w : ℂ) :
    A'.metric.inner (X.map x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w) =
      (pulledData X A').metric.inner x (Complex.I * v) w := by
  have hinv : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (inverseMarking X).map (X.map x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x u)) = u :=
    HeegaardFloer.ModuliTransport.mfderiv_mfderiv_symm X.map.symm x
  have hpoint : ∀ y : D.Surface, y = x → ∀ a b : ℂ, (pulledData X A').metric.inner y a b =
      (pulledData X A').metric.inner x a b := by
    rintro _ rfl _ _
    rfl
  have h := metric_markedData (D := markedDiagram D X) (inverseMarking X) A' (X.map x)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w)
  rw [hinv, hinv] at h
  exact h.symm.trans (hpoint _ (X.map.symm_apply_apply x) _ _)

/-- Data on a marked surface have the paths of the data carried back. -/
theorem isPath_markedData_pulledData {J : (markedDiagram D X).target.Path D.d} :
    (markedData X (pulledData X A')).IsPath J ↔ A'.IsPath J := by
  show IsNearlySymmetricPathFor _ (markedData X (pulledData X A')).nearDiagonal
    (markedData X (pulledData X A')).metric J ↔ _
  rw [nearDiagonal_pulledData, ← eq_metric_markedData (inner_metric_pulledData X A')]

/-- The paths of data on a marked surface are those of carried data. -/
theorem exists_markedData_isPath_iff :
    ∃ A : AnalyticData D, ∀ J, (markedData X A).IsPath J ↔ A'.IsPath J :=
  ⟨pulledData X A', fun _ => isPath_markedData_pulledData X A'⟩

end Diagram

/-- **Data of a multi-diagram on a marked surface are carried data.** -/
theorem exists_markedMultiData_eq {N : ℕ} {M : MultiDiagram N} (X : MarkedSurface M.Surface)
    (Δ' : MultiAnalyticData (markedMulti M X)) :
    ∃ Δ : MultiAnalyticData M, markedMultiData X Δ = Δ' := by
  have hc : (fun i c => (inverseMarking X).map ∘ X.map ∘ M.curve i c) = M.curve :=
    funext₂ fun i c => inverseMarking_comp X (M.curve i c)
  have hw : (inverseMarking X).map ∘ X.map ∘ M.w = M.w := inverseMarking_comp X M.w
  let Δ₀ := markedMultiData (M := markedMulti M X) (inverseMarking X) Δ'
  let Δ : MultiAnalyticData M :=
    { marked := Δ₀.marked
      nearDiagonal := Δ₀.nearDiagonal
      metric := Δ₀.metric
      exists_isNearlySymmetric := hc ▸ Δ₀.exists_isNearlySymmetric
      meetsEveryRegion := hc ▸ Δ₀.meetsEveryRegion
      w_mem := hw ▸ Δ₀.w_mem
      disjoint_closure := hc ▸ Δ₀.disjoint_closure }
  have h1 : (markedMultiData X Δ).marked = Δ'.marked := X.map.toEquiv.image_symm_image _
  have h2 : (markedMultiData X Δ).nearDiagonal = Δ'.nearDiagonal :=
    (symmetricHomeomorph X.map).toEquiv.image_symm_image _
  have h3 : (markedMultiData X Δ).metric = Δ'.metric :=
    (eq_metric_markedData (A := Δ.pairData _ _ (zero_ne_one_index M))
      (inner_metric_pulledData (D := M.pair _ _ (zero_ne_one_index M)) X
        (Δ'.pairData _ _ (zero_ne_one_index M)))).symm
  refine ⟨Δ, ?_⟩
  generalize markedMultiData X Δ = Δ₁ at h1 h2 h3
  obtain ⟨_, _, _, _, _, _, _⟩ := Δ₁
  obtain ⟨_, _, _, _, _, _, _⟩ := Δ'
  obtain rfl := h1
  obtain rfl := h2
  obtain rfl := h3
  rfl

end FurtherProofs.FloerNaturality
