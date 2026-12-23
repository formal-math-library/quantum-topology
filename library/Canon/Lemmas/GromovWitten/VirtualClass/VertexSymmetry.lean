/-
New labels and roots of unity carry the vectors of the charts at the vertices to each other.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.StableSymmetry
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel

/-!
# Symmetries of the charts at the vertices

The poles of a polar map can get new labels, and its root vectors can be multiplied by roots of
unity.  On the vectors of the charts these are continuous maps.

## Main definitions

* `GromovWitten.VertexModel.HasSymmetry`: new labels and factors are a continuous map of vectors.

## Main results

* `GromovWitten.VertexModel.HasSymmetry.reindex`
* `GromovWitten.VertexModel.hasSymmetry_stable`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- Polar maps with equal new labels are equal. -/
theorem PolarMap.relabel_congr {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} (P : PolarMap μ)
    {σ τ : Fin n ≃ Fin n'} (h : σ = τ) (hσ : ∀ i, μ' (σ i) = μ i) (hτ : ∀ i, μ' (τ i) = μ i) :
    P.relabel hσ = P.relabel hτ := by
  subst h
  rfl

namespace VertexModel

variable {g g' n n' m r r' k k' : ℕ} {μ : Fin k → ℕ} {μ' : Fin k' → ℕ}

/-- A continuous map of the vectors **carries their polar maps** to those with the new labels `σ` of
the poles and the root vectors multiplied by the numbers `ζ`. -/
def HasSymmetry (X : VertexModel g n m r μ) (X' : VertexModel g' n' m r' μ') {σ : Fin k ≃ Fin k'}
    (hσ : ∀ i, μ' (σ i) = μ i) (ζ : Fin k → ℂ) : Prop :=
  ∃ h : C(X.bundle.Total, X'.bundle.Total), ∀ {x P t}, X.IsMap x P t →
    X'.IsMap (h x) (P.relabel hσ) fun i => ζ (σ.symm i) * t (σ.symm i)

/-- Symmetries of charts with other labels of the poles. -/
theorem HasSymmetry.reindex {X : VertexModel g n m r μ} {X' : VertexModel g' n' m r' μ'} {l l' : ℕ}
    {ν : Fin l → ℕ} {ν' : Fin l' → ℕ} {τ : Fin l ≃ Fin k} {τ' : Fin l' ≃ Fin k'}
    (hτ : ∀ i, μ (τ i) = ν i) (hτ' : ∀ i, μ' (τ' i) = ν' i) {σ : Fin l ≃ Fin l'}
    (hσ : ∀ i, ν' (σ i) = ν i) {ζ : Fin l → ℂ}
    (h : X.HasSymmetry X' (σ := (τ.symm.trans σ).trans τ') (fun i => by simp [hτ', hσ, ← hτ])
      (ζ ∘ τ.symm)) : (X.reindex τ hτ).HasSymmetry (X'.reindex τ' hτ') hσ ζ := by
  obtain ⟨h, hh⟩ := h
  refine ⟨h, fun {x P t} hx => (congrArg₂ (X'.IsMap (h x)) ?_ ?_).mp (hh hx)⟩
  · exact P.relabel_congr (σ := τ.trans ((τ.symm.trans σ).trans τ')) (τ := σ.trans τ')
      (by ext; simp) (fun i => by simp [hτ', hσ]) fun i => by simp [hτ', hσ]
  · ext i
    simp

/-- **The symmetries of stable vertices**, for coordinates at the marks that do not depend on the
labels. -/
theorem hasSymmetry_stable {Z : ∀ g n, ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
    (hZ : ∀ g n (σ : Equiv.Perm (Fin n)) C i, Z g n (relabelMarks σ C) (σ i) = Z g n C i)
    {μ k : Fin n → ℕ} {μ' k' : Fin n' → ℕ} {N N' : ℕ} (hg₀ : g = g') {hg hg'}
    {hz : IsMarkCoordinates (N + 1) (Z g n)} {hz' : IsMarkCoordinates (N' + 1) (Z g' n')}
    {hN hN' hμ hμ'} {hm hm' : 0 < m} {hk : ∀ i, k i * μ i = m} {hk' : ∀ i, k' i * μ' i = m}
    {hr : r + 2 = 2 * g + n + ∑ i, μ i} {hr' : r' + 2 = 2 * g' + n' + ∑ i, μ' i}
    {σ : Fin n ≃ Fin n'} (hσ : ∀ i, μ' (σ i) = μ i) {ζ : Fin n → Circle}
    (hζ : ∀ i, ζ i ^ μ i = 1) : (stable hg hz hN hμ hm hk hr).HasSymmetry
      (stable hg' hz' hN' hμ' hm' hk' hr') hσ fun i => ζ i := by
  subst hg₀
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  let e := CurveBundle.Total.prodHomeomorph (polarBundle g μ k) fun _ : Unit => m
  let e' := CurveBundle.Total.prodHomeomorph (polarBundle g μ' k') fun _ : Unit => m
  let a : C((polarBundle g μ k).Total, (polarBundle g μ' k').Total) :=
    (relabelPolarMap hσ).comp (turnPolarMap μ k fun i => (ζ i : ℂ))
  refine ⟨⟨fun y => e'.symm (a (e y).1, (e y).2), e'.symm.continuous.comp
    ((a.continuous.comp (continuous_fst.comp e.continuous)).prodMk
      (continuous_snd.comp e.continuous))⟩, fun {_ P t} hx => ?_⟩
  obtain ⟨C, x, f, i, j, rfl, hf, hP⟩ := hx
  refine ⟨relabelMarks σ C, (relabelPolar hσ (turnPolar (fun i => (ζ i : ℂ)) x.1), x.2), f, i,
    fun l => j (σ.symm l) ∘ FixedMaps.turn (ζ (σ.symm l))⁻¹, rfl, ?_, (hP.turn hζ).relabel hσ⟩
  exact (hf.turn hζ).relabel (z := Z g n C) (z' := Z g n (relabelMarks σ C)) hσ (hZ g n σ C)

end VertexModel

end GromovWitten
