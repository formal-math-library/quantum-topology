/-
Automorphisms of the bundle of a four-orbifold on its parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism

/-!
# Automorphisms on parts of orbifolds

An automorphism of a bundle of quaternion algebras gives automorphisms of the bundles which are
embedded in it.  If a bordism is a part of a four-orbifold with a bundle, then automorphisms of this
bundle which do not depend on the time on the ends are symmetries of the bordism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_comp`: embedded bundles.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isSymmetry`: **symmetries of a part**.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **Automorphisms of a bundle** give automorphisms of the bundles which are embedded in it. -/
theorem QuaternionBundle.IsBundleMap.exists_comp {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I' X] {T' : MetricFrame I' X n} {F' : QuaternionBundle T'}
    {a : OpenPartialHomeomorph X M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsBundleMap F (.refl M) U 1 b) (ha : F'.AgreesAlong F.toMetricBundle a)
    (hs : a.source = univ) : ∃ b', F'.IsBundleMap F' (.refl X) (fun x => U (a x)) 1 b' := by
  obtain ⟨B, c, h1, -⟩ := exists_isBundleMap ha.isPositive (fun _ _ _ => rfl) ha.isCovered
  have h2 := h1.trans (h.trans (h1.symm ha.isPositive))
  have hx (x : X) : x ∈ a.source := hs.ge trivial
  have h3 : a.trans ((OpenPartialHomeomorph.refl M).trans a.symm) = .refl X :=
    OpenPartialHomeomorph.ext _ _ (fun x => a.left_inv (hx x)) (fun x => a.left_inv (hx x))
      (eq_univ_of_forall fun x => ⟨hx x, trivial, a.map_source (hx x)⟩)
  have h4 : (fun x => B x * ((1 : M → Matrix (Fin n) (Fin n) ℝ) (a x) *
      (B (a.symm (OpenPartialHomeomorph.refl M (a x))))⁻¹)) = 1 := funext fun x => by
    simp [a.left_inv (hx x), Matrix.mul_nonsing_inv _ (h1.det_pos ha.isPositive (hx x)).ne'.isUnit]
  rw [h3, h4] at h2
  exact ⟨_, h2⟩

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'}
  {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {O : Set M} {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
  {a : OpenPartialHomeomorph X.Space M} {Γ : Type*} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {u : ∀ e, (Bordism.slice N N' e).Symmetries Γ}

/-- **Symmetries of a part** of a four-orbifold. -/
theorem Bordism.IsEmbedded.isSymmetry (h : X.IsEmbedded F O e e' a)
    (hU : ∀ g, ∃ b, F.IsBundleMap F (.refl M) (U g) 1 b)
    (hin : ∀ i, ∃ r, 0 ≤ r ∧ ∀ g, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r →
      U g (e i p) = (u (.inl i)).turn g p.2)
    (hout : ∀ k, ∃ r, 0 ≤ r ∧ ∀ g, ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 →
      U g (e' k p) = (u (.inr k)).turn g p.2) : X.IsSymmetry (fun g x => U g (a x)) u where
  exists_isBundleMap g := by
    obtain ⟨b, hb⟩ := hU g
    exact hb.exists_comp h.agreesAlong h.source_eq
  exists_incoming i := by
    obtain ⟨r, hr, h1⟩ := hin i
    exact ⟨r, fun g p hp => (congrArg (U g) (h.incoming i p (by linarith))).trans (h1 g p hp)⟩
  exists_outgoing k := by
    obtain ⟨r, hr, h1⟩ := hout k
    exact ⟨r, fun g p hp => (congrArg (U g) (h.outgoing k p (by linarith))).trans (h1 g p hp)⟩

end FurtherProofs.Orbifold
