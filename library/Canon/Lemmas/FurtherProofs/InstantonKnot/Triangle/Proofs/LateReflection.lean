/-
Null-homotopies from reflections of a bordism, for data whose terms live late on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.LateClosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OffData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.NullHomotopy

/-!
# Reflections of late data

Let a four-manifold with ends have a reflection which is the identity on the ends.  It maps late
terms to late terms.  So regular data have paths to late data, and from these to their image, whose
numbers give a homotopy between twice the number of solutions and zero.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.image_mem_lateData`: images of late terms.
* `FurtherProofs.InstantonKnot.Bordism.exists_isPathMap_image`: **the homotopy**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {R : ℝ}

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}

/-- **The images of late terms** under a symmetry which is the identity on the ends. -/
theorem image_mem_lateData (h : z ∈ W.lateData R) {C : Set M} (hC : IsClosed C)
    (hC0 : ∀ x ∈ C, W.time x ≤ 0) {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) : hi.image z ∈ W.lateData R := by
  refine ⟨fun x hx => ?_, h.2⟩
  have hxC : x ∉ C := fun h' => (hC0 x h').not_gt hx
  refine (MetricFrame.Stretch.comap_eq (hi.eventuallyEq 0 hC hxC) _ (hi.contMDiff_apply 0)
    (hi.det_derivMatrix_pos 0) (h.1 x hx ▸ Matrix.PosDef.one)).trans (h.1 x hx)

end QuaternionBundle.Ends

namespace Bordism

open QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {p : Family F Unit}

theorem IsPathNumber.isPathMap {σ : SignSystem W Q o₀ r r'} {q : Family F Unit}
    {a : Entries (fun _ : Unit => N) fun _ : Unit => N'} (h : IsPathNumber σ 𝒟 p q a) :
    IsPathMap σ 𝒟 p q a.chainMap :=
  ⟨a, h, 0, by
    rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
    exact (sub_zero a.chainMap).symm⟩

/-- **Twice the numbers of solutions are homotopic to zero** on a bordism with a reflection which is
the identity on the ends.  The homotopy is a path to late data, there and back, and a path between
these and their image. -/
theorem exists_isPathMap_image (σ : SignSystem W Q o₀ r r')
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h𝒟 : W.IsLateClosed 𝒟 R) (hR : 0 < R) (hQ : (1, Q.toFun) ∈ W.lateData R)
    (hQR : ∀ x ∈ Q.support, R ≤ W.time x) {C : Set M} (hC : IsCompact C)
    (hC0 : ∀ x ∈ C, W.time x ≤ 0) {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) (hs : (hi.isEquivalence 0 hC).HasSign (-1))
    (hp : p.IsRegularIn W Q 𝒟 0) :
    ∃ (s t : Family F Unit) (u v : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ),
      (s.IsRegularIn W Q (W.lateData R) 0 ∧ t.IsRegularIn W Q (W.lateData R) 0 ∧
        (t.metric (), t.term ()) = hi.image (s.metric (), s.term ())) ∧
      IsPathMap σ 𝒟 p s u ∧ IsPathMap σ 𝒟 s t v ∧
        N'.orientation.differential ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ N.orientation.differential =
          (-2 * homotopySign Unit : ℂ) • Entries.chainMap fun x y =>
            (σ.number hp.toIsOver univ (limits x y) : ℂ) := by
  have hK : C ⊆ interior {x | W.time x < R} := fun x hx =>
    (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).interior_eq.superset
      ((hC0 x hx).trans_lt hR)
  obtain ⟨s, t, u, v, h1, h2, h3, hu, hv, h4⟩ :=
    (comparisonLaws_of_isLateClosed σ ho₀ hE hM h𝒟 hR hQ).exists_nullHomotopy
      (comparisonLaws_of_isLateClosed σ ho₀ hE hM (isLateClosed_lateData hR) hR hQ) hQ
      (disjoint_left.2 fun x hx hx' => (hQR x hx).not_gt hx') hC hK hi hs
      (fun z hz => ⟨h𝒟.lateData_subset hz, isTermOff_of_mem_lateData hz hR fun _ => id,
        h𝒟.lateData_subset (image_mem_lateData hz hC.isClosed hC0 hi)⟩) hp
  refine ⟨s, t, u.chainMap, v.chainMap, ⟨h1, ⟨⟨h2.toIsOver, fun _ => ?_⟩, h2.isRegularTo⟩, h3⟩,
    hu.isPathMap, hv.isPathMap, ?_⟩
  · exact h3 ▸ image_mem_lateData (h1.mem ()) hC.isClosed hC0 hi
  · rw [← h4, Entries.chainMap_add, two_nsmul, two_nsmul, Entries.chainMap_add]

end Bordism

end FurtherProofs.InstantonKnot
