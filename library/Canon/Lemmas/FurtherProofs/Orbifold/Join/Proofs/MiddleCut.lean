/-
The join over orbifolds is cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Time

/-!
# The join cut at time zero

The join of the cylinder over `Y` is cut at time zero.  There it is the closed three-orbifold `Y'`
which arises when `Y` is cut along the copies of `S` and glued again crosswise.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_middleCut`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y Y' Z : Type} [TopologicalSpace S] [Nonempty S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y'] [TopologicalSpace Z]
  [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3}
  {T' : MetricFrame (𝓡 3) Y' 3} {TS : MetricFrame J S 2}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {c : OpenPartialHomeomorph (ℝ × Y') Z}
  {ι κ : Type} [Finite ι] [Finite κ] {N : ι → 𝒮} {N' : κ → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
  [∀ k, Nonempty (datum (N' k)).Slice] {y : ∀ j, (datum (N j)).Slice → Y}
  {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {y' : ∀ k, (datum (N' k)).Slice → Y'}
  {m' : ∀ k, (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The join is cut at time zero** into a bordism from the slices `N` of `Y` to the slices `N'` of
`Y'` and one back.  Near this time it is the cylinder over `Y'`, by the map `c`. -/
theorem IsJoin.exists_middleCut (h : IsJoin u i r t) (hu : IsPair u)
    (huF : ∀ o, G.cylinder.AgreesAlong F.toMetricBundle (u o))
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hy' : IsDivision N' F' y' m') (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hct : c.target = {z | |t z| < 1}) (hca : F'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hcp : ∀ q ∈ c.source, t (c q) = q.1) {b : ℝ} (hb : 1 ≤ b) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N'))
      (R : Bordism (Sum.elim noSlice N') (Sum.elim N noSlice)) (e : _) (e' : _) (a : _) (a₁ : _)
      (a₂ : _) (U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) e e' ∧
        X.IsPart F₀ univ (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun j p => i (p.1 + b, y j p.2))
          (Sum.rec (fun j p => m j p.2) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun j p => m j p.2) a (fun x => U (a x)) ∧
        L.IsPart F₀ {z | t z < 0} (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun k p => c (-(1 + p.1)⁻¹, y' k p.2))
          (Sum.rec (fun j p => m j p.2) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun k p => m' k p.2) a₁ (fun x => U (a₁ x)) ∧
        R.IsPart F₀ {z | 0 < t z} (Sum.rec (fun k => k.elim) fun k p => c ((1 - p.1)⁻¹, y' k p.2))
          (Sum.rec (fun j p => i (p.1 + b, y j p.2)) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun k p => m' k p.2)
          (Sum.rec (fun j p => m j p.2) fun k => k.elim) a₂ fun x => U (a₂ x) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  exact (h.isTimed hu hi hr hb).exists_middleCut hb (h.hasIndexStep hu huF hi hr hY) hy hy' hcs hct
    hca hcp

end FurtherProofs.Orbifold.Join
