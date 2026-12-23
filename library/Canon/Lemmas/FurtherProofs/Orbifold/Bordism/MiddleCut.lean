/-
Four-orbifolds with a proper time cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ZeroCut

/-!
# Four-orbifolds cut at time zero

A four-orbifold with a proper time is the cylinder over `Y` far out, and near time zero it is the
cylinder over another closed three-orbifold `Y'`.  If these consist of slices, it is cut at time
zero into a bordism from the slices of `Y` to those of `Y'` and one back.

## Main result

* `FurtherProofs.Orbifold.IsTimed.exists_middleCut`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y Y' Z : Type} [TopologicalSpace Y] [Nonempty Y]
  [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y'] [TopologicalSpace Z]
  [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3}
  {T' : MetricFrame (𝓡 3) Y' 3} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {t : Z → ℝ} {c : OpenPartialHomeomorph (ℝ × Y') Z}
  {ι κ : Type} [Finite ι] [Finite κ] {N : ι → 𝒮} {N' : κ → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
  [∀ k, Nonempty (datum (N' k)).Slice] {y : ∀ j, (datum (N j)).Slice → Y}
  {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {y' : ∀ k, (datum (N' k)).Slice → Y'}
  {m' : ∀ k, (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ}

/-- **A four-orbifold with a proper time is cut at time zero** into a bordism from the slices `N` of
`Y` to the slices `N'` of `Y'` and one back.  Near this time it is the cylinder over `Y'`, by the
map `c`. -/
theorem IsTimed.exists_middleCut (h : IsTimed F F₀ i t b) (hb : 1 ≤ b)
    (hZ : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) Z) (hy : IsDivision N F y m)
    (hy' : IsDivision N' F' y' m') (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hct : c.target = {z | |t z| < 1}) (hca : F'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hcp : ∀ q ∈ c.source, t (c q) = q.1) :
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
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  obtain ⟨n, hn, hnc, hnm, hnt, hnd⟩ := exists_isCut_zero h.continuous_time hcs hct hca hcp hy'
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) Z)
  have htime {s : ℝ} (x : Y) (hs : b < |s|) : t (i (s, x)) = s :=
    h.time_apply _ (h.mem_source _ hs)
  have h1 {s : ℝ} (x : Y) (hs : s < -b) : t (i (s, x)) < 0 := by
    rw [htime x (lt_abs.2 (.inr (lt_neg.1 hs)))]
    linarith
  have h2 {s : ℝ} (x : Y) (hs : b < s) : 0 < t (i (s, x)) := by
    rw [htime x (lt_abs.2 (.inl hs))]
    linarith
  have : ∀ j, Nonempty (datum (Sum.elim N noSlice j)).Slice :=
    Sum.rec (fun j => (inferInstance : Nonempty (datum (N j)).Slice)) fun k => k.elim
  have : ∀ j, Nonempty (datum (Sum.elim noSlice N j)).Slice :=
    Sum.rec (fun k => k.elim) fun j => (inferInstance : Nonempty (datum (N j)).Slice)
  obtain ⟨f, f', hf, hf', h3⟩ := h.exists_isMarkedCut hb0 hZ hy.elim_noSlice hy.noSlice_elim hnm hnd
    (fun k z hz => (hnt k z hz).le.trans hb) hn
    ⟨_, h1 x₀ (sub_one_lt (-b))⟩ ⟨_, h2 x₀ (lt_add_one b)⟩
    (fun j x s hs => h1 _ hs) (fun j => j.elim) (fun j => j.elim) fun j x s hs => h2 _ hs
  obtain ⟨X, L, R, e, e', a, a₁, a₂, U, h4, h5, h6, h7⟩ := h3.exists_isComposite_trans
  exact ⟨X, L, R, e, e', a, a₁, a₂, U, h4,
    h5.congr rfl (Sum.rec (fun j p _ => hf (.inl j) p) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun j p _ => hf' (.inr j) p)
      (Sum.rec (fun _ _ => rfl) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ => rfl),
    h6.congr rfl (Sum.rec (fun j p _ => hf (.inl j) p) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun k p _ => hnc k _) (Sum.rec (fun _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ => rfl),
    h7.congr rfl (Sum.rec (fun k => k.elim) fun k p _ => hnc k _)
      (Sum.rec (fun j p _ => hf' (.inr j) p) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun k => k.elim)⟩

end FurtherProofs.Orbifold
