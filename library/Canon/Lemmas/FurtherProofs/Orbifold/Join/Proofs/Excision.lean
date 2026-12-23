/-
The bordism of an excision over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.RingParts

/-!
# Excision over orbifolds

Closed three-orbifolds which consist of slices are cut along two copies of a closed two-orbifold and
glued again crosswise.  There are bordisms from the old slices to the new ones and back.  The
composite is also cut along the product of the two-orbifold and the circle, into the cylinders over
the old slices without tubes.

## Main result

* `FurtherProofs.Orbifold.Join.exists_excision`
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y Y' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y']
  [OrbifoldSpace (𝓡 3) Y'] {TS : MetricFrame J S 2} {T : MetricFrame (𝓡 3) Y 3}
  {T' : MetricFrame (𝓡 3) Y' 3} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}
  {ι₁ ι₂ κ η : Type} [Finite ι₁] [Finite ι₂] [Finite κ] [Finite η] {N₁ : ι₁ → 𝒮}
  {N₂ : ι₂ → 𝒮} {N' : κ → 𝒮} {K : η → 𝒮} [∀ i, Nonempty (datum (N₁ i)).Slice]
  [∀ i, Nonempty (datum (N₂ i)).Slice] [∀ i, Nonempty (datum (N' i)).Slice]
  [∀ j, Nonempty (datum (K j)).Slice]

/-- **Excision.**  The slices `N₁` and `N₂` are cut along copies of `S` and glued again crosswise,
which gives the slices `N'`.  The composite `X'` of the two bordisms `W` and `W'` is the bordism
`X`, which is cut along the products of `S` and the circle.  Its parts are the cylinders over `N₁`
and `N₂` without tubes. -/
theorem exists_excision (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y)
    (hΨ : IsCrossing G F F' u v Ψ) {y : ∀ i, (datum (Sum.elim N₁ N₂ i)).Slice → Y}
    {m : ∀ i, (datum (Sum.elim N₁ N₂ i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision (Sum.elim N₁ N₂) F y m) {y' : ∀ i, (datum (N' i)).Slice → Y'}
    {m' : ∀ i, (datum (N' i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hy' : IsDivision N' F' y' m')
    {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hk : IsRing K G k n) (h₁ : ∀ p, ∃ i x, y (.inl i) x = u false p)
    (h₂ : ∀ p, ∃ i x, y (.inr i) x = u true p) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁ N₂))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁ K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂ noSlice))
      (X' : Bordism (Sum.elim (Sum.elim N₁ N₂) noSlice) (Sum.elim noSlice (Sum.elim N₁ N₂)))
      (W : Bordism (Sum.elim (Sum.elim N₁ N₂) noSlice) (Sum.elim noSlice N'))
      (W' : Bordism (Sum.elim noSlice N') (Sum.elim (Sum.elim N₁ N₂) noSlice))
      (left : _) (right : _) (c : _) (c' : _) (left' : _) (right' : _) (e : _) (e' : _)
      (j : _) (U : _) (a₁ : _) (U₁ : _) (a₂ : _) (U₂ : _),
      X.IsComposite L R left right c c' ∧ X'.IsComposite W W' left' right' e e' ∧
        (X'.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism X j U ∧
        L.IsPart F.cylinder
          {q | (∃ i x, y (.inl i) x = q.2) ∧ ∀ p, tube (u false) p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun i p => (p.1 - far, y (.inl i) p.2)) fun i => i.elim)
          (Sum.rec (fun i p => (p.1 + far, y (.inl i) p.2))
            fun j p => tube (u false) (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun i p => m (.inl i) p.2) fun i => i.elim)
          (Sum.rec (fun i p => m (.inl i) p.2) fun j p => n j p.2) a₁ U₁ ∧
        R.IsPart F.cylinder
          {q | (∃ i x, y (.inr i) x = q.2) ∧ ∀ p, tube (u true) p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun i p => (p.1 - far, y (.inr i) p.2))
            fun j p => tube (u true) (polar true (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun i p => (p.1 + far, y (.inr i) p.2)) fun i => i.elim)
          (Sum.rec (fun i p => m (.inr i) p.2) fun j p => n j p.2)
          (Sum.rec (fun i p => m (.inr i) p.2) fun i => i.elim) a₂ U₂ := by
  have hu := hΨ.isPair
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨Z, _, _, _, T₀, F₀, i, r, t, hJ, hi, hr⟩ := hu.exists_isJoin (G := G) hΨ.agreesAlong
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  have : ∀ i, Nonempty (datum (Sum.elim N₁ N₂ i)).Slice :=
    Sum.rec (fun i => (inferInstance : Nonempty (datum (N₁ i)).Slice))
      fun i => (inferInstance : Nonempty (datum (N₂ i)).Slice)
  obtain ⟨X, L, R, c, c', a, a₁, a₂, V, h4, h5, h6, h7⟩ :=
    hJ.exists_ringCut hu hΨ.agreesAlong hi hr hY hy hk h₁ h₂ le_rfl
  have : Nonempty Y' := ⟨Ψ (u true (0, s₀))⟩
  obtain ⟨n, hns, hnt, hna, hnp, -⟩ := hJ.exists_neck hΨ hi hr
  obtain ⟨X', W, W', e, e', a', a₁', a₂', V', h9, h10, -, -⟩ :=
    hJ.exists_middleCut hu hΨ.agreesAlong hi hr hY hy hy' hns hnt hna hnp hfar.le
  obtain ⟨V'', h11⟩ :=
    (h10.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).isIsomorphism h5
  obtain ⟨g, hg, hgF⟩ := hJ.exists_isUnfolding hu hΨ.agreesAlong hi
  exact ⟨X, L, R, X', W, W', _, _, c, c', _, _, e, e', _, V'', _, _, _, _, h4, h9,
    h11, hg.isPart_left hgF hJ le_rfl hy h₁ h₂ h6, hg.isPart_right hgF hJ le_rfl hy h₁ h₂ h7⟩

end FurtherProofs.Orbifold.Join
