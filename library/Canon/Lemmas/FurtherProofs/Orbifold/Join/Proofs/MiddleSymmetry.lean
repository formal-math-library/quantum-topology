/-
The automorphisms of the middle slice of a join.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.LineSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.RingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DualSurfaces
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Generators

/-!
# Automorphisms of the middle slice of a join

The join of the cylinder over `Y` is cut at time zero, along the closed three-orbifold `Y'` which
arises when `Y` is cut along two copies of `S` and glued again crosswise.  Automorphisms of the
bundle over `Y'` which are gauge transformations off these copies are slices of automorphisms of the
bundle over the half at negative times.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_symmetry`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {S Y Y' Z : Type} [TopologicalSpace S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [T2Space Y']
  [OrbifoldSpace (𝓡 3) Y'] [TopologicalSpace Z] [T2Space Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3} {T' : MetricFrame (𝓡 3) Y' 3}
  {TS : MetricFrame J S 2} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z}
  {t : Z → ℝ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {y' : ∀ k, (N' k).Space → Y'} {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ξ : S → ℍ[ℝ]}

/-- A connected surface lies in one of the slices. -/
private theorem eq_of_mem_target [PreconnectedSpace S] (hy' : IsDivision N' F' y' m')
    {w : OpenPartialHomeomorph (ℝ × S) Y'} (hw : w.source = univ) {k k' : κ} {x : (N' k).Space}
    {x' : (N' k').Space} (hx : y' k x ∈ w.target) (hx' : y' k' x' ∈ w.target) : k = k' := by
  have h1 : IsPreconnected w.target := by
    rw [← w.image_source_eq_target, hw]
    exact isPreconnected_univ.image _ (hw ▸ w.continuousOn)
  have h2 : IsClopen (range (y' k)) := ⟨(isCompact_range (continuous_iff_continuousAt.2 fun x =>
    (hy'.isCoveredAt k x).continuousAt)).isClosed, hy'.isOpen_range k⟩
  obtain ⟨z, hz⟩ := h1.subset_isClopen h2 ⟨_, hx, x, rfl⟩ hx'
  exact congrArg Sigma.fst (@hy'.bijective.1 ⟨k, z⟩ ⟨k', x'⟩ hz)

variable [CompactSpace S] (h : IsJoin u i r t) (hΨ : IsCrossing G F F' u v Ψ)
  (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hy' : IsDivision N' F' y' m')
  (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) {c : OpenPartialHomeomorph (ℝ × Y') Z}
  (hc : ∀ s x, |s| < 1 → (∀ o z, u o (0, z) ≠ x) → c (s, Ψ x) = i (s, x)) {b : ℝ}
  {L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N')} {a V}
  (hL : L.IsPart F₀ {z | t z < 0} (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun k p => c (-(1 + p.1)⁻¹, y' k p.2))
    (Sum.rec (fun j p => m j p.2) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun k p => m' k p.2) a V)
  {SL : ∀ e, (Sum.elim N noSlice e).Symmetry} {SL' : ∀ e, (Sum.elim noSlice N' e).Symmetry}
  (hS : ∀ j, (SL (.inl j)).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x})
  (hS' : ∀ k, (SL' (.inr k)).group = (N' k).bundle.innerOver {x | ∀ o s, v o (0, s) ≠ y' k x})
include h hΨ hr hy' hξ h1 hc hL hS hS'

/-- **An automorphism of the half at negative times** whose late slices are dual to the middle of
the collar `v o`. -/
private theorem IsJoin.exists_symmetry_collar (o : Bool) :
    ∃ U ∈ L.symmetries SL SL', ∀ k, ∀ A : (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x q, m' k x (A x q) = collarRotor (v o) ξ (y' k x) * m' k x q *
        (collarRotor (v o) ξ (y' k x))⁻¹) → ∀ τ > 1,
          (fun x : (N' k).Space => U (L.outgoing (.inr k) (τ, x))) * A⁻¹ ∈
            (N' k).bundle.innerAutomorphisms := by
  obtain ⟨U₀, hU₀, hU₀f⟩ := h.exists_lineTurn hr hξ hΨ.isPair h1 o
  have hU := QuaternionBundle.conj_mem_innerOver hL.source_eq hL.isPositive hL.isCovered hL.map_mul
    hU₀
  have hi {x : L.Space} {s : ℝ} {y : Y} (hx : a x = i (s, y)) (hy : ∀ o s, u o (0, s) ≠ y) :
      x ∈ a ⁻¹' (i '' {q | q ∈ i.source ∧ ∀ o s, u o (0, s) ≠ q.2}) :=
    ⟨(s, y), ⟨h.source_left.ge fun ⟨_, o, z, h2⟩ => hy o z h2, hy⟩, hx.symm⟩
  have hlate {τ : ℝ} (hτ : 1 < τ) : |-(1 + τ)⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨_, ⟨hU.1, ?_, ?_⟩, ?_⟩
  · refine Sum.rec (fun j => ⟨1, fun s hs => (hS j).ge ?_⟩) fun k => k.elim
    refine QuaternionBundle.innerOver_anti (fun x hx => ?_)
      (QuaternionBundle.slice_mem_innerOver (L.agreesAlong_incoming (.inl j)) (fun x => ?_) hU)
    · exact hi (hL.incoming (.inl j) (s, x) hs) hx
    · exact (L.source_incoming (.inl j)).ge (hs.trans (neg_lt_zero.2 one_pos))
  · refine Sum.rec (fun k => k.elim) fun k => ⟨1, fun s hs => (hS' k).ge ?_⟩
    refine QuaternionBundle.innerOver_anti (fun x hx => ?_)
      (QuaternionBundle.slice_mem_innerOver (L.agreesAlong_outgoing (.inr k)) (fun x => ?_) hU)
    · obtain ⟨z, hz⟩ := Ψ.surjective (y' k x)
      have h2 (o s) : u o (0, s) ≠ z := fun h2 =>
        hx o s ((hΨ.apply_of_nonpos o 0 s le_rfl).symm.trans ((congrArg Ψ h2).trans hz))
      exact hi ((hL.outgoing (.inr k) (s, x) hs).trans
        ((congrArg (fun z => c (-(1 + s)⁻¹, z)) hz.symm).trans (hc _ z (hlate hs) h2))) h2
    · exact (L.source_outgoing (.inr k)).ge (one_pos.trans hs)
  · intro k A hA τ hτ
    have hmem (x : (N' k).Space) : (τ, x) ∈ (L.outgoing (.inr k)).source :=
      (L.source_outgoing (.inr k)).ge (one_pos.trans hτ)
    refine h.mul_inv_mem_innerAutomorphisms hΨ hr hξ h1 hc (hlate hτ) (hy'.isCoveredAt k)
      (hy'.map_mul k) (R := fun x => V (L.outgoing (.inr k) (τ, x))) (fun x => hL.map_mul _)
      (f := fun x => a (L.outgoing (.inr k) (τ, x))) ?_ (fun x => hL.outgoing (.inr k) (τ, x) hτ)
      (fun w x hw => ?_) (o := o) (fun x q => ?_) hA
    · exact (continuousOn_univ.1 (hL.source_eq ▸ a.continuousOn)).comp
        ((L.outgoing (.inr k)).continuousOn.comp_continuous (.prodMk_right τ) hmem)
    · have h2 : L.bundle.IsSmoothAt (fun z => (V z).symm (w (a z))) (L.outgoing (.inr k) (τ, x)) :=
        MetricBundle.IsCoveredAt.isSmoothAt ⟨a, hL.source_eq.ge trivial, .rfl, hL.isPositive,
          hL.isCovered⟩ hw
      exact (((L.agreesAlong_outgoing (.inr k)).isCovered.isSmoothAt_comp_iff (hmem x)).2 h2).slice
    · exact ((V _).apply_symm_apply _).trans (hU₀f _ _)

variable [ConnectedSpace S] [Finite κ]

/-- **The automorphisms of the middle slice** of a join are slices of automorphisms of the bundle
over the half at negative times, up to gauge transformations. -/
theorem IsJoin.exists_symmetry {w : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hw : ∀ k, w k ∈ (SL' (.inr k)).group) :
    ∃ U ∈ L.symmetries SL SL', ∀ k, ∃ q, ∀ t > q,
      (fun x : (N' k).Space => U (L.outgoing (.inr k) (t, x))) * (w k)⁻¹ ∈
        (N' k).bundle.innerAutomorphisms := by
  choose D hD using fun o x => exists_forall_eq_mul_mul_inv (norm_collarRotor (w := v o) h1 x)
  refine Bordism.exists_symmetry_of_le
    (A := fun k => {A | ∃ o, ∀ x q, m' k x (A x q) = D o (y' k x) (m' k x q)}) (fun k => ?_) ?_ hw
  · refine (hS' k).le.trans (hy'.innerOver_le hΨ.isPair'.source_eq ?_ hΨ.agreesAlong' (fun o =>
      isDualTo_of_eq_collarRotor (hΨ.isPair'.source_eq o) (hΨ.agreesAlong' o) hξ h1 (hD o)) k)
    rintro (_ | _) (_ | _) ho
    exacts [absurd rfl ho, hΨ.isPair'.disjoint, hΨ.isPair'.disjoint.symm, absurd rfl ho]
  · rintro k A ⟨o, hA⟩
    simp only [hD] at hA
    by_cases hk : ∃ x, y' k x ∈ (v o).target
    · obtain ⟨x, hx⟩ := hk
      obtain ⟨U, hU, h2⟩ := h.exists_symmetry_collar hΨ hr hy' hξ h1 hc hL hS hS' o
      refine ⟨U, hU, 2, two_pos, h2 k A hA 2 one_lt_two, fun k' hk' => ?_⟩
      have h3 (x') : y' k' x' ∉ (v o).target := fun hx' =>
        hk' (eq_of_mem_target hy' (hΨ.isPair'.source_eq o) hx' hx)
      have h4 := h2 k' 1 (fun x q => by simp [collarRotor, h3]) 2 one_lt_two
      rwa [inv_one, mul_one] at h4
    · push Not at hk
      refine ⟨1, one_mem _, 1, one_pos, ?_, fun _ _ => one_mem _⟩
      have h2 : A = 1 := funext fun x => LinearIsometryEquiv.ext fun q =>
        (m' k x).injective (by simp [hA, collarRotor, hk])
      rw [h2, inv_one, mul_one]
      exact one_mem _

end FurtherProofs.Orbifold.Join
