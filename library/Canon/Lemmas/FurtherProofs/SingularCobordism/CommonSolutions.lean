/-
Solutions on two bundles over a cobordism which have gauge equivalent connections in common.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.DenseConjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicProblems
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeMaps

/-!
# Common solutions

Two model connections over `ℝ × S³` for a surface and a sheet give two bundles over the same
orbifold, which agree over its ends.  If a connection on the one bundle is gauge equivalent to a
connection on the other, then there is an isomorphism of the bundles.  Near the ends it is a gauge
transformation, and it can be chosen constant in time there.  So it identifies the problems on the
two bundles, and each connection with limits on the one bundle is gauge equivalent to a connection
with limits on the other.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_isBundleMap_eventually`: the isomorphism.
* `FurtherProofs.Orbifold.IsCobordism.exists_problemIsomorphism`: the solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (readPath formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {T₀ T₁ T₂ : MetricFrame I X 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {M₀ M₁ M₂ A₁ A₂ : PairPath}
  {F₀ : QuaternionBundle T₀} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {r : X → ℝ × ℍ[ℝ]} {a₁ a₂ : X → FormSpace} {C : Set X}

omit [T2Space X] in
/-- Sections over the complement are smooth for both bundles. -/
private theorem isSmoothAt_of_isSmoothAt (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r) {x : X} (hx : (r x).2 ∈ W (r x).1) {f : X → ℍ[ℝ]}
    (hf : F₁.IsSmoothAt f x) : F₂.IsSmoothAt f x := by
  rw [← proj_lift (I := I) x] at hx hf ⊢
  exact MetricBundle.isSmoothAt_proj.2 ((isSmoothAt_iff h₂ hx).2
    ((isSmoothAt_iff h₁ hx).1 (MetricBundle.isSmoothAt_proj.1 hf)))

/-- **Gauge equivalent connections** on two bundles which are the same near `C`.  There is an
isomorphism of the bundles, which is a gauge transformation near `C` and over the complement of the
surface and the sheet. -/
theorem exists_isBundleMap_eventually (hX : IsLocallyDouble I X)
    (hr : ∀ y : Cover I X, (r (proj y)).2 ∈ W (r (proj y)).1 → y ∈ regular)
    (h₀ : IsCobordism W G M₀ R F₀ r) (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r) (hF₁ : F₁.IsRelative F₀ C) (hF₂ : F₂.IsRelative F₀ C)
    (ha₁ : F₁.IsConnection a₁) (ha₂ : F₂.IsConnection a₂)
    (hA₁ : ∀ x, (r x).2 ∈ W (r x).1 → a₁ x = readPath R r (A₁ - M₁) x)
    (hA₂ : ∀ x, (r x).2 ∈ W (r x).1 → a₂ x = readPath R r (A₂ - M₂) x)
    (h : A₂ ∈ cobordismGaugeOrbit W A₁) :
    ∃ (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : X → FormSpace) (g : X → ℍ[ℝ]),
      F₁.IsBundleMap F₂ (.refl X) U (fun _ => 1) b ∧
        (∀ᶠ x in 𝓝ˢ C, (F₀.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
          ∀ x, (r x).2 ∈ W (r x).1 →
            (F₁.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x := by
  have hT : T₁.IsIdentification T₂ (.refl X) := by
    simpa using hF₁.isIdentification_frame.trans hF₂.isIdentification_frame.symm
  obtain ⟨U, b, u, hU, -, hu⟩ :=
    exists_isBundleMap_of_mem_cobordismGaugeOrbit hr hT h₁ h₂ ha₁ ha₂ hA₁ hA₂ h
  have hc {x : X} (hx : (r x).2 ∈ W (r x).1) : ContinuousAt u x := by
    have h3 : F₁.onCover.IsSmoothAt (u ∘ proj) (lift x) :=
      MetricBundle.isSmoothAt_proj.1 (by rw [proj_lift]; exact (hu x hx).1.1)
    have h4 := ((isSmoothAt_iff h₁ (by rwa [proj_lift])).1 h3).continuousAt
    have h5 : map proj (𝓝 (lift x : Cover I X)) = 𝓝 x := by rw [map_proj_nhds, proj_lift]
    rw [ContinuousAt, ← h5, tendsto_map'_iff]
    simpa only [ContinuousAt, Function.comp_apply, proj_lift] using h4
  have hN : IsNonseparating (proj ⁻¹' {x | (r x).2 ∈ W (r x).1} : Set (Cover I X))ᶜ :=
    ⟨h₁.isThin_complement.dense_compl, h₁.isThin_complement.isPreconnected_diff⟩
  obtain ⟨U', b', g, hU', hg, hgu⟩ := hU.exists_eventually_eq hF₁ hF₂ hX hN hr
    (fun x hx q => (isSmoothAt_const h₀ hx q).1) (fun x hx => (hu x hx).1.2)
    (fun x hx => (hc hx).continuousWithinAt) fun x hx => (hu x hx).2
  have hS : IsClosed {x : X | (r x).2 ∉ W (r x).1} := isClosed_of_isThin h₁.isThin_complement
  refine ⟨U', b', g, hU', hg, fun x hx => ?_⟩
  obtain ⟨h3, h4⟩ := hgu x hx
  refine ⟨⟨(hu x hx).1.1.congr_of_eventuallyEq ?_, h4 ▸ (hu x hx).1.2⟩, h3 ▸ h4 ▸ (hu x hx).2⟩
  filter_upwards [hS.isOpen_compl.mem_nhds (not_not.2 hx)] with y hy using (hgu y (not_not.1 hy)).2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [MeasurableSpace X] [BorelSpace X] {κ : Type*}
  [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {Z : F₀.Ends N ε} {s : ℝ}
  {x : ∀ k, (N k).CriticalClass} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F₀ Λ}

/-- **Solutions on two bundles** with a common gauge class of connections: each bounded connection
with limits on the one bundle is gauge equivalent to one on the other bundle, for an isomorphism of
the problems. -/
theorem exists_problemIsomorphism (hX : IsLocallyDouble I X)
    (hr : ∀ y : Cover I X, (r (proj y)).2 ∈ W (r (proj y)).1 → y ∈ regular)
    (h₀ : IsCobordism W G M₀ R F₀ r) (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r) (hF₁ : F₁.IsRelative F₀ C) (hF₂ : F₂.IsRelative F₀ C)
    (ha₁ : F₁.IsConnection a₁) (ha₂ : F₂.IsConnection a₂)
    (hA₁ : ∀ x, (r x).2 ∈ W (r x).1 → a₁ x = readPath R r (A₁ - M₁) x)
    (hA₂ : ∀ x, (r x).2 ∈ W (r x).1 → a₂ x = readPath R r (A₂ - M₂) x)
    (h : A₂ ∈ cobordismGaugeOrbit W A₁) (hC : IsClosed C) (hs : 0 < s)
    (hZC : ∀ x, 0 < Z.time x → x ∈ C) (hPC : P.IsWithin C) (hPs : P.IsWithin {x | s ≤ Z.time x})
    {a : X → FormSpace} (ha : F₁.theory.IsField a) (hx : a ∈ (hF₁.ends Z hZC).withLimits x) :
    ∃ (e : ((hF₂.carryFamily hC hPC).problem fun _ _ => ()).Isomorphism
        ((hF₁.carryFamily hC hPC).problem fun _ _ => ())), ∃ b ∈ (hF₂.ends Z hZC).withLimits x,
      e.field b = a ∧ M₂ + ofPath W R r b ∈ cobordismGaugeOrbit W (M₁ + ofPath W R r a) := by
  obtain ⟨U, c, g, hU, hg, hgV⟩ :=
    exists_isBundleMap_eventually hX hr h₀ h₁ h₂ hF₁ hF₂ ha₁ ha₂ hA₁ hA₂ h
  obtain ⟨v, hv, V, c', e, hV, hVU, -, he, b, hb, hba⟩ := hU.exists_problemIsomorphism
    (hg.filter_mono (nhdsSet_mono fun y hy => hZC y (hs.trans_le hy))) hs hF₁ hF₂ hC hZC hPC hPs ha
      hx
  refine ⟨e, b, hb, hba, mem_cobordismGaugeOrbit_of_isBundleMap h₁ h₂ hV (u := g * v)
    (fun y hy => ?_) (fun y hy q => ?_) (h₁.eq_readPath_ofPath a) (h₂.eq_readPath_ofPath b)
      fun y => congrFun ((he b).symm.trans hba) y⟩
  · exact ⟨QuaternionBundle.isSmoothAt_mul (hgV y hy).1.1
      (isSmoothAt_of_isSmoothAt h₂ h₁ hy (hv.1.isSmoothAt y)), by simp [(hgV y hy).1.2, hv.2 y]⟩
  · rw [hVU, (hgV y hy).2]
    simp [mul_assoc]

end FurtherProofs.Orbifold.IsCobordism
