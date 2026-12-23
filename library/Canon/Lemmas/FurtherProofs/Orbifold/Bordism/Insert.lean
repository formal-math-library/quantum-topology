/-
Bundles over orbifolds which are changed on a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# Changes on a compact set

Let two bundles of quaternion algebras be isomorphic near a point.  Then the metric and the bundle
over the second orbifold can be changed on a compact set such that they are those over the first one
near this point.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_compl`
-/

open scoped Quaternion Topology
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A bundle is changed on a compact set** such that it is another one near a given point, where
the two are isomorphic. -/
theorem exists_isIdentification_compl [T2Space X] [LocallyCompactSpace X] (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (hj : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hm : ∀ x p q, U x (p * q) = U x p * U x q) {x : X'} (hx : x ∈ j.source) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (K : Set X) (hK : IsClosed K)
      (i : OpenPartialHomeomorph X' X), IsCompact K ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet Kᶜ hK.isOpen_compl) ∧
          x ∈ i.source ∧ F'.toMetricBundle.IsIdentification F₁.toMetricBundle i := by
  obtain ⟨K₀, hK₀, hxK₀, -⟩ := exists_compact_subset j.open_target (j.map_source hx)
  obtain ⟨K₁, hK₁, hK₀K₁⟩ := exists_compact_superset hK₀
  -- the same sections near the point and far from it
  obtain ⟨F₁, R, hRm, hR, h1⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => X')
    (S := fun _ => T') (fun _ => F') (c := fun _ => j) (m := fun _ => U) (fun _ => hj) (fun _ => hm)
    (fun _ => hU) (fun _ _ h => absurd rfl h)
  have hR' : F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun x => (R x).symm := hR.symm
  let c (b : Bool) : OpenPartialHomeomorph X X :=
    cond b (.ofSet (interior K₀) isOpen_interior) (.ofSet K₀ᶜ hK₀.isClosed.isOpen_compl)
  have hc (b : Bool) {F : QuaternionBundle T} : F.AgreesAlong F.toMetricBundle (c b) :=
    (AgreesAlong.refl F.toMetricBundle).of_eqOn (subset_univ _) fun x _ => by cases b <;> rfl
  have hcd : Pairwise (Function.onFun Disjoint fun b => (c b).target) := fun a b hab => by
    have h := disjoint_compl_right.mono_left (interior_subset (s := K₀))
    cases a <;> cases b
    exacts [absurd rfl hab, h.symm, h, absurd rfl hab]
  let m (b : Bool) (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := cond b (.refl ℝ ℍ[ℝ]) (R x).symm
  have hmm (b : Bool) (x : X) (p q : ℍ[ℝ]) : m b x (p * q) = m b x p * m b x q := by
    cases b
    exacts [(R x).injective (by simp [m, hRm]), rfl]
  have hmc (b : Bool) : (cond b F₁ F).toMetricBundle.IsCovered F₁.toMetricBundle (c b) (m b) := by
    cases b
    exacts [.of_forall fun x _ => ⟨_, .rfl, .refl X, trivial, .of_forall fun _ => rfl, hR'⟩,
      (hc true).isCovered]
  obtain ⟨F₂, _, -, -, h2⟩ := F₁.exists_withFibres (Z := fun _ => X) (S := fun _ => T)
    (fun b => cond b F₁ F) (fun b => (hc b (F := F)).isPositive) hmm hmc hcd
  -- the metric and the connection near the point
  have h3 := (h1 ()).1.trans (h2 true).1
  have hjx : j x ∈ (j.trans (c true)).target := ⟨hxK₀, j.map_source hx⟩
  obtain ⟨T₃, F₃, s, hs, D, hD, ⟨hT₃, hF₃⟩, hxs, -, h4, -⟩ := exists_isIdentification (F := F₂)
    (F' := F') h3.isPositive h3.isCovered isClosed_singleton (singleton_subset_iff.2 hjx)
  -- the metric and the connection far from it
  have h5 : F₂.AgreesAlong F₃.toMetricBundle (.refl X) := ⟨hT₃.symm, hF₃⟩
  replace h5 : F.AgreesAlong F₃.toMetricBundle (c false) :=
    (c false).trans_refl ▸ (h2 false).1.trans h5
  obtain ⟨T₄, F₄, s', hs', D', hD', -, hKs, hKD, h6, h7⟩ := exists_isIdentification (F := F₃)
    (F' := F) h5.isPositive h5.isCovered isOpen_interior.isClosed_compl
    (compl_subset_compl.2 hK₀K₁)
  have hK := (hK₀.isClosed.isOpen_compl.inter hs').isClosed_compl
  refine ⟨T₄, F₄, (K₀ᶜ ∩ s')ᶜ, hK, _, ?_, ?_, ?_, h4.trans h7⟩
  · refine hK₁.of_isClosed_subset hK fun y hy => ?_
    by_contra h
    exact hy (hKs fun h' => h (interior_subset h'))
  · exact h6.of_eqOnSource ⟨compl_compl (K₀ᶜ ∩ s'), fun _ _ => rfl⟩
  · have h8 := hxs rfl
    have h9 : (j.trans (c true)).symm (j x) = x := j.left_inv hx
    exact ⟨⟨⟨hx, hxK₀⟩, h9 ▸ h8.2⟩, hKD (not_not.2 (interior_subset hxK₀))⟩

end FurtherProofs.Orbifold.QuaternionBundle
