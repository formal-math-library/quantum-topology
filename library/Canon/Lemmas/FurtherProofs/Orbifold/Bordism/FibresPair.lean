/-
Other identifications of the fibres of a bundle over two disjoint parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres

/-!
# Identifications of fibres over two parts

The fibres of a bundle over an orbifold can be identified anew by means of isomorphisms to bundles
over two other orbifolds.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_withFibres_pair`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {Y Y' : Type*} [TopologicalSpace Y] [OrbifoldSpace I' Y] [TopologicalSpace Y']
  [OrbifoldSpace I' Y'] {n : ℕ} {T : MetricFrame I X n} {S : MetricFrame I' Y n}
  {S' : MetricFrame I' Y' n}

open OrbifoldSpace in
omit [I.Boundaryless] [I'.Boundaryless] in
/-- Functions which agree at regular points are composed with the map of an isomorphism. -/
private theorem EqOnRegular.comp {F : QuaternionBundle T} {G : QuaternionBundle S}
    {j : OpenPartialHomeomorph Y X} {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R R' : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hG : G.IsCovered F.toMetricBundle j U) (h : EqOnRegular I R R' j.target)
    (h' : EqOnRegular I' (fun y => R' (j y)) U j.source) :
    EqOnRegular I' (fun y => R (j y)) U j.source := fun z hz hzj => by
  obtain ⟨e, W, he⟩ := hG _ hzj
  have h1 : (lift (j (proj z)) : Cover I X) ∈ regular := by
    rw [← he.apply_lift, he.mem_regular_iff he.lift_mem_source]
    exact lift_mem_regular_iff.2 hz
  have h2 := h _ h1 (by
    rw [proj_lift]
    exact j.map_source hzj)
  rw [proj_lift] at h2
  exact h2.trans (h' z hz hzj)

/-- **Other identifications of the fibres** by means of isomorphisms over two disjoint parts. -/
theorem QuaternionBundle.exists_withFibres_pair (F : QuaternionBundle T) (G : QuaternionBundle S)
    (G' : QuaternionBundle S') {j : OpenPartialHomeomorph Y X} {j' : OpenPartialHomeomorph Y' X}
    {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hj : S.IsPositive T j)
    (hj' : S'.IsPositive T j') (hU : ∀ y p q, U y (p * q) = U y p * U y q)
    (hU' : ∀ y p q, U' y (p * q) = U' y p * U' y q) (hG : G.IsCovered F.toMetricBundle j U)
    (hG' : G'.IsCovered F.toMetricBundle j' U') (hd : Disjoint j.target j'.target) :
    ∃ (F₁ : QuaternionBundle T) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, R x (p * q) = R x p * R x q) ∧ F₁.IsCovered F.toMetricBundle (.refl X) R ∧
        (G.AgreesAlong F₁.toMetricBundle j ∧ EqOnRegular I' (fun y => R (j y)) U j.source) ∧
          G'.AgreesAlong F₁.toMetricBundle j' ∧
            EqOnRegular I' (fun y => R (j' y)) U' j'.source := by
  obtain ⟨F₁, R₁, hR₁, hF₁, h1⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => Y)
    (S := fun _ => S) (fun _ => G) (c := fun _ => j) (m := fun _ => U) (fun _ => hj) (fun _ => hU)
    (fun _ => hG) (fun _ _ h => absurd rfl h)
  obtain ⟨F₂, R₂, hR₂, hF₂, h2⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => Y')
    (S := fun _ => S') (fun _ => G') (c := fun _ => j') (m := fun _ => U') (fun _ => hj')
    (fun _ => hU') (fun _ => hG') (fun _ _ h => absurd rfl h)
  let c (b : Bool) : OpenPartialHomeomorph X X :=
    cond b (.ofSet j.target j.open_target) (.ofSet j'.target j'.open_target)
  have hc (b : Bool) : T.IsPositive T (c b) :=
    ((MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn (subset_univ _)
      fun x _ => by cases b <;> rfl).isPositive
  obtain ⟨F₃, R, hR, hF₃, h3⟩ := F.exists_withFibres (Z := fun _ => X) (S := fun _ => T)
    (fun b => cond b F₁ F₂) (c := c) (m := fun b => cond b R₁ R₂) hc
    (fun b => by cases b <;> assumption) (fun b => by
      cases b
      · exact .of_forall fun x _ => ⟨_, .rfl, .refl X, trivial, .of_forall fun _ => rfl, hF₂⟩
      · exact .of_forall fun x _ => ⟨_, .rfl, .refl X, trivial, .of_forall fun _ => rfl, hF₁⟩)
    fun a b hab => by
      cases a <;> cases b
      exacts [absurd rfl hab, hd.symm, hd, absurd rfl hab]
  refine ⟨F₃, R, hR, hF₃, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((h1 ()).1.trans (h3 true).1).of_eqOn (fun y hy => ⟨hy, j.map_source hy⟩) fun _ _ => rfl
  · exact .comp hG (h3 true).2 (h1 ()).2
  · exact ((h2 ()).1.trans (h3 false).1).of_eqOn (fun y hy => ⟨hy, j'.map_source hy⟩) fun _ _ => rfl
  · exact .comp hG' (h3 false).2 (h2 ()).2

end FurtherProofs.Orbifold
