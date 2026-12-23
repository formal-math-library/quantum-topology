import Canon.CobordismProgram.TangentialStructure
import Canon.CobordismProgram.Theta.Proofs.ValueKind
import Canon.Published2.ThetaGrassmannian

/-!
# Values of a tangential structure

For a tangential structure `θ : X → BO(d)` the proofs record a `θ`-structure at a tangent space `W`
by a point `x` of `X` and an isomorphism from the plane `θ x` to `W`, given by the images of the
projections to `θ x` of the unit vectors of `ℝ^∞`.  Officially it is the inverse isomorphism, from
`W` to the fibre at `x` of the bundle of `θ`.

## Main results

* `Published2.Links.StructuredPlane.isThetaValue_iff_exists_equiv`: the values at a subspace of any
  normed space.
* `Published2.Links.StructuredPlane.isThetaValue_iff`: the values at a subspace of a Euclidean space
  are the planes with an official structure, `Published2.StructuredPlane`.
-/

open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta

noncomputable section

namespace Published2.Links.StructuredPlane

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A vector of a plane of `ℝ^∞` is the combination of the projections of the unit vectors with its
coordinates. -/
theorem linearCombination_projColumn {W : TopCat.infiniteGrassmannian d} {w : ℕ →₀ ℝ}
    (hw : w ∈ W.1) : Finsupp.linearCombination ℝ (projColumn W) w = w := by
  refine eq_of_dot_eq (Submodule.sum_mem _ fun m _ => W.1.smul_mem _ (projColumn_spec W m).1) hw
    fun u hu => ?_
  refine (Finsupp.apply_linearCombination ℝ (Finsupp.linearCombination ℝ u) _ w).trans ?_
  exact congrArg (Finsupp.linearCombination ℝ · w) (funext fun m => (projColumn_spec W m).2 u hu)

variable (θ) in
/-- The projection of a unit vector of `ℝ^∞` to a fibre of the bundle of `θ`. -/
def unitProjection (x : X) (m : ℕ) : TangentialFibre θ x :=
  ⟨projColumn (θ x) m, (projColumn_spec _ m).1⟩

/-- The linear map from `ℝ^∞` that is given by an isomorphism of a subspace with a fibre. -/
theorem columnsMap_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Submodule ℝ E}
    {x : X} (φ : W ≃ₗ[ℝ] TangentialFibre θ x) (w : TangentialFibre θ x) :
    columnsMap (fun m => (φ.symm (unitProjection θ x m) : E)) w.vec = φ.symm w := by
  have e : Finsupp.linearCombination ℝ (unitProjection θ x) w.vec = w :=
    TangentialFibre.vec_injective ((Finsupp.apply_linearCombination ℝ (θ x).1.subtype _ _).trans
      (linearCombination_projColumn w.vec_mem))
  conv_rhs => rw [← e]
  exact (Finsupp.apply_linearCombination ℝ (W.subtype ∘ₗ φ.symm.toLinearMap) _ _).symm

/-- **Values of a tangential structure.**  A `θ`-structure at a subspace `W` of a normed space, in
the sense of the proofs, is an isomorphism of `W` with the fibre at a point `x` of the bundle of
`θ`; it is recorded by the vectors of `W` that go to the projections of the unit vectors. -/
theorem isThetaValue_iff_exists_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} {x : X} {b : ℕ → E} : IsThetaValue θ W (x, b) ↔
      ∃ φ : W ≃ₗ[ℝ] TangentialFibre θ x, ∀ m, φ.symm (unitProjection θ x m) = b m := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    let g : TangentialFibre θ x →ₗ[ℝ] W :=
      ((columnsMap b).comp (θ x).1.subtype).codRestrict W fun w => h2 ▸ ⟨_, w.2, rfl⟩
    have hg : Function.Bijective g := by
      refine ⟨(injective_iff_map_eq_zero g).2 fun w hw => TangentialFibre.vec_injective
        (h3 _ w.vec_mem (congrArg Subtype.val hw)), fun v => ?_⟩
      obtain ⟨w, hw, hwv⟩ := h2.ge v.2
      exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩
    exact ⟨(LinearEquiv.ofBijective g hg).symm, h1⟩
  · rintro ⟨φ, hφ⟩
    obtain rfl := funext hφ
    refine ⟨fun m => columnsMap_symm φ (unitProjection θ x m), le_antisymm ?_ fun v hv => ?_,
      fun w hw h0 => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (columnsMap_symm φ ⟨w, hw⟩) ▸ Subtype.prop _
    · exact ⟨(φ ⟨v, hv⟩).vec, TangentialFibre.vec_mem _, (columnsMap_symm φ _).trans (by simp)⟩
    · exact congrArg TangentialFibre.vec ((LinearEquiv.map_eq_zero_iff φ.symm).1
        (Subtype.ext ((columnsMap_symm φ ⟨w, hw⟩).symm.trans h0)))

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The point and the vectors by which the proofs record a plane with an official structure. -/
def value (p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) V) :
    X × (ℕ → V) :=
  (p.point, fun m => p.equiv.symm (unitProjection θ p.point m))

/-- **Values in a Euclidean space.**  The `θ`-structures of the proofs at a subspace `W` of a
Euclidean space are the planes with an official `θ`-structure of which the plane is `W`. -/
theorem isThetaValue_iff {W : Submodule ℝ V} {y : X × (ℕ → V)} : IsThetaValue θ W y ↔
    ∃ p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) V,
      p.plane.toSubmodule = W ∧ value p = y := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := isThetaValue_iff_exists_equiv.1 h
    exact ⟨⟨⟨W.starProjection, isStarProjection_starProjection,
      W.range_starProjection.symm ▸ h.finrank_eq⟩, y.1,
        (LinearEquiv.ofEq _ _ W.range_starProjection).trans φ⟩,
          W.range_starProjection, Prod.ext rfl (funext hφ)⟩
  · rintro ⟨p, rfl, rfl⟩
    exact isThetaValue_iff_exists_equiv.2 ⟨p.equiv, fun _ => rfl⟩

/-- **Injective linear maps** act on the values of the proofs as they do officially. -/
theorem value_map {f : V →ₗ[ℝ] V'} (hf : Function.Injective f)
    (p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) V) :
    value (StructuredPlane.map f hf p) = (p.point, fun m => f ((value p).2 m)) := by
  refine Prod.ext rfl (funext fun m => ?_)
  have h := StructuredPlane.equiv_map f hf p (p.equiv.symm (unitProjection θ p.point m))
  rw [p.equiv.apply_symm_apply] at h
  exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 h.symm)

end Published2.Links.StructuredPlane
