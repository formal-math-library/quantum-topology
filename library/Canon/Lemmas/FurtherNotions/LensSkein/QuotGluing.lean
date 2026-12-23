/-
The quotient presentation of two manifolds glued along open subsets.
-/
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Two glued manifolds as a quotient of the disjoint union

The space glued from `M` and `N` along open subsets (`Manifold.OpenGluing.Space`) is the quotient of
the disjoint union of `M` and `N` by the relation that relates every point `x` of the open subset of
`M` to its image in `N`.  The quotient map is a local homeomorphism, and the identifications it
makes are smooth if the gluing is; so the quotient is a manifold with the charts of `M` and `N`.

## Main definitions and results

* `FurtherNotions.quotHomeomorph`: the homeomorphism of the quotient with the glued space.
* `FurtherNotions.isLocalHomeomorph_quotMk`, `FurtherNotions.hasContMDiffTransitions_quotMk`: the quotient
  map.
-/

open Set Function Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (D : OpenGluing M N)
  {r : M ⊕ N → M ⊕ N → Prop}

/-- Two points of the disjoint union are identified in the quotient exactly if they are the same
point of the glued space. -/
theorem quot_mk_eq_iff (hr : ∀ x y, r x y ↔ ∃ u ∈ D.U, x = Sum.inl u ∧ y = Sum.inr (D.σ u))
    {x y : M ⊕ N} : Quot.mk r x = Quot.mk r y ↔ D.proj x = D.proj y := by
  constructor
  · intro h
    refine congrArg (Quot.lift D.proj ?_) h
    intro x y hxy
    obtain ⟨u, hu, rfl, rfl⟩ := (hr x y).1 hxy
    exact (D.inr_σ hu).symm
  · have key : ∀ u v, D.inl u = D.inr v → Quot.mk r (Sum.inl u) = Quot.mk r (Sum.inr v) := by
      intro u v huv
      obtain ⟨hu, rfl⟩ := D.inl_eq_inr_iff.1 huv
      exact Quot.sound ((hr _ _).2 ⟨u, hu, rfl, rfl⟩)
    intro h
    rcases x with u | v <;> rcases y with u' | v'
    · rw [D.inl_injective h]
    · exact key u v' h
    · exact (key u' v h.symm).symm
    · rw [D.inr_injective h]

/-- The quotient of the disjoint union is the glued space. -/
def quotHomeomorph (hr : ∀ x y, r x y ↔ ∃ u ∈ D.U, x = Sum.inl u ∧ y = Sum.inr (D.σ u)) :
    Quot r ≃ₜ D.Space where
  toFun := Quot.lift D.proj fun _ _ h => (quot_mk_eq_iff D hr).1 (Quot.sound h)
  invFun y := Quot.mk r (surjInv D.surjective_proj y)
  left_inv := by
    rintro ⟨x⟩
    exact (quot_mk_eq_iff D hr).2 (surjInv_eq D.surjective_proj _)
  right_inv y := surjInv_eq D.surjective_proj y
  continuous_toFun := continuous_quot_lift _ D.continuous_proj
  continuous_invFun := by
    refine continuous_coinduced_dom.2 (continuous_quot_mk.congr fun x => ?_)
    exact (quot_mk_eq_iff D hr).2 (surjInv_eq D.surjective_proj _).symm

/-- The quotient map is a local homeomorphism. -/
theorem isLocalHomeomorph_quotMk
    (hr : ∀ x y, r x y ↔ ∃ u ∈ D.U, x = Sum.inl u ∧ y = Sum.inr (D.σ u)) :
    IsLocalHomeomorph (Quot.mk r) := by
  have h := (quotHomeomorph D hr).symm.isLocalHomeomorph.comp D.isLocalHomeomorph_proj
  rwa [show (quotHomeomorph D hr).symm ∘ D.proj = Quot.mk r from
    funext fun _ => (quotHomeomorph D hr).symm_apply_eq.2 rfl] at h

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M] [ChartedSpace H N] {D}

/-- The identifications made by the quotient map are smooth if the gluing is. -/
theorem hasContMDiffTransitions_quotMk
    (hr : ∀ x y, r x y ↔ ∃ u ∈ D.U, x = Sum.inl u ∧ y = Sum.inr (D.σ u)) (hD : D.IsSmooth I n) :
    HasContMDiffTransitions I n (Quot.mk r) := fun x y hxy => by
  obtain ⟨φ, h1, h2, h3⟩ :=
    OpenGluing.hasContMDiffTransitions_proj hD x y ((quot_mk_eq_iff D hr).1 hxy)
  exact ⟨φ, h1, h2, h3.mono fun z hz => (quot_mk_eq_iff D hr).2 hz⟩

end Smooth

end FurtherNotions
