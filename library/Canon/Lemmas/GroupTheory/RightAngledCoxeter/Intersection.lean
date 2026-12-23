import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Retraction
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Boundary subgroups of extensions of right-angled Coxeter groups

Let a group `Q` preserve a set `J` of vertices. The subgroup of `J` extended by `Q` models the
stabiliser of a lifted boundary surface in the reflection group of a piece. The supports of the
elements of a coset of the subgroup of `J` are closed under intersection, so a translate of that
surface whose stabiliser contains `Q` has a finite support which `Q` permutes: it is the surface
itself, unless a vertex outside `J` has a finite orbit under `Q`.

## Main results

* `SimpleGraph.coxeterRetraction_eq_self_or_exists_finite_orbit`: the dichotomy.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open SemidirectProduct

namespace SimpleGraph

variable {V P : Type*} [Group P] [MulAction P V] {D : SimpleGraph V}

/-- If two elements of a coset of the subgroup of `J` are supported in `K` and in `L`, then some
element of the coset is supported in `K ∩ L`. -/
theorem exists_coxeterRetraction_mul_inter {J K L : Set V} {c j : D.coxeterMatrix.Group}
    (hj : D.coxeterRetraction J j = j) (hK : D.coxeterRetraction K c = c)
    (hL : D.coxeterRetraction L (j * c) = j * c) :
    ∃ j', D.coxeterRetraction J j' = j' ∧
      D.coxeterRetraction (K ∩ L) (j' * c) = j' * c := by
  have e : D.coxeterRetraction K j * c = D.coxeterRetraction (K ∩ L) (j * c) := by
    rw [← coxeterRetraction_coxeterRetraction, hL, map_mul, hK]
  refine ⟨D.coxeterRetraction K j, ?_, ?_⟩
  · rw [coxeterRetraction_coxeterRetraction, Set.inter_comm, ← coxeterRetraction_coxeterRetraction,
      hj]
  · rw [e, coxeterRetraction_coxeterRetraction, Set.inter_self]

variable (hD : CoxeterExtension.IsInvariant P D)

/-- **No interval bundle.** If conjugation by a Coxeter element `a` maps a subgroup `Q` of the
acting group, which preserves `J`, into the subgroup of `J` extended by `Q`, then `a` lies in the
subgroup of `J`, or a vertex outside `J` has a finite orbit under `Q`. -/
theorem coxeterRetraction_eq_self_or_exists_finite_orbit {J : Set V} (Q : Subgroup P)
    (hJ : ∀ q ∈ Q, ∀ v ∈ J, q • v ∈ J) {a : D.coxeterMatrix.Group}
    (ha : ∀ q ∈ Q,
      D.coxeterRetraction J (inl a * inr q * (inl a)⁻¹ : CoxeterExtension.Ext hD).left =
        (inl a * inr q * (inl a)⁻¹ : CoxeterExtension.Ext hD).left) :
    D.coxeterRetraction J a = a ∨ ∃ u, u ∉ J ∧ (MulAction.orbit Q u).Finite := by
  classical
  let S : Set (Finset V) := {U | ∃ j, D.coxeterRetraction J j = j ∧
    D.coxeterRetraction U (j * a) = j * a}
  obtain ⟨U₀, hU₀⟩ := D.exists_finset_coxeterRetraction_eq_self a
  have hne : S.Nonempty := ⟨U₀, 1, map_one _, by simpa using hU₀⟩
  let U := Function.argminOn Finset.card S hne
  obtain ⟨j, hj, hjU⟩ := Function.argminOn_mem Finset.card S hne
  have hinv : ∀ q ∈ Q, ∀ u ∈ U, q • u ∈ U := by
    intro q hq
    set ψ := CoxeterExtension.autHom hD q
    set b := a * (ψ a)⁻¹ with hb
    have hbJ : D.coxeterRetraction J b = b := by
      simpa [hb, ψ] using ha q hq
    have hjq : D.coxeterRetraction J (ψ j) = ψ j := by
      rw [coxeterRetraction_autHom, coxeterRetraction_eq_self_of_subset (U' := (q • ·) ⁻¹' J) (hJ q hq) hj]
    have hk : D.coxeterRetraction J (ψ j * b⁻¹ * j⁻¹) = ψ j * b⁻¹ * j⁻¹ := by
      simp only [map_mul, map_inv, hjq, hbJ, hj]
    have himg : D.coxeterRetraction ↑(U.image (q • ·)) (ψ j * b⁻¹ * j⁻¹ * (j * a)) =
        ψ j * b⁻¹ * j⁻¹ * (j * a) := by
      have e : ψ j * b⁻¹ * j⁻¹ * (j * a) = ψ (j * a) := by rw [hb, map_mul]; group
      rw [e, Finset.coe_image]
      exact D.coxeterRetraction_image_autHom hD q hjU
    obtain ⟨j', hj', hj'U⟩ := exists_coxeterRetraction_mul_inter hk hjU himg
    rw [← Finset.coe_inter, ← mul_assoc] at hj'U
    have hle : U.card ≤ (U ∩ U.image (q • ·)).card :=
      Function.argminOn_le Finset.card S ⟨j' * j, by rw [map_mul, hj', hj], hj'U⟩
    have hsub : U ⊆ U.image (q • ·) :=
      fun v hv => (Finset.mem_inter.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        hle ▸ hv)).2
    intro u hu
    rw [Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective _ (MulAction.injective q)).le]
    exact Finset.mem_image_of_mem _ hu
  by_cases hUJ : (U : Set V) ⊆ J
  · left
    have := coxeterRetraction_eq_self_of_subset hUJ hjU
    rwa [map_mul, hj, mul_right_inj] at this
  · obtain ⟨u, hu, huJ⟩ := Set.not_subset.1 hUJ
    refine Or.inr ⟨u, huJ, U.finite_toSet.subset ?_⟩
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    exact hinv q hq u hu

end SimpleGraph
