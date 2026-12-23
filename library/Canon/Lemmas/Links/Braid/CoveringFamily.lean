import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops

/-!
# The fibres of a covering inside a product

Let `S` be a subset of `M × X` whose projection to `X` is a covering with `n` sheets. Its fibres are
sets of `n` points of `M`, and they vary continuously with the point of `X`.
-/

namespace Published.Braid

open Function UnorderedConfigurationSpace

/-- A set of `n` points is a configuration. -/
theorem exists_points_eq {M : Type*} [TopologicalSpace M] {n : ℕ} {A : Set M} (hA : A.encard = n) :
    ∃ u : UnorderedConfigurationSpace (Fin n) M, points u = A := by
  have := (Set.finite_of_encard_eq_coe hA).to_subtype
  have hc : Nat.card A = n := by
    rw [Nat.card_coe_set_eq, Set.ncard, hA]
    rfl
  let e := Finite.equivFinOfCardEq hc
  exact ⟨mk ⟨fun i => e.symm i, Subtype.val_injective.comp e.symm.injective⟩,
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val⟩

/-- The fibres of a covering with `n` sheets inside `M × X` form a continuous family of
configurations of `n` points of `M`. -/
theorem exists_continuousMap_of_isCoveringMap {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] {n : ℕ} {S : Set (M × X)} (hS : IsCoveringMap fun p : S => p.1.2)
    (hn : ∀ y, {z | (z, y) ∈ S}.encard = n) :
    ∃ E : C(X, UnorderedConfigurationSpace (Fin n) M), ∀ y, points (E y) = {z | (z, y) ∈ S} := by
  choose E hE using fun y => exists_points_eq (hn y)
  refine ⟨⟨E, continuous_iff_continuousAt.2 fun y => ?_⟩, hE⟩
  obtain ⟨-, U, hyU, hU, -, H, hH⟩ := hS y
  let sheet (i : (fun p : S => p.1.2) ⁻¹' {y}) (u : U) : M := (H.symm (u, i)).1.1.1
  have hsheet : ∀ i, Continuous (sheet i) := fun i => by fun_prop
  have hsnd : ∀ i u, (H.symm (u, i)).1.1.2 = u.1 := fun i u => by
    have := hH (H.symm (u, i))
    rw [H.apply_symm_apply] at this
    exact this.symm
  have hinj : ∀ u, Injective fun i => sheet i u := fun u i j h => by
    have : H.symm (u, i) = H.symm (u, j) :=
      Subtype.ext (Subtype.ext (Prod.ext h ((hsnd i u).trans (hsnd j u).symm)))
    exact congrArg Prod.snd (H.symm.injective this)
  have hrange : ∀ u, Set.range (fun i => sheet i u) = {z | (z, u.1) ∈ S} := fun u => by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨i, rfl⟩
      exact hsnd i u ▸ (H.symm (u, i)).1.2
    · refine ⟨(H ⟨⟨(z, u.1), hz⟩, u.2⟩).2, ?_⟩
      have h1 : (H ⟨⟨(z, u.1), hz⟩, u.2⟩).1 = u := Subtype.ext (hH _)
      have h2 : H.symm (u, (H ⟨⟨(z, u.1), hz⟩, u.2⟩).2) = ⟨⟨(z, u.1), hz⟩, u.2⟩ := by
        rw [H.symm_apply_eq]
        exact Prod.ext h1.symm rfl
      exact congrArg (fun q => q.1.1.1) h2
  obtain ⟨w, hw⟩ := mk_surjective (E y)
  have hex : ∀ k, ∃ i, sheet i ⟨y, hyU⟩ = w.1 k := fun k => by
    have : w.1 k ∈ points (E y) := hw ▸ Set.mem_range_self k
    rw [hE, ← hrange ⟨y, hyU⟩] at this
    exact this
  choose e he using hex
  have heinj : Injective e := fun k l h => w.2 (by rw [← he, ← he, h])
  have hesurj : Surjective e := fun i => by
    have : sheet i ⟨y, hyU⟩ ∈ points (mk w) := by
      rw [hw, hE, ← hrange ⟨y, hyU⟩]
      exact Set.mem_range_self i
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hinj ⟨y, hyU⟩ ((he k).trans hk)⟩
  have hEU : E ∘ (↑) = fun u : U => mk ⟨fun k => sheet (e k) u, (hinj u).comp heinj⟩ := by
    refine funext fun u => points_injective ?_
    exact (hE u).trans ((hrange u).symm.trans (hesurj.range_comp fun i => sheet i u).symm)
  refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hyU⟩)).1 ?_
  rw [hEU]
  exact (continuous_mk.comp (continuous_tuple fun k => hsheet (e k))).continuousAt

end Published.Braid
