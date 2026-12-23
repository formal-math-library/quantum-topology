import Canon.Lemmas.OblomkovRozansky.LeadingHomotopy

/-!
# Isomorphisms up to homotopy at a fixed point

At a point where the differential of one of two homotopy equivalent factorizations vanishes, each of
its vectors comes from a cycle of the other, with the same parity and the same weight for every
element of the torus that fixes the point.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization.EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- The form of degree zero of a field acts on the form of degree zero. -/
theorem act_apply_empty {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W)
    (z : S.Point) : S.act σ σ' f m ∅ z = f ∅ z (m ∅ z) := by
  simp [BorelSpace.act, Forms.mul]

/-- The total operator in form degree zero. -/
theorem total_apply_empty (m : Finset (Root n ℓ) → S.Point → X.carrier) (z : S.Point) :
    X.total m ∅ z = X.diff ∅ z (m ∅ z) := by
  rw [X.total_apply_of_lower fun U hU => absurd hU (by simp)]
  simp

/-- A map commutes with the differentials in form degree zero. -/
theorem Hom.field_empty_diff (f : X ⟶ Y) (z : S.Point) (w : X.carrier) :
    f.field ∅ z (X.diff ∅ z w) = Y.diff ∅ z (f.field ∅ z w) := by
  have h := congrFun (congrFun (f.comm (Forms.single ∅ fun _ => w)
    (BorelSpace.single_mem_cochains _ (const_mem_regularMaps w))) ∅) z
  rw [act_apply_empty, total_apply_empty, total_apply_empty, act_apply_empty,
    Forms.single_apply_self] at h
  exact h

/-- Where the differential of `Y` vanishes, a vector of `Y` comes from a cycle of `X`. -/
theorem exists_cycle_of_iso
    (e : (CategoryTheory.Quotient.functor homotopic).obj X ≅
      (CategoryTheory.Quotient.functor homotopic).obj Y) {z : S.Point} (hz : Y.diff ∅ z = 0)
    {w : Y.carrier} (hw : w ≠ 0) :
    ∃ u : X.carrier, u ≠ 0 ∧ X.diff ∅ z u = 0 ∧ (∀ ε : ℂ, Y.sign w = ε • w → X.sign u = ε • u) ∧
      ∀ s : StrongGroup G n ℓ, strongIncl G n ℓ s • z = z → ∀ c : ℂ,
        Y.rep (strongIncl G n ℓ s) w = c • w → X.rep (strongIncl G n ℓ s) u = c • u := by
  obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor homotopic).map_surjective e.inv
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor homotopic).map_surjective e.hom
  have h : (CategoryTheory.Quotient.functor homotopic).map (f ≫ g) =
      (CategoryTheory.Quotient.functor homotopic).map (𝟙 Y) := by
    rw [CategoryTheory.Functor.map_comp, hf, hg, e.inv_hom_id, CategoryTheory.Functor.map_id]
  obtain ⟨k, -, hk⟩ := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h
  have hgf : g.field ∅ z (f.field ∅ z w) = w := by
    have h := congrFun (congrFun (hk (Forms.single ∅ fun _ => w)
      (BorelSpace.single_mem_cochains _ (const_mem_regularMaps w))) ∅) z
    rw [Pi.add_apply, Pi.add_apply, act_apply_empty, total_apply_empty, act_apply_empty,
      act_apply_empty, total_apply_empty, Forms.single_apply_self, hz] at h
    have hc : (f ≫ g).field ∅ z w = g.field ∅ z (f.field ∅ z w) := by
      simp [comp_field, BorelSpace.compField, Forms.mul]
    have hi : Hom.field (𝟙 Y) ∅ z w = w := by
      simp [id_field, BorelSpace.idField, Forms.single_apply_self]
    simp only [Pi.sub_apply, LinearMap.sub_apply, hc, hi, LinearMap.zero_apply, map_zero,
      add_zero, sub_eq_zero] at h
    exact h
  refine ⟨f.field ∅ z w, fun h0 => hw ?_, ?_, fun ε hε => ?_, fun s hs c hc => ?_⟩
  · rw [← hgf, h0, map_zero]
  · rw [← f.field_empty_diff, hz, LinearMap.zero_apply, map_zero]
  · have := f.homogeneous.parity ∅ z w
    rw [this, hε, map_smul]
    simp
  · have := f.homogeneous.equivariant s ∅ z w
    rw [hs, hc, map_smul] at this
    simpa using this.symm

end MatrixFactorization.EquivariantFactorization
