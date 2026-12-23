/-
The projections to the simple summands of the unit of a multifusion 2-category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Functions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Numbered

/-!
# Projections to the simple summands of the unit

The simple summands of the unit of a multifusion 2-category with centre `sVect` are its points.  The
endomorphisms of the identity of the unit are the functions on them, so every point has its
projection.

## Main definitions

* `FurtherProofs.MultifusionClassification.SuperMultifusion.Point.projection`: the projection to a
  simple summand.
* `FurtherProofs.MultifusionClassification.SuperMultifusion.framed`: a multifusion 2-category with
  the projections to its numbered simple summands.

## Main results

* `FurtherProofs.MultifusionClassification.SuperMultifusion.isDecomposed_framed`: they split the
  unit.
* `FurtherProofs.MultifusionClassification.SuperMultifusion.exists_framed_eq`: every splitting is
  of this kind.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification.SuperMultifusion

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : SuperMultifusion k}

instance : Finite X.Point := by
  classical
  have := isMultifusion_endUnit X.isMultifusion
  have : Module.Finite k X.Unit := IsLocallyFinite.finite_hom _ _
  let F : X.Unit →ₗ[k] X.Point → k := LinearMap.pi Point.toFun
  have : Module.Finite k (X.Point → k) := Module.Finite.of_surjective F X.bijective_toFun.2
  exact (Pi.linearIndependent_single_one X.Point k).finite_of_isNoetherian

instance : Nonempty X.Point := by
  by_contra h
  rw [not_nonempty_iff] at h
  let J := X.toCentralCat.central
  have := X.isEquivalence_lift
  have h0 : 𝟙 (𝟙_ (X.toCentralCat.toGrayCat.EndUnit 0)) = 0 :=
    X.bijective_toFun.1 (funext fun χ => (h.false χ).elim)
  have : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  refine id_nonzero (𝟙_ (SuperVec k).1) (J.lift.map_injective (LinearGrayCat.CentralEnd.Hom.ext
    (funext fun i => ?_)))
  obtain rfl := Subsingleton.elim i 0
  let e := Functor.Monoidal.εIso (J.fn 0)
  refine (cancel_epi e.hom).1 ?_
  rw [← Category.id_comp e.hom, h0, Limits.zero_comp]
  exact Limits.zero_comp.trans Limits.zero_comp.symm

/-- The projection to a simple summand of the unit. -/
noncomputable def Point.projection (χ : X.Point) : X.Unit :=
  open Classical in (X.bijective_toFun.2 fun χ' => if χ' = χ then 1 else 0).choose

open Classical in
theorem Point.toFun_projection (χ χ' : X.Point) :
    χ'.toFun χ.projection = if χ' = χ then 1 else 0 :=
  congrFun (X.bijective_toFun.2 fun χ' => if χ' = χ then 1 else 0).choose_spec χ'

theorem Point.toFun_projection_self (χ : X.Point) : χ.toFun χ.projection = 1 := by
  rw [toFun_projection, if_pos rfl]

theorem Point.toFun_projection_of_ne {χ χ' : X.Point} (h : χ' ≠ χ) :
    χ'.toFun χ.projection = 0 := by
  rw [toFun_projection, if_neg h]

theorem unitMap_projection (Φ : X ⟶ Y) (χ : X.Point) :
    unitMap Φ χ.projection = (Point.equiv Φ χ).projection := by
  classical
  refine Y.bijective_toFun.1 (funext fun χ' => ?_)
  obtain ⟨χ', rfl⟩ := (Point.equiv Φ).surjective χ'
  change (Point.equiv Φ χ').toFun _ = (Point.equiv Φ χ').toFun _
  rw [Point.equiv_toFun, Point.toFun_projection, Point.toFun_projection]
  simp

/-- A linear Gray monoid with the projections to the simple summands of its unit. -/
noncomputable abbrev framed {n : ℕ} (X : SuperMultifusion k) (ν : Fin (n + 1) ≃ X.Point) :
    Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1 := ⟨X.toCentralCat, fun i => (ν i).projection⟩

/-- The projections split the unit. -/
theorem isDecomposed_framed {n : ℕ} (ν : Fin (n + 1) ≃ X.Point) : (X.framed ν).IsDecomposed where
  idempotent i := by
    classical
    refine X.bijective_toFun.1 (funext fun χ => (χ.map_mul _ _).trans ?_)
    change χ.toFun (ν i).projection * χ.toFun (ν i).projection = χ.toFun (ν i).projection
    rw [Point.toFun_projection]
    split_ifs <;> simp
  orthogonal {i j} h := by
    classical
    refine X.bijective_toFun.1 (funext fun χ => (χ.map_mul _ _).trans ?_)
    change χ.toFun (ν i).projection * χ.toFun (ν j).projection = χ.toFun 0
    rw [Point.toFun_projection, Point.toFun_projection, map_zero]
    split_ifs with h₁ h₂
    · exact absurd (ν.injective (h₁.symm.trans h₂)) h
    all_goals simp
  sum_eq := by
    classical
    refine X.bijective_toFun.1 (funext fun χ => (map_sum χ.toFun _ _).trans ?_)
    obtain ⟨i, rfl⟩ := ν.surjective χ
    refine (Finset.sum_congr rfl fun j _ => Point.toFun_projection (ν j) (ν i)).trans ?_
    simpa using (ν i).map_one.symm
  minimal i a := by
    classical
    refine ⟨(ν i).toFun a, X.bijective_toFun.1 (funext fun χ => (χ.map_mul _ _).trans
      (Eq.trans ?_ (map_smul χ.toFun _ _).symm))⟩
    change χ.toFun (ν i).projection * χ.toFun a = (ν i).toFun a * χ.toFun (ν i).projection
    rw [Point.toFun_projection]
    split_ifs with h
    · rw [h, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  ne_zero i h := by
    have h₁ := (ν i).toFun_projection_self
    rw [show (ν i).projection = 0 from h, map_zero] at h₁
    exact zero_ne_one h₁

/-- **Every splitting of the unit is given by a numbering of its simple summands.** -/
theorem exists_framed_eq {n : ℕ} {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1}
    (hX : X.IsSplit) :
    ∃ ν : Fin (n + 1) ≃ Point ⟨X.toCentralCat, hX.isMultifusion, hX.isEquivalence_lift⟩,
      framed _ ν = X := by
  classical
  let Y : SuperMultifusion k := ⟨X.toCentralCat, hX.isMultifusion, hX.isEquivalence_lift⟩
  let e (i : Fin (n + 1)) : Y.Unit := X.frame i
  have he (i : Fin (n + 1)) : e i ≠ 0 := hX.ne_zero i
  choose c hc using fun i (a : Y.Unit) => hX.minimal i a
  have hc' (i : Fin (n + 1)) (a : Y.Unit) : e i ≫ a = c i a • e i := hc i a
  have hu (i : Fin (n + 1)) {r s : k} (h : r • e i = s • e i) : r = s :=
    smul_left_injective k (he i) h
  let χ (i : Fin (n + 1)) : Y.Point :=
    { toFun :=
        { toFun := c i
          map_add' := fun a b => hu i (by
            rw [← hc', Preadditive.comp_add, hc', hc', add_smul])
          map_smul' := fun r a => hu i (by
            rw [← hc', Linear.comp_smul, hc', smul_smul]
            rfl) }
      map_mul := fun a b => hu i (by
        change c i (a ≫ b) • e i = (c i a * c i b) • e i
        rw [← hc', ← Category.assoc, hc', Linear.smul_comp, hc', smul_smul])
      map_one := hu i (by
        change c i (𝟙 _) • e i = (1 : k) • e i
        rw [← hc', Category.comp_id, one_smul]) }
  have hχ (i j : Fin (n + 1)) : (χ i).toFun (e j) = if i = j then 1 else 0 := hu i (by
    change c i (e j) • e i = _
    rw [← hc']
    split_ifs with h
    · subst h
      rw [one_smul]
      exact hX.idempotent i
    · rw [zero_smul]
      exact hX.orthogonal h)
  have hinj : Function.Injective χ := fun i j hij => by
    by_contra h
    have h₁ := hχ i i
    rw [hij, hχ, if_neg (Ne.symm h), if_pos rfl] at h₁
    exact zero_ne_one h₁
  have hsurj : Function.Surjective χ := fun ψ => by
    have h₁ : ∑ i, ψ.toFun (e i) = 1 :=
      (map_sum ψ.toFun _ _).symm.trans ((congrArg ψ.toFun hX.sum_eq).trans ψ.map_one)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁.trans_ne one_ne_zero)
    refine ⟨i, Point.ext_toFun fun a => mul_left_cancel₀ hi ?_⟩
    rw [← ψ.map_mul, hc', map_smul, smul_eq_mul, mul_comm]
    rfl
  let ν : Fin (n + 1) ≃ Y.Point := Equiv.ofBijective χ ⟨hinj, hsurj⟩
  refine ⟨ν, congrArg (Framed.mk X.toCentralCat) (funext fun i => Y.bijective_toFun.1
    (funext fun ψ => ?_))⟩
  obtain ⟨j, rfl⟩ := ν.surjective ψ
  refine (Point.toFun_projection (ν i) (ν j)).trans (Eq.trans ?_ (hχ j i).symm)
  simp

end FurtherProofs.MultifusionClassification.SuperMultifusion
