import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Orbit

/-!
# The coaction on functions on an orbit

A group acts on the functions on itself, with parameters in `R`.  A stable subalgebra `B` over `R`
is a comodule, and its invariants are the elements of `R`.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_orbitCoaction`: the comodule.
* `ClassicalLanglands.BunG.TwoChartTorsor.coaction_eq_iff`: its invariants.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_parameters`: the average is linear over them.
-/

noncomputable section

open TensorProduct Coalgebra

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B]

variable (H) in
/-- The action on functions on the group is natural in the parameters. -/
theorem map_orbitAction (f : B →ₐ[k] R) (z : B ⊗[k] H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (AlgHom.id k H)
      (orbitAction (k := k) H B z) =
        orbitAction (k := k) H R (Algebra.TensorProduct.map f (AlgHom.id k H) z) := by
  have h (b : B) (y : H ⊗[k] H) : Algebra.TensorProduct.map (Algebra.TensorProduct.map f
      (AlgHom.id k H)) (AlgHom.id k H) ((Algebra.TensorProduct.assoc k k B B H H).symm (b ⊗ₜ y)) =
        (Algebra.TensorProduct.assoc k k R R H H).symm (f b ⊗ₜ y) := by
    induction y with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul y z => rfl
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b x => exact h b _

variable (H) in
/-- Values at the unit element are natural in the parameters. -/
theorem valueAtOne_map (f : B →ₐ[k] R) (z : B ⊗[k] H) :
    valueAtOne (k := k) H R (Algebra.TensorProduct.map f (AlgHom.id k H) z) =
      f (valueAtOne (k := k) H B z) := by
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b x => simp [valueAtOne]

/-- The action on functions on the group is coassociative. -/
theorem map_orbitAction_orbitAction (z : R ⊗[k] H) :
    Algebra.TensorProduct.map ((orbitAction (k := k) H R).restrictScalars k) (AlgHom.id k H)
      (orbitAction (k := k) H R z) =
        orbitAction (k := k) H (R ⊗[k] H) (orbitAction (k := k) H R z) := by
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r x =>
    let Θ : H ⊗[k] (H ⊗[k] H) →ₗ[k] ((R ⊗[k] H) ⊗[k] H) ⊗[k] H :=
      (TensorProduct.assoc k (R ⊗[k] H) H H).symm.toLinearMap ∘ₗ
        (TensorProduct.mk k R H r).rTensor (H ⊗[k] H)
    have h₁ (y : H ⊗[k] H) : Algebra.TensorProduct.map
        ((orbitAction (k := k) H R).restrictScalars k) (AlgHom.id k H)
          ((Algebra.TensorProduct.assoc k k R R H H).symm (r ⊗ₜ y)) =
            Θ (TensorProduct.assoc k H H H (comul.rTensor H y)) := by
      induction y with
      | zero => simp
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul g l =>
        have h (y : H ⊗[k] H) : (Algebra.TensorProduct.assoc k k R R H H).symm (r ⊗ₜ y) ⊗ₜ[k] l =
            Θ (TensorProduct.assoc k H H H (y ⊗ₜ l)) := by
          induction y with
          | zero => simp
          | add y z hy hz => simp only [tmul_add, map_add, add_tmul, hy, hz]
          | tmul g h => rfl
        exact h _
    have h₂ (y : H ⊗[k] H) : orbitAction (k := k) H (R ⊗[k] H)
        ((Algebra.TensorProduct.assoc k k R R H H).symm (r ⊗ₜ y)) = Θ (comul.lTensor H y) := by
      induction y with
      | zero => simp
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul g l => rfl
    exact (h₁ _).trans ((congrArg Θ (Coalgebra.coassoc_apply x)).trans (h₂ _).symm)

/-- The value at the unit element of a translated function. -/
theorem valueAtOne_orbitAction (z : R ⊗[k] H) :
    valueAtOne (k := k) H (R ⊗[k] H) (orbitAction (k := k) H R z) = z := by
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r x =>
    have h (y : H ⊗[k] H) : valueAtOne (k := k) H (R ⊗[k] H)
        ((Algebra.TensorProduct.assoc k k R R H H).symm (r ⊗ₜ y)) =
          r ⊗ₜ TensorProduct.rid k H (counit.lTensor H y) := by
      induction y with
      | zero => simp
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul g l => simp [valueAtOne]
    refine (h _).trans ?_
    change r ⊗ₜ TensorProduct.rid k H (counit.lTensor H (comul x)) = r ⊗ₜ x
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- Functions that do not change are constant. -/
theorem eq_tmul_one_of_orbitAction_eq {z : R ⊗[k] H} (h : orbitAction (k := k) H R z = z ⊗ₜ 1) :
    z = valueAtOne (k := k) H R z ⊗ₜ 1 := by
  let v := Algebra.TensorProduct.map ((valueAtOne (k := k) H R).restrictScalars k) (AlgHom.id k H)
  have hv (z : R ⊗[k] H) : v (orbitAction (k := k) H R z) = z := by
    induction z with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul r x =>
      have h (y : H ⊗[k] H) : v ((Algebra.TensorProduct.assoc k k R R H H).symm (r ⊗ₜ y)) =
          r ⊗ₜ TensorProduct.lid k H (counit.rTensor H y) := by
        induction y with
        | zero => simp
        | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
        | tmul g l => simp [v, valueAtOne, smul_tmul]
      refine (h _).trans ?_
      change r ⊗ₜ TensorProduct.lid k H (counit.rTensor H (comul x)) = r ⊗ₜ x
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  exact (hv z).symm.trans ((congrArg v h).trans (by simp [v]))

section Subalgebra

variable {j : B →ₐ[k] R ⊗[k] H} (hj : Function.Injective j) {ρ : B →ₐ[k] B ⊗[k] H}
  (h : ∀ b, Algebra.TensorProduct.map j (AlgHom.id k H) (ρ b) = orbitAction (k := k) H R (j b))

include hj h

/-- The action on a stable algebra of functions is coassociative. -/
theorem map_coaction (b : B) : Algebra.TensorProduct.map ρ (AlgHom.id k H) (ρ b) =
    orbitAction (k := k) H B (ρ b) := by
  have hinj {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
      {f : A →ₐ[k] A'} (hf : Function.Injective f) :
      Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := H) f.toLinearMap hf
  refine hinj (hinj hj) ?_
  rw [map_orbitAction, h, ← map_orbitAction_orbitAction, ← h]
  have h₁ : (Algebra.TensorProduct.map (Algebra.TensorProduct.map j (AlgHom.id k H))
      (AlgHom.id k H)).comp (Algebra.TensorProduct.map ρ (AlgHom.id k H)) =
        (Algebra.TensorProduct.map ((orbitAction (k := k) H R).restrictScalars k)
          (AlgHom.id k H)).comp (Algebra.TensorProduct.map j (AlgHom.id k H)) :=
    Algebra.TensorProduct.ext' fun b x => by simp [h]
  exact DFunLike.congr_fun h₁ (ρ b)

/-- The value of the action at the unit element. -/
theorem valueAtOne_coaction (b : B) : valueAtOne (k := k) H B (ρ b) = b :=
  hj ((valueAtOne_map H j _).symm.trans
    ((congrArg _ (h b)).trans (valueAtOne_orbitAction (j b))))

/-- **Stable algebras of functions on the group are comodules.** -/
theorem exists_orbitCoaction : ∃ σ : RightComodule k H B, σ.coact = ρ.toLinearMap := by
  refine ⟨⟨ρ.toLinearMap, LinearMap.ext fun b => ?_, LinearMap.ext fun b => ?_⟩, rfl⟩
  · have h₁ := congrArg (TensorProduct.assoc k B H H) (map_coaction hj h b)
    refine h₁.trans ?_
    exact (TensorProduct.assoc k B H H).apply_symm_apply _
  · exact valueAtOne_coaction hj h b

/-- **Invariant functions on the orbit** are the parameters. -/
theorem coaction_eq_iff {b : B} : ρ b = b ⊗ₜ 1 ↔ ∃ r : R, j b = r ⊗ₜ 1 := by
  refine ⟨fun hb => ⟨_, eq_tmul_one_of_orbitAction_eq (by rw [← h, hb]; simp)⟩, fun ⟨r, hr⟩ => ?_⟩
  have h₁ : orbitAction (k := k) H R (j b) = j b ⊗ₜ 1 := by
    rw [hr]
    exact (orbitAction (k := k) H R).commutes r
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.toLinearMap hj
    ((h b).trans h₁)

end Subalgebra

/-- A coaction with invariants `R` makes `B` an algebra over `R`, after any automorphism of `R`; an
augmentation and the average over the group are linear over `R`. -/
theorem exists_parameters {ρ : B →ₐ[k] B ⊗[k] H} {σ : RightComodule k H B}
    (hσ : σ.coact = ρ.toLinearMap) {f : R →ₐ[k] B} (hf : f.toRingHom.FiniteType)
    (hρ : ∀ b, ρ b = b ⊗ₜ 1 ↔ b ∈ Set.range f) {s₀ : B →ₐ[k] R} (hs : ∀ r, s₀ (f r) = r)
    (θ : R ≃ₐ[k] R) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (_ : Algebra R B) (_ : IsScalarTower k R B) (_ : Algebra.FiniteType R B) (s : B →ₐ[R] R)
      (ν : B →ₗ[R] R), (∀ r, algebraMap R B r = f (θ r)) ∧ (∀ b, θ (s b) = s₀ b) ∧
        ∀ b, algebraMap R B (ν b) = TensorProduct.rid k B (μ.lTensor B (ρ b)) := by
  let : Algebra R B := (f.comp θ.toAlgHom).toRingHom.toAlgebra
  have hR (r : R) : algebraMap R B r = f (θ r) := rfl
  have h₁ : IsScalarTower k R B := .of_algebraMap_eq fun x => ((f.comp θ.toAlgHom).commutes x).symm
  have h₂ : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.1
    (hf.comp (.of_surjective θ.toAlgHom.toRingHom θ.surjective))
  let s : B →ₐ[R] R := { θ.symm.toAlgHom.comp s₀ with
    commutes' := fun r => (congrArg θ.symm (hs (θ r))).trans (θ.symm_apply_apply r) }
  have hθs (b : B) : θ (s b) = s₀ b := θ.apply_symm_apply _
  have hav (b : B) : TensorProduct.rid k B (μ.lTensor B (ρ b)) = σ.reynolds μ b := by
    rw [σ.reynolds_apply, hσ]
    rfl
  have hs' (b : B) : algebraMap R B (s (σ.reynolds μ b)) = σ.reynolds μ b := by
    obtain ⟨r, hr⟩ := (hρ (σ.reynolds μ b)).1
      ((LinearMap.congr_fun hσ _).symm.trans (σ.reynolds_mem_invariants hμ b))
    rw [hR, hθs, ← hr, hs]
  refine ⟨this, h₁, h₂, s, ⟨⟨fun b => s (σ.reynolds μ b), fun b b' => by simp only [map_add]⟩,
    fun r b => ?_⟩, hR, hθs, fun b => (hs' b).trans (hav b).symm⟩
  have h₃ : σ.reynolds μ (r • b) = r • σ.reynolds μ b := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact RightComodule.IsAlgebraCoaction.reynolds_mul ⟨(LinearMap.congr_fun hσ 1).trans ρ.map_one,
      fun a b => by rw [hσ]; exact map_mul ρ a b⟩ μ
        ((LinearMap.congr_fun hσ _).trans ((hρ _).2 ⟨θ r, rfl⟩)) b
  change s (σ.reynolds μ (r • b)) = r • s (σ.reynolds μ b)
  rw [h₃, map_smul]

end ClassicalLanglands.BunG.TwoChartTorsor
