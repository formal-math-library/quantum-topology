/-
A braided equivalence of two categories from towers with the same parameters on the endomorphisms
of the tensor powers of their generating objects.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BraidedReconstruction
import Canon.Lemmas.KazhdanWenzl.BCD.PowerBraided
import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness of a category from its tower

* `TubaWenzl.Tower.IsPowerTower`: a tower on the endomorphism algebras of the tensor powers of a
  self-dual object whose crossings and cups over caps are, up to the scalar `γ`, the braiding and
  the cup–caps.
* `TubaWenzl.Tower.IsPowerTower.pow_four_eq_one`: the scalar is a fourth root of unity.
* `TubaWenzl.Tower.IsPowerTower.exists_braided_functor`: a braided functor from a category with a
  power tower that is reached by its generators to one with a power tower for the same parameters.
* `TubaWenzl.Tower.exists_braided_equivalence`: two such categories with the same `γ` and the same
  parameters are braided equivalent, respecting the generating objects, when their towers are
  nondegenerate and no larger than a nondegenerate generated tower with these parameters.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe w v u v' u' z

variable {k : Type w} [Field k] {P : Param k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C'] [BraidedCategory C']
  {X : C} {X' : C'}

namespace Tower

/-- The tower on the endomorphism algebras of the tensor powers of `X` has as inclusions the
tensoring with `X`, as crossings the braiding divided by `γ`, and as cups over caps the cup–caps
of the pairing `p` times `γ ^ 2`, the loop value of `p` being `d / γ ^ 2`. The zigzag identities of
`p` leave only the fourth roots of unity for `γ` (`IsPowerTower.pow_four_eq_one`). -/
structure IsPowerTower (T : Tower P fun n => End (lpow X n)) (p : ExactPairing X X) (γ : k) :
    Prop where
  /-- The inclusions tensor with `X`. -/
  incl_eq : ∀ n (x : End (lpow X n)), T.incl n x = x ▷ X
  /-- The crossings are the braiding divided by `γ`. -/
  g_eq : ∀ n, (T.g n : End (lpow X (n + 2))) = γ⁻¹ • lastTwo (β_ X X).hom (lpow X n)
  /-- The cups over caps are the cup–caps times `γ ^ 2`. -/
  e_eq : ∀ n, T.e n = γ ^ 2 • lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X n)
  /-- The loop value of the pairing. -/
  loop : p.coevaluation' ≫ p.evaluation' = (P.d / γ ^ 2) • 𝟙 (𝟙_ C)

variable {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}

/-- The crossings of a power tower are placed braidings. -/
theorem IsPowerTower.gAt_eq (hT : T.IsPowerTower p γ) :
    ∀ {n i : ℕ}, i + 2 ≤ n →
      (T.gAt n i : End (lpow X n)) = γ⁻¹ • ePlace (β_ X X).hom n i := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i + 1 = n
    · subst h
      rw [gAt_last, hT.g_eq, ePlace_last]
    · rw [T.coe_gAt_succ (by omega), hT.incl_eq, ih (by omega), ePlace_succ _ (by omega)]
      exact MonoidalLinear.smul_whiskerRight _ _ _

/-- The cups over caps of a power tower are placed cup–caps. -/
theorem IsPowerTower.eAt_eq (hT : T.IsPowerTower p γ) :
    ∀ {n i : ℕ}, i + 2 ≤ n →
      T.eAt n i = γ ^ 2 • ePlace (p.evaluation' ≫ p.coevaluation') n i := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i + 1 = n
    · subst h
      rw [eAt_last, hT.e_eq, ePlace_last]
    · rw [T.eAt_succ (by omega), hT.incl_eq, ih (by omega), ePlace_succ _ (by omega)]
      exact MonoidalLinear.smul_whiskerRight _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [Linear k C]
  [BraidedCategory C] in
/-- An endomorphism of `X ⊗ X` is determined by its copy on the second tensor power. -/
theorem lastTwo_tensorUnit_injective {f g : X ⊗ X ⟶ X ⊗ X}
    (h : lastTwo f (𝟙_ C) = lastTwo g (𝟙_ C)) : f = g := by
  rwa [lastTwo_tensorUnit, lastTwo_tensorUnit, cancel_epi, cancel_mono] at h

/-- The scalar of a power tower is a fourth root of unity: on three strands both the cup–caps of
the pairing and their multiples by `γ ^ 2` satisfy `e e' e = e`. -/
theorem IsPowerTower.pow_four_eq_one (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (h : 𝟙 (𝟙_ C) ≠ 0) : γ ^ 4 = 1 := by
  let E := p.evaluation' ≫ p.coevaluation'
  have hz : lastTwo E (lpow X 1) ≫ lastTwo E (lpow X 0) ▷ X ≫ lastTwo E (lpow X 1) =
      lastTwo E (lpow X 1) := by
    have hc : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
        lastThree (f ≫ g) (lpow X 0) = lastThree f (lpow X 0) ≫ lastThree g (lpow X 0) :=
      fun f g => by simp [lastThree]
    have h := congrArg (fun f => lastThree f (lpow X 0)) (SelfDual.cupCap_last_first_last X)
    rw [hc, hc] at h
    rw [← lastThree_whiskerRight]
    exact lastThree_lastTwo E (lpow X 0) ▸ h
  have hrel := T.e_e_e 0
  rw [hT.incl_eq, hT.e_eq, hT.e_eq] at hrel
  change (γ ^ 2 • lastTwo E (lpow X 1)) ≫ (γ ^ 2 • lastTwo E (lpow X 0)) ▷ X ≫
    (γ ^ 2 • lastTwo E (lpow X 1)) = γ ^ 2 • lastTwo E (lpow X 1) at hrel
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hz,
    smul_smul] at hrel
  by_contra hne
  have hE : lastTwo E (lpow X 1) = 0 := by
    have h' := sub_eq_zero.2 hrel
    rw [← sub_smul] at h'
    refine (smul_eq_zero.1 h').resolve_left fun h0 => hne (mul_left_cancel₀ (pow_ne_zero 2 hγ) ?_)
    linear_combination h0
  have h0 : (0 : End (lpow X 2)) = 1 := by
    rw [← T.cond_e 1, hT.e_eq]
    exact ((congrArg _ ((congrArg _ hE).trans (smul_zero _))).trans (map_zero _)).symm
  have hsub := subsingleton_of_zero_eq_one h0
  have h2 : 𝟙 (X ⊗ X) = 0 := lastTwo_tensorUnit_injective (hsub.elim _ _)
  have hl := hT.loop
  rw [← Category.id_comp p.evaluation', h2, zero_comp, comp_zero, eq_comm, smul_eq_zero] at hl
  exact hl.elim (div_ne_zero P.d_ne (pow_ne_zero 2 hγ)) h

variable (k) in
/-- The inverse of the parameter `r`, scaled: the eigenvalue of the braiding on the cup. -/
def unitEigenvalue (P : Param k) (γ : k) : k := γ * (P.r : k)⁻¹

/-- In a power tower the braiding fixes the line of the cup. -/
theorem IsPowerTower.cup_braiding (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) :
    p.coevaluation' ≫ (β_ X X).hom = unitEigenvalue k P γ • p.coevaluation' := by
  have h : lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) ≫
      lastTwo (β_ X X).hom (lpow X 0) =
        unitEigenvalue k P γ • lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) := by
    have h := T.g_mul_e 0
    rw [hT.g_eq, hT.e_eq] at h
    change (γ ^ 2 • _) ≫ (γ⁻¹ • _) = _ at h
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at h
    have h' := congrArg ((γ * (γ ^ 2)⁻¹) • ·) h
    simp only [smul_smul] at h'
    have e1 : γ * (γ ^ 2)⁻¹ * (γ⁻¹ * γ ^ 2) = 1 := by field_simp
    have e1' : γ * (γ ^ 2)⁻¹ * (γ ^ 2 * γ⁻¹) = 1 := by field_simp
    have e2 : γ * (γ ^ 2)⁻¹ * ((P.r : k)⁻¹ * γ ^ 2) = unitEigenvalue k P γ := by
      rw [unitEigenvalue]
      field_simp
    simpa only [e1, e1', e2, one_smul] using h'
  rw [← lastTwo_comp, ← lastTwoAlgHom_apply k, ← lastTwoAlgHom_apply k, ← map_smul,
    lastTwoAlgHom_apply, lastTwoAlgHom_apply] at h
  have h' := lastTwo_tensorUnit_injective h
  have hne : P.d / γ ^ 2 ≠ 0 := div_ne_zero P.d_ne (pow_ne_zero 2 hγ)
  refine smul_right_injective _ hne ?_
  calc (P.d / γ ^ 2) • (p.coevaluation' ≫ (β_ X X).hom)
      = p.coevaluation' ≫ (p.evaluation' ≫ p.coevaluation') ≫ (β_ X X).hom := by
        rw [Category.assoc, reassoc_of% hT.loop, Linear.smul_comp, Category.id_comp]
    _ = p.coevaluation' ≫ (unitEigenvalue k P γ • (p.evaluation' ≫ p.coevaluation')) :=
        congrArg (p.coevaluation' ≫ ·) h'
    _ = (P.d / γ ^ 2) • (unitEigenvalue k P γ • p.coevaluation') := by
        rw [Linear.comp_smul, reassoc_of% hT.loop, Linear.smul_comp, Category.id_comp, smul_comm]

/-- In a power tower the braiding fixes the line of the cap. -/
theorem IsPowerTower.braiding_cap (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) :
    (β_ X X).hom ≫ p.evaluation' = unitEigenvalue k P γ • p.evaluation' := by
  have h : lastTwo (β_ X X).hom (lpow X 0) ≫
      lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) =
        unitEigenvalue k P γ • lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) := by
    have h := T.e_mul_g 0
    rw [hT.g_eq, hT.e_eq] at h
    change (γ⁻¹ • _) ≫ (γ ^ 2 • _) = _ at h
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at h
    have h' := congrArg ((γ * (γ ^ 2)⁻¹) • ·) h
    simp only [smul_smul] at h'
    have e1 : γ * (γ ^ 2)⁻¹ * (γ⁻¹ * γ ^ 2) = 1 := by field_simp
    have e1' : γ * (γ ^ 2)⁻¹ * (γ ^ 2 * γ⁻¹) = 1 := by field_simp
    have e2 : γ * (γ ^ 2)⁻¹ * ((P.r : k)⁻¹ * γ ^ 2) = unitEigenvalue k P γ := by
      rw [unitEigenvalue]
      field_simp
    simpa only [e1, e1', e2, one_smul] using h'
  rw [← lastTwo_comp, ← lastTwoAlgHom_apply k, ← lastTwoAlgHom_apply k, ← map_smul,
    lastTwoAlgHom_apply, lastTwoAlgHom_apply] at h
  have h' := lastTwo_tensorUnit_injective h
  have hne : P.d / γ ^ 2 ≠ 0 := div_ne_zero P.d_ne (pow_ne_zero 2 hγ)
  refine smul_right_injective _ hne ?_
  calc (P.d / γ ^ 2) • ((β_ X X).hom ≫ p.evaluation')
      = ((β_ X X).hom ≫ (p.evaluation' ≫ p.coevaluation')) ≫ p.evaluation' := by
        rw [Category.assoc, Category.assoc, hT.loop, Linear.comp_smul, Linear.comp_smul,
          Category.comp_id]
    _ = (unitEigenvalue k P γ • (p.evaluation' ≫ p.coevaluation')) ≫ p.evaluation' :=
        congrArg (· ≫ p.evaluation') h'
    _ = (P.d / γ ^ 2) • (unitEigenvalue k P γ • p.evaluation') := by
        rw [Linear.smul_comp, Category.assoc, hT.loop, Linear.comp_smul, Category.comp_id,
          smul_comm]

/-- In a power tower the braiding satisfies the quadratic relation with the eigenvalues `γ q` and
`-γ q⁻¹` modulo the cup–cap. -/
theorem IsPowerTower.quadratic (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) :
    ((β_ X X).hom - (γ * P.q) • 𝟙 (X ⊗ X)) ≫
        ((β_ X X).hom - (-(γ * (P.q : k)⁻¹)) • 𝟙 (X ⊗ X)) =
      (-(γ ^ 4 * P.eta * (P.r : k)⁻¹)) • (p.evaluation' ≫ p.coevaluation') := by
  have h : (T.g 0 : End (lpow X 2)) * T.g 0 - P.eta • (T.g 0 : End (lpow X 2)) - 1 =
      -(P.eta * (P.r : k)⁻¹) • T.e 0 := by
    have h := congrArg ((T.g 0 : End (lpow X 2)) * ·) (T.skein 0)
    simp only [mul_sub, Units.mul_inv, mul_smul_comm, mul_one, T.g_mul_e, smul_sub, smul_smul] at h
    linear_combination (norm := module) h
  have hgs : (T.g 0 : End (lpow X 2)) =
      lastTwoAlgHom k X (lpow X 0) (γ⁻¹ • ((β_ X X).hom : End (X ⊗ X))) := by
    rw [map_smul, lastTwoAlgHom_apply]
    exact hT.g_eq 0
  have hes : T.e 0 = lastTwoAlgHom k X (lpow X 0)
      (γ ^ 2 • (p.evaluation' ≫ p.coevaluation' : End (X ⊗ X))) := by
    rw [map_smul, lastTwoAlgHom_apply]
    exact hT.e_eq 0
  rw [hgs, hes, ← map_mul, ← map_smul, ← map_sub, ← map_one (lastTwoAlgHom k X (lpow X 0)),
    ← map_sub, ← map_smul] at h
  have h' := lastTwo_tensorUnit_injective (show lastTwo _ (𝟙_ C) = lastTwo _ (𝟙_ C) from h)
  have key : (β_ X X).hom ≫ (β_ X X).hom = (γ * P.eta) • (β_ X X).hom + γ ^ 2 • 𝟙 (X ⊗ X) +
      (-(γ ^ 4 * P.eta * (P.r : k)⁻¹)) • (p.evaluation' ≫ p.coevaluation') := by
    have h'' := congrArg (γ ^ 2 • ·) h'
    simp only [End.mul_def, End.one_def, Linear.smul_comp, Linear.comp_smul, smul_sub,
      smul_smul] at h''
    linear_combination (norm := skip) h''
    match_scalars
    · field_simp
      ring
    · ring
    · field_simp
      ring
    · ring
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, smul_sub, smul_smul]
  rw [key]
  match_scalars
  · simp only [Param.eta]
    ring
  · field_simp
    ring
  · ring

variable {T' : Tower P fun n => End (lpow X' n)} {p' : ExactPairing X' X'}
  {R : ℕ → Type z} [∀ n, Ring (R n)] [∀ n, Algebra k (R n)]

/-- The endomorphisms of the powers are generated by the braidings and the cup–caps, when the
generators of a power tower reach every level. -/
theorem IsPowerTower.adjoin_eq_top (hT : T.IsPowerTower p γ) {m : ℕ}
    (hs : Function.Surjective (T.genHom m)) :
    Algebra.adjoin k {x : End (lpow X m) | ∃ i, i + 2 ≤ m ∧ (x = ePlace (β_ X X).hom m i ∨
      x = ePlace (p.evaluation' ≫ p.coevaluation') m i)} = ⊤ := by
  refine Algebra.eq_top_iff.2 fun x => ?_
  obtain ⟨y, rfl⟩ := hs x
  set A := Algebra.adjoin k {x : End (lpow X m) | ∃ i, i + 2 ≤ m ∧
    (x = ePlace (β_ X X).hom m i ∨ x = ePlace (p.evaluation' ≫ p.coevaluation') m i)}
  have hg : ∀ i : Fin (m - 1),
      (T.gAt m i : End (lpow X m)) ∈ A ∧ T.eAt m i ∈ A := fun i => by
    have hi : (i : ℕ) + 2 ≤ m := by omega
    rw [hT.gAt_eq hi, hT.eAt_eq hi]
    refine ⟨Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _,
      Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _⟩
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  induction y using BWMAlgebra.induction with
  | halg s =>
    rw [AlgHom.commutes]
    exact A.algebraMap_mem s
  | hg i => exact (T.genHom_g m i).symm ▸ (hg i).1
  | hginv i =>
    rw [BWMAlgebra.g_inv_eq, map_sub, map_smul, map_sub, map_one, genHom_g, genHom_e]
    exact sub_mem (hg i).1 (Subalgebra.smul_mem _ (sub_mem (hg i).2 (one_mem _)) _)
  | he i => exact (T.genHom_e m i).symm ▸ (hg i).2
  | hadd x y hx hy => exact (map_add (T.genHom m) x y).symm ▸ add_mem hx hy
  | hmul x y hx hy => exact (map_mul (T.genHom m) x y).symm ▸ mul_mem hx hy

/-- The functor between the categories of tensor powers given by two power towers for the same
scalar `γ` and the same parameters, when the generators of the first reach every level and their
combinations that vanish in the first tower vanish in the second. It is an isomorphism if the
generators of the second tower reach every level as well, with the same kernels. -/
theorem IsPowerTower.exists_powerHom [CharZero k] (hT : T.IsPowerTower p γ)
    (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0) (hs : ∀ n, Function.Surjective (T.genHom n))
    (hker : ∀ n x, T.genHom n x = 0 → T'.genHom n x = 0)
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0) :
    ∃ Φ : PowerHom k X X', (∀ m x, Φ.hom m m (T.genHom m x) = T'.genHom m x) ∧
      Φ.hom 2 2 (lastTwo (β_ X X).hom (𝟙_ C)) = lastTwo (β_ X' X').hom (𝟙_ C') ∧
      ((∀ n, Function.Surjective (T'.genHom n)) → (∀ n x, T'.genHom n x = 0 → T.genHom n x = 0) →
        (∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0) →
        ∀ m m', Function.Bijective (Φ.hom m m')) := by
  have hg : ∀ m i, i + 2 ≤ m → ∃ x, T.genHom m x = ePlace (β_ X X).hom m i ∧
      T'.genHom m x = ePlace (β_ X' X').hom m i := fun m i hi => by
    refine ⟨γ • BWMAlgebra.g P.r P.d (-P.eta) (⟨i, by omega⟩ : Fin (m - 1)), ?_⟩
    rw [map_smul, map_smul, genHom_g, genHom_g, hT.gAt_eq hi, hT'.gAt_eq hi, smul_inv_smul₀ hγ,
      smul_inv_smul₀ hγ]
    exact ⟨rfl, rfl⟩
  have he : ∀ m i, i + 2 ≤ m →
      ∃ x, T.genHom m x = ePlace (p.evaluation' ≫ p.coevaluation') m i ∧
        T'.genHom m x = ePlace (p'.evaluation' ≫ p'.coevaluation') m i := fun m i hi => by
    refine ⟨(γ ^ 2)⁻¹ • BWMAlgebra.e P.r P.d (-P.eta) (⟨i, by omega⟩ : Fin (m - 1)), ?_⟩
    rw [map_smul, map_smul, genHom_e, genHom_e, hT.eAt_eq hi, hT'.eAt_eq hi,
      inv_smul_smul₀ (pow_ne_zero 2 hγ), inv_smul_smul₀ (pow_ne_zero 2 hγ)]
    exact ⟨rfl, rfl⟩
  obtain ⟨Φ, hΦ, hbij⟩ := exists_powerHom_of_generators p p'
    (div_ne_zero P.d_ne (pow_ne_zero 2 hγ)) hT.loop hT'.loop (hT.cup_braiding hγ)
    (hT.braiding_cap hγ) (hT.quadratic hγ) (fun m => hT.adjoin_eq_top (hs m)) hzero
    T.genHom T'.genHom hs hker hg he
  obtain ⟨x, hx, hx'⟩ := hg 2 0 le_rfl
  rw [ePlace_last] at hx hx'
  exact ⟨Φ, hΦ, hx ▸ hx' ▸ hΦ 2 x, hbij⟩

/-- **A functor from a generated tower.** When the generators of a power tower on `X` reach every
level and their combinations that vanish there vanish in a power tower on `X'` for the same scalar
`γ` and the same parameters, there is a braided functor that carries `X` to `X'` and the generators
to the generators. -/
theorem IsPowerTower.exists_braided_functor [CharZero k] [HasFiniteBiproducts C']
    [IsIdempotentComplete C'] (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hs : ∀ n, Function.Surjective (T.genHom n))
    (hker : ∀ n x, T.genHom n x = 0 → T'.genHom n x = 0)
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (g : RetractPres.Generates (lpow X)) :
    ∃ (F : C ⥤ C') (_ : F.Braided) (_ : F.Additive) (e : ∀ m, F.obj (lpow X m) ≅ lpow X' m),
      F.Linear k ∧ ∀ m x, F.map (T.genHom m x) ≫ (e m).hom = (e m).hom ≫ T'.genHom m x := by
  obtain ⟨Φ, hΦ, hβ, -⟩ := hT.exists_powerHom hT' hγ hs hker hzero
  obtain ⟨F, hB, hA, f, hL, hf⟩ := Φ.exists_braided_functor g hβ
  exact ⟨F, hB, hA, f, hL, fun m x => by rw [hf, hΦ]⟩

/-- **Uniqueness from the kernels.** Two semisimple braided multitensor categories, generated by
self-dual objects without morphisms between powers of different parity, with power towers for the
same scalar `γ` and the same parameters whose generators reach every level with the same kernels,
are braided equivalent by an equivalence that respects the generating objects. -/
theorem exists_braided_equivalence_of_surjective [CharZero k] [IsMultitensor k C] [IsSemisimple C]
    [IsMultitensor k C'] [IsSemisimple C']
    (hX : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m)))
    (hX' : ∀ S : C', Simple S → ∃ m, Nonempty (Retract S (lpow X' m)))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (hγ : γ ≠ 0) (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hs : ∀ n, Function.Surjective (T.genHom n)) (hs' : ∀ n, Function.Surjective (T'.genHom n))
    (hker : ∀ n x, T.genHom n x = 0 ↔ T'.genHom n x = 0) :
    ∃ (F : C ⥤ C') (_ : F.Braided), IsBraidedEquivalence k F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨Φ, -, hβ, hbij⟩ := hT.exists_powerHom hT' hγ hs (fun n x => (hker n x).1) hzero
  exact PowerIso.exists_braided_equivalence ⟨Φ, hbij hs' (fun n x => (hker n x).2) hzero'⟩ hX hX' hβ

/-- **Uniqueness from the towers.** Two semisimple braided multitensor categories, generated by
self-dual objects without morphisms between powers of different parity, with power towers for the
same scalar `γ` and the same parameters, are braided equivalent by an equivalence that respects
the generating objects, if both towers are nondegenerate and are, level by level, no larger than
a nondegenerate tower with these parameters whose generators generate it. -/
theorem exists_braided_equivalence [CharZero k] [IsMultitensor k C] [IsSemisimple C]
    [IsMultitensor k C'] [IsSemisimple C']
    (hX : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m)))
    (hX' : ∀ S : C', Simple S → ∃ m, Nonempty (Retract S (lpow X' m)))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    [∀ n, Module.Finite k (End (lpow X n))] [∀ n, Module.Finite k (End (lpow X' n))]
    (hγ : γ ≠ 0) (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hnd : T.IsNondegenerate) (hnd' : T'.IsNondegenerate) (S : Tower P R)
    (hS : S.IsNondegenerate) (hSgen : ∀ n, Function.Surjective (S.genHom n))
    (hle : ∀ n, Module.finrank k (End (lpow X n)) ≤ Module.finrank k (R n))
    (hle' : ∀ n, Module.finrank k (End (lpow X' n)) ≤ Module.finrank k (R n)) :
    ∃ (F : C ⥤ C') (_ : F.Braided), IsBraidedEquivalence k F ∧ Nonempty (F.obj X ≅ X') := by
  have hs := T.genHom_surjective_of_finrank_le S hnd.1.injective hS hSgen hle
  have hs' := T'.genHom_surjective_of_finrank_le S hnd'.1.injective hS hSgen hle'
  exact exists_braided_equivalence_of_surjective hX hX' hzero hzero' hγ hT hT' hs hs'
    (T.genHom_eq_zero_iff T' hnd hnd' hs hs')

end Tower

end TubaWenzl
