/-
The nondegenerate generated tower of the model of a braiding datum, and its semisimple category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.PowerModel
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Generator

/-!
# The tower of the model

* `KazhdanWenzl.BraidDatum.modelTower`: the tower on the tensor powers of the generating object of
  the model; `isPowerTower_modelTower`, `genHom_modelTower_surjective`,
  `isNondegenerate_modelTower`, and `trace_modelTower`: its trace is the charged sum.
* `KazhdanWenzl.BraidDatum.exists_model`: for a braiding datum with the parameters `P` there are,
  in any two universes, an abelian semisimple braided tensor category, an object and a
  nondegenerate power tower with the parameters `P` reached by its generators, every simple object
  being a retract of a power of the object and powers of different parity having no morphisms.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory WordArray SelfDual

universe z w v u

namespace BraidDatum

section Tower

variable {k : Type z} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

attribute [local instance] modelPairing

/-- The square of `1` is minus the product of `q` and `-q⁻¹`. -/
theorem one_sq_eq_neg_mul : ((1 : kˣ) : k) ^ 2 = -((P.q : k) * -(P.q : k)⁻¹) := by
  simp

/-- The parameters of the crossing data of the model are `P`. -/
theorem param_eq : B.crossingData.param P.d_ne (one_sq_eq_neg_mul (P := P)) = P := by
  obtain ⟨q, r, d, hd, hs⟩ := P
  simp only [CrossingData.param, TubaWenzl.Param.mk.injEq]
  refine ⟨Units.ext (by simp), Units.ext ?_, by simp⟩
  simp [CrossingData.coe_rParam]

/-- The tensor powers of the generating object carry a power tower with the partial traces as
conditional expectations. -/
theorem exists_modelTower : ∃ T : TubaWenzl.Tower P fun n => End (lpow B.gen n),
    T.IsPowerTower B.modelPairing 1 ∧
      ∀ n x, T.cond n x = partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) (lpow B.gen n) x := by
  suffices ∀ Q : TubaWenzl.Param k, Q = P → ∀ T : TubaWenzl.Tower Q fun n => End (lpow B.gen n),
      T.IsPowerTower B.modelPairing 1 →
      (∀ n x, T.cond n x = partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) (lpow B.gen n) x) →
      ∃ T' : TubaWenzl.Tower P fun n => End (lpow B.gen n), T'.IsPowerTower B.modelPairing 1 ∧
        ∀ n x, T'.cond n x = partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) (lpow B.gen n) x by
    refine this _ B.param_eq (B.crossingData.tower P.d_ne (one_sq_eq_neg_mul (P := P)))
      (by simpa using B.crossingData.isPowerTower_tower P.d_ne (one_sq_eq_neg_mul (P := P))) fun n x
        => ?_
    simp [CrossingData.tower]
  rintro Q rfl T hT hc
  exact ⟨T, hT, hc⟩

/-- The tower on the tensor powers of the generating object of the model. -/
noncomputable def modelTower : TubaWenzl.Tower P fun n => End (lpow B.gen n) :=
  B.exists_modelTower.choose

/-- The model tower is a power tower for the pairing of the model. -/
theorem isPowerTower_modelTower : B.modelTower.IsPowerTower B.modelPairing 1 :=
  B.exists_modelTower.choose_spec.1

/-- On endomorphisms of words the conditional expectation of the model tower closes the last
strand. -/
theorem cond_modelTower (n : ℕ) (f : End (B.obj (n + 1))) :
    B.modelTower.cond n (B.powHom (n + 1) f) =
      B.powHom n (WordSystem.homMk (B.close n n f.1) (B.close_mem_hom f.2)) :=
  (B.exists_modelTower.choose_spec.2 n _).trans (B.partialTrace_powHom n f)

/-- The trace of the model tower is the charged sum. -/
theorem trace_modelTower : ∀ (n : ℕ) (f : End (B.obj n)),
    B.modelTower.trace n (B.powHom n f) = algebraMap k _ (B.charged n f.1)
  | 0, f => by
    obtain ⟨x, rfl⟩ := B.strandHom_surjective 0 f
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) zero_le_one x
    have hc : B.charged 0 (B.strandHom 0 (algebraMap k _ c)).1 = c := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, end_smul_val, map_smul, end_one_val,
        B.charged_one, pow_zero, smul_eq_mul, mul_one]
    rw [hc, AlgHom.commutes, ← powAlgHom_apply, AlgHom.commutes]
    rfl
  | n + 1, f => by
    change B.modelTower.trace n (B.modelTower.cond n _) = _
    rw [cond_modelTower, trace_modelTower n, WordSystem.homMk_val, B.charged_close]

/-- The crossings and the cups over caps of the model tower are those of the strands. -/
theorem ePlace_eq_powHom (e : B.obj 1 ⊗ B.obj 1 ⟶ B.obj 1 ⊗ B.obj 1) :
    ∀ {n i : ℕ}, i + 2 ≤ n → ∀ {g : End (B.obj n)}, g.1 = placeVal i 2 n e.1 →
      ePlace (B.toModel.map e) n i = B.powHom n g := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi g hg
    have he : e.1 ∈ space k ι 2 2 := WordSystem.val_mem_space e
    by_cases h : i + 1 = n
    · subst h
      refine (ePlace_last (B.toModel.map e) i).trans (B.powHom_padL i e ?_).symm
      rw [hg, placeVal, show i + 1 + 1 - i - 2 = 0 by omega, padR_zero he]
    · have hm := B.placeVal_mem (show i + 2 ≤ n by omega) e.2
      refine ((ePlace_succ (B.toModel.map e) (show i + 2 ≤ n by omega)).trans
        (congrArg (· ▷ B.gen) (ih (show i + 2 ≤ n by omega)
          (g := WordSystem.homMk (placeVal i 2 n e.1) hm) rfl))).trans (B.powHom_padR n _ ?_).symm
      obtain ⟨j, rfl⟩ : ∃ j, n = i + (2 + j) := ⟨n - i - 2, by omega⟩
      rw [hg, WordSystem.homMk_val, placeVal, placeVal, show i + (2 + j) - i - 2 = j by omega,
        show i + (2 + j) + 1 - i - 2 = j + 1 by omega, padR_padL, padR_padR]

/-- The map from the algebra on `n` strands to the level `n` factors through the strands. -/
theorem genHom_modelTower (n : ℕ) :
    B.modelTower.genHom n = (B.powAlgHom n).comp (B.strandHom n) := by
  refine BWMAlgebra.algHom_ext (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, B.modelTower.genHom_g, B.strandHom_g, powAlgHom_apply,
      B.isPowerTower_modelTower.gAt_eq (show (i : ℕ) + 2 ≤ n by omega), inv_one, one_smul]
    refine B.ePlace_eq_powHom _ (by omega) ?_
    rw [gStrand_val]
    exact congrArg (placeVal (i : ℕ) 2 n) B.braiding_gen_val.symm
  · rw [AlgHom.comp_apply, B.modelTower.genHom_e, B.strandHom_e, powAlgHom_apply,
      B.isPowerTower_modelTower.eAt_eq (show (i : ℕ) + 2 ≤ n by omega), one_pow, one_smul,
      modelPairing_coev, modelPairing_ev]
    refine (congrArg (fun t => ePlace t n i.val) (B.toModel.map_comp _ _).symm).trans
      (B.ePlace_eq_powHom (B.capHom ≫ B.cupHom) (by omega) ?_)
    rw [eStrand_val]
    rfl

/-- The generators reach every level of the model tower. -/
theorem genHom_modelTower_surjective (n : ℕ) : Function.Surjective (B.modelTower.genHom n) := by
  rw [B.genHom_modelTower n]
  exact (B.powHom_surjective n).comp (B.strandHom_surjective n)

/-- The model tower is nondegenerate. -/
theorem isNondegenerate_modelTower : B.modelTower.IsNondegenerate := by
  refine ⟨B.bijective_algebraMap_unit, fun n a b => ?_, fun n a ha => ?_⟩
  · obtain ⟨a, rfl⟩ := B.powHom_surjective n a
    obtain ⟨b, rfl⟩ := B.powHom_surjective n b
    rw [← powHom_mul, ← powHom_mul, trace_modelTower, trace_modelTower]
    exact congrArg _ (B.charged_comp_comm b.2 a.1)
  · obtain ⟨a, rfl⟩ := B.powHom_surjective n a
    have h : B.toModel.map (X := B.obj n) (Y := B.obj n) a = 0 := by
      refine (B.negligible.quotientFunctor_map_eq_zero_iff _).2 fun g => ?_
      have h' := ha (B.powHom n g)
      rw [← powHom_mul, trace_modelTower] at h'
      rw [WordSystem.comp_val, B.charged_comp_comm a.2]
      exact B.bijective_algebraMap_unit.1 (h'.trans (map_zero _).symm)
    rw [powHom, h, Limits.zero_comp, Limits.comp_zero]

/-- Every object of the model is a power of the generating object. -/
theorem exists_iso_lpow (Y : B.Model) : ∃ n, Nonempty (Y ≅ lpow B.gen n) := by
  obtain ⟨Y, rfl⟩ := B.negligible.quotientFunctor_obj_surjective Y
  exact ⟨Y.as, ⟨B.powIso Y.as⟩⟩

/-- Powers of different parity have no morphisms between them in the model. -/
theorem lpow_hom_eq_zero {m m' : ℕ} (h : ¬ m ≡ m' [MOD 2]) (f : lpow B.gen m ⟶ lpow B.gen m') :
    f = 0 := by
  obtain ⟨g, hg⟩ := B.negligible.quotientFunctor_map_surjective _ _
    ((B.powIso m).hom ≫ f ≫ (B.powIso m').inv)
  have hg0 : g = 0 :=
    WordSystem.hom_ext ((Submodule.mem_bot k).1 ((B.hom_eq_bot_of_parity h).le g.2))
  calc f = (B.powIso m).inv ≫ ((B.powIso m).hom ≫ f ≫ (B.powIso m').inv) ≫ (B.powIso m').hom := by
        simp
    _ = 0 := by rw [← hg, hg0, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

end Tower

/-- **The category of a braiding datum.** In any two universes there are an abelian semisimple
braided tensor category, an object and a nondegenerate power tower with the parameters of the
datum reached by its generators, every simple object being a retract of a power of the object. -/
theorem exists_model {k : Type} [Field k] {P : TubaWenzl.Param k} {ι : Type} [Fintype ι]
    [DecidableEq ι] (B : BraidDatum P ι) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear k C) (_ : MonoidalCategory C)
      (_ : BraidedCategory C) (X : C) (p : ExactPairing X X)
      (T : TubaWenzl.Tower P fun n => End (lpow X n)),
      TensorCat.IsTensor k C ∧ TensorCat.IsSemisimple C ∧
        T.IsPowerTower p 1 ∧ T.IsNondegenerate ∧ (∀ n, Function.Surjective (T.genHom n)) ∧
        (∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m))) ∧
          ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0 :=
  TubaWenzl.exists_completion_powerTower k B.isPowerTower_modelTower B.isNondegenerate_modelTower
    B.genHom_modelTower_surjective B.exists_iso_lpow (fun _ _ => B.lpow_hom_eq_zero)
    B.finite_hom_model B.exists_regular_model B.exists_comp_ne_zero

end BraidDatum

end KazhdanWenzl
