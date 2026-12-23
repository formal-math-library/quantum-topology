import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Coinduced
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Factorizations with one correction

Over a point every product of odd generators of simple roots is the correction of a factorization
of `0` of rank two.  With these one sees what a pullback does to corrections.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory.EquivariantSplitting

namespace FurtherTheory

variable {n ℓ : ℕ}

/-- A point, with `ℓ` copies of the Borel subgroup. -/
abbrev borelPoint (n ℓ : ℕ) : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ where
  Point := Unit
  action := { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

/-- The closure map of points. -/
def borelPointClosure (n : ℕ) : DiagonalMorphism (borelPoint n 1) (borelPoint n 2) where
  toFun := id
  hom := 1
  regular _ ha := ha
  regular_hom a _ := Subalgebra.algebraMap_mem _ (a ())
  map_smul _ _ := rfl

/-- The product of the generators of simple roots is closed. -/
theorem ce_single_simple {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n ℓ) W} (hρ : ∀ a t, ρ (rootSubgroup a t) = 1)
    {T : Finset (Root n ℓ)} (hT : ∀ a ∈ T, a.col.val = a.row.val + 1)
    (f : (borelPoint n ℓ).Point → W) : (borelPoint n ℓ).ce ρ (Forms.single T f) = 0 := by
  have h₀ (a : Root n ℓ) : Forms.ext a (0 : Finset (Root n ℓ) → (borelPoint n ℓ).Point → W) = 0 :=
    Forms.mul_zero _ _ _
  refine Finset.sum_eq_zero fun a _ => ?_
  have h₁ : (borelPoint n ℓ).lieForm ρ a (Forms.single T f) = 0 := funext fun U =>
    (congrArg curveDeriv (funext fun t => funext fun z =>
      show ρ (rootSubgroup a t) (Forms.single T f U z) = Forms.single T f U z by
        rw [hρ, Module.End.one_apply])).trans (curveDeriv_const _)
  have h₂ : (borelPoint n ℓ).bracketForm a (Forms.single T f) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : Forms.int a (Forms.single T f) = 0 := by
      funext U z
      by_cases hU : a ∈ U
      · exact if_pos hU
      · refine (if_neg hU).trans ((congrArg _ (congrFun (Forms.single_apply_ne ?_ f) z)).trans
          (smul_zero _))
        rintro rfl
        have := hT a (Finset.mem_insert_self a U)
        have := j.2.1
        have := j.2.2
        omega
    rw [h, h₀, h₀]
  rw [h₁, h₂, h₀, sub_zero]

/-- The simple root `i` of the copy `k` of the Borel subgroup of `GL 3`. -/
abbrev simpleRoot (k : Fin ℓ) (i : Fin 2) : Root 3 ℓ :=
  ⟨k, i.castSucc, i.succ, i.castSucc_lt_succ⟩

variable (T : Finset (Root n ℓ))

/-- The weight of the second summand. -/
def formWeight : EquivGroup Unit n ℓ →* ℂ where
  toFun h := (monomialWeight Unit T (torusPart h) : ℂ) * (h.2.2.2 : ℂ)
  map_one' := by simp
  map_mul' g h := by simp [mul_mul_mul_comm]

theorem formWeight_mem : ⇑(formWeight T) ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ := by
  have h : (fun h : EquivGroup Unit n ℓ => (monomialWeight Unit T (torusPart h) : ℂ)) ∈
      equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ := by
    convert Subalgebra.prod_mem _ fun a (_ : a ∈ T) =>
      rootWeight_mem_equivGroupRing (G := Unit) a using 1
    funext h
    simp [monomialWeight]
  exact mul_mem h (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- The representation on `ℂ × ℂ` by `1` and the weight. -/
def formRep : Representation ℂ (EquivGroup Unit n ℓ) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap LinearMap.id (formWeight T h • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

theorem formRep_apply (h : EquivGroup Unit n ℓ) (w : ℂ × ℂ) :
    formRep T h w = (w.1, formWeight T h * w.2) :=
  rfl

theorem isRationalRep_formRep :
    IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) (formRep T) := fun w => by
  convert add_mem (const_mem_regularMaps ((w.1, 0) : ℂ × ℂ))
    (smul_vec_mem_regularMaps (formWeight_mem T) ((0, w.2) : ℂ × ℂ)) using 1
  funext h
  simp [formRep_apply]

theorem formRep_rootSubgroup (a : Root n ℓ) (t : ℂ) : formRep T (rootSubgroup a t) = 1 := by
  have h : formWeight T (rootSubgroup a t) = 1 := by
    show (monomialWeight Unit T (torusPart (rootSubgroup a t)) : ℂ) * ((1 : ℂˣ) : ℂ) = 1
    simp
  ext <;> simp [formRep_apply, h]

/-- The parity of the second summand is that of the correction. -/
def formSign : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id ((-1 : ℂ) ^ (1 + T.card) • LinearMap.id)

theorem formSign_apply (w : ℂ × ℂ) : formSign T w = (w.1, (-1) ^ (1 + T.card) * w.2) :=
  rfl

theorem formSign_formSign (w : ℂ × ℂ) : formSign T (formSign T w) = w := by
  simp [formSign_apply, ← mul_assoc, ← mul_pow]

/-- The product of the generators of `T`, with a coefficient, from the second summand to the
first. -/
def formField (c : ℂ) : (borelPoint n ℓ).Field (ℂ × ℂ) (ℂ × ℂ) :=
  Forms.single T fun _ => (c • LinearMap.snd ℂ ℂ ℂ).prod 0

theorem formField_self (c : ℂ) (z : (borelPoint n ℓ).Point) (w : ℂ × ℂ) :
    formField T c T z w = (c * w.2, 0) := by
  rw [formField, Forms.single_apply_self]
  rfl

theorem formField_of_ne {U : Finset (Root n ℓ)} (h : U ≠ T) (c : ℂ) : formField T c U = 0 :=
  Forms.single_apply_ne h _

theorem formField_one_apply (U : Finset (Root n ℓ)) (z : (borelPoint n ℓ).Point) :
    formField T 1 U z (0, 1) = if U = T then (1, 0) else 0 := by
  split_ifs with h
  · rw [h, formField_self, one_mul]
  · rw [formField_of_ne T h]
    rfl

theorem isHomogeneous_formField (c : ℂ) : (borelPoint n ℓ).IsHomogeneous (formRep T) (formSign T)
    (formRep T) (formSign T) 1 (formField T c) where
  regular U w := const_mem_regularMaps (formField T c U () w)
  parity U z w := by
    rcases eq_or_ne U T with rfl | h
    · have e : ((-1 : ℂ) ^ (1 + U.card)) * (-1) ^ (1 + U.card) = 1 := by simp [← mul_pow]
      rw [formField_self, formField_self, formSign_apply, formSign_apply,
        show (1 : ℤ) + U.card = ((1 + U.card : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      ext
      · show c * w.2 = (-1) ^ (1 + U.card) * (c * ((-1) ^ (1 + U.card) * w.2))
        linear_combination -(c * w.2) * e
      · simp
    · simp [formField_of_ne T h]
  equivariant s U z w := by
    rcases eq_or_ne U T with rfl | h
    · rw [formField_self, formField_self, formRep_apply, formRep_apply]
      ext
      · show c * ((monomialWeight Unit U (torusPart (strongIncl Unit n ℓ s)) : ℂ) * (s.2.2.2 : ℂ) *
          w.2) = (monomialWeight Unit U s : ℂ) * (s.2.2.2 : ℂ) ^ (1 : ℤ) * (c * w.2)
        rw [torusPart_strongIncl, zpow_one]
        ring
      · simp
    · simp [formField_of_ne T h]

variable {T} (hT : ∀ a ∈ T, a.col.val = a.row.val + 1)

include hT in
theorem totalOp_totalOp_formField (c : ℂ) (w : ℂ × ℂ) :
    (borelPoint n ℓ).totalOp (formRep T) (formSign T) (formField T c)
        ((borelPoint n ℓ).totalOp (formRep T) (formSign T) (formField T c)
          (Forms.single ∅ fun _ => w)) =
      (borelPoint n ℓ).potentialMul (fun _ => 0) (Forms.single ∅ fun _ => w) := by
  have h₁ : (borelPoint n ℓ).act (formSign T) (formSign T) (formField T c)
      (Forms.single ∅ fun _ => w) = Forms.single T fun _ => (c * w.2, 0) := by
    funext U z
    rw [act_single_const]
    rcases eq_or_ne U T with rfl | h
    · rw [formField_self, Forms.single_apply_self]
    · rw [formField_of_ne T h, Forms.single_apply_ne h]
      rfl
  have h₂ : (borelPoint n ℓ).act (formSign T) (formSign T) (formField T c)
      (Forms.single T fun _ => (c * w.2, 0)) = 0 := by
    funext U z
    refine Finset.sum_eq_zero fun V _ => ?_
    have h (k : ℕ) (x : ℂ) : (conjParity (formSign T) (formSign T) ^ k) (formField T c V z) (x, 0) =
        0 := by
      rw [(isHomogeneous_formField T c).conjParity_pow (formSign_formSign T), LinearMap.smul_apply]
      rcases eq_or_ne V T with rfl | h
      · rw [formField_self, mul_zero]
        exact smul_zero _
      · rw [formField_of_ne T h]
        exact smul_zero _
    rcases eq_or_ne (U \ V) T with e | e
    · rw [e, Forms.single_apply_self]
      exact (congrArg _ (h _ _)).trans (smul_zero _)
    · rw [Forms.single_apply_ne e]
      exact (congrArg _ (h _ 0)).trans (smul_zero _)
  have h₃ : (borelPoint n ℓ).totalOp (formRep T) (formSign T) (formField T c)
      (Forms.single ∅ fun _ => w) = Forms.single T fun _ => (c * w.2, 0) := by
    rw [totalOp, ce_single_simple (formRep_rootSubgroup T) (by simp), zero_add, h₁]
  rw [h₃, totalOp, ce_single_simple (formRep_rootSubgroup T) hT, zero_add, h₂]
  funext U z
  exact (zero_smul ℂ _).symm

/-- The factorization of `0` of rank two with the correction `c ξ_T`, `T` a set of simple roots. -/
def formFactorization (c : ℂ) : MixedFactorization (borelPoint n ℓ) fun _ => 0 where
  carrier := ℂ × ℂ
  rep := formRep T
  rational := isRationalRep_formRep T
  sign := formSign T
  sign_sign := formSign_formSign T
  sign_rep h w := by simp [formRep_apply, formSign_apply, mul_left_comm]
  diff := formField T c
  homogeneous := isHomogeneous_formField T c
  filtered := by
    have h (U : Finset (Root n ℓ)) (z : (borelPoint n ℓ).Point) (w : ℂ × ℂ) :
        (formField T c U z w).2 = 0 ∧ (w.2 = 0 → formField T c U z w = 0) := by
      rcases eq_or_ne U T with rfl | h
      · rw [formField_self]
        exact ⟨rfl, fun h => by rw [h, mul_zero]; rfl⟩
      · rw [formField_of_ne T h]
        exact ⟨rfl, fun _ => rfl⟩
    refine ⟨2,
      fun k => if k = 0 then ⊤ else if k = 1 then LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) else ⊥,
      rfl, rfl, fun i j hij => ?_, fun k g w hw => ?_, fun k w hw => ?_, fun U _ z k w hw => ?_⟩
    · rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
    · rcases k with _ | _ | k <;> simp_all [formRep_apply]
    · rcases k with _ | _ | k <;> simp_all [formSign_apply]
    · rcases k with _ | _ | k
      exacts [(h U z w).1, (h U z w).2 hw, (congrArg _ hw).trans (map_zero _)]
  total_total := EquivariantFactorization.total_total_of_const (isRationalRep_formRep T)
    (formSign_formSign T) (isHomogeneous_formField T c).regular
    (isHomogeneous_formField T c).parity (totalOp_totalOp_formField hT c)

/-- The character `∏ b_k ^ m_k` of the copies of the Borel subgroup of `GL 1`. -/
def powerWeight (m : Fin ℓ → ℕ) : EquivGroup Unit 1 ℓ →* ℂ where
  toFun h := ∏ k, (h.2.1 k : GL (Fin 1) ℂ).val 0 0 ^ m k
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem powerWeight_mem (m : Fin ℓ → ℕ) :
    ⇑(powerWeight m) ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 ℓ := by
  convert Subalgebra.prod_mem _ fun k (_ : k ∈ Finset.univ) =>
    pow_mem (entry_mem_equivGroupRing (G := Unit) (n := 1) k 0 0) (m k) using 1
  funext h
  simp [powerWeight, borelMat]

/-- The line on which the copies of the Borel subgroup of `GL 1` act by a character. -/
def powerLine (m : Fin ℓ → ℕ) : MixedFactorization (borelPoint 1 ℓ) fun _ => 0 :=
  EquivariantFactorization.ofStrict (W := ℂ) (borelPoint 1 ℓ) (fun _ => 0)
    { toFun := fun h => powerWeight m h • LinearMap.id
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun g h => LinearMap.ext fun v => by simp [mul_assoc, mul_left_comm] }
    (smul_vec_mem_regularMaps (powerWeight_mem m))
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ => by simp)

end FurtherTheory
