import Canon.Lemmas.FurtherTheory.EquivariantSplitting.FormMap

/-!
# The Cartan operator of a vector field

A function for each root is a vector field along the unipotent radical.  Its contraction is an odd
derivation of cochains, and its commutator with the Chevalley–Eilenberg differential, the Lie
derivative, is a derivation whose values on functions and generators are computed here.

## Main definitions

* `FurtherTheory.EquivariantSplitting.contrC`: the contraction of cochains with a vector field.
* `FurtherTheory.EquivariantSplitting.cartanC`: the Lie derivative along a vector field.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

/-- The odd derivation that removes a generator. -/
def intC (a : Root n ℓ) : Module.End ℂ (S.cochains W) where
  toFun m := ⟨Forms.int a m.1, int_mem_cochains a m.2⟩
  map_add' m m' := Subtype.ext (Forms.int_add a m.1 m'.1)
  map_smul' c m := Subtype.ext (Forms.int_smul a c m.1)

@[simp] theorem coe_intC (a : Root n ℓ) (m : S.cochains W) :
    (intC a m : S.cochains W).1 = Forms.int a m.1 :=
  rfl

theorem intC_mulC (a : Root n ℓ) (g : S.ring) (m : S.cochains W) :
    intC a (mulC g m) = mulC g (intC a m) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  by_cases h : a ∈ T <;> simp [Forms.int, h, smul_comm (g.1 z)]

theorem intC_extC (a b : Root n ℓ) (m : S.cochains W) :
    intC b (extC a m) = (if a = b then m else 0) - extC a (intC b m) := by
  refine Subtype.ext ?_
  have h := Forms.int_mul (LinearMap.lsmul ℂ W) LinearMap.id b
    (Forms.single ({a} : Finset (Root n ℓ)) fun _ : S.Point => (1 : ℂ)) m.1
  have hs : Forms.totalSign LinearMap.id
      (Forms.single ({a} : Finset (Root n ℓ)) fun _ : S.Point => (1 : ℂ)) =
      -Forms.single {a} fun _ => (1 : ℂ) := by
    rw [Forms.totalSign_single]
    funext T z
    by_cases h : T = {a} <;> simp [Forms.single, h]
  rw [hs, Forms.neg_mul, Forms.int_single] at h
  refine h.trans ?_
  rw [sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg]
  refine congrArg₂ (· + ·) ?_ rfl
  by_cases hab : a = b
  · subst hab
    rw [if_pos (Finset.mem_singleton_self a), if_pos rfl, Finset.erase_singleton,
      Forms.single_empty_mul]
    funext T z
    simp
  · rw [if_neg (by simpa using Ne.symm hab), if_neg hab, Forms.zero_mul]
    rfl

/-- The contraction of cochains with the vector field with components `φ`. -/
def contrC (φ : Root n ℓ → S.ring) : Module.End ℂ (S.cochains W) :=
  ∑ a, mulC (φ a) * intC a

theorem mulC_mulC (g g' : S.ring) (m : S.cochains W) :
    mulC g (mulC g' m) = mulC (g * g') m :=
  Subtype.ext (funext fun _ => funext fun _ => smul_smul _ _ _)

theorem mulC_comm (g g' : S.ring) (m : S.cochains W) :
    mulC g (mulC g' m) = mulC g' (mulC g m) := by
  rw [mulC_mulC, mulC_mulC, mul_comm]

theorem extC_mulC (a : Root n ℓ) (g : S.ring) (m : S.cochains W) :
    extC a (mulC g m) = mulC g (extC a m) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  by_cases h : a ∈ T <;> simp [ext_coeff, h, smul_comm (g.1 z)]

theorem contrC_mulC (φ : Root n ℓ → S.ring) (g : S.ring) (m : S.cochains W) :
    contrC φ (mulC g m) = mulC g (contrC φ m) := by
  simp only [contrC, LinearMap.sum_apply, Module.End.mul_apply, map_sum, intC_mulC]
  exact Finset.sum_congr rfl fun a _ => mulC_comm _ _ _

theorem contrC_extC (φ : Root n ℓ → S.ring) (a : Root n ℓ) (m : S.cochains W) :
    contrC φ (extC a m) = mulC (φ a) m - extC a (contrC φ m) := by
  simp only [contrC, LinearMap.sum_apply, Module.End.mul_apply, map_sum, intC_extC, map_sub,
    Finset.sum_sub_distrib, extC_mulC]
  congr 1
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg hb.symm, map_zero])
    fun h => absurd (Finset.mem_univ a) h, if_pos rfl]

/-- The Lie derivative along a vector field: the commutator of the differential and the
contraction. -/
def cartanC (hρ : IsRationalRep R₀ ρ) (φ : Root n ℓ → S.ring) : Module.End ℂ (S.cochains W) :=
  ceC hρ * contrC φ + contrC φ * ceC hρ

theorem cartanC_apply (hρ : IsRationalRep R₀ ρ) (φ : Root n ℓ → S.ring) (m : S.cochains W) :
    cartanC hρ φ m = ceC hρ (contrC φ m) + contrC φ (ceC hρ m) :=
  rfl

/-- The infinitesimal action on a regular function. -/
def lieC (a : Root n ℓ) (g : S.ring) : S.ring :=
  ⟨S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a g.1,
    regularMaps_complex.1 (lie_mem_regularMaps isRationalRep_trivial a
      (regularMaps_complex.2 g.2))⟩

theorem gradC_apply (g : S.ring) (m : S.cochains W) :
    gradC g m = ∑ a, extC a (mulC (lieC a g) m) := by
  simp [gradC, lieC, LinearMap.sum_apply]

theorem cartanC_mulC (hρ : IsRationalRep R₀ ρ) (φ : Root n ℓ → S.ring) (g : S.ring)
    (m : S.cochains W) :
    cartanC hρ φ (mulC g m) = mulC (∑ a, φ a * lieC a g) m + mulC g (cartanC hρ φ m) := by
  have h : contrC φ (gradC g m) = mulC (∑ a, φ a * lieC a g) m - gradC g (contrC φ m) := by
    simp only [gradC_apply, map_sum, contrC_extC, contrC_mulC, Finset.sum_sub_distrib, mulC_mulC]
    congr 1
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    simp [Finset.sum_smul]
  rw [cartanC_apply, cartanC_apply, contrC_mulC, ceC_mulC, ceC_mulC, map_add, contrC_mulC, h,
    map_add]
  abel

theorem bracketC_apply (a : Root n ℓ) (m : S.cochains W) :
    bracketC a m = -∑ j : {j : Fin n // a.row < j ∧ j < a.col},
      extC (Root.mk a.copy a.row j j.2.1) (extC (Root.mk a.copy j a.col j.2.2) m) := by
  simp [bracketC, LinearMap.sum_apply]

theorem cartanC_extC (hρ : IsRationalRep R₀ ρ) (φ : Root n ℓ → S.ring) (a : Root n ℓ)
    (m : S.cochains W) :
    cartanC hρ φ (extC a m) = gradC (φ a) m -
      ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
        (mulC (φ ⟨a.copy, a.row, j, j.2.1⟩) (extC ⟨a.copy, j, a.col, j.2.2⟩ m) -
          mulC (φ ⟨a.copy, j, a.col, j.2.2⟩) (extC ⟨a.copy, a.row, j, j.2.1⟩ m)) +
        extC a (cartanC hρ φ m) := by
  have h : contrC φ (bracketC a m) = bracketC a (contrC φ m) -
      ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
        (mulC (φ ⟨a.copy, a.row, j, j.2.1⟩) (extC ⟨a.copy, j, a.col, j.2.2⟩ m) -
          mulC (φ ⟨a.copy, j, a.col, j.2.2⟩) (extC ⟨a.copy, a.row, j, j.2.1⟩ m)) := by
    simp only [bracketC_apply, map_neg, map_sum, contrC_extC, map_sub, Finset.sum_sub_distrib,
      extC_mulC]
    abel
  rw [cartanC_apply, cartanC_apply, contrC_extC, map_sub, ceC_mulC, ceC_extC, ceC_extC, map_sub, h,
    contrC_extC, map_add]
  abel

end FurtherTheory.EquivariantSplitting
