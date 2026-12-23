/-
The direct sum of two von Neumann algebras and its standard form.
-/
import Canon.Lemmas.VonNeumann.Modular.BlockSum
import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Subfactor.GeneratedAlgebra

/-!
# The direct sum of two von Neumann algebras

The operators `x ⊕ y` with `x` in `M` and `y` in `N` form a von Neumann algebra on the sum of the
two spaces. Its elements are pairs, and the sum of two standard forms is a standard form of it.

## Main definitions

* `FurtherNotions.DirectSum.sumAlgebra`: the direct sum of two von Neumann algebras.
* `FurtherNotions.DirectSum.sumStandardForm`: the direct sum of two standard forms.
-/

universe u

open Filter Topology VonNeumannAlgebra TomitaTakesaki.BlockSum
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FurtherNotions.DirectSum

variable {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Pairs of operators, as operators on the sum. -/
def diagHom (H H' : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] :
    (H →L[ℂ] H) × (H' →L[ℂ] H') →⋆ₐ[ℂ] (Column H H' →L[ℂ] Column H H') where
  toFun p := diag p.1 p.2
  map_one' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_mul' p q := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_zero' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_add' p q := ContinuousLinearMap.ext fun v =>
    column_ext (by simp [map_add]) (by simp [map_add])
  commutes' c := ContinuousLinearMap.ext fun v =>
    column_ext (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
  map_star' p := by
    simp only [ContinuousLinearMap.star_eq_adjoint, diag, map_add, Prod.fst_star, Prod.snd_star,
      ContinuousLinearMap.adjoint_comp, adjoint_inl, adjoint_inr, adjoint_fst, adjoint_snd,
      ContinuousLinearMap.comp_assoc]

/-- The first coordinate of the image. -/
@[simp] theorem fst_diagHom (p : (H →L[ℂ] H) × (H' →L[ℂ] H')) (v : Column H H') :
    fst H H' (diagHom H H' p v) = p.1 (fst H H' v) := fst_diag _ _ v

/-- The second coordinate of the image. -/
@[simp] theorem snd_diagHom (p : (H →L[ℂ] H) × (H' →L[ℂ] H')) (v : Column H H') :
    snd H H' (diagHom H H' p v) = p.2 (snd H H' v) := snd_diag _ _ v

/-- The two operators are determined by the one on the sum. -/
theorem diagHom_injective : Function.Injective (diagHom H H') := fun p q h =>
  Prod.ext
    (ContinuousLinearMap.ext fun v => by
      simpa using congrArg (fun T : Column H H' →L[ℂ] Column H H' => fst H H' (T (inl H H' v))) h)
    (ContinuousLinearMap.ext fun v => by
      simpa using congrArg (fun T : Column H H' →L[ℂ] Column H H' => snd H H' (T (inr H H' v))) h)

/-- An operator that commutes with the projection to the first summand is a pair. -/
theorem exists_diagHom_eq {T : Column H H' →L[ℂ] Column H H'}
    (h : diagHom H H' (1, 0) * T = T * diagHom H H' (1, 0)) : ∃ p, diagHom H H' p = T := by
  have h₁ : ∀ v, diagHom H H' (1, 0) (T v) = T (diagHom H H' (1, 0) v) := fun v =>
    congrArg (fun A : Column H H' →L[ℂ] Column H H' => A v) h
  refine ⟨(fst H H' ∘L T ∘L inl H H', snd H H' ∘L T ∘L inr H H'),
    ContinuousLinearMap.ext fun v => ?_⟩
  have e₁ : diagHom H H' (1, 0) v = inl H H' (fst H H' v) := column_ext (by simp) (by simp)
  have e₂ : v = inl H H' (fst H H' v) + inr H H' (snd H H' v) := column_ext (by simp) (by simp)
  have a := h₁ v
  rw [e₁] at a
  refine column_ext ?_ ?_
  · rw [fst_diagHom]
    exact (congrArg (fst H H') a).symm.trans (fst_diagHom _ _)
  · have c : snd H H' (T (inl H H' (fst H H' v))) = 0 :=
      (congrArg (snd H H') a).symm.trans (snd_diagHom _ _)
    have d := congrArg (fun w => snd H H' (T w)) e₂
    simp only [map_add, c, zero_add] at d
    rw [snd_diagHom]
    exact d.symm

/-- Two right actions, as one on the sum. -/
def pairOp {P : Type*} [Ring P] [Algebra ℂ P] [StarRing P] (f : P →⋆ₐ[ℂ] (H →L[ℂ] H)ᵐᵒᵖ)
    (g : P →⋆ₐ[ℂ] (H' →L[ℂ] H')ᵐᵒᵖ) : P →⋆ₐ[ℂ] (Column H H' →L[ℂ] Column H H')ᵐᵒᵖ where
  toFun z := .op (diagHom H H' ((f z).unop, (g z).unop))
  map_one' := by
    rw [map_one, map_one]
    exact congrArg _ (map_one (diagHom H H'))
  map_mul' x y := by
    rw [map_mul, map_mul]
    exact congrArg _ (map_mul (diagHom H H') ((f y).unop, (g y).unop) ((f x).unop, (g x).unop))
  map_zero' := by
    rw [map_zero, map_zero]
    exact congrArg _ (map_zero (diagHom H H'))
  map_add' x y := by
    rw [map_add, map_add]
    exact congrArg _ (map_add (diagHom H H') ((f x).unop, (g x).unop) ((f y).unop, (g y).unop))
  commutes' c := by
    rw [AlgHomClass.commutes, AlgHomClass.commutes]
    exact congrArg _ (AlgHomClass.commutes (diagHom H H') c)
  map_star' x := by
    rw [map_star, map_star]
    exact congrArg _ (map_star (diagHom H H') ((f x).unop, (g x).unop))

/-- Pairs of normal maps are normal. -/
theorem isNormalMap_diagHom {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P : VonNeumannAlgebra K} {f : P.toStarSubalgebra → (H →L[ℂ] H)}
    {g : P.toStarSubalgebra → (H' →L[ℂ] H')} (hf : IsNormalMap f) (hg : IsNormalMap g) :
    IsNormalMap fun x => diagHom H H' (f x, g x) := by
  refine ⟨fun x => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_,
    fun x hx => ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := (f x).le_of_opNorm_le (hf.1 x) (fst H H' v)
      rwa [← fst_diagHom (f x, g x)] at this
    · rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := (g x).le_of_opNorm_le (hg.1 x) (snd H H' v)
      rwa [← snd_diagHom (f x, g x)] at this
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    have h₁ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (hf.2 x hx) (fst H H' v) (fst H H' w)
    have h₂ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (hg.2 x hx) (snd H H' v) (snd H H' w)
    have e : ∀ y, ⟪w, diagHom H H' (f y, g y) v⟫_ℂ = ⟪fst H H' w, f y (fst H H' v)⟫_ℂ +
        ⟪snd H H' w, g y (snd H H' v)⟫_ℂ := fun y => by
      rw [WithLp.prod_inner_apply]
      exact congrArg₂ (· + ·) (congrArg _ (fst_diagHom _ v)) (congrArg _ (snd_diagHom _ v))
    show Tendsto (fun y => ⟪w, diagHom H H' (f y, g y) v⟫_ℂ) _ (𝓝 ⟪w, diagHom H H' (f x, g x) v⟫_ℂ)
    simp only [e]
    exact h₁.add h₂

variable (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H')

/-- The direct sum of two von Neumann algebras. -/
def sumAlgebra : VonNeumannAlgebra (Column H H') :=
  ofCommutant {T | ∃ a ∈ M.commutant, ∃ b ∈ N.commutant, diagHom H H' (a, b) = T}

variable {M N}

/-- The elements of the direct sum. -/
theorem diagHom_mem_iff {p : (H →L[ℂ] H) × (H' →L[ℂ] H')} :
    diagHom H H' p ∈ sumAlgebra M N ↔ p.1 ∈ M ∧ p.2 ∈ N := by
  rw [sumAlgebra, mem_ofCommutant_of_star_mem]
  · constructor
    · intro h
      constructor
      · rw [← commutant_commutant M, mem_commutant_iff]
        intro a ha
        have := h _ ⟨a, ha, 0, zero_mem _, rfl⟩
        rw [← map_mul, ← map_mul] at this
        exact congrArg Prod.fst (diagHom_injective this)
      · rw [← commutant_commutant N, mem_commutant_iff]
        intro b hb
        have := h _ ⟨0, zero_mem _, b, hb, rfl⟩
        rw [← map_mul, ← map_mul] at this
        exact congrArg Prod.snd (diagHom_injective this)
    · rintro ⟨h₁, h₂⟩ _ ⟨a, ha, b, hb, rfl⟩
      rw [← map_mul, ← map_mul]
      exact congrArg _ (Prod.ext (mem_commutant_iff.1 ha _ h₁).symm
        (mem_commutant_iff.1 hb _ h₂).symm)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨star a, star_mem ha, star b, star_mem hb, map_star (diagHom H H') (a, b)⟩

/-- Every element of the direct sum is a pair. -/
theorem exists_of_mem_sumAlgebra {T : Column H H' →L[ℂ] Column H H'} (h : T ∈ sumAlgebra M N) :
    ∃ p, diagHom H H' p = T :=
  exists_diagHom_eq ((mem_ofCommutant.1 h _ ⟨1, one_mem _, 0, zero_mem _, rfl⟩).1)

variable (M N) in
/-- Elements of the direct sum are pairs of elements. -/
def sumEquiv : M.toStarSubalgebra × N.toStarSubalgebra ≃⋆ₐ[ℂ] (sumAlgebra M N).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (((diagHom H H').comp ((M.toStarSubalgebra.subtype.comp (StarAlgHom.fst ℂ _ _)).prod
      (N.toStarSubalgebra.subtype.comp (StarAlgHom.snd ℂ _ _)))).codRestrict
        (sumAlgebra M N).toStarSubalgebra fun p => diagHom_mem_iff.2 ⟨p.1.2, p.2.2⟩)
    ⟨fun p q h => by
      have := diagHom_injective (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this)),
    fun T => by
      obtain ⟨p, hp⟩ := exists_of_mem_sumAlgebra T.2
      have h := diagHom_mem_iff.1 (hp.symm ▸ T.2 : diagHom H H' p ∈ sumAlgebra M N)
      exact ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2⟩), Subtype.ext hp⟩⟩

/-- Pairs generate the direct sum when the projection to the first summand is among them and their
components generate the two algebras. -/
theorem isGeneratedBy_sumAlgebra {R : Set (Column H H' →L[ℂ] Column H H')}
    {S : Set (H →L[ℂ] H)} {T : Set (H' →L[ℂ] H')} (hS : M.IsGeneratedBy S)
    (hT : N.IsGeneratedBy T) (hR : R ⊆ sumAlgebra M N) (h₀ : diagHom H H' (1, 0) ∈ R)
    (h₁ : ∀ a ∈ S, ∃ b, diagHom H H' (a, b) ∈ R) (h₂ : ∀ b ∈ T, ∃ a, diagHom H H' (a, b) ∈ R) :
    (sumAlgebra M N).IsGeneratedBy R := by
  refine ⟨hR, fun Q hQ z hz => ?_⟩
  rw [← commutant_commutant Q, mem_commutant_iff]
  intro t ht
  have hc : ∀ r ∈ R, r * t = t * r := fun r hr => mem_commutant_iff.1 ht r (hQ hr)
  have hc' : ∀ r ∈ R, r * star t = star t * r := fun r hr =>
    mem_commutant_iff.1 (star_mem ht) r (hQ hr)
  obtain ⟨q, rfl⟩ := exists_diagHom_eq (hc _ h₀)
  obtain ⟨p, rfl⟩ := exists_of_mem_sumAlgebra hz
  obtain ⟨hp₁, hp₂⟩ := diagHom_mem_iff.1 hz
  have hq₁ : M ≤ ofCommutant {q.1} := hS.2 fun a ha => mem_ofCommutant.2 <| by
    rintro _ rfl
    obtain ⟨b, hb⟩ := h₁ a ha
    have e₁ := hc _ hb
    have e₂ := hc' _ hb
    rw [← map_mul, ← map_mul] at e₁
    rw [← map_star, ← map_mul, ← map_mul] at e₂
    exact ⟨(congrArg Prod.fst (diagHom_injective e₁)).symm,
      (congrArg Prod.fst (diagHom_injective e₂)).symm⟩
  have hq₂ : N ≤ ofCommutant {q.2} := hT.2 fun b hb => mem_ofCommutant.2 <| by
    rintro _ rfl
    obtain ⟨a, ha⟩ := h₂ b hb
    have e₁ := hc _ ha
    have e₂ := hc' _ ha
    rw [← map_mul, ← map_mul] at e₁
    rw [← map_star, ← map_mul, ← map_mul] at e₂
    exact ⟨(congrArg Prod.snd (diagHom_injective e₁)).symm,
      (congrArg Prod.snd (diagHom_injective e₂)).symm⟩
  rw [← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (mem_ofCommutant.1 (hq₁ hp₁) _ rfl).1
    (mem_ofCommutant.1 (hq₂ hp₂) _ rfl).1)

variable (M N)

/-- The first component of an element of the direct sum. -/
def firstHom : (sumAlgebra M N).toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra :=
  (StarAlgHom.fst ℂ _ _).comp (sumEquiv M N).symm.toStarAlgHom

/-- The second component of an element of the direct sum. -/
def secondHom : (sumAlgebra M N).toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
  (StarAlgHom.snd ℂ _ _).comp (sumEquiv M N).symm.toStarAlgHom

variable {M N}

/-- The operator of an element, from its components. -/
theorem diagHom_components (z : (sumAlgebra M N).toStarSubalgebra) :
    diagHom H H' (firstHom M N z, secondHom M N z) = z :=
  congrArg Subtype.val ((sumEquiv M N).apply_symm_apply z)

/-- The first component of a pair. -/
@[simp] theorem firstHom_sumEquiv (p : M.toStarSubalgebra × N.toStarSubalgebra) :
    firstHom M N (sumEquiv M N p) = p.1 :=
  congrArg Prod.fst ((sumEquiv M N).symm_apply_apply p)

/-- The second component of a pair. -/
@[simp] theorem secondHom_sumEquiv (p : M.toStarSubalgebra × N.toStarSubalgebra) :
    secondHom M N (sumEquiv M N p) = p.2 :=
  congrArg Prod.snd ((sumEquiv M N).symm_apply_apply p)

/-- An element of the direct sum is determined by its components. -/
theorem sum_ext {y z : (sumAlgebra M N).toStarSubalgebra} (h₁ : firstHom M N y = firstHom M N z)
    (h₂ : secondHom M N y = secondHom M N z) : y = z :=
  (sumEquiv M N).symm.injective (Prod.ext h₁ h₂)

/-- The first component is a normal function. -/
theorem isNormalMap_firstHom : IsNormalMap fun z => (firstHom M N z : H →L[ℂ] H) := by
  refine cast (congrArg _ (funext fun z => ?_)) ((isNormalMap_subtype (sumAlgebra M N)).compress
    (inl H H') (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_))
  · rw [adjoint_inl, ← diagHom_components z]
    exact ContinuousLinearMap.ext fun v => by simp
  · rw [one_mul]
    exact (WithLp.norm_toLp_fst 2 H H' v).le

/-- The second component is a normal function. -/
theorem isNormalMap_secondHom : IsNormalMap fun z => (secondHom M N z : H' →L[ℂ] H') := by
  refine cast (congrArg _ (funext fun z => ?_)) ((isNormalMap_subtype (sumAlgebra M N)).compress
    (inr H H') (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_))
  · rw [adjoint_inr, ← diagHom_components z]
    exact ContinuousLinearMap.ext fun v => by simp
  · rw [one_mul]
    exact (WithLp.norm_toLp_snd 2 H H' v).le

section StandardForm

variable (S : StandardForm M) (T : StandardForm N)

/-- The sum of the two conjugations. -/
def sumJ : Column S.space T.space ≃ₗᵢ⋆[ℂ] Column S.space T.space where
  toFun v := inl _ _ (S.J (fst _ _ v)) + inr _ _ (T.J (snd _ _ v))
  map_add' v w := column_ext (by simp) (by simp)
  map_smul' c v := column_ext (by simp [map_smulₛₗ S.J]) (by simp [map_smulₛₗ T.J])
  invFun v := inl _ _ (S.J (fst _ _ v)) + inr _ _ (T.J (snd _ _ v))
  left_inv v := column_ext (by simp [S.J_J]) (by simp [T.J_J])
  right_inv v := column_ext (by simp [S.J_J]) (by simp [T.J_J])
  norm_map' v := by
    have h₁ : (inl _ _ (S.J (fst _ _ v)) + inr _ _ (T.J (snd _ _ v))).fst = S.J v.fst :=
      add_zero _
    have h₂ : (inl _ _ (S.J (fst _ _ v)) + inr _ _ (T.J (snd _ _ v))).snd = T.J v.snd :=
      zero_add _
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((WithLp.prod_norm_sq_eq_of_L2 _).trans ?_)
    refine (congrArg₂ (fun a b => ‖a‖ ^ 2 + ‖b‖ ^ 2) h₁ h₂).trans ?_
    rw [S.J.norm_map, T.J.norm_map, WithLp.prod_norm_sq_eq_of_L2]

/-- The first coordinate of the conjugation. -/
@[simp] theorem fst_sumJ (v : Column S.space T.space) :
    fst _ _ (sumJ S T v) = S.J (fst _ _ v) := add_zero _

/-- The second coordinate of the conjugation. -/
@[simp] theorem snd_sumJ (v : Column S.space T.space) :
    snd _ _ (sumJ S T v) = T.J (snd _ _ v) := zero_add _

/-- The sum of the two representations. -/
def sumRep : (sumAlgebra M N).toStarSubalgebra →⋆ₐ[ℂ]
    (Column S.space T.space →L[ℂ] Column S.space T.space) :=
  (diagHom S.space T.space).comp ((S.rep.comp (firstHom M N)).prod (T.rep.comp (secondHom M N)))

/-- The value of the sum of the representations. -/
theorem sumRep_apply (z : (sumAlgebra M N).toStarSubalgebra) :
    sumRep S T z = diagHom _ _ (S.rep (firstHom M N z), T.rep (secondHom M N z)) := rfl

/-- The operators that commute with the sum of the representations. -/
theorem diagHom_mem_centralizer {p : (S.space →L[ℂ] S.space) × (T.space →L[ℂ] T.space)} :
    diagHom _ _ p ∈ Set.centralizer (Set.range (sumRep S T)) ↔
      p.1 ∈ Set.centralizer (Set.range S.rep) ∧ p.2 ∈ Set.centralizer (Set.range T.rep) := by
  constructor
  · intro h
    have hc : ∀ x y, (S.rep x, T.rep y) * p = p * (S.rep x, T.rep y) := fun x y =>
      diagHom_injective <| by
        have := h _ ⟨sumEquiv M N (x, y), rfl⟩
        rwa [sumRep_apply, firstHom_sumEquiv, secondHom_sumEquiv, ← map_mul, ← map_mul] at this
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact congrArg Prod.fst (hc x 0)
    · rintro _ ⟨y, rfl⟩
      exact congrArg Prod.snd (hc 0 y)
  · rintro ⟨h₁, h₂⟩ _ ⟨z, rfl⟩
    rw [sumRep_apply, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext (h₁ _ ⟨_, rfl⟩) (h₂ _ ⟨_, rfl⟩))

/-- An operator that commutes with the sum of the representations is a pair. -/
theorem exists_diagHom_eq_of_mem_centralizer
    {z : Column S.space T.space →L[ℂ] Column S.space T.space}
    (h : z ∈ Set.centralizer (Set.range (sumRep S T))) : ∃ p, diagHom _ _ p = z :=
  exists_diagHom_eq <| by
    have := h _ ⟨sumEquiv M N (1, 0), rfl⟩
    rwa [sumRep_apply, firstHom_sumEquiv, secondHom_sumEquiv, map_one, map_zero] at this

/-- The image of the sum of the representations is its own bicommutant. -/
theorem mem_range_sumRep {z : Column S.space T.space →L[ℂ] Column S.space T.space}
    (hz : z ∈ Set.centralizer (Set.centralizer (Set.range (sumRep S T)))) :
    z ∈ Set.range (sumRep S T) := by
  obtain ⟨p, rfl⟩ := exists_diagHom_eq (hz _ ((diagHom_mem_centralizer S T).2
    ⟨Set.one_mem_centralizer, Set.zero_mem_centralizer⟩))
  have hc : ∀ q, q.1 ∈ Set.centralizer (Set.range S.rep) →
      q.2 ∈ Set.centralizer (Set.range T.rep) → q * p = p * q := fun q h₁ h₂ =>
    diagHom_injective <| by
      rw [map_mul, map_mul]
      exact hz _ ((diagHom_mem_centralizer S T).2 ⟨h₁, h₂⟩)
  obtain ⟨x, hx⟩ := S.mem_range_rep p.1 fun a ha =>
    congrArg Prod.fst (hc (a, 0) ha Set.zero_mem_centralizer)
  obtain ⟨y, hy⟩ := T.mem_range_rep p.2 fun a ha =>
    congrArg Prod.snd (hc (0, a) Set.zero_mem_centralizer ha)
  refine ⟨sumEquiv M N (x, y), ?_⟩
  rw [sumRep_apply, firstHom_sumEquiv, secondHom_sumEquiv, hx, hy]

/-- **The direct sum of two standard forms.** -/
def sumStandardForm : StandardForm (sumAlgebra M N) where
  space := Column S.space T.space
  rep := sumRep S T
  rep_injective y z h := sum_ext
    (S.rep_injective (congrArg Prod.fst (diagHom_injective h)))
    (T.rep_injective (congrArg Prod.snd (diagHom_injective h)))
  rep_normal := isNormalMap_diagHom (S.rep_normal.comp_map isNormalMap_firstHom)
    (T.rep_normal.comp_map isNormalMap_secondHom)
  mem_range_rep _ hz := mem_range_sumRep S T hz
  J := sumJ S T
  J_J v := column_ext (by simp [S.J_J]) (by simp [T.J_J])
  cone := {v | fst _ _ v ∈ S.cone ∧ snd _ _ v ∈ T.cone}
  cone_eq := by
    have hS : (0 : S.space) ∈ S.cone := by
      rw [S.cone_eq]
      exact fun η _ => (inner_zero_left (𝕜 := ℂ) η).ge
    have hT : (0 : T.space) ∈ T.cone := by
      rw [T.cone_eq]
      exact fun η _ => (inner_zero_left (𝕜 := ℂ) η).ge
    refine Set.ext fun v => ⟨fun hv w hw => ?_, fun hv => ⟨?_, ?_⟩⟩
    · rw [WithLp.prod_inner_apply]
      exact add_nonneg ((S.cone_eq ▸ hv.1 : _ ∈ {ξ | ∀ η ∈ S.cone, 0 ≤ ⟪ξ, η⟫_ℂ}) _ hw.1)
        ((T.cone_eq ▸ hv.2 : _ ∈ {ξ | ∀ η ∈ T.cone, 0 ≤ ⟪ξ, η⟫_ℂ}) _ hw.2)
    · rw [S.cone_eq]
      intro η hη
      rw [← inner_inl]
      exact hv _ ⟨hη, hT⟩
    · rw [T.cone_eq]
      intro η hη
      rw [← inner_inr]
      exact hv _ ⟨hS, hη⟩
  right := pairOp (S.right.comp (firstHom M N)) (T.right.comp (secondHom M N))
  right_apply y v := column_ext
    ((fst_diagHom _ v).trans ((S.right_apply _ _).trans
      (by simp [sumRep_apply, map_star (firstHom M N)])))
    ((snd_diagHom _ v).trans ((T.right_apply _ _).trans
      (by simp [sumRep_apply, map_star (secondHom M N)])))
  right_normal := isNormalMap_diagHom (S.right_normal.comp_map isNormalMap_firstHom)
    (T.right_normal.comp_map isNormalMap_secondHom)
  mem_commutant z := by
    constructor
    · intro hz
      obtain ⟨p, rfl⟩ := exists_diagHom_eq_of_mem_centralizer S T hz
      obtain ⟨h₁, h₂⟩ := (diagHom_mem_centralizer S T).1 hz
      obtain ⟨x, hx⟩ := (S.mem_commutant p.1).1 h₁
      obtain ⟨y, hy⟩ := (T.mem_commutant p.2).1 h₂
      exact ⟨sumEquiv M N (x, y), by simp [pairOp, hx, hy]⟩
    · rintro ⟨y, rfl⟩
      exact (diagHom_mem_centralizer S T).2
        ⟨(S.mem_commutant _).2 ⟨_, rfl⟩, (T.mem_commutant _).2 ⟨_, rfl⟩⟩
  right_of_mem_center c hc := by
    have h : ∀ p, sumEquiv M N p * c = c * sumEquiv M N p := fun p =>
      Subtype.ext (mem_commutant_iff.1 hc _ (sumEquiv M N p).2)
    refine congrArg (diagHom _ _) (Prod.ext (S.right_of_mem_center _ ?_)
      (T.right_of_mem_center _ ?_))
    · refine mem_commutant_iff.2 fun a ha => ?_
      have := congrArg (firstHom M N) (h (⟨a, ha⟩, 0))
      rw [map_mul, map_mul, firstHom_sumEquiv] at this
      exact congrArg Subtype.val this
    · refine mem_commutant_iff.2 fun a ha => ?_
      have := congrArg (secondHom M N) (h (0, ⟨a, ha⟩))
      rw [map_mul, map_mul, secondHom_sumEquiv] at this
      exact congrArg Subtype.val this
  J_of_mem_cone v hv := column_ext (by simp [S.J_of_mem_cone _ hv.1])
    (by simp [T.J_of_mem_cone _ hv.2])
  mul_right_mem_cone a v hv := by
    constructor
    · have := S.mul_right_mem_cone (firstHom M N a) _ hv.1
      simpa [sumRep_apply, pairOp, map_star (firstHom M N)] using this
    · have := T.mul_right_mem_cone (secondHom M N a) _ hv.2
      simpa [sumRep_apply, pairOp, map_star (secondHom M N)] using this

end StandardForm

end FurtherNotions.DirectSum
