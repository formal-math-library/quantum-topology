/-
Actions of the h-adic quantum group on algebras, given by maps to two by two matrices.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.LegMatrix

/-!
# Actions given by matrices

Let `ρ g` be maps of algebras from `A` to the two by two matrices over `A`, one for each generator
`g` of the h-adic quantum group. If the linear maps from weight representations that carry the
matrices of the generators to the `ρ g` have images that span `A`, then the corners of the `ρ g`
make `A` an algebra in the category of representations.

## Main results

* `FurtherTheory.IsMatrixEquivariant.mul`: products of such maps are such maps.
* `FurtherTheory.isMatrixEquivariant_of_isEquivariant`: maps that commute with the corners carry
  the whole matrices.
-/

open PowerSeries TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A]

/-- The corner of a map of algebras to two by two matrices, as a linear map. -/
def corner (r : A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A) : Module.End ℂ⟦X⟧ A where
  toFun a := r a 0 1
  map_add' a b := by rw [map_add, Matrix.add_apply]
  map_smul' s a := by rw [map_smul, Matrix.smul_apply, RingHom.id_apply]

/-- A generator sends the unit to zero. -/
theorem corner_one (r : A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A) : corner r 1 = 0 := by
  change r 1 0 1 = 0
  rw [map_one, Matrix.one_apply_ne (by decide)]

/-- The linear map `f` carries the matrices of the generators on `W` to the maps `ρ g`. -/
def IsMatrixEquivariant (ρ : 𝔥 ⊕ ι ⊕ ι → A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A)
    (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A) : Prop :=
  ∀ g i j w, ρ g (f w) i j = f (generatorMatrix W g i j w)

variable {ρ : 𝔥 ⊕ ι ⊕ ι → A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A} {W W' : HadicWeightRep Λ B α}
  {f : W.M →ₗ[ℂ⟦X⟧] A} {f' : W'.M →ₗ[ℂ⟦X⟧] A}

theorem IsMatrixEquivariant.isEquivariant (h : IsMatrixEquivariant ρ W f) :
    IsEquivariant (fun g => corner (ρ g)) W f := fun g =>
  LinearMap.ext fun w => ((h g 0 1 w).trans (by rw [generatorMatrix_zero_one]; rfl)).symm

/-- Products of maps that carry the matrices of the generators are such maps on the tensor
product. -/
theorem IsMatrixEquivariant.mul (h : IsMatrixEquivariant ρ W f) (h' : IsMatrixEquivariant ρ W' f') :
    IsMatrixEquivariant ρ (W.tensorObj W') (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') := by
  intro g i j
  suffices h : ∀ (P : Module.End ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)), (∀ v w, P (v ⊗ₜ[ℂ⟦X⟧] w) =
      ∑ k, generatorMatrix W g i k v ⊗ₜ[ℂ⟦X⟧] generatorMatrix W' g k j w) →
      ∀ z, ρ g ((LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') z) i j =
        (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') (P z) from
    h _ (generatorMatrix_tensorObj W W' g i j)
  intro P hP z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Matrix.zero_apply]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]
  | tmul v w =>
    have e : (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') (v ⊗ₜ[ℂ⟦X⟧] w) = f v * f' w := rfl
    rw [hP, map_sum, e, map_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) (h g i k v) (h' g k j w)

/-- The elements of `A` in the images of the maps that carry the matrices. -/
def matrixSpan (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (ρ : 𝔥 ⊕ ι ⊕ ι → A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A) : Submodule ℂ⟦X⟧ A :=
  Submodule.span ℂ⟦X⟧ {a | ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A),
    IsMatrixEquivariant ρ W f ∧ a ∈ LinearMap.range f}

theorem one_mem_matrixSpan : 1 ∈ matrixSpan Λ B α ρ := by
  refine Submodule.subset_span ⟨HadicWeightRep.trivial Λ B α, Algebra.linearMap ℂ⟦X⟧ A, ?_,
    (1 : ℂ⟦X⟧), (algebraMap ℂ⟦X⟧ A).map_one⟩
  intro g i j r
  rw [generatorMatrix_trivial]
  refine (congrFun₂ ((ρ g).commutes r) i j).trans ?_
  change Matrix.diagonal (fun _ => algebraMap ℂ⟦X⟧ A r) i j = _
  obtain rfl | h := eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    exact ((algebraMap ℂ⟦X⟧ A).map_zero).symm

/-- The span of the images is closed under products. -/
theorem mul_mem_matrixSpan {a b : A} (ha : a ∈ matrixSpan Λ B α ρ) (hb : b ∈ matrixSpan Λ B α ρ) :
    a * b ∈ matrixSpan Λ B α ρ := by
  have := Submodule.mul_mem_mul ha hb
  rw [matrixSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨W, f, hf, v, rfl⟩, _, ⟨W', f', hf', w, rfl⟩, rfl⟩
  exact ⟨_, _, hf.mul hf', v ⊗ₜ[ℂ⟦X⟧] w, rfl⟩

/-- The images span the algebra if they contain generators of the algebra. -/
theorem matrixSpan_eq_top {G : Set A} (hG : Algebra.adjoin ℂ⟦X⟧ G = ⊤)
    (h : ∀ a ∈ G, a ∈ matrixSpan Λ B α ρ) : matrixSpan Λ B α ρ = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have ha : a ∈ Algebra.adjoin ℂ⟦X⟧ G := hG ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_mem_matrixSpan
  | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
  | mul a b _ _ ha hb => exact mul_mem_matrixSpan (ha trivial) (hb trivial)

/-- The weight vectors among the elements in the images of the maps that carry the matrices. -/
def matrixWeightSpan (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]
    [Fact (∀ i, α i ∈ Λ)] (ρ : 𝔥 ⊕ ι ⊕ ι → A →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) A)
    (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ A :=
  Submodule.span ℂ⟦X⟧ {a | ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A),
    IsMatrixEquivariant ρ W f ∧ ∃ w ∈ HadicWeightRep.weightSpace W.H l, f w = a}

theorem iSup_matrixWeightSpan (h : matrixSpan Λ B α ρ = ⊤) :
    ⨆ l, matrixWeightSpan Λ B α ρ l = ⊤ := by
  rw [eq_top_iff, ← h, matrixSpan, Submodule.span_le]
  rintro _ ⟨W, f, hf, w, rfl⟩
  have hw : w ∈ ⨆ l, HadicWeightRep.weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem l w hw =>
    exact Submodule.mem_iSup_of_mem l (Submodule.subset_span ⟨W, f, hf, w, hw, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- The vectors of weight `l` for the corners are spanned by images of such vectors. -/
theorem weightSpace_corner (h : matrixSpan Λ B α ρ = ⊤) (l : Module.Dual ℂ 𝔥) :
    HadicWeightRep.weightSpace (fun x => corner (ρ (.inl x))) l = matrixWeightSpan Λ B α ρ l := by
  refine (congrFun (((HadicWeightRep.iSupIndep_weightSpace _).le_iff_eq_of_iSup_eq_top
    (iSup_matrixWeightSpan h)).1 fun l => ?_) l).symm
  refine Submodule.span_le.2 ?_
  rintro _ ⟨W, f, hf, w, hw, rfl⟩
  rw [SetLike.mem_coe, HadicWeightRep.mem_weightSpace] at *
  intro x
  refine (hf (.inl x) 0 1 w).trans ?_
  rw [generatorMatrix_zero_one]
  exact (congrArg f (hw x)).trans (map_smul f _ _)

/-- Outside its corner the matrix of a generator acts on weight vectors by scalars, the same for all
weight representations. -/
theorem exists_generatorMatrix_eq_smul (g : 𝔥 ⊕ ι ⊕ ι) {i j : Fin 2} (hij : ¬(i = 0 ∧ j = 1))
    (l : Module.Dual ℂ 𝔥) : ∃ c : ℂ⟦X⟧, ∀ W : HadicWeightRep Λ B α,
      ∀ w ∈ HadicWeightRep.weightSpace W.H l, generatorMatrix W g i j w = c • w := by
  obtain x | k | k := g <;> fin_cases i <;> fin_cases j <;>
    simp only [not_true_eq_false, Fin.zero_eta, Fin.mk_one, and_self] at hij
  · exact ⟨1, fun W w _ => (one_smul _ w).symm⟩
  · exact ⟨0, fun W w _ => (zero_smul _ w).symm⟩
  · exact ⟨1, fun W w _ => (one_smul _ w).symm⟩
  · exact ⟨1, fun W w _ => (one_smul _ w).symm⟩
  · exact ⟨0, fun W w _ => (zero_smul _ w).symm⟩
  · exact ⟨_, fun W w hw => W.K_apply (α k) l w hw⟩
  · exact ⟨_, fun W w hw => W.K_apply (-α k) l w hw⟩
  · exact ⟨0, fun W w _ => (zero_smul _ w).symm⟩
  · exact ⟨1, fun W w _ => (one_smul _ w).symm⟩

/-- Maps that commute with the corners carry the whole matrices of the generators. -/
theorem isMatrixEquivariant_of_isEquivariant (h : matrixSpan Λ B α ρ = ⊤)
    (hf : IsEquivariant (fun g => corner (ρ g)) W f) : IsMatrixEquivariant ρ W f := by
  intro g i j w
  by_cases hij : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hij
    rw [generatorMatrix_zero_one]
    exact (LinearMap.congr_fun (hf g) w).symm
  have hw : w ∈ ⨆ l, HadicWeightRep.weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | zero => simp only [map_zero, Matrix.zero_apply]
  | add x y _ _ hx hy => simp only [map_add, Matrix.add_apply, hx, hy]
  | mem l w hw =>
    obtain ⟨c, hc⟩ := exists_generatorMatrix_eq_smul (Λ := Λ) (B := B) (α := α) g hij l
    have hl : f w ∈ matrixWeightSpan Λ B α ρ l := by
      rw [← weightSpace_corner h, HadicWeightRep.mem_weightSpace]
      intro x
      rw [← map_smul, ← HadicWeightRep.mem_weightSpace.1 hw x]
      exact (LinearMap.congr_fun (hf (.inl x)) w).symm
    rw [hc W w hw, map_smul]
    refine Submodule.span_induction (p := fun a _ => ρ g a i j = c • a) ?_ ?_ ?_ ?_ hl
    · rintro _ ⟨W', f', hf', w', hw', rfl⟩
      rw [hf' g i j w', hc W' w' hw', map_smul]
    · rw [map_zero, Matrix.zero_apply, smul_zero]
    · intro x y _ _ hx hy
      rw [map_add, Matrix.add_apply, hx, hy, smul_add]
    · intro s x _ hx
      rw [map_smul, Matrix.smul_apply, hx, smul_comm]

end FurtherTheory
