import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.KernelEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Cone
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The cohomology of varieties of projectors near a point

Square matrices over a strictly local ring act on some of the blocks of the matrices of projectors.
By changes of bases such a matrix becomes block diagonal with a unit matrix and a matrix that
vanishes at the point. If the entries of the latter are coordinates near the point, the variety of
the projectors whose images lie in the kernels of the square matrices has the same cohomology of
roots of unity as the variety of the projectors in the kernels at the point.

## Main results

* `WebsterWilliamson.BlockProjector.kernelIdeal_eq_top`: there are no such projectors, if the corank
  of a matrix is less than the rank of the projectors.
* `WebsterWilliamson.BlockProjector.exists_isTorsionEquiv`: the equivalence.
-/

open Matrix StatementNotions StatementNotions.EtaleCohomology FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

section Coordinate

variable {S D : Set (Fin N)} {A : Type*} [CommRing A] {M : Matrix (Fin N) (Fin N) A}

theorem mul_coordinateProjector_eq_iff :
    M * coordinateProjector S A = M ↔ ∀ i, ∀ j ∉ S, M i j = 0 := by
  classical
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [coordinateProjector, mul_diagonal]
  by_cases hj : j ∈ S <;> simp [hj, eq_comm]

theorem coordinateProjector_mul_eq_iff :
    coordinateProjector S A * M = M ↔ ∀ i ∉ S, ∀ j, M i j = 0 := by
  classical
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [coordinateProjector, diagonal_mul]
  by_cases hi : i ∈ S <;> simp [hi, eq_comm]

/-- The rank of a projector in a block depends only on the columns that do not vanish. -/
theorem charpoly_eq_of_inter_eq (hM : M * coordinateProjector S A = M) (hDS : D ⊆ S)
    {T T' : Set (Fin N)} (h : T ∩ S = T' ∩ S)
    (hT : (M * coordinateProjector T A).charpoly = (coordinateProjector (D ∩ T) A).charpoly) :
    (M * coordinateProjector T' A).charpoly = (coordinateProjector (D ∩ T') A).charpoly := by
  have h₁ (T : Set (Fin N)) : M * coordinateProjector T A = M * coordinateProjector (T ∩ S) A := by
    nth_rw 1 [← hM]
    rw [mul_assoc, coordinateProjector_mul, Set.inter_comm]
  have h₂ (T : Set (Fin N)) : D ∩ T = D ∩ (T ∩ S) := by
    rw [Set.inter_comm T, ← Set.inter_assoc, Set.inter_eq_left.2 hDS]
  rw [h₁, h₂, ← h, ← h₁, ← h₂, hT]

end Coordinate

section Blocks

variable {m n r s : ℕ} {e : Fin m ≃ Fin r ⊕ Fin s} {A : Type*} [CommRing A]

/-- The equations that a block diagonal matrix with a unit matrix gives. -/
theorem submatrix_fromBlocks_mul_eq_zero_iff {Y : Matrix (Fin s) (Fin s) A}
    {M : Matrix (Fin m) (Fin n) A} : (fromBlocks 1 0 0 Y).submatrix e e * M = 0 ↔
      (∀ i j, M (e.symm (.inl i)) j = 0) ∧ ∀ i j, ∑ l, Y i l * M (e.symm (.inr l)) j = 0 := by
  have h (i j) : ((fromBlocks 1 0 0 Y).submatrix e e * M) i j = (e i).elim
      (fun i ↦ M (e.symm (.inl i)) j) fun i ↦ ∑ l, Y i l * M (e.symm (.inr l)) j := by
    rw [mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type]
    obtain ⟨i | i, rfl⟩ := e.symm.surjective i <;> simp [one_apply]
  rw [← Matrix.ext_iff]
  simp only [h]
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun h i j ↦ ?_⟩
  · simpa using h (e.symm (.inl i)) j
  · simpa using h (e.symm (.inr i)) j
  · obtain ⟨i | i, rfl⟩ := e.symm.surjective i
    · simpa using h.1 i j
    · simpa using h.2 i j

theorem map_submatrix_fromBlocks {B : Type*} [CommRing B] (f : A →+* B)
    (Y : Matrix (Fin s) (Fin s) A) : ((fromBlocks 1 0 0 Y).submatrix e e).map f =
      (fromBlocks 1 0 0 (Y.map f)).submatrix e e := by
  rw [← submatrix_map, fromBlocks_map, Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]

end Blocks

namespace BlockProjector

section Refined

variable {b : Fin N → Fin N} {D S : Set (Fin N)} {A : Type*} [CommRing A]

/-- A projector vanishes in the blocks where its rank is zero. -/
theorem apply_eq_zero_of_forall_ne (p : BlockProjector b D A) {i : Fin N} (hi : ∀ q ∈ D, b q ≠ b i)
    (j : Fin N) : p.matrix i j = 0 := by
  by_cases hij : b i = b j
  · let c := coordinateProjector (b ⁻¹' {b i}) A
    have hc : p.matrix * c = c * p.matrix := commute_coordinateProjector p.apply_eq_zero _
    have hc' : c * c = c := by rw [coordinateProjector_mul, Set.inter_self]
    have h : IsIdempotentElem (p.matrix * c) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc c, ← hc, mul_assoc p.matrix, hc', ← mul_assoc,
        p.mul_self]
    have h₁ := aeval_self_charpoly (p.matrix * c)
    have h₂ : D ∩ b ⁻¹' {b i} = ∅ := Set.eq_empty_of_forall_notMem fun q hq ↦ hi q hq.1 hq.2
    have h₃ : coordinateProjector (∅ : Set (Fin N)) A = 0 := by simp [coordinateProjector]
    rw [p.charpoly_eq, h₂, h₃, charpoly_zero, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h₁
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
    have h₄ := (mul_diagonal _ _ i j).symm.trans congr($((h.pow_succ_eq N).symm.trans h₁) i j)
    rwa [Set.indicator_of_mem (show j ∈ b ⁻¹' {b i} from hij.symm), Pi.one_apply, mul_one] at h₄
  · exact p.apply_eq_zero i j hij

/-- The columns of a projector can be multiplied with factors that do not change its rows. -/
@[simps]
def scale (p : BlockProjector b D A) (d : Fin N → A) (hd : diagonal d * p.matrix = p.matrix) :
    BlockProjector b D A where
  matrix := p.matrix * diagonal d
  mul_self := by rw [mul_assoc, ← mul_assoc (diagonal d), hd, ← mul_assoc, p.mul_self]
  apply_eq_zero i j h := by rw [mul_diagonal, p.apply_eq_zero i j h, zero_mul]
  charpoly_eq c := by
    have h : diagonal d * coordinateProjector (b ⁻¹' {c}) A =
        coordinateProjector (b ⁻¹' {c}) A * diagonal d := by
      simp only [coordinateProjector, diagonal_mul_diagonal, mul_comm]
    rw [mul_assoc, h, ← mul_assoc, charpoly_mul_comm, ← mul_assoc, hd, p.charpoly_eq]

theorem preimage_refinedBlocks_inter {i : Fin N} (hi : i ∈ S) :
    refinedBlocks b S ⁻¹' {refinedBlocks b S i} ∩ S = b ⁻¹' {b i} ∩ S := by
  ext j
  refine and_congr_left fun hj ↦ (refinedBlocks_eq_iff b S).trans ?_
  simp [hi, hj]

variable (hDS : D ⊆ S)
include hDS

/-- A projector whose rows and columns outside a set vanish, for the finer partition. -/
@[simps]
def toRefined (p : BlockProjector b D A) (hp : p.matrix * coordinateProjector S A = p.matrix)
    (hp' : coordinateProjector S A * p.matrix = p.matrix) :
    BlockProjector (refinedBlocks b S) D A where
  matrix := p.matrix
  mul_self := p.mul_self
  apply_eq_zero i j h := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact p.apply_eq_zero i j fun h' ↦ h ((refinedBlocks_eq_iff b S).2 ⟨h', by simp [hi, hj]⟩)
      · exact mul_coordinateProjector_eq_iff.1 hp i j hj
    · exact coordinateProjector_mul_eq_iff.1 hp' i hi j
  charpoly_eq c := by
    obtain h | ⟨i, rfl, hi⟩ := (refinedBlocks b S ⁻¹' {c} ∩ S).eq_empty_or_nonempty
    · exact charpoly_eq_of_inter_eq hp hDS (T := ∅) (by rw [h, Set.empty_inter])
        (by simp [coordinateProjector])
    · exact charpoly_eq_of_inter_eq hp hDS (preimage_refinedBlocks_inter hi).symm (p.charpoly_eq _)

theorem coordinateProjector_mul_of_refined (q : BlockProjector (refinedBlocks b S) D A) :
    coordinateProjector S A * q.matrix = q.matrix :=
  coordinateProjector_mul_eq_iff.2 fun _ hi j ↦ q.apply_eq_zero_of_forall_ne (fun _ hq h ↦
    hi (((refinedBlocks_eq_iff b S).1 h).2.1 (hDS hq))) j

theorem mul_coordinateProjector_of_refined (q : BlockProjector (refinedBlocks b S) D A) :
    q.matrix * coordinateProjector S A = q.matrix := by
  refine mul_coordinateProjector_eq_iff.2 fun i j hj ↦ ?_
  by_cases h : refinedBlocks b S i = refinedBlocks b S j
  · exact q.apply_eq_zero_of_forall_ne (fun _ hq h' ↦
      hj (((refinedBlocks_eq_iff b S).1 (h'.trans h)).2.1 (hDS hq))) j
  · exact q.apply_eq_zero i j h

end Refined

/-- A change of the bases does not change whether the image of a projector lies in the kernel of a
square matrix. -/
theorem mul_submatrix_eq_zero_iff {b : Fin N → Fin N} {D : Set (Fin N)} {A : Type*} [CommRing A]
    {m : ℕ} {c : Fin m ↪ Fin N} (hc : ∀ i q, b (c i) = b q → q ∈ Set.range c) {U : GL (Fin m) A}
    {B : Matrix (Fin m) (Fin m) A} {g : blockSubgroup b A} {p : BlockProjector b D A} :
    U.1 * B * g.1.1.submatrix c c * p.matrix.submatrix c c = 0 ↔
      B * (g • p).matrix.submatrix c c = 0 := by
  rw [submatrix_smul hc, ← mul_assoc, ← mul_assoc, Units.mul_left_eq_zero, mul_assoc U.1,
    mul_assoc U.1, Units.mul_right_eq_zero]
  rfl

theorem map_mul_submatrix {b : Fin N → Fin N} {D : Set (Fin N)} {A R R' : Type*} [CommRing A]
    [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R'] (f : R →ₐ[A] R') {m : ℕ}
    (M : Matrix (Fin m) (Fin m) A) (c : Fin m → Fin N) (p : BlockProjector b D R) :
    (M.map (algebraMap A R) * p.matrix.submatrix c c).map f =
      M.map (algebraMap A R') * (p.map f.toRingHom).matrix.submatrix c c := by
  rw [Matrix.map_mul]
  congr 1
  exact Matrix.ext fun i j ↦ f.commutes _

variable {E ι : Type} {m : ι → ℕ} {x : ι → E} {col : ∀ t, Fin (m t) ↪ Fin N}
  {b : E → Fin N → Fin N}

section Lift

variable {D : E → Set (Fin N)} {A : Type} [CommRing A] {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A}

theorem mul_kernelUniversal (t : ι) : (M t).map (algebraMap A (KernelRing x col b D M)) *
    (kernelUniversal x col b D M (x t)).matrix.submatrix (col t) (col t) = 0 :=
  (map_mul_submatrix (Ideal.Quotient.mkₐ A _) (M t) (col t) (universal b D A (x t))).symm.trans
    (Matrix.ext fun i j ↦ Ideal.Quotient.eq_zero_iff_mem.2 (mul_mem_kernelIdeal t i j))

variable {R : Type} [CommRing R] [Algebra A R] (p : ∀ y, BlockProjector (b y) (D y) R)
  (hp : ∀ t, (M t).map (algebraMap A R) * (p (x t)).matrix.submatrix (col t) (col t) = 0)

/-- The homomorphism that projectors with images in the kernels of the square matrices give. -/
def kernelLift : KernelRing x col b D M →ₐ[A] R :=
  Ideal.Quotient.liftₐ _ (lift A p) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker (lift A p))).2 ?_ ha
    rintro _ ⟨t, i, j, rfl⟩
    have h := map_mul_submatrix (lift A p) (M t) (col t) (universal b D A (x t))
    rw [map_lift_universal, hp] at h
    exact congr($h i j)

theorem map_kernelLift (y : E) :
    (kernelUniversal x col b D M y).map (kernelLift p hp).toRingHom = p y :=
  map_lift_universal p y

theorem kernelRing_hom_ext {f g : KernelRing x col b D M →ₐ[A] R} (h : ∀ y,
    (kernelUniversal x col b D M y).map f.toRingHom =
      (kernelUniversal x col b D M y).map g.toRingHom) : f = g :=
  Ideal.Quotient.algHom_ext _ (hom_ext h)

end Lift

variable {I r s : ι → ℕ} {e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)}

variable (x col) in
/-- The first columns of square blocks. -/
def firstColumns (I : ι → ℕ) (y : E) : Set (Fin N) :=
  {q | ∃ t, x t = y ∧ ∃ j : Fin (m t), (j : ℕ) < I t ∧ col t j = q}

theorem col_mem_firstColumns_iff (hx : Function.Injective x) {t : ι} {j : Fin (m t)} :
    col t j ∈ firstColumns x col I (x t) ↔ (j : ℕ) < I t := by
  refine ⟨?_, fun h ↦ ⟨t, rfl, j, h, rfl⟩⟩
  rintro ⟨t', h, j', hj', h'⟩
  obtain rfl := hx h
  exact (col t').injective h' ▸ hj'

/-- If the corank of a square matrix is less than the rank of the projectors in its block, their
images do not lie in its kernel. -/
theorem kernelIdeal_eq_top {A : Type} [CommRing A] (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    {U V : ∀ t, GL (Fin (m t)) A} {Y : ∀ t, Matrix (Fin (s t)) (Fin (s t)) A}
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A}
    (hM : ∀ t, M t = (U t).1 * (fromBlocks 1 0 0 (Y t)).submatrix (e t) (e t) * (V t).1)
    {t : ι} (ht : s t < I t) (ht' : I t ≤ m t)
    (p : ∀ y, BlockProjector (b y) (firstColumns x col I y) A) : kernelIdeal x col M p = ⊤ := by
  classical
  by_contra h
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal _ h
  let := Ideal.Quotient.field P
  let π := Ideal.Quotient.mk P
  let q := (p (x t)).map π
  let Q : Matrix (Fin (m t)) (Fin (m t)) (A ⧸ P) := q.matrix.submatrix (col t) (col t)
  let U' := GeneralLinearGroup.map π (U t)
  let V' := GeneralLinearGroup.map π (V t)
  have hU (g : GL (Fin (m t)) (A ⧸ P)) : IsUnit g.1.det := (isUnit_iff_isUnit_det _).1 g.isUnit
  have hQ : (fromBlocks 1 0 0 ((Y t).map π)).submatrix (e t) (e t) * (V'.1 * Q) = 0 := by
    refine U'.isUnit.mul_right_eq_zero.1 ?_
    have h : (M t * (p (x t)).matrix.submatrix (col t) (col t)).map π = 0 := Matrix.ext fun i j ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (hIP (mul_mem_kernelIdeal t i j))
    rw [Matrix.map_mul, hM, Matrix.map_mul, Matrix.map_mul, map_submatrix_fromBlocks, mul_assoc,
      mul_assoc] at h
    exact h
  have h₁ : (V'.1 * Q).rank ≤ s t := by
    let Z := (V'.1 * Q).submatrix (fun l ↦ (e t).symm (.inr l)) id
    let J : Matrix (Fin (m t)) (Fin (s t)) (A ⧸ P) := .of fun i l ↦ if e t i = .inr l then 1 else 0
    have h : V'.1 * Q = J * Z := by
      ext i j
      obtain ⟨i | i, rfl⟩ := (e t).symm.surjective i
      · simpa [J, mul_apply] using (submatrix_fromBlocks_mul_eq_zero_iff.1 hQ).1 i j
      · simp [J, Z, mul_apply (M := J)]
    rw [h]
    exact (rank_mul_le_right J Z).trans ((rank_le_card_height Z).trans_eq (Fintype.card_fin _))
  obtain ⟨σ, hσ⟩ : ∃ σ, (mixedRows q.matrix σ).det ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((sum_det_mixedRows q.matrix).symm.trans (Finset.sum_eq_zero fun σ _ ↦ h σ))
  obtain ⟨g, hg⟩ := q.exists_smul_eq (isUnit_iff_ne_zero.2 hσ)
  have h₂ : (coordinateProjector (firstColumns x col I (x t)) (A ⧸ P)).submatrix (col t) (col t) =
      diagonal fun j : Fin (m t) ↦ if (j : ℕ) < I t then 1 else 0 := by
    refine (submatrix_diagonal_embedding _ (col t)).trans (congrArg diagonal (funext fun j ↦ ?_))
    simp [Set.indicator_apply, col_mem_firstColumns_iff hx]
  have h₃ := congrArg rank (submatrix_smul (fun i q ↦ (hcol t i q).1) g q)
  rw [hg, coordinate_matrix, h₂, rank_diagonal, rank_mul_eq_left_of_isUnit_det _ _ (hU _),
    rank_mul_eq_right_of_isUnit_det _ _ (hU _), Fintype.card_subtype] at h₃
  rw [rank_mul_eq_right_of_isUnit_det _ _ (hU _), ← h₃] at h₁
  exact ht.not_ge (by simpa [Fin.card_filter_val_lt, ht'] using h₁)

/-- Projectors with images in the kernels vanish in the rows outside the first columns, if these are
the columns on which the square matrices vanish. -/
theorem coordinateProjector_mul_eq {A : Type*} [CommRing A]
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (he : ∀ t i, (∃ j, e t i = .inr j) ↔ (i : ℕ) < s t)
    {p : ∀ y, BlockProjector (b y) (firstColumns x col I y) A}
    (hp : ∀ t i j, (p (x t)).matrix (col t ((e t).symm (.inl i))) (col t j) = 0) (y : E) :
    coordinateProjector (firstColumns x col s y) A * (p y).matrix = (p y).matrix := by
  refine coordinateProjector_mul_eq_iff.2 fun i hi j ↦ ?_
  by_cases h : ∃ t i', x t = y ∧ col t i' = i
  · obtain ⟨t, i, rfl, rfl⟩ := h
    by_cases hj : b (x t) (col t i) = b (x t) j
    · obtain ⟨j, rfl⟩ := (hcol t i j).1 hj
      obtain ⟨i | i, rfl⟩ := (e t).symm.surjective i
      · exact hp t i j
      · exact absurd ⟨t, rfl, _, (he t _).1 ⟨i, (e t).apply_symm_apply _⟩, rfl⟩ hi
    · exact (p (x t)).apply_eq_zero _ _ hj
  · refine (p y).apply_eq_zero_of_forall_ne ?_ j
    rintro _ ⟨t, rfl, i', -, rfl⟩ h'
    obtain ⟨i', rfl⟩ := (hcol t i' i).1 h'
    exact h ⟨t, i', rfl, rfl⟩

open TensorProduct in
theorem algebraMap_mul_coneUnit {F C P κ τ : Type} [CommRing F] [CommRing C] [CommRing P]
    [Algebra F C] [Algebra F P] [Fintype τ] (a : κ → τ → P) (y : τ → C) (c : C) (p : P) :
    algebraMap C (ConeRing (k := F) a y) c * coneUnit a y p = Ideal.Quotient.mk _ (c ⊗ₜ p) := by
  refine (map_mul (Ideal.Quotient.mk _) (c ⊗ₜ[F] (1 : P)) (1 ⊗ₜ p)).symm.trans ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

open TensorProduct in
/-- Up to changes of bases the equations of the projectors whose images lie in the kernels of the
square matrices are linear equations with the entries of the matrices `Y` as unknowns. -/
theorem exists_algEquiv_kernelRing {F C : Type} [CommRing F] [CommRing C] [Algebra F C] [Fintype ι]
    {D : E → Set (Fin N)} (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q → q ∈ Set.range (col t))
    {Y : ∀ t, Matrix (Fin (s t)) (Fin (s t)) C} {U : ∀ t, GL (Fin (m t)) C}
    {g : ∀ y, blockSubgroup (b y) C} {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) C}
    (hM : ∀ t, M t = (U t).1 * (fromBlocks 1 0 0 (Y t)).submatrix (e t) (e t) *
      (g (x t)).1.1.submatrix (col t) (col t)) :
    ∃ (κ : Type) (a : κ → (Σ t, Fin (s t) × Fin (s t)) → KernelRing x col b D
        fun t ↦ (fromBlocks 1 0 0 0 : Matrix _ _ F).submatrix (e t) (e t))
      (ε : ConeRing (k := F) a (fun w ↦ Y w.1 w.2.1 w.2.2) ≃ₐ[F] KernelRing x col b D M),
      ∀ y, (kernelUniversal x col b D _ y).map (ε.toAlgHom.comp (coneUnit a _)).toRingHom =
        blockSubgroup.map (b y) (algebraMap C (KernelRing x col b D M)) (g y) •
          kernelUniversal x col b D M y := by
  let M₀ (t) : Matrix (Fin (m t)) (Fin (m t)) F := (fromBlocks 1 0 0 0).submatrix (e t) (e t)
  let P := KernelRing x col b D M₀
  let T := KernelRing x col b D M
  let u := kernelUniversal x col b D M₀
  let v := kernelUniversal x col b D M
  have hP {R : Type} [CommRing R] [Algebra F R] (p : ∀ y, BlockProjector (b y) (D y) R) :
      (∀ t, (M₀ t).map (algebraMap F R) * (p (x t)).matrix.submatrix (col t) (col t) = 0) ↔
        ∀ t i j, (p (x t)).matrix (col t ((e t).symm (.inl i))) (col t j) = 0 := by
    simp only [M₀, map_submatrix_fromBlocks, submatrix_fromBlocks_mul_eq_zero_iff]
    simp
  let G (R : Type) [CommRing R] [Algebra C R] (y) := blockSubgroup.map (b y) (algebraMap C R) (g y)
  have hG {R S : Type} [CommRing R] [CommRing S] [Algebra C R] [Algebra C S] (φ : R →ₐ[C] S) (y) :
      blockSubgroup.map (b y) φ.toRingHom (G R y) = G S y :=
    Subtype.ext (Units.ext (Matrix.ext fun i j ↦ φ.commutes _))
  have hT {R : Type} [CommRing R] [Algebra C R] (p : ∀ y, BlockProjector (b y) (D y) R) :
      (∀ t, (M t).map (algebraMap C R) * (p (x t)).matrix.submatrix (col t) (col t) = 0) ↔
        ∀ t, (∀ i j, (G R (x t) • p (x t)).matrix (col t ((e t).symm (.inl i))) (col t j) = 0) ∧
          ∀ i j, ∑ l, algebraMap C R (Y t i l) *
            (G R (x t) • p (x t)).matrix (col t ((e t).symm (.inr l))) (col t j) = 0 := by
    refine forall_congr' fun t ↦ ?_
    rw [hM, Matrix.map_mul, Matrix.map_mul, map_submatrix_fromBlocks]
    exact (mul_submatrix_eq_zero_iff (hcol t) (U := GeneralLinearGroup.map (algebraMap C R) (U t))
      (g := G R (x t))).trans submatrix_fromBlocks_mul_eq_zero_iff
  have hv := (hT v).1 mul_kernelUniversal
  let v' (y) := G T y • v y
  let f : P →ₐ[F] T := kernelLift v' ((hP v').2 fun t ↦ (hv t).1)
  have hf (y) : (u y).map f.toRingHom = v' y := map_kernelLift ..
  -- the coefficients of the linear equations
  let τ := Σ t, Fin (s t) × Fin (s t)
  let z (w : τ) : C := Y w.1 w.2.1 w.2.2
  let c (q : Σ t, Fin (s t) × Fin (m t)) (l) : P :=
    (u (x q.1)).matrix (col q.1 ((e q.1).symm (.inr l))) (col q.1 q.2.2)
  let a (q) : τ → P := Function.extend (fun l ↦ ⟨q.1, q.2.1, l⟩) (c q) 0
  have ha {R : Type} [AddCommMonoid R] (φ : C → P → R) (hφ : ∀ c, φ c 0 = 0) (q) :
      ∑ w, φ (z w) (a q w) = ∑ l, φ (Y q.1 q.2.1 l) (c q l) := by
    have hq : Function.Injective fun l ↦ (⟨q.1, q.2.1, l⟩ : τ) := fun l l' hl ↦ by simpa using hl
    refine (Fintype.sum_of_injective _ hq _ _ (fun w hw ↦ ?_) fun l ↦ ?_).symm
    · exact (congrArg (φ _) (Function.extend_apply' _ _ _ hw)).trans (hφ _)
    · exact congrArg (φ _) (hq.extend_apply (c q) 0 l).symm
  let Q := ConeRing (k := F) a z
  let h : P →ₐ[F] Q := coneUnit a z
  let u' (y) := (G Q y)⁻¹ • (u y).map h.toRingHom
  let α : T →ₐ[C] Q := kernelLift u' ((hT u').2 fun t ↦ by
    rw [smul_inv_smul]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · exact (congrArg h ((hP u).1 mul_kernelUniversal t i j)).trans (map_zero h)
    · refine Eq.trans ?_ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨t, i, j⟩, rfl⟩))
      refine (Finset.sum_congr rfl fun l _ ↦ algebraMap_mul_coneUnit a z _ _).trans ?_
      refine .trans (ha (fun c p ↦ Ideal.Quotient.mk _ (c ⊗ₜ p)) (fun c ↦ ?_) ⟨t, i, j⟩).symm
        (map_sum (Ideal.Quotient.mk _) _ _).symm
      rw [tmul_zero, map_zero])
  have hα (y) : (v y).map α.toRingHom = u' y := map_kernelLift ..
  let γ := Algebra.TensorProduct.lift (Algebra.ofId C T) f fun _ _ ↦ .all _ _
  have hγ (c p) : γ (c ⊗ₜ p) = algebraMap C T c * f p := Algebra.TensorProduct.lift_tmul ..
  let β : Q →ₐ[C] T := Ideal.Quotient.liftₐ _ γ fun c hc ↦ by
    refine (Ideal.span_le (I := RingHom.ker γ)).2 ?_ hc
    rintro _ ⟨q, rfl⟩
    refine (map_sum γ _ _).trans ((ha (fun c p ↦ γ (c ⊗ₜ p)) (fun c ↦ ?_) q).trans ?_)
    · rw [tmul_zero, map_zero]
    · refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans ((hv q.1).2 q.2.1 q.2.2)
      exact (hγ _ _).trans congr(_ * $(congrArg matrix (hf (x q.1))) _ _)
  have hβ (p) : β (h p) = f p := by
    refine (hγ 1 p).trans ?_
    rw [map_one, one_mul]
  have hβ' (y) : ((u y).map h.toRingHom).map β.toRingHom = v' y :=
    .trans (BlockProjector.ext (Matrix.ext fun i j ↦ hβ _)) (hf y)
  have hαf : (α.restrictScalars F).comp f = h := kernelRing_hom_ext fun y ↦ by
    change ((u y).map f.toRingHom).map α.toRingHom = _
    rw [hf, map_smul, hα, hG, smul_inv_smul]
  have hαβ : α.comp β = .id C Q := Ideal.Quotient.algHom_ext _ <|
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) <| AlgHom.ext fun p ↦
      (congrArg α (hβ p)).trans congr($hαf p)
  have hβα : β.comp α = .id C T := kernelRing_hom_ext fun y ↦ by
    change ((v y).map α.toRingHom).map β.toRingHom = _
    rw [hα, map_smul, map_inv, hG, hβ', inv_smul_smul]
    exact BlockProjector.ext (Matrix.map_id _).symm
  exact ⟨_, a, (AlgEquiv.ofAlgHom β α hβα hαβ).restrictScalars F, hβ'⟩

variable {F : Type} [Field F] [IsAlgClosed F] (J : UnitsResolution.{0, 0} F) {n : ℕ}
  (hn : (n : F) ≠ 0)

include hn

/-- A homomorphism that is homotopic to the identity is an equivalence. -/
theorem isTorsionEquiv_of_polynomial {R : Type} [CommRing R] [Algebra F R]
    (H : R →ₐ[F] Polynomial R)
    (hH : ((Polynomial.aeval 1 : _ →ₐ[R] R).restrictScalars F).comp H = .id F R) :
    J.IsTorsionEquiv n (((Polynomial.aeval 0 : _ →ₐ[R] R).restrictScalars F).comp H) := by
  have h (c : R) : J.IsTorsionEquiv n ((Polynomial.aeval c : _ →ₐ[R] R).restrictScalars F) := by
    refine (J.isTorsionEquiv_CAlgHom hn R).of_comp_right ?_
    convert FlasqueComplex.isTorsionEquiv_algEquiv (J := J.toFlasqueComplex) (N := n)
      (.refl : R ≃ₐ[F] R)
    exact AlgHom.ext fun a ↦ Polynomial.aeval_C ..
  refine (h 0).comp (.of_comp_left (h 1) ?_)
  rw [hH]
  exact FlasqueComplex.isTorsionEquiv_algEquiv .refl

/-- The projectors to subspaces of the span of the first columns have the same cohomology as the
projectors for the finer partition. -/
theorem exists_isTorsionEquiv_refined (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (hI : ∀ t, I t ≤ s t) (he : ∀ t i, (∃ j, e t i = .inr j) ↔ (i : ℕ) < s t) :
    ∃ f : KernelRing x col b (firstColumns x col I)
        (fun t ↦ (fromBlocks 1 0 0 0 : Matrix _ _ F).submatrix (e t) (e t)) →ₐ[F]
        UniversalRing (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
          (firstColumns x col I) F,
      J.IsTorsionEquiv n f ∧
        ∀ y, ((kernelUniversal x col b (firstColumns x col I) _ y).map f.toRingHom).matrix =
          (universal (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
            (firstColumns x col I) F y).matrix := by
  classical
  let D := firstColumns x col I
  let S := firstColumns x col s
  let M (t) : Matrix (Fin (m t)) (Fin (m t)) F := (fromBlocks 1 0 0 0).submatrix (e t) (e t)
  let P := KernelRing x col b D M
  let P' := UniversalRing (fun y ↦ refinedBlocks (b y) (S y)) D F
  let u := kernelUniversal x col b D M
  let u' := universal (fun y ↦ refinedBlocks (b y) (S y)) D F
  have hDS (y) : D y ⊆ S y := by
    rintro _ ⟨t, rfl, j, hj, rfl⟩
    exact ⟨t, rfl, j, hj.trans_le (hI t), rfl⟩
  have hM {R : Type} [CommRing R] [Algebra F R] (p : ∀ y, BlockProjector (b y) (D y) R) :
      (∀ t, (M t).map (algebraMap F R) * (p (x t)).matrix.submatrix (col t) (col t) = 0) ↔
        ∀ y, coordinateProjector (S y) R * (p y).matrix = (p y).matrix := by
    simp only [M, map_submatrix_fromBlocks, submatrix_fromBlocks_mul_eq_zero_iff]
    refine ⟨fun h ↦ coordinateProjector_mul_eq hcol he fun t ↦ (h t).1,
      fun h t ↦ ⟨fun i j ↦ ?_, by simp⟩⟩
    refine coordinateProjector_mul_eq_iff.1 (h (x t)) _ (fun hi ↦ ?_) _
    obtain ⟨j, hj⟩ := (he t _).2 ((col_mem_firstColumns_iff hx).1 hi)
    simp at hj
  -- the projectors for the finer partition
  let q (y) : BlockProjector (b y) (D y) P' :=
    (u' y).coarsen (fun _ _ h ↦ ((refinedBlocks_eq_iff ..).1 h).1) rfl
  let f : P →ₐ[F] P' :=
    kernelLift q ((hM q).2 fun y ↦ coordinateProjector_mul_of_refined (hDS y) (u' y))
  have hf (y) : (u y).map f.toRingHom = q y := map_kernelLift ..
  -- the restrictions of projectors to the span of the first columns
  have hu := (hM u).1 mul_kernelUniversal
  let p (y) := (u y).scale _ (hu y)
  have hp (y) : (p y).matrix * coordinateProjector (S y) P = (p y).matrix := by
    refine (mul_assoc ..).trans (congrArg ((u y).matrix * ·) ?_)
    exact (coordinateProjector_mul ..).trans (by rw [Set.inter_self]; rfl)
  have hp' (y) : coordinateProjector (S y) P * (p y).matrix = (p y).matrix :=
    (mul_assoc ..).symm.trans (congrArg (· * _) (hu y))
  let g : P' →ₐ[F] P := lift F fun y ↦ toRefined (hDS y) (p y) (hp y) (hp' y)
  have hg (y) : (u' y).matrix.map g = (p y).matrix := map_universalMatrix _ y
  have hfg : f.comp g = .id F P' := by
    refine hom_ext fun y ↦ BlockProjector.ext ?_
    change ((u' y).matrix.map g).map f.toRingHom = (u' y).matrix.map id
    rw [hg, Matrix.map_id]
    refine (Matrix.map_mul (f := f.toRingHom)).trans ?_
    refine .trans ?_ (mul_coordinateProjector_of_refined (hDS y) (u' y))
    exact congr($(congrArg matrix (hf y)) * $(map_coordinateProjector (S y) f.toRingHom))
  -- the homotopy multiplies the other columns with the variable
  let C : P →+* Polynomial P := Polynomial.C
  let d (y) (i : Fin N) : Polynomial P := if i ∈ S y then 1 else .X
  have hd (y) : diagonal (d y) * ((u y).map C).matrix = ((u y).map C).matrix := by
    ext1 i j
    rw [diagonal_mul]
    by_cases hi : i ∈ S y
    · rw [show d y i = 1 from if_pos hi, one_mul]
    · rw [map_matrix, map_apply, coordinateProjector_mul_eq_iff.1 (hu y) i hi j, map_zero, mul_zero]
  let v (y) := ((u y).map C).scale (d y) (hd y)
  let ev (c : P) : Polynomial P →ₐ[F] P := (Polynomial.aeval c : _ →ₐ[P] P).restrictScalars F
  have hv (y) (i j) : (v y).matrix i j = C ((u y).matrix i j) * d y j := mul_diagonal ..
  have hv' (c : P) (y) : (v y).matrix.map (ev c) =
      (u y).matrix * diagonal fun i ↦ if i ∈ S y then 1 else c := by
    ext1 i j
    rw [mul_diagonal, map_apply, hv, map_mul]
    refine congrArg₂ (· * ·) (Polynomial.aeval_C (R := P) (A := P) c _) ?_
    by_cases hj : j ∈ S y
    · rw [show d y j = 1 from if_pos hj, if_pos hj, map_one]
    · rw [show d y j = .X from if_neg hj, if_neg hj]
      exact Polynomial.aeval_X c
  let H : P →ₐ[F] Polynomial P := kernelLift v ((hM v).2 fun y ↦
    coordinateProjector_mul_eq_iff.2 fun i hi j ↦ by
      rw [hv, coordinateProjector_mul_eq_iff.1 (hu y) i hi j, map_zero, zero_mul])
  have hH (y) : (u y).map H.toRingHom = v y := map_kernelLift ..
  have hH₁ : (ev 1).comp H = .id F P := by
    refine kernelRing_hom_ext fun y ↦ BlockProjector.ext ?_
    change ((u y).map H.toRingHom).matrix.map (ev 1) = (u y).matrix.map id
    rw [hH, hv', Matrix.map_id]
    simp
  have hH₀ : (ev 0).comp H = g.comp f := by
    refine kernelRing_hom_ext fun y ↦ BlockProjector.ext ?_
    change ((u y).map H.toRingHom).matrix.map (ev 0) = ((u y).map f.toRingHom).matrix.map g
    rw [hH, hv', hf]
    exact .trans rfl (hg y).symm
  refine ⟨f, isTorsionEquiv_of_comp_comp (g := g) (h := f)
    (hH₀ ▸ isTorsionEquiv_of_polynomial J hn H hH₁) ?_, fun y ↦ congr(($(hf y)).matrix)⟩
  rw [hfg]
  exact FlasqueComplex.isTorsionEquiv_algEquiv .refl

open MvPolynomial in
/-- **The cohomology of varieties of projectors near a point.** The projectors whose images lie in
the kernels of the square matrices have the same cohomology as the projectors for the finer
partition. -/
theorem exists_isTorsionEquiv [Finite ι] (hx : Function.Injective x)
    (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q ↔ q ∈ Set.range (col t))
    (hI : ∀ t, I t ≤ s t) {σ : Type} [Finite σ] {C : Type} [CommRing C] [Algebra F C]
    [IsLocalRing C] [HasEtaleSections C]
    [Algebra (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C]
    [IsScalarTower F (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C]
    [Algebra.WeaklyEtale (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C] (ρ : C →ₐ[F] F)
    {Y : ∀ t, Matrix (Fin (s t)) (Fin (s t)) C}
    (hY : ∀ t i j, algebraMap (MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F) C
      (X (.inr ⟨t, i, j⟩)) = Y t i j) (hρ : ∀ t i j, ρ (Y t i j) = 0)
    (he : ∀ t i, (∃ j, e t i = .inr j) ↔ (i : ℕ) < s t)
    {U : ∀ t, GL (Fin (m t)) C} {g : ∀ y, blockSubgroup (b y) C}
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) C}
    (hM : ∀ t, M t = (U t).1 * (fromBlocks 1 0 0 (Y t)).submatrix (e t) (e t) *
      (g (x t)).1.1.submatrix (col t) (col t)) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra F P)
      (π : UniversalRing b (firstColumns x col I) F →ₐ[F] P)
      (f : P →ₐ[F] KernelRing x col b (firstColumns x col I) M)
      (f' : P →ₐ[F] UniversalRing (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
        (firstColumns x col I) F),
        J.IsTorsionEquiv n f ∧ J.IsTorsionEquiv n f' ∧
        (∀ y, (universal b (firstColumns x col I) F y).map (f.comp π).toRingHom =
          blockSubgroup.map (b y) (algebraMap C (KernelRing x col b (firstColumns x col I) M))
            (g y) • kernelUniversal x col b (firstColumns x col I) M y) ∧
        ∀ y, ((universal b (firstColumns x col I) F y).map (f'.comp π).toRingHom).matrix =
          (universal (fun y ↦ refinedBlocks (b y) (firstColumns x col s y))
            (firstColumns x col I) F y).matrix := by
  have := Fintype.ofFinite ι
  obtain ⟨f', hf', hf''⟩ := exists_isTorsionEquiv_refined (b := b) J hn hx hcol hI he
  obtain ⟨κ, a, ε, hε⟩ := exists_algEquiv_kernelRing (F := F) (D := firstColumns x col I)
    (fun t i q ↦ (hcol t i q).1) hM
  let π : UniversalRing b (firstColumns x col I) F →ₐ[F] KernelRing x col b (firstColumns x col I)
    fun t ↦ (fromBlocks 1 0 0 0 : Matrix _ _ F).submatrix (e t) (e t) := Ideal.Quotient.mkₐ F _
  exact ⟨_, inferInstance, inferInstance, π, ε.toAlgHom.comp (coneUnit a _), f',
    (FlasqueComplex.isTorsionEquiv_algEquiv ε).comp
      (isTorsionEquiv_coneUnit J hn a ρ (fun w ↦ hY ..) fun w ↦ hρ ..), hf', hε, hf''⟩

end BlockProjector

end WebsterWilliamson
