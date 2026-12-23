import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack

/-!
# Decompositions into lines

The strands of an edge of a web are vector bundles. We consider their decompositions into lines, as
families of projectors. They form a smooth affine scheme. Locally, they are conjugate under the
invertible block diagonal matrices.

## Main definitions

* `WebsterWilliamson.LineDecomposition b A`: the decompositions of the blocks of the partition `b`.
* `WebsterWilliamson.LineDecomposition.UniversalRing b A`: the functions on the variety of the
  decompositions.

## Main results

* `WebsterWilliamson.LineDecomposition.exists_smul_eq`,
  `WebsterWilliamson.LineDecomposition.exists_det_frame_notMem`: the local conjugation.
* `WebsterWilliamson.LineDecomposition.formallySmooth_universalRing`: they form a smooth scheme.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ} {b : Fin N → Fin N} {A B : Type*} [CommRing A] [CommRing B]

/-- A block diagonal projector has the ranks that it has modulo an ideal with square zero. -/
theorem BlockProjector.exists_matrix_eq {D : Set (Fin N)} {I : Ideal A} (hI : I ^ 2 = ⊥)
    (p : BlockProjector b D (A ⧸ I)) {e : Matrix (Fin N) (Fin N) A} (he : e * e = e)
    (hb : ∀ i j, b i ≠ b j → e i j = 0) (hp : e.map (Ideal.Quotient.mk I) = p.matrix) :
    ∃ q : BlockProjector b D A, q.matrix = e := by
  obtain ⟨q, rfl⟩ := exists_map_eq hI p
  let π := (Ideal.Quotient.mk I).mapMatrix (m := Fin N)
  have hp : π e = π q.matrix := hp
  have hq : π q.matrix * π q.matrix = π q.matrix := by rw [← map_mul, q.mul_self]
  have h₁ (e : Matrix (Fin N) (Fin N) A) (he : ∀ i j, b i ≠ b j → e i j = 0) (i j : Fin N)
      (h : b i ≠ b j) : (1 - e) i j = 0 := by
    rw [Matrix.sub_apply, he i j h, one_apply_ne fun h' ↦ h (congrArg b h'), sub_zero]
  obtain ⟨g, hg, -⟩ := blockSubgroup.exists_map_eq (b := b) hI (g := 1)
    (M := e * q.matrix + (1 - e) * (1 - q.matrix)) (by
      change π _ = 1
      simp [hp, mul_sub, sub_mul, hq]) fun i j h ↦ by
    rw [Matrix.add_apply, mul_apply_eq_zero hb q.apply_eq_zero i j h,
      mul_apply_eq_zero (h₁ e hb) (h₁ _ q.apply_eq_zero) i j h, add_zero]
  refine ⟨g • q, ?_⟩
  have h : g.1.1 * q.matrix = e * g.1.1 := by
    rw [hg, add_mul, mul_add, mul_assoc, q.mul_self, mul_assoc (1 - e), sub_mul 1 q.matrix,
      one_mul, q.mul_self, sub_self, mul_zero, ← mul_assoc, he, ← mul_assoc, mul_sub e, mul_one, he,
      sub_self, zero_mul]
  rw [matrix_smul, h, mul_assoc]
  exact (congrArg (e * ·) g.1.mul_inv).trans (mul_one e)

/-- The decompositions of the blocks of a partition into lines: orthogonal projectors to the lines,
one for every index. -/
@[ext]
structure LineDecomposition (b : Fin N → Fin N) (A : Type*) [CommRing A] where
  /-- The projector to a line. -/
  proj (i : Fin N) : BlockProjector b {i} A
  mul_eq_zero {i j : Fin N} : i ≠ j → (proj i).matrix * (proj j).matrix = 0

namespace LineDecomposition

variable (b A) in
/-- The decomposition into the lines of the standard basis. -/
@[simps]
def coordinate : LineDecomposition b A where
  proj i := .coordinate b {i} A
  mul_eq_zero h := (coordinateProjector_mul _ _).trans (by
    rw [(Set.disjoint_singleton.2 h).inter_eq, coordinateProjector_empty])

/-- The image under a homomorphism of rings. -/
@[simps]
def map (f : A →+* B) (d : LineDecomposition b A) : LineDecomposition b B where
  proj i := (d.proj i).map f
  mul_eq_zero h := Matrix.map_mul.symm.trans (by
    rw [d.mul_eq_zero h, Matrix.map_zero _ (map_zero f)])

/-- Invertible block diagonal matrices act by conjugation. -/
instance : MulAction (blockSubgroup b A) (LineDecomposition b A) where
  smul g d :=
    { proj i := g • d.proj i
      mul_eq_zero {i j} h := by
        have : g⁻¹.1.1 * g.1.1 = 1 := g.1.inv_mul
        rw [BlockProjector.matrix_smul, BlockProjector.matrix_smul, mul_assoc, mul_assoc,
          ← mul_assoc g⁻¹.1.1, ← mul_assoc g⁻¹.1.1, this, one_mul, ← mul_assoc (d.proj i).matrix,
          d.mul_eq_zero h, zero_mul, mul_zero] }
  one_smul d := LineDecomposition.ext (funext fun i ↦ one_smul _ _)
  mul_smul g h d := LineDecomposition.ext (funext fun i ↦ mul_smul _ _ _)

theorem map_smul (f : A →+* B) (g : blockSubgroup b A) (d : LineDecomposition b A) :
    (g • d).map f = blockSubgroup.map b f g • d.map f :=
  LineDecomposition.ext (funext fun i ↦ BlockProjector.map_smul f g (d.proj i))

theorem map_coordinate (f : A →+* B) : (coordinate b A).map f = coordinate b B :=
  LineDecomposition.ext (funext fun i ↦ BlockProjector.ext (map_coordinateProjector {i} f))

/-- The stabiliser of the decomposition into the lines of the standard basis consists of the
diagonal matrices. -/
theorem smul_coordinate_eq_iff {g : blockSubgroup b A} :
    g • coordinate b A = coordinate b A ↔ ∀ i j, i ≠ j → g.1.1 i j = 0 := by
  have h (i) : g • BlockProjector.coordinate b {i} A = .coordinate b {i} A ↔
      g.1.1 * coordinateProjector {i} A = coordinateProjector {i} A * g.1.1 :=
    BlockProjector.smul_eq_iff
  rw [LineDecomposition.ext_iff, funext_iff]
  refine (forall_congr' h).trans ⟨fun h i j hij ↦ ?_, fun h i ↦ Matrix.ext fun p q ↦ ?_⟩
  · simpa [coordinateProjector, mul_diagonal, diagonal_mul, hij] using congr($(h j) i j)
  · rw [coordinateProjector, mul_diagonal, diagonal_mul]
    by_cases hpq : p = q
    · rw [hpq, mul_comm]
    · rw [h p q hpq, zero_mul, mul_zero]

section Frame

variable (d : LineDecomposition b A) (w : Matrix (Fin N) (Fin N) A)

/-- The matrix of the projections of the columns of a matrix to the lines. -/
def frame : Matrix (Fin N) (Fin N) A := .of fun p i ↦ ((d.proj i).matrix * w) p i

theorem proj_mul_frame (i : Fin N) :
    (d.proj i).matrix * d.frame w = d.frame w * coordinateProjector {i} A := by
  ext p j
  have h : ((d.proj i).matrix * d.frame w) p j =
      ((d.proj i).matrix * ((d.proj j).matrix * w)) p j := rfl
  rw [h, coordinateProjector, mul_diagonal, ← mul_assoc]
  by_cases hij : j = i
  · subst hij
    rw [(d.proj j).mul_self, Set.indicator_of_mem (Set.mem_singleton j), Pi.one_apply, mul_one]
    rfl
  · rw [d.mul_eq_zero (Ne.symm hij), zero_mul, Set.indicator_of_notMem (by simpa using hij),
      mul_zero, Matrix.zero_apply]

theorem frame_apply_eq_zero {p i : Fin N} (h : b p ≠ b i) : d.frame w p i = 0 := by
  have h₁ : d.frame w p i = ((d.proj i).matrix * w) p i := rfl
  rw [h₁, mul_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hq : b i = b q
  · rw [(d.proj i).apply_eq_zero p q (hq ▸ h), zero_mul]
  · rw [(d.proj i).matrix_apply_eq_zero (by simpa using hq), zero_mul]

theorem map_frame (f : A →+* B) : (d.frame w).map f = (d.map f).frame (w.map f) :=
  Matrix.ext fun p i ↦
    congr($(Matrix.map_mul (L := (d.proj i).matrix) (M := w) (f := f)) p i)

variable {d w}

/-- If the projections of some vectors to the lines are a basis, then the decomposition is conjugate
to that into the lines of the standard basis. -/
theorem exists_smul_eq (h : IsUnit (d.frame w).det) :
    ∃ g : blockSubgroup b A, g • coordinate b A = d :=
  ⟨⟨.mk'' _ h, fun _ _ ↦ d.frame_apply_eq_zero w⟩, LineDecomposition.ext (funext fun i ↦
    BlockProjector.smul_eq_iff.2 (d.proj_mul_frame w i).symm)⟩

theorem frame_smul_coordinate (g : blockSubgroup b A) :
    (g • coordinate b A).frame g.1.1 = g.1.1 := by
  ext p i
  have h : ((g • coordinate b A).proj i).matrix * g.1.1 = g.1.1 * coordinateProjector {i} A :=
    (mul_assoc _ _ _).trans ((congrArg (_ * ·) g.1.inv_mul).trans (mul_one _))
  refine congr($h p i).trans ?_
  simp [coordinateProjector, mul_diagonal]

/-- A decomposition is conjugate to that into the lines of the standard basis, if it is modulo an
ideal with square zero. -/
theorem exists_smul_eq_of_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) {g : blockSubgroup b (A ⧸ I)}
    (h : g • coordinate b (A ⧸ I) = d.map (Ideal.Quotient.mk I)) :
    ∃ g : blockSubgroup b A, g • coordinate b A = d := by
  choose w hw using fun p q ↦ Ideal.Quotient.mk_surjective (g.1.1 p q)
  have hw' : Matrix.map (.of w) (Ideal.Quotient.mk I) = g.1.1 := Matrix.ext hw
  refine exists_smul_eq (w := .of w) ((isUnit_iff_isUnit_det _).1
    (isUnit_of_map_eq hI (g := g.1) ?_))
  rw [map_frame, ← h, hw', frame_smul_coordinate]

variable (d) in
theorem exists_apply_ne_zero [Nontrivial A] (i : Fin N) : ∃ p q, (d.proj i).matrix p q ≠ 0 := by
  by_contra! h
  have h₁ := (d.proj i).charpoly_eq (b i)
  rw [show (d.proj i).matrix = 0 from Matrix.ext h, zero_mul, ← coordinateProjector_empty] at h₁
  have h₂ := ncard_eq_of_charpoly_eq h₁
  rw [Set.inter_eq_left.2 (by simp)] at h₂
  simp at h₂

variable (d) in
/-- Locally, the projections of some vectors to the lines are a basis. -/
theorem exists_det_frame_notMem (P : Ideal A) [P.IsPrime] : ∃ w, (d.frame w).det ∉ P := by
  choose p q h using (d.map (Ideal.Quotient.mk P)).exists_apply_ne_zero
  let w : Matrix (Fin N) (Fin N) A := .of fun j i ↦ if j = q i then 1 else 0
  have hw (p i) : d.frame w p i = (d.proj i).matrix p (q i) := by
    simp [frame, mul_apply, w]
  refine ⟨w, fun h' ↦ ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, RingHom.mapMatrix_apply, map_frame,
    ← exists_mulVec_eq_zero_iff] at h'
  obtain ⟨v, hv, hv'⟩ := h'
  refine hv (funext fun i ↦ ?_)
  have h₁ := congr((((d.map (Ideal.Quotient.mk P)).proj i).matrix *ᵥ $hv') (p i))
  rw [mulVec_mulVec, proj_mul_frame, ← mulVec_mulVec, mulVec_zero, Pi.zero_apply,
    coordinateProjector, ← map_frame, mulVec, dotProduct, Finset.sum_eq_single i] at h₁
  · have h₂ : Ideal.Quotient.mk P (d.frame w (p i) i) ≠ 0 := by
      rw [hw]
      exact h i
    simpa [mulVec_diagonal, h₂] using h₁
  · intro j _ hj
    simp [mulVec_diagonal, hj]
  · simp

end Frame

/-- Decompositions lift along ideals with square zero. -/
theorem exists_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) (d : LineDecomposition b (A ⧸ I)) :
    ∃ d' : LineDecomposition b A, d'.map (Ideal.Quotient.mk I) = d := by
  let R : Subring (Matrix (Fin N) (Fin N) A) :=
    { carrier := {M | ∀ i j, b i ≠ b j → M i j = 0}
      mul_mem' := mul_apply_eq_zero
      one_mem' i j h := one_apply_ne fun h' ↦ h (congrArg b h')
      add_mem' hM hM' i j h := by rw [Matrix.add_apply, hM i j h, hM' i j h, add_zero]
      zero_mem' _ _ _ := rfl
      neg_mem' hM i j h := by rw [Matrix.neg_apply, hM i j h, neg_zero] }
  choose M hM using fun l i j ↦ Ideal.Quotient.mk_surjective ((d.proj l).matrix i j)
  let f : R →+* Matrix (Fin N) (Fin N) (A ⧸ I) := (Ideal.Quotient.mk I).mapMatrix.comp R.subtype
  have hf (M : R) (hM : M ∈ RingHom.ker f) : M ^ 2 = 0 := by
    have hM (i j : Fin N) : M.1 i j ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.1 congr(($hM : Matrix _ _ _) i j)
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    have h (l : Fin N) : M.1 i l * M.1 l j = 0 := by
      have := Ideal.mul_mem_mul (hM i l) (hM l j)
      rwa [← pow_two, hI, Ideal.mem_bot] at this
    rw [pow_two]
    exact (mul_apply ..).trans (Finset.sum_eq_zero fun l _ ↦ h l)
  obtain ⟨e, he, he'⟩ := OrthogonalIdempotents.lift_of_isNilpotent_ker f
    (fun M hM ↦ ⟨2, hf M hM⟩) (e := fun i ↦ (d.proj i).matrix)
    ⟨fun i ↦ (d.proj i).mul_self, fun i j h ↦ d.mul_eq_zero h⟩ fun l ↦
      ⟨⟨.of fun i j ↦ if b i = b j then M l i j else 0, fun i j h ↦ if_neg h⟩, by
        ext i j
        by_cases h : b i = b j
        · exact (congrArg (Ideal.Quotient.mk I) (if_pos h)).trans (hM l i j)
        · exact (congrArg (Ideal.Quotient.mk I) (if_neg h)).trans
            ((map_zero _).trans ((d.proj l).apply_eq_zero i j h).symm)⟩
  choose q hq using fun i ↦ (d.proj i).exists_matrix_eq hI (congrArg Subtype.val (he.idem i))
    (e i).2 (congrFun he' i)
  exact ⟨⟨q, fun {i j} h ↦ by
    rw [hq, hq]
    exact congrArg Subtype.val (he.ortho h)⟩, LineDecomposition.ext (funext fun i ↦
      BlockProjector.ext ((congrArg (·.map (Ideal.Quotient.mk I)) (hq i)).trans (congrFun he' i)))⟩

section Universal

variable {E : Type} (b : E → Fin N → Fin N) (A : Type) [CommRing A]

/-- The functions on the variety of the families of projectors to lines. -/
abbrev ProjectorRing : Type :=
  BlockProjector.UniversalRing (fun x : E × Fin N ↦ b x.1) (fun x ↦ {x.2}) A

/-- The universal projectors to lines. -/
def universalProj (x : E) (i : Fin N) : BlockProjector (b x) {i} (ProjectorRing b A) :=
  BlockProjector.universal (fun x : E × Fin N ↦ b x.1) (fun x ↦ {x.2}) A (x, i)

/-- The equations that say that projectors are orthogonal. -/
def orthogonalityIdeal : Ideal (ProjectorRing b A) :=
  .span {a | ∃ x i j, i ≠ j ∧
    ∃ p q, ((universalProj b A x i).matrix * (universalProj b A x j).matrix) p q = a}

/-- The functions on the variety of the families of decompositions. -/
abbrev UniversalRing : Type := ProjectorRing b A ⧸ orthogonalityIdeal b A

/-- The universal decompositions. -/
def universal (x : E) : LineDecomposition (b x) (UniversalRing b A) where
  proj i := (universalProj b A x i).map (Ideal.Quotient.mk (orthogonalityIdeal b A))
  mul_eq_zero {i j} h := Matrix.map_mul.symm.trans (Matrix.ext fun p q ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, i, j, h, p, q, rfl⟩))

variable {b A} {B : Type} [CommRing B] [Algebra A B] (d : ∀ x, LineDecomposition (b x) B)

variable (A) in
/-- The homomorphism that a family of decompositions gives. -/
def lift : UniversalRing b A →ₐ[A] B :=
  let f : ProjectorRing b A →ₐ[A] B :=
    BlockProjector.lift A fun x : E × Fin N ↦ (d x.1).proj x.2
  have hf (x i) : (universalProj b A x i).map f.toRingHom = (d x).proj i :=
    BlockProjector.map_lift_universal (fun x : E × Fin N ↦ (d x.1).proj x.2) (x, i)
  have h : orthogonalityIdeal b A ≤ RingHom.ker f.toRingHom := Ideal.span_le.2 <| by
    rintro _ ⟨x, i, j, h, p, q, rfl⟩
    have h₁ := (d x).mul_eq_zero h
    rw [← hf, ← hf, BlockProjector.map_matrix, BlockProjector.map_matrix, ← Matrix.map_mul] at h₁
    exact congr($h₁ p q)
  Ideal.Quotient.liftₐ _ f fun a ha ↦ h ha

theorem map_lift_universal (x : E) : (universal b A x).map (lift A d).toRingHom = d x :=
  LineDecomposition.ext (funext fun i ↦ BlockProjector.map_lift_universal
    (fun x : E × Fin N ↦ (d x.1).proj x.2) (x, i))

theorem hom_ext {f g : UniversalRing b A →ₐ[A] B} (h : ∀ x, (universal b A x).map f.toRingHom =
    (universal b A x).map g.toRingHom) : f = g :=
  Ideal.Quotient.algHom_ext _ (BlockProjector.hom_ext fun x ↦ congr(($(h x.1)).proj x.2))

variable (b A) in
/-- The variety of the families of decompositions is smooth. -/
theorem formallySmooth_universalRing : Algebra.FormallySmooth A (UniversalRing b A) := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  choose d hd using fun x ↦ exists_map_eq hI ((universal b A x).map f.toRingHom)
  refine ⟨lift A d, hom_ext fun x ↦ .trans ?_ (hd x)⟩
  exact congrArg (map (Ideal.Quotient.mk I)) (map_lift_universal d x)

end Universal

end LineDecomposition

end WebsterWilliamson
