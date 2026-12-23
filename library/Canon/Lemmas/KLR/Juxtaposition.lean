import Canon.KLR.Juxtaposition
import Canon.Lemmas.KLR.Basic

/-!
# Lemmas on diagrams placed side by side

Values of `KLRAlgebra.juxt` on generators and on the unit, its compatibility with degrees, and
its associativity and unit laws up to the identifications `KLRAlgebra.congr`.
-/

section PartJuxtaposition

/-!
## Lemmas on diagrams placed side by side

Values of `KLRAlgebra.juxt` on the generators, its value `1_{ν,ν'}` on the unit, and the fact
that it adds degrees.
-/

universe u v

open scoped TensorProduct

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν ν' : Multiset I)

@[simp]
theorem juxt_tmul (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') :
    juxt Q ν ν' (x ⊗ₜ[k] y) = juxtFirst Q ν ν' x * juxtSecond Q ν ν' y := rfl

variable {ν ν'}

theorem juxtFirst_idem (i : Seq ν) :
    juxtFirst Q ν ν' (idem Q i) = ∑ j : Seq ν', idem Q (i.append j) := by
  rw [juxtFirst, liftCut_idem, juxtGenFirst_mul_splitIdem]; rfl

theorem juxtFirst_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    juxtFirst Q ν ν' (dot Q a i) = ∑ j : Seq ν', dot Q (posLeft ν ν' a) (i.append j) := by
  rw [juxtFirst, liftCut_dot, juxtGenFirst_mul_splitIdem]; rfl

theorem juxtFirst_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    juxtFirst Q ν ν' (cross Q a i) = ∑ j : Seq ν', cross Q (crossLeft ν ν' a) (i.append j) := by
  rw [juxtFirst, liftCut_cross, juxtGenFirst_mul_splitIdem]; rfl

theorem juxtSecond_idem (j : Seq ν') :
    juxtSecond Q ν ν' (idem Q j) = ∑ i : Seq ν, idem Q (i.append j) := by
  rw [juxtSecond, liftCut_idem, juxtGenSecond_mul_splitIdem]; rfl

theorem juxtSecond_dot (b : Fin (Multiset.card ν')) (j : Seq ν') :
    juxtSecond Q ν ν' (dot Q b j) = ∑ i : Seq ν, dot Q (posRight ν ν' b) (i.append j) := by
  rw [juxtSecond, liftCut_dot, juxtGenSecond_mul_splitIdem]; rfl

theorem juxtSecond_cross (b : Fin (Multiset.card ν' - 1)) (j : Seq ν') :
    juxtSecond Q ν ν' (cross Q b j) = ∑ i : Seq ν, cross Q (crossRight ν ν' b) (i.append j) := by
  rw [juxtSecond, liftCut_cross, juxtGenSecond_mul_splitIdem]; rfl

variable (ν ν')

theorem juxtFirst_one : juxtFirst Q ν ν' 1 = splitIdem Q ν ν' := liftCut_one Q _ _ _ _ _

theorem juxtSecond_one : juxtSecond Q ν ν' 1 = splitIdem Q ν ν' := liftCut_one Q _ _ _ _ _

/-- `ι_{ν,ν'}` sends the unit to `1_{ν,ν'}`. -/
theorem juxt_one : juxt Q ν ν' 1 = splitIdem Q ν ν' := by
  rw [Algebra.TensorProduct.one_def, juxt_tmul, juxtFirst_one, juxtSecond_one, splitIdem_mul_self]

variable {ν ν'}

/-- `ι_{ν,ν'}` sends `1_i ⊗ 1_j` to `1_{ij}`. -/
theorem juxt_idem_tmul_idem (i : Seq ν) (j : Seq ν') :
    juxt Q ν ν' (idem Q i ⊗ₜ[k] idem Q j) = idem Q (i.append j) := by
  rw [juxt_tmul, juxtFirst_idem, juxtSecond_idem, leftIdem_mul_rightIdem]

theorem sum_dot_mul_rightIdem (c : Fin (Multiset.card (ν + ν'))) (i : Seq ν) (j : Seq ν') :
    (∑ j' : Seq ν', dot Q c (i.append j')) * ∑ i' : Seq ν, idem Q (i'.append j) =
      dot Q c (i.append j) := by
  have h : ∑ j' : Seq ν', dot Q c (i.append j') =
      dotSum Q c * ∑ j' : Seq ν', idem Q (i.append j') := by
    simp only [Finset.mul_sum, dotSum_mul_idem]
  rw [h, mul_assoc, leftIdem_mul_rightIdem, dotSum_mul_idem]

theorem sum_cross_mul_rightIdem (c : Fin (Multiset.card (ν + ν') - 1)) (i : Seq ν)
    (j : Seq ν') :
    (∑ j' : Seq ν', cross Q c (i.append j')) * ∑ i' : Seq ν, idem Q (i'.append j) =
      cross Q c (i.append j) := by
  have h : ∑ j' : Seq ν', cross Q c (i.append j') =
      crossSum Q c * ∑ j' : Seq ν', idem Q (i.append j') := by
    simp only [Finset.mul_sum, crossSum_mul_idem]
  rw [h, mul_assoc, leftIdem_mul_rightIdem, crossSum_mul_idem]

theorem leftIdem_mul_sum_dot (c : Fin (Multiset.card (ν + ν'))) (i : Seq ν) (j : Seq ν') :
    (∑ j' : Seq ν', idem Q (i.append j')) * ∑ i' : Seq ν, dot Q c (i'.append j) =
      dot Q c (i.append j) := by
  have h : ∑ i' : Seq ν, dot Q c (i'.append j) =
      (∑ i' : Seq ν, idem Q (i'.append j)) * dotSum Q c := by
    simp only [Finset.sum_mul, idem_mul_dotSum]
  rw [h, ← mul_assoc, leftIdem_mul_rightIdem, idem_mul_dotSum]

/-- A dot on a strand of the left diagram. -/
theorem juxt_dot_tmul_idem (a : Fin (Multiset.card ν)) (i : Seq ν) (j : Seq ν') :
    juxt Q ν ν' (dot Q a i ⊗ₜ[k] idem Q j) = dot Q (posLeft ν ν' a) (i.append j) := by
  rw [juxt_tmul, juxtFirst_dot, juxtSecond_idem, sum_dot_mul_rightIdem]

/-- A crossing of the left diagram. -/
theorem juxt_cross_tmul_idem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) (j : Seq ν') :
    juxt Q ν ν' (cross Q a i ⊗ₜ[k] idem Q j) = cross Q (crossLeft ν ν' a) (i.append j) := by
  rw [juxt_tmul, juxtFirst_cross, juxtSecond_idem, sum_cross_mul_rightIdem]

/-- A dot on a strand of the right diagram. -/
theorem juxt_idem_tmul_dot (i : Seq ν) (b : Fin (Multiset.card ν')) (j : Seq ν') :
    juxt Q ν ν' (idem Q i ⊗ₜ[k] dot Q b j) = dot Q (posRight ν ν' b) (i.append j) := by
  rw [juxt_tmul, juxtFirst_idem, juxtSecond_dot, leftIdem_mul_sum_dot]

/-- A crossing of the right diagram. -/
theorem juxt_idem_tmul_cross (i : Seq ν) (b : Fin (Multiset.card ν' - 1)) (j : Seq ν') :
    juxt Q ν ν' (idem Q i ⊗ₜ[k] cross Q b j) = cross Q (crossRight ν ν' b) (i.append j) := by
  have h : ∑ i' : Seq ν, cross Q (crossRight ν ν' b) (i'.append j) =
      crossSum Q (crossRight ν ν' b) * ∑ i' : Seq ν, idem Q (i'.append j) := by
    simp only [Finset.mul_sum, crossSum_mul_idem]
  rw [juxt_tmul, juxtFirst_idem, juxtSecond_cross, h, ← mul_assoc,
    ← (commute_crossRight_leftIdem Q b i).eq, mul_assoc, leftIdem_mul_rightIdem,
    crossSum_mul_idem]

section Grading

variable (c : I → I → ℤ)

theorem splitIdem_mem_grading : splitIdem Q ν ν' ∈ grading c Q (ν + ν') 0 :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => idem_mem_grading c Q _ _

theorem juxtGenFirst_mem_grading (g : Gen ν) :
    juxtGenFirst Q ν ν' g ∈ grading c Q (ν + ν') (genDegree c g) := by
  rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
  · exact Submodule.sum_mem _ fun j _ => idem_mem_grading c Q _ _
  · refine Submodule.sum_mem _ fun j _ => ?_
    have := dot_mem_grading c Q (ν + ν') (posLeft ν ν' a) (i.append j)
    rwa [Seq.append_posLeft] at this
  · refine Submodule.sum_mem _ fun j _ => ?_
    have := cross_mem_grading c Q (ν + ν') (crossLeft ν ν' a) (i.append j)
    rwa [lo_crossLeft, hi_crossLeft, Seq.append_posLeft, Seq.append_posLeft] at this

theorem juxtGenSecond_mem_grading (g : Gen ν') :
    juxtGenSecond Q ν ν' g ∈ grading c Q (ν + ν') (genDegree c g) := by
  rcases g with j | ⟨b, j⟩ | ⟨b, j⟩
  · exact Submodule.sum_mem _ fun i _ => idem_mem_grading c Q _ _
  · refine Submodule.sum_mem _ fun i _ => ?_
    have := dot_mem_grading c Q (ν + ν') (posRight ν ν' b) (i.append j)
    rwa [Seq.append_posRight] at this
  · refine Submodule.sum_mem _ fun i _ => ?_
    have := cross_mem_grading c Q (ν + ν') (crossRight ν ν' b) (i.append j)
    rwa [lo_crossRight, hi_crossRight, Seq.append_posRight, Seq.append_posRight] at this

theorem list_prod_mem_grading {μ μ' : Multiset I} (f : Gen μ → KLRAlgebra Q μ')
    (hf : ∀ g, f g ∈ grading c Q μ' (genDegree c g)) (l : List (Gen μ)) :
    (l.map f).prod ∈ grading c Q μ' (l.map (genDegree c)).sum := by
  induction l with
  | nil => simpa using one_mem_grading c Q μ'
  | cons g l ih => simpa using mul_mem_grading c Q μ' (hf g) ih

/-- Placing vertical strands to the right of a diagram keeps its degree. -/
theorem juxtFirst_mem_grading {d : ℤ} {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d) :
    juxtFirst Q ν ν' x ∈ grading c Q (ν + ν') d := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, rfl, rfl⟩ := h
    have h1 : (l.map fun g => mk Q (FreeAlgebra.ι k g)).prod =
        mk Q (l.map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [h1, juxtFirst, liftCut_mk, map_list_prod, List.map_map]
    have h2 : (FreeAlgebra.lift k (juxtGenFirst Q ν ν')) ∘ FreeAlgebra.ι k =
        juxtGenFirst Q ν ν' := by
      funext g; simp
    rw [h2]
    simpa using mul_mem_grading c Q _ (list_prod_mem_grading Q c _
      (juxtGenFirst_mem_grading Q c) l) (splitIdem_mem_grading Q c)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- Placing vertical strands to the left of a diagram keeps its degree. -/
theorem juxtSecond_mem_grading {d : ℤ} {y : KLRAlgebra Q ν'} (hy : y ∈ grading c Q ν' d) :
    juxtSecond Q ν ν' y ∈ grading c Q (ν + ν') d := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, rfl, rfl⟩ := h
    have h1 : (l.map fun g => mk Q (FreeAlgebra.ι k g)).prod =
        mk Q (l.map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [h1, juxtSecond, liftCut_mk, map_list_prod, List.map_map]
    have h2 : (FreeAlgebra.lift k (juxtGenSecond Q ν ν')) ∘ FreeAlgebra.ι k =
        juxtGenSecond Q ν ν' := by
      funext g; simp
    rw [h2]
    simpa using mul_mem_grading c Q _ (list_prod_mem_grading Q c _
      (juxtGenSecond_mem_grading Q c) l) (splitIdem_mem_grading Q c)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- `ι_{ν,ν'}` adds degrees: it is a homomorphism of graded rings. -/
theorem juxt_mem_grading {d d' : ℤ} {x : KLRAlgebra Q ν} {y : KLRAlgebra Q ν'}
    (hx : x ∈ grading c Q ν d) (hy : y ∈ grading c Q ν' d') :
    juxt Q ν ν' (x ⊗ₜ[k] y) ∈ grading c Q (ν + ν') (d + d') := by
  rw [juxt_tmul]
  exact mul_mem_grading c Q _ (juxtFirst_mem_grading Q c hx) (juxtSecond_mem_grading Q c hy)

end Grading

end KLRAlgebra

end PartJuxtaposition

section PartJuxtAssoc

/-!
## Associativity and unit of placing diagrams side by side

The homomorphisms `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` (`KLRAlgebra.juxt`) are associative, and
the unit of `R(0) = k` is a unit for them, up to the identifications of `R((ν + ν') + ν'')` with
`R(ν + (ν' + ν''))` and of `R(0 + ν)`, `R(ν + 0)` with `R(ν)` (`KLRAlgebra.congr`).
-/

universe u v

open scoped TensorProduct

open Finset

namespace KLRAlgebra

variable {I : Type u} {ν ν' ν'' : Multiset I}

section Index

theorem cast_posLeft_posLeft (h : Multiset.card (ν + ν' + ν'') = Multiset.card (ν + (ν' + ν'')))
    (a : Fin (Multiset.card ν)) :
    Fin.cast h (posLeft (ν + ν') ν'' (posLeft ν ν' a)) = posLeft ν (ν' + ν'') a :=
  Fin.ext rfl

theorem cast_posLeft_posRight (h : Multiset.card (ν + ν' + ν'') = Multiset.card (ν + (ν' + ν'')))
    (b : Fin (Multiset.card ν')) :
    Fin.cast h (posLeft (ν + ν') ν'' (posRight ν ν' b)) =
      posRight ν (ν' + ν'') (posLeft ν' ν'' b) :=
  Fin.ext rfl

theorem cast_posRight_posRight
    (h : Multiset.card (ν + ν' + ν'') = Multiset.card (ν + (ν' + ν'')))
    (c : Fin (Multiset.card ν'')) :
    Fin.cast h (posRight (ν + ν') ν'' c) = posRight ν (ν' + ν'') (posRight ν' ν'' c) :=
  Fin.ext (by simp [Multiset.card_add, add_assoc])

theorem cast_crossLeft_crossLeft
    (h : Multiset.card (ν + ν' + ν'') - 1 = Multiset.card (ν + (ν' + ν'')) - 1)
    (a : Fin (Multiset.card ν - 1)) :
    Fin.cast h (crossLeft (ν + ν') ν'' (crossLeft ν ν' a)) = crossLeft ν (ν' + ν'') a :=
  Fin.ext rfl

theorem cast_crossLeft_crossRight
    (h : Multiset.card (ν + ν' + ν'') - 1 = Multiset.card (ν + (ν' + ν'')) - 1)
    (b : Fin (Multiset.card ν' - 1)) :
    Fin.cast h (crossLeft (ν + ν') ν'' (crossRight ν ν' b)) =
      crossRight ν (ν' + ν'') (crossLeft ν' ν'' b) :=
  Fin.ext rfl

theorem cast_crossRight_crossRight
    (h : Multiset.card (ν + ν' + ν'') - 1 = Multiset.card (ν + (ν' + ν'')) - 1)
    (c : Fin (Multiset.card ν'' - 1)) :
    Fin.cast h (crossRight (ν + ν') ν'' c) = crossRight ν (ν' + ν'') (crossRight ν' ν'' c) :=
  Fin.ext (by simp [Multiset.card_add, add_assoc])

/-- Concatenation of sequences is associative. -/
theorem Seq.append_assoc (i : Seq ν) (j : Seq ν') (l : Seq ν'') :
    ((i.append j).append l).cast (add_assoc ν ν' ν'') = i.append (j.append l) := by
  ext c
  rw [Seq.cast_apply]
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have h : Fin.cast (congrArg Multiset.card (add_assoc ν ν' ν'').symm)
        (posLeft ν (ν' + ν'') a) = posLeft (ν + ν') ν'' (posLeft ν ν' a) := Fin.ext rfl
    rw [h, Seq.append_posLeft, Seq.append_posLeft, Seq.append_posLeft]
  · rcases pos_cases b with ⟨b', rfl⟩ | ⟨c', rfl⟩
    · have h : Fin.cast (congrArg Multiset.card (add_assoc ν ν' ν'').symm)
          (posRight ν (ν' + ν'') (posLeft ν' ν'' b')) =
          posLeft (ν + ν') ν'' (posRight ν ν' b') := Fin.ext rfl
      rw [h, Seq.append_posLeft, Seq.append_posRight, Seq.append_posRight, Seq.append_posLeft]
    · have h : Fin.cast (congrArg Multiset.card (add_assoc ν ν' ν'').symm)
          (posRight ν (ν' + ν'') (posRight ν' ν'' c')) = posRight (ν + ν') ν'' c' :=
        Fin.ext (by simp [Multiset.card_add, add_assoc])
      rw [h, Seq.append_posRight, Seq.append_posRight, Seq.append_posRight]

/-- The empty sequence is a left unit for concatenation. -/
theorem Seq.zero_append (i : Seq (0 : Multiset I)) (j : Seq ν) :
    (i.append j).cast (zero_add ν) = j := by
  ext c
  have h : Fin.cast (congrArg Multiset.card (zero_add ν).symm) c = posRight 0 ν c :=
    Fin.ext (by simp)
  rw [Seq.cast_apply, h, Seq.append_posRight]

/-- The empty sequence is a right unit for concatenation. -/
theorem Seq.append_zero (i : Seq ν) (j : Seq (0 : Multiset I)) :
    (i.append j).cast (add_zero ν) = i := by
  ext c
  have h : Fin.cast (congrArg Multiset.card (add_zero ν).symm) c = posLeft ν 0 c := Fin.ext rfl
  rw [Seq.cast_apply, h, Seq.append_posLeft]

theorem Seq.subsingleton_zero : Subsingleton (Seq (0 : Multiset I)) :=
  Seq.subsingleton_of_forall_eq fun x hx => absurd hx (Multiset.notMem_zero x)

end Index

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section Hom

variable {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- The non-unital homomorphism `x ↦ x ⊗ e` for an idempotent `e`. -/
def tmulRightHom (e : B) (he : e * e = e) : A →ₙₐ[k] A ⊗[k] B where
  toFun x := x ⊗ₜ[k] e
  map_smul' c x := rfl
  map_zero' := TensorProduct.zero_tmul _ _
  map_add' x y := TensorProduct.add_tmul x y e
  map_mul' x y := by rw [Algebra.TensorProduct.tmul_mul_tmul, he]

/-- The non-unital homomorphism `y ↦ e ⊗ y` for an idempotent `e`. -/
def tmulLeftHom (e : A) (he : e * e = e) : B →ₙₐ[k] A ⊗[k] B where
  toFun y := e ⊗ₜ[k] y
  map_smul' c y := TensorProduct.tmul_smul c e y
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' x y := TensorProduct.tmul_add e x y
  map_mul' x y := by rw [Algebra.TensorProduct.tmul_mul_tmul, he]

end Hom

/-- The identification `KLRAlgebra.congr` as a non-unital homomorphism. -/
noncomputable def congrHom {ν μ : Multiset I} (h : ν = μ) :
    KLRAlgebra Q ν →ₙₐ[k] KLRAlgebra Q μ :=
  ((congr Q h : KLRAlgebra Q ν →ₐ[k] KLRAlgebra Q μ) : KLRAlgebra Q ν →ₙₐ[k] KLRAlgebra Q μ)

theorem congrHom_apply {ν μ : Multiset I} (h : ν = μ) (x : KLRAlgebra Q ν) :
    congrHom Q h x = congr Q h x := rfl

/-- Vertical strands of contents `ν'` and then `ν''` to the right of a diagram. -/
theorem congr_juxtFirst_juxtFirst (x : KLRAlgebra Q ν) :
    congr Q (add_assoc ν ν' ν'') (juxtFirst Q (ν + ν') ν'' (juxtFirst Q ν ν' x)) =
      juxtFirst Q ν (ν' + ν'') x * juxtSecond Q ν (ν' + ν'') (splitIdem Q ν' ν'') := by
  have h : (congrHom Q (add_assoc ν ν' ν'')).comp
      ((juxtFirst Q (ν + ν') ν'').comp (juxtFirst Q ν ν')) =
      (juxt Q ν (ν' + ν'')).comp (tmulRightHom (splitIdem Q ν' ν'') (splitIdem_mul_self Q)) := by
    refine nonUnitalAlgHom_ext Q (fun i => ?_) (fun a i => ?_) (fun a i => ?_)
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulRightHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtFirst_idem, map_sum, congr_idem, Seq.append_assoc,
        TensorProduct.tmul_sum, juxt_idem_tmul_idem]
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulRightHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtFirst_dot, map_sum, congr_dot, Seq.append_assoc,
        TensorProduct.tmul_sum, juxt_dot_tmul_idem, cast_posLeft_posLeft]
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulRightHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtFirst_cross, map_sum, congr_cross, Seq.append_assoc,
        TensorProduct.tmul_sum, juxt_cross_tmul_idem, cast_crossLeft_crossLeft]
  exact DFunLike.congr_fun h x

/-- Vertical strands of content `ν` to the left and of content `ν''` to the right of a
diagram, in either order. -/
theorem congr_juxtFirst_juxtSecond (y : KLRAlgebra Q ν') :
    congr Q (add_assoc ν ν' ν'') (juxtFirst Q (ν + ν') ν'' (juxtSecond Q ν ν' y)) =
      juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y) := by
  have h : (congrHom Q (add_assoc ν ν' ν'')).comp
      ((juxtFirst Q (ν + ν') ν'').comp (juxtSecond Q ν ν')) =
      (juxtSecond Q ν (ν' + ν'')).comp (juxtFirst Q ν' ν'') := by
    refine nonUnitalAlgHom_ext Q (fun j => ?_) (fun b j => ?_) (fun b j => ?_)
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_idem, juxtSecond_idem,
        map_sum, congr_idem, Seq.append_assoc]
      exact Finset.sum_comm
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_dot, juxtSecond_dot,
        map_sum, congr_dot, Seq.append_assoc, cast_posLeft_posRight]
      exact Finset.sum_comm
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_cross, juxtSecond_cross,
        map_sum, congr_cross, Seq.append_assoc, cast_crossLeft_crossRight]
      exact Finset.sum_comm
  exact DFunLike.congr_fun h y

/-- Vertical strands of contents `ν'` and then `ν` to the left of a diagram. -/
theorem juxtSecond_juxtSecond (z : KLRAlgebra Q ν'') :
    juxtSecond Q ν (ν' + ν'') (juxtSecond Q ν' ν'' z) =
      congr Q (add_assoc ν ν' ν'') (juxtFirst Q (ν + ν') ν'' (splitIdem Q ν ν')) *
        congr Q (add_assoc ν ν' ν'') (juxtSecond Q (ν + ν') ν'' z) := by
  have h : (juxtSecond Q ν (ν' + ν'')).comp (juxtSecond Q ν' ν'') =
      (congrHom Q (add_assoc ν ν' ν'')).comp ((juxt Q (ν + ν') ν'').comp
        (tmulLeftHom (splitIdem Q ν ν') (splitIdem_mul_self Q))) := by
    refine nonUnitalAlgHom_ext Q (fun l => ?_) (fun c l => ?_) (fun c l => ?_)
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulLeftHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtSecond_idem, map_sum, TensorProduct.sum_tmul,
        juxt_idem_tmul_idem, congr_idem, Seq.append_assoc]
      exact Finset.sum_comm
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulLeftHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtSecond_dot, map_sum, TensorProduct.sum_tmul,
        juxt_idem_tmul_dot, congr_dot, Seq.append_assoc, cast_posRight_posRight]
      exact Finset.sum_comm
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulLeftHom, splitIdem,
        NonUnitalAlgHom.coe_mk, juxtSecond_cross, map_sum, TensorProduct.sum_tmul,
        juxt_idem_tmul_cross, congr_cross, Seq.append_assoc, cast_crossRight_crossRight]
      exact Finset.sum_comm
  have h' := DFunLike.congr_fun h z
  simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, tmulLeftHom, NonUnitalAlgHom.coe_mk,
    juxt_tmul, map_mul] at h'
  exact h'

/-- Placing diagrams side by side is associative: `ι_{ν+ν',ν''} ∘ (ι_{ν,ν'} ⊗ 1)` and
`ι_{ν,ν'+ν''} ∘ (1 ⊗ ι_{ν',ν''})` agree under the identification of `R((ν + ν') + ν'')` with
`R(ν + (ν' + ν''))`. -/
theorem juxt_assoc (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') (z : KLRAlgebra Q ν'') :
    congr Q (add_assoc ν ν' ν'') (juxt Q (ν + ν') ν'' (juxt Q ν ν' (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      juxt Q ν (ν' + ν'') (x ⊗ₜ[k] juxt Q ν' ν'' (y ⊗ₜ[k] z)) := by
  have h1 : juxtSecond Q ν (ν' + ν'') (splitIdem Q ν' ν'') *
      juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y) =
      juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y) := by
    rw [← juxtFirst_one, ← map_mul, ← map_mul, one_mul]
  have h2 : juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y) *
      congr Q (add_assoc ν ν' ν'') (juxtFirst Q (ν + ν') ν'' (splitIdem Q ν ν')) =
      juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y) := by
    rw [← congr_juxtFirst_juxtSecond, ← juxtSecond_one, ← map_mul, ← map_mul, ← map_mul, mul_one]
  rw [juxt_tmul, juxt_tmul, juxt_tmul, juxt_tmul, map_mul, map_mul, map_mul, map_mul,
    congr_juxtFirst_juxtFirst, juxtSecond_juxtSecond, congr_juxtFirst_juxtSecond,
    mul_assoc (juxtFirst Q ν (ν' + ν'') x), h1,
    ← mul_assoc (juxtSecond Q ν (ν' + ν'') (juxtFirst Q ν' ν'' y)), h2, mul_assoc]

/-- The unit of `R(0)` is a left unit for placing diagrams side by side. -/
theorem juxt_one_tmul (y : KLRAlgebra Q ν) :
    congr Q (zero_add ν) (juxt Q 0 ν (1 ⊗ₜ[k] y)) = y := by
  have : Subsingleton (Seq (0 : Multiset I)) := Seq.subsingleton_zero
  obtain ⟨i₀⟩ := Seq.nonempty (0 : Multiset I)
  have h : (congrHom Q (zero_add ν)).comp (juxtSecond Q 0 ν) = NonUnitalAlgHom.id k _ := by
    refine nonUnitalAlgHom_ext Q (fun j => ?_) (fun b j => ?_) (fun b j => ?_)
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtSecond_idem,
        Fintype.sum_subsingleton _ i₀, congr_idem, Seq.zero_append, NonUnitalAlgHom.coe_id,
        id_eq]
    · have hb : Fin.cast (congrArg Multiset.card (zero_add ν)) (posRight 0 ν b) = b :=
        Fin.ext (by simp)
      simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtSecond_dot,
        Fintype.sum_subsingleton _ i₀, congr_dot, Seq.zero_append, NonUnitalAlgHom.coe_id,
        id_eq, hb]
    · have hb : Fin.cast (congrArg (fun ν => Multiset.card ν - 1) (zero_add ν))
          (crossRight 0 ν b) = b := Fin.ext (by simp)
      simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtSecond_cross,
        Fintype.sum_subsingleton _ i₀, congr_cross, Seq.zero_append, NonUnitalAlgHom.coe_id,
        id_eq, hb]
  rw [juxt_tmul, juxtFirst_one, ← juxtSecond_one, ← map_mul, one_mul]
  exact DFunLike.congr_fun h y

/-- The unit of `R(0)` is a right unit for placing diagrams side by side. -/
theorem juxt_tmul_one (x : KLRAlgebra Q ν) :
    congr Q (add_zero ν) (juxt Q ν 0 (x ⊗ₜ[k] 1)) = x := by
  have : Subsingleton (Seq (0 : Multiset I)) := Seq.subsingleton_zero
  obtain ⟨i₀⟩ := Seq.nonempty (0 : Multiset I)
  have h : (congrHom Q (add_zero ν)).comp (juxtFirst Q ν 0) = NonUnitalAlgHom.id k _ := by
    refine nonUnitalAlgHom_ext Q (fun i => ?_) (fun a i => ?_) (fun a i => ?_)
    · simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_idem,
        Fintype.sum_subsingleton _ i₀, congr_idem, Seq.append_zero, NonUnitalAlgHom.coe_id,
        id_eq]
    · have ha : Fin.cast (congrArg Multiset.card (add_zero ν)) (posLeft ν 0 a) = a :=
        Fin.ext rfl
      simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_dot,
        Fintype.sum_subsingleton _ i₀, congr_dot, Seq.append_zero, NonUnitalAlgHom.coe_id,
        id_eq, ha]
    · have ha : Fin.cast (congrArg (fun ν => Multiset.card ν - 1) (add_zero ν))
          (crossLeft ν 0 a) = a := Fin.ext rfl
      simp only [NonUnitalAlgHom.comp_apply, congrHom_apply, juxtFirst_cross,
        Fintype.sum_subsingleton _ i₀, congr_cross, Seq.append_zero, NonUnitalAlgHom.coe_id,
        id_eq, ha]
  rw [juxt_tmul, juxtSecond_one, ← juxtFirst_one, ← map_mul, mul_one]
  exact DFunLike.congr_fun h x

end KLRAlgebra

end PartJuxtAssoc
