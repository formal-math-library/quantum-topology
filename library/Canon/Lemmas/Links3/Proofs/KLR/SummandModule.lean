/-
The summands of finite sums of shifted objects as graded projective modules.
-/
import Canon.Lemmas.KTheory.IdemK0
import Canon.Lemmas.Links3.Proofs.QuantumGroup.SummandCategory

/-!
# Summands as graded projective modules

The proof that the structure constants of the canonical basis are positive works with graded
homomorphisms between objects, and with summands of finite sums of shifted objects.  When the
homomorphisms are the elements between idempotents of a graded algebra, the summands are graded
projective modules over this algebra.

## Main definitions

* `Published3.Links.SummandModule.Realisation`: a graded algebra whose elements between idempotents
  are the homomorphisms.
* `Published3.Links.SummandModule.Realisation.functor`: the graded module of a summand.
-/

universe u

open CategoryTheory IdemModule QuantumGroup.PositivityRoute Published3.Links.SummandCategory

noncomputable section

namespace Published3.Links.SummandModule

variable {O E : Type} [Ring E] [Algebra ℝ E] (H : GradedHoms O E) {A : Type u} [Ring A]
  [Algebra ℝ A] (𝒜 : ℤ → Submodule ℝ A)

/-- A graded algebra with an idempotent for each object, such that the homomorphisms from `u` to `v`
are the elements between the idempotents of `u` and of `v`. The composite of two homomorphisms is
the product of the elements, the first homomorphism on the left. -/
structure Realisation where
  /-- The idempotent of an object. -/
  idem : O → A
  /-- The homomorphism of an element. -/
  operator : O → O → A →ₗ[ℝ] E
  /-- The homomorphism of a product is the composite. -/
  operator_mul : ∀ {u v w : O} {a : A} (b : A), a * idem v = a →
    operator u w (a * b) = operator v w b * operator u v a
  /-- The homomorphism of an element has its degree. -/
  operator_mem : ∀ {u v : O} {N : ℤ} {a : A}, a ∈ 𝒜 N → operator u v a ∈ H.hom u v N
  /-- Every homomorphism is that of an element between the idempotents. -/
  exists_element : ∀ {u v : O} {N : ℤ} {f : E}, f ∈ H.hom u v N →
    ∃ a ∈ 𝒜 N, idem u * a = a ∧ a * idem v = a ∧ operator u v a = f
  /-- An element between the idempotents is determined by its homomorphism. -/
  eq_zero : ∀ {u v : O} {a : A}, idem u * a = a → a * idem v = a → operator u v a = 0 → a = 0

namespace Realisation

variable {H 𝒜} (R : Realisation H 𝒜)

/-- Two elements between the same idempotents are equal when their homomorphisms are. -/
theorem eq_of_operator_eq {u v : O} {a b : A} (ha : R.idem u * a = a) (ha' : a * R.idem v = a)
    (hb : R.idem u * b = b) (hb' : b * R.idem v = b) (h : R.operator u v a = R.operator u v b) :
    a = b :=
  sub_eq_zero.1 (R.eq_zero (u := u) (v := v) (by rw [mul_sub, ha, hb]) (by rw [sub_mul, ha', hb'])
    (by rw [map_sub, h, sub_self]))

/-- The element of a homomorphism. -/
def element {u v : O} {N : ℤ} {f : E} (hf : f ∈ H.hom u v N) : A := (R.exists_element hf).choose

variable {u v w : O} {N M : ℤ} {f : E} (hf : f ∈ H.hom u v N)

theorem element_mem : R.element hf ∈ 𝒜 N := (R.exists_element hf).choose_spec.1

theorem idem_mul_element : R.idem u * R.element hf = R.element hf :=
  (R.exists_element hf).choose_spec.2.1

theorem element_mul_idem : R.element hf * R.idem v = R.element hf :=
  (R.exists_element hf).choose_spec.2.2.1

theorem operator_element : R.operator u v (R.element hf) = f :=
  (R.exists_element hf).choose_spec.2.2.2

variable {S T U : Summand H}

/-- The matrix of elements of a matrix of homomorphisms. -/
def matrix {f : Matrix T.Index S.Index E} (hf : f ∈ S.corner T N) : Matrix S.Index T.Index A :=
  Matrix.of fun s t => R.element (hf.1 t s)

/-- The matrix of a composite is the product. -/
theorem matrix_mul {f : Matrix T.Index S.Index E} {g : Matrix U.Index T.Index E}
    {h : Matrix U.Index S.Index E} {K : ℤ} (hf : f ∈ S.corner T N) (hg : g ∈ T.corner U M)
    (hh : h ∈ S.corner U K) (hfg : g * f = h) : R.matrix hf * R.matrix hg = R.matrix hh := by
  refine Matrix.ext fun s t => R.eq_of_operator_eq (u := S.obj s) (v := U.obj t) ?_ ?_
    (R.idem_mul_element (hh.1 t s)) (R.element_mul_idem (hh.1 t s)) ?_
  · rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (R.idem_mul_element (hf.1 r s))
  · rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc]
    exact congrArg (_ * ·) (R.element_mul_idem (hg.1 t r))
  · refine Eq.trans ?_ (R.operator_element (hh.1 t s)).symm
    rw [Matrix.mul_apply, map_sum, ← hfg, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine (R.operator_mul _ (R.element_mul_idem (hf.1 r s))).trans ?_
    exact congrArg₂ _ (R.operator_element (hg.1 t r)) (R.operator_element (hf.1 r s))

/-- The matrix of a homomorphism of degree zero is homogeneous. -/
theorem isHomog_matrix {f : Matrix T.Index S.Index E} (hf : f ∈ S.corner T 0) :
    IsHomog 𝒜 S.shift T.shift (R.matrix hf) := fun s t => by
  have h : R.matrix hf s t ∈ 𝒜 (0 + S.shift s - T.shift t) := R.element_mem (hf.1 t s)
  rwa [zero_add] at h

/-- The idempotent matrix of a summand. -/
def datum (S : Summand H) : Datum 𝒜 S.Index where
  shift := S.shift
  matrix := R.matrix S.idem_mem_corner
  idem := R.matrix_mul _ _ _ S.idem_mul_idem
  homog := R.isHomog_matrix _

variable [GradedRing 𝒜]

/-- **The graded module of a summand**: the row vectors over the algebra that are fixed by the
idempotent matrix of the summand. A homomorphism is the multiplication by its matrix. -/
def functor : Summand H ⥤ GradedModuleCatB 𝒜 where
  obj S := (R.datum S).module
  map {S T} f := GradedModuleCatB.ofLinearMap (M := (R.datum S).module) (N := (R.datum T).module)
    (mapOfMatrix (R.datum S).matrix (R.matrix (mat_mem f))
      (R.matrix_mul (mat_mem f) T.idem_mem_corner _ (Summand.idem_mul (mat_mem f))))
    fun _ _ h => mapOfMatrix_mem_piece 𝒜 _ _ (R.isHomog_matrix _) h
  map_id S := GradedModuleCatB.hom_ext_apply fun x => Subtype.ext x.2
  map_comp {S T U} f g := GradedModuleCatB.hom_ext_apply fun x => Subtype.ext (by
    refine Eq.trans ?_ (Matrix.vecMul_vecMul _ _ _).symm
    exact congrArg (Matrix.vecMul _) (R.matrix_mul (mat_mem f) (mat_mem g) _ rfl).symm)

/-- A homomorphism of summands is determined by the homomorphism of their graded modules. -/
instance : R.functor.Faithful where
  map_injective {S T} f g h := by
    have hm : ∀ f : S ⟶ T, (R.datum S).matrix * R.matrix (mat_mem f) = R.matrix (mat_mem f) :=
      fun f => R.matrix_mul S.idem_mem_corner (mat_mem f) _ (Summand.mul_idem (mat_mem f))
    have h1 : R.matrix (mat_mem f) = R.matrix (mat_mem g) := by
      rw [← hm f, ← hm g]
      refine funext fun s => ?_
      have h2 : Matrix.vecMul ((R.datum S).matrix s) (R.datum S).matrix = (R.datum S).matrix s :=
        congrFun (R.datum S).idem s
      exact congrArg Subtype.val (LinearMap.congr_fun (congrArg Subtype.val h)
        ⟨(R.datum S).matrix s, h2⟩)
    refine hom_ext (Matrix.ext fun t s => ?_)
    have h2 := congrArg (R.operator (S.obj s) (T.obj t)) (congrFun (congrFun h1 s) t)
    exact (R.operator_element ((mat_mem f).1 t s)).symm.trans
      (h2.trans (R.operator_element ((mat_mem g).1 t s)))

end Realisation

end Published3.Links.SummandModule

end
