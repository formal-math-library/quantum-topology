/-
A unitary theory in the functorial sense gives one in vector form.
-/
import Canon.Bordism.PartitionFunction
import Canon.Bordism.UnitaryTQFT3.Strict
import Canon.Lemmas.Bordism.ColouringTQFT3
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.ConjugationLaws

/-!
# The vector form of a unitary functorial theory

A symmetric monoidal functor on 3-dimensional bordisms with values in Hilbert spaces, which sends
the reversed bordism to the adjoint map, gives a theory in vector form: the vector of a 3-manifold
with boundary is the image of the unit under its map.  All laws hold exactly, and the number of a
closed manifold is the partition function of the functor.

## Main definitions and results

* `FurtherTheory.FunctorForm.ofFunctor`: the theory in vector form.
* `FurtherTheory.FunctorForm.isStrict_ofFunctor`,
  `FurtherTheory.FunctorForm.closedValue_ofFunctor`.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.FunctorForm

section Space

variable {m : ℕ} {Z : TQFT m (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}

/-- The inner product of a space. -/
abbrev core (hZ : Z.IsHilbertUnitary h) (M : ClosedOrientedManifold m) :
    InnerProductSpace.Core ℂ (Z.obj M) where
  inner x y := h M x y
  conj_inner_symm x y := (hZ.symm M y x).symm
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hZ.re_pos M x hx).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := by
    by_contra hne
    have := hZ.re_pos M x hne
    simp [hx] at this

/-- The norm of a space. -/
abbrev normedSpace (hZ : Z.IsHilbertUnitary h) (M : ClosedOrientedManifold m) :
    NormedAddCommGroup (Z.obj M) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (core hZ M)

/-- The space with its inner product. -/
abbrev innerSpace (hZ : Z.IsHilbertUnitary h) (M : ClosedOrientedManifold m) :
    @InnerProductSpace ℂ (Z.obj M) _ (normedSpace hZ M).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore _

end Space

variable {Z : TQFT 2 (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold 2, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
  (hZ : Z.IsHilbertUnitary h)

/-- The space of the empty surface is `ℂ`. -/
def unitIso : @LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ (Z.obj (empty 2)) ℂ
    (normedSpace hZ (empty 2)).toSeminormedAddCommGroup _
    (innerSpace hZ (empty 2)).toNormedSpace.toModule _ :=
  letI := normedSpace hZ (empty 2)
  letI := innerSpace hZ (empty 2)
  (LinearEquiv.ofLinearMap (value Z) (LinearMap.toSpanSingleton ℂ _ (one Z))
    (LinearMap.ext_ring (by simp [value_one]))
    (LinearMap.ext fun z => value_smul_one Z z)).isometryOfInner fun x y => by
      change inner ℂ (value Z x) (value Z y) = h (empty 2) x y
      rw [RCLike.inner_apply']
      conv_rhs => rw [← value_smul_one Z x]
      rw [map_smulₛₗ, LinearMap.smul_apply, form_one hZ]
      rfl

/-- The unitary map of a diffeomorphism. -/
def diffIso {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) :
    @LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ (Z.obj M) (Z.obj N)
      (normedSpace hZ M).toSeminormedAddCommGroup (normedSpace hZ N).toSeminormedAddCommGroup
      (innerSpace hZ M).toNormedSpace.toModule (innerSpace hZ N).toNormedSpace.toModule :=
  letI := normedSpace hZ M
  letI := innerSpace hZ M
  letI := normedSpace hZ N
  letI := innerSpace hZ N
  (LinearEquiv.ofLinearMap (diffMap Z f hf) (diffMap Z f.symm (preserves_symm f hf))
    (LinearMap.ext fun x => diffMap_symm_apply Z f.symm (preserves_symm f hf) x)
    (LinearMap.ext fun x => diffMap_symm_apply Z f hf x)).isometryOfInner
      fun x y => form_diffMap hZ f hf x y

/-- The antiunitary conjugation. -/
def conjIso (M : ClosedOrientedManifold 2) :
    @LinearIsometryEquiv ℂ ℂ _ _ (starRingEnd ℂ) (starRingEnd ℂ) _ _ (Z.obj M) (Z.obj M.reverse)
      (normedSpace hZ M).toSeminormedAddCommGroup
      (normedSpace hZ M.reverse).toSeminormedAddCommGroup
      (innerSpace hZ M).toNormedSpace.toModule
      (innerSpace hZ M.reverse).toNormedSpace.toModule :=
  letI := normedSpace hZ M
  letI := innerSpace hZ M
  letI := normedSpace hZ M.reverse
  letI := innerSpace hZ M.reverse
  { toLinearEquiv := conjEquiv hZ M
    norm_map' := fun x => by
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
      exact congrArg (fun c : ℂ => Real.sqrt (RCLike.re c)) (form_conjEquiv hZ x x) }

include hZ in
/-- The inner product with a conjugate is the pairing. -/
theorem form_conjEquiv_eq_pairing {M : ClosedOrientedManifold 2} (z : Z.obj M)
    (w : Z.obj M.reverse) : h M.reverse (conjEquiv hZ M z) w = pairing Z M w z := by
  obtain ⟨u, rfl⟩ := (conjEquiv hZ M).surjective w
  rw [form_conjEquiv, pairing_conjEquiv]

include hZ in
/-- The vector of the bent cylinder is the identity. -/
theorem form_cylinder {M : ClosedOrientedManifold 2} (x y : Z.obj M) :
    h (M.sum M.reverse) (tensor Z M M.reverse (x ⊗ₜ[ℂ] conjEquiv hZ M y)) (copairing Z M) =
      h M x y := by
  rw [hZ.symm (M.sum M.reverse) (copairing Z M), form_copairing hZ, pairing_conjEquiv, ← hZ.symm]

/-- The scalar of the empty bordism is `1`. -/
theorem value_vector_id : value Z (vector Z (Hom.id (empty 2))) = 1 :=
  (congrArg (value Z) (congrArg (fun φ : Z.obj (empty 2) ⟶ Z.obj (empty 2) => φ.hom (one Z))
    (Z.toFunctor.map_id (empty 2)))).trans (value_one Z)

include hZ in
/-- The number of a glued manifold is the form of the two vectors. -/
theorem value_vector_comp_reverse {M : ClosedOrientedManifold 2} (s₁ s₂ : Hom (empty 2) M) :
    value Z (vector Z (s₁.comp s₂.reverse)) = h M (vector Z s₂) (vector Z s₁) :=
  (congrArg (value Z) (mapHom_comp Z s₁ s₂.reverse (one Z))).trans
    (form_vector hZ s₂ (vector Z s₁)).symm

/-- The **vector form** of a unitary functorial theory. -/
def ofFunctor : UnitaryTQFT3 where
  H M := Z.obj M
  normedAddCommGroup := normedSpace hZ
  innerProductSpace := innerSpace hZ
  finiteDimensional M := TQFT.finite_obj Z M
  unit := unitIso hZ
  vec s := vector Z s
  U f hf := diffIso hZ f hf
  tensor M N := tensor Z M N
  conj M := conjIso hZ M
  inner_tensor _ _ x x' y y' := form_tensor hZ x x' y y'
  U_trans f hf g hg := .of_eq (funext fun x => diffMap_trans Z f hf g hg x)
  U_sumCongr f hf g hg := .of_eq (funext fun p => diffMap_sumCongr Z f hf g hg p.1 p.2)
  U_sumComm _ _ := .of_eq (funext fun p => diffMap_sumComm Z p.1 p.2)
  U_sumAssoc _ _ _ := .of_eq (funext fun p => diffMap_sumAssoc Z p.1 p.2.1 p.2.2)
  U_sumEmpty _ := .of_eq (funext fun p => diffMap_sumEmpty Z p.1 p.2)
  conj_U f hf := .of_eq (funext fun x => diffMap_conjEquiv hZ f hf x)
  conj_conj _ := .of_eq (funext fun x => conjEquiv_conjEquiv hZ x)
  conj_tensor _ _ := .of_eq (funext fun p => conjEquiv_tensor hZ p.1 p.2)
  U_vec f hf S₁ S₂ ψ hψ hout := .of_eq <| by
    change diffMap Z f hf (vector Z (Hom.mk S₁)) = vector Z (Hom.mk S₂)
    rw [← Bending.mk_comp_ofDiffeo_of_boundary S₁ S₂ f hf ψ hψ hout]
    exact (mapHom_comp Z (Hom.mk S₁) (Hom.ofDiffeo f hf) (one Z)).symm
  vec_empty := .of_eq value_vector_id
  vec_sum s t := .of_eq (vector_sum s t)
  vec_opposite s := .of_eq (vector_opposite hZ s)
  vec_glue s₁ s₂ := .of_eq (value_vector_comp_reverse hZ s₁ s₂)
  vec_cylinder _ := .of_eq (funext fun p => form_cylinder hZ p.1 p.2)
  vec_glueAlong {M₁ M₂ M₃} s₁ s₂ := .of_eq <| by
    refine (vector_glueAlong s₁ s₂).trans ?_
    refine congrArg (fun b => tensor Z M₁ M₂ (tensorContract b _)) ?_
    exact LinearMap.ext fun z => LinearMap.ext fun w => (form_conjEquiv_eq_pairing hZ z w).symm

/-- The vector form of a functorial theory has no anomaly. -/
theorem isStrict_ofFunctor : (ofFunctor hZ).IsStrict where
  inner_tensor_eq _ _ x x' y y' := form_tensor hZ x x' y y'
  vec_empty_eq := value_vector_id
  U_trans_eq f hf g hg x := diffMap_trans Z f hf g hg x
  U_sumCongr_eq f hf g hg x y := diffMap_sumCongr Z f hf g hg x y
  U_sumComm_eq _ _ x y := diffMap_sumComm Z x y
  U_sumAssoc_eq _ _ _ x y z := diffMap_sumAssoc Z x y z
  U_sumEmpty_eq _ x y := diffMap_sumEmpty Z x y
  conj_U_eq f hf x := diffMap_conjEquiv hZ f hf x
  conj_conj_eq _ x := conjEquiv_conjEquiv hZ x
  conj_tensor_eq _ _ x y := conjEquiv_tensor hZ x y
  U_vec_eq f hf S₁ S₂ ψ hψ hout :=
    ((mapHom_comp Z (Hom.mk S₁) (Hom.ofDiffeo f hf) (one Z)).symm).trans
      (congrArg (vector Z) (Bending.mk_comp_ofDiffeo_of_boundary S₁ S₂ f hf ψ hψ hout))
  vec_sum_eq s t := vector_sum s t
  vec_opposite_eq s := vector_opposite hZ s
  vec_glue_eq s₁ s₂ := value_vector_comp_reverse hZ s₁ s₂
  vec_cylinder_eq _ x y := form_cylinder hZ x y
  vec_glueAlong_eq {M₁ M₂ M₃} s₁ s₂ := by
    refine (vector_glueAlong s₁ s₂).trans ?_
    refine congrArg (fun b => tensor Z M₁ M₂ (tensorContract b _)) ?_
    exact LinearMap.ext fun z => LinearMap.ext fun w => (form_conjEquiv_eq_pairing hZ z w).symm

/-- The number of a closed manifold is the partition function of the functor. -/
theorem closedValue_ofFunctor (M : ClosedOrientedManifold 3) :
    (ofFunctor hZ).closedValue M =
      Z.partitionFunction (BordismB.ofClosed (M := empty 2) (N := empty 2)
        (Manifold.OverHalfSpace 3 M.carrier)
        (Manifold.OverHalfSpace.orientation 3 M.orientation)) :=
  rfl

end FurtherTheory.FunctorForm

end
