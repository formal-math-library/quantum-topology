import Canon.Lemmas.KLR.Basic
import Canon.KLR.OrientedDatum
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of the field of coefficients of `R(ν)`

For a field extension `K / F` and a matrix `Q` over `F` there is a ring homomorphism
`KLRAlgebra.mapCoeff` from `R(ν)` over `F` to `R(ν)` over `K` for the image of `Q`, which takes
generators to generators and is semilinear.  It makes the second algebra the extension of
scalars of the first: the pieces of degree `n` over `K` are spanned by the images of those over
`F`, and no linear relation appears.

## Main results

* `KLRAlgebra.grading_mapMatrix_eq_span`: the pieces over `K` are spanned by those over `F`.
* `KLRAlgebra.mem_span_singleton_of_mapCoeff`: an element whose image is a multiple of the image
  of `b` is a multiple of `b`.
* `KLRAlgebra.mapMatrix_orientedDatum`: the matrix of a quiver is defined over the prime field.
-/

universe u v w

open TensorProduct

namespace KLRAlgebra

variable {I : Type u} {F : Type v} [Field F] (K : Type w) [Field K] [Algebra F K]

/-- The matrix over `K` with the images of the coefficients of a matrix over `F`. -/
noncomputable def mapMatrix (Q : I → I → MvPolynomial (Fin 2) F) :
    I → I → MvPolynomial (Fin 2) K :=
  fun i j => MvPolynomial.map (algebraMap F K) (Q i j)

variable (Q : I → I → MvPolynomial (Fin 2) F) {ν : Multiset I}

/-- A homogeneous matrix stays homogeneous over a larger field. -/
theorem IsHomogeneous.mapMatrix {c : I → I → ℤ} (h : IsHomogeneous c Q) :
    IsHomogeneous c (mapMatrix K Q) :=
  fun i j hij m hm => h i j hij m (MvPolynomial.support_map_subset _ _ hm)

/-- The matrix of a quiver has integral coefficients. -/
theorem mapMatrix_orientedDatum (Γ : Quiver I) :
    mapMatrix K (orientedDatum (k := F) Γ) = orientedDatum (k := K) Γ := by
  funext i j
  unfold mapMatrix orientedDatum
  split <;> simp

/-- The change of coefficients on the free algebra of the generators. -/
noncomputable def freeMapCoeff : FreeAlgebra F (Gen ν) →ₐ[F] FreeAlgebra K (Gen ν) :=
  FreeAlgebra.lift F (FreeAlgebra.ι K)

theorem freeMapCoeff_ι (g : Gen ν) :
    freeMapCoeff K (FreeAlgebra.ι F g) = FreeAlgebra.ι K g :=
  FreeAlgebra.lift_ι_apply _ _

theorem freeMapCoeff_evalTwo (p : MvPolynomial (Fin 2) F) (e x y : FreeAlgebra F (Gen ν)) :
    freeMapCoeff K (evalTwo p e x y) = evalTwo (MvPolynomial.map (algebraMap F K) p)
      (freeMapCoeff K e) (freeMapCoeff K x) (freeMapCoeff K y) := by
  simp [evalTwo, map_sum, MvPolynomial.support_map_of_injective _
    (algebraMap F K).injective, MvPolynomial.coeff_map, algebraMap_smul]

theorem freeMapCoeff_divDiff (p : MvPolynomial (Fin 2) F) (e x y z : FreeAlgebra F (Gen ν)) :
    freeMapCoeff K (divDiff p e x y z) = divDiff (MvPolynomial.map (algebraMap F K) p)
      (freeMapCoeff K e) (freeMapCoeff K x) (freeMapCoeff K y) (freeMapCoeff K z) := by
  simp [divDiff, map_sum, MvPolynomial.support_map_of_injective _
    (algebraMap F K).injective, MvPolynomial.coeff_map, algebraMap_smul]

theorem freeMapCoeff_idemF (i : Seq ν) :
    freeMapCoeff K (idemF (k := F) i) = idemF i :=
  freeMapCoeff_ι K _

theorem freeMapCoeff_dotF (a : Fin (Multiset.card ν)) (i : Seq ν) :
    freeMapCoeff K (dotF (k := F) a i) = dotF a i :=
  freeMapCoeff_ι K _

theorem freeMapCoeff_crossF (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    freeMapCoeff K (crossF (k := F) a i) = crossF a i :=
  freeMapCoeff_ι K _

theorem freeMapCoeff_finsum_idemF :
    freeMapCoeff (F := F) K (∑ᶠ i : Seq ν, idemF i) = ∑ᶠ i : Seq ν, idemF i := by
  rw [map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun i => freeMapCoeff_idemF K i

attribute [local simp] freeMapCoeff_idemF freeMapCoeff_dotF freeMapCoeff_crossF
  freeMapCoeff_evalTwo freeMapCoeff_divDiff freeMapCoeff_finsum_idemF mapMatrix in
/-- The defining relations over `K` are the images of those over `F`. -/
theorem rel_mapMatrix_iff {p q : FreeAlgebra K (Gen ν)} :
    Rel (mapMatrix K Q) ν p q ↔
      ∃ p' q', Rel Q ν p' q' ∧ freeMapCoeff K p' = p ∧ freeMapCoeff K q' = q := by
  simp only [Rel, or_and_right, exists_or]
  repeat' apply or_congr
  all_goals simp [and_assoc, eq_comm]

/-- The change of coefficients `R(ν)_F → R(ν)_K`: generators go to generators and scalars to
their images. -/
noncomputable def mapCoeff : KLRAlgebra Q ν →+* KLRAlgebra (mapMatrix K Q) ν :=
  RingQuot.lift ⟨(mk (mapMatrix K Q)).toRingHom.comp (freeMapCoeff K).toRingHom,
    fun _ _ h => mk_rel _ ((rel_mapMatrix_iff K Q).2 ⟨_, _, h, rfl, rfl⟩)⟩

theorem mapCoeff_mk (p : FreeAlgebra F (Gen ν)) :
    mapCoeff K Q (mk Q p) = mk (mapMatrix K Q) (freeMapCoeff K p) := by
  rw [mk, mk, RingQuot.mkAlgHom_def]
  exact RingQuot.lift_mkRingHom_apply _ _ _

theorem mapCoeff_smul (r : F) (x : KLRAlgebra Q ν) :
    mapCoeff K Q (r • x) = algebraMap F K r • mapCoeff K Q x := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  rw [← map_smul, mapCoeff_mk, mapCoeff_mk, map_smul, ← algebraMap_smul K r, map_smul]

theorem mapCoeff_prod_gen (l : List (Gen ν)) :
    mapCoeff K Q (l.map fun g => mk Q (FreeAlgebra.ι F g)).prod =
      (l.map fun g => mk (mapMatrix K Q) (FreeAlgebra.ι K g)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun g _ => by
    simp [mapCoeff_mk, freeMapCoeff_ι])

/-- The piece of degree `n` over `K` is spanned by the image of the piece over `F`. -/
theorem grading_mapMatrix_eq_span (c : I → I → ℤ) (n : ℤ) :
    grading c (mapMatrix K Q) ν n =
      Submodule.span K (mapCoeff K Q '' (grading c Q ν n : Set (KLRAlgebra Q ν))) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨l, hl, rfl⟩, mapCoeff_prod_gen K Q l⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact Submodule.subset_span ⟨l, hl, mapCoeff_prod_gen K Q l⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mapCoeff_smul]; exact Submodule.smul_mem _ _ hy

/-- The algebra over `K` maps to the extension of scalars of the algebra over `F`, the image
of `x` going to `1 ⊗ x`. -/
theorem exists_algHom_tensor :
    ∃ ψ : KLRAlgebra (mapMatrix K Q) ν →ₐ[K] K ⊗[F] KLRAlgebra Q ν,
      ∀ x, ψ (mapCoeff K Q x) = 1 ⊗ₜ x := by
  let g : Gen ν → K ⊗[F] KLRAlgebra Q ν := fun y => 1 ⊗ₜ mk Q (FreeAlgebra.ι F y)
  have hg : ((FreeAlgebra.lift K g).restrictScalars F).comp (freeMapCoeff K) =
      Algebra.TensorProduct.includeRight.comp (mk Q) := by
    refine FreeAlgebra.hom_ext (funext fun y => ?_)
    simp [g, freeMapCoeff_ι]
  have h : ∀ p, FreeAlgebra.lift K g (freeMapCoeff K p) = 1 ⊗ₜ mk Q p :=
    fun p => DFunLike.congr_fun hg p
  refine ⟨lift _ g fun p q hpq => ?_, fun x => ?_⟩
  · obtain ⟨p', q', h', rfl, rfl⟩ := (rel_mapMatrix_iff K Q).1 hpq
    rw [h, h, mk_rel Q h']
  · obtain ⟨p, rfl⟩ := mk_surjective Q x
    rw [mapCoeff_mk, lift_mk, h]

/-- An element whose image is a multiple of the image of `b` is a multiple of `b`: the change
of coefficients creates no linear relation. -/
theorem mem_span_singleton_of_mapCoeff {a b : KLRAlgebra Q ν} {r : K}
    (h : mapCoeff K Q a = r • mapCoeff K Q b) : a ∈ F ∙ b := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_tensor K Q (ν := ν)
  have h1 := congrArg ψ h
  rw [map_smul, hψ, hψ] at h1
  have h2 := congrArg (LinearMap.lTensor K (F ∙ b).mkQ) h1
  simp only [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, Submodule.mkQ_apply] at h2
  rw [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self b),
    TensorProduct.tmul_zero] at h2
  refine (Submodule.Quotient.mk_eq_zero (F ∙ b)).1 ?_
  refine (TensorProduct.lid F (KLRAlgebra Q ν ⧸ (F ∙ b))).symm.injective
    (Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap F K)
      (algebraMap F K).injective ?_)
  simpa using h2

end KLRAlgebra
