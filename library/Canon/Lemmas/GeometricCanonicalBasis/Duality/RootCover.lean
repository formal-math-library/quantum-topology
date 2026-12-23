import Canon.Lemmas.StatementNotions.EtaleCohomology.PuncturedLine
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The punctured line with all roots of the coordinate

Let `k` be an algebraically closed field, `N` an integer that is invertible in `k` and `M` the group
`ℤ[1/N]`. The spectrum of the group algebra `k[M]` is the limit of the coverings of the punctured
line given by the roots of degree `N ^ m` of the coordinate. It has no cohomology with coefficients
in the `N`-th roots of unity, and the same is true of the projection from a product with it.

## Main results

* `FlasqueComplex.exists_map_eq_of_sequence`: torsion cocycles over the colimit of a sequence of
  algebras.
* `UnitsResolution.isTorsionEquiv_includeLeft_addMonoidAlgebra`: the projection from a product with
  the spectrum of `k[M]`.
-/

universe u v

open CategoryTheory Limits LaurentPolynomial TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology

section Sequence

variable {k : Type u} [CommRing k] {P B : Type u} [CommRing P] [CommRing B] [Algebra k P]
  [Algebra k B] {φ : P →ₐ[k] P} {β : ℕ → P →ₐ[k] B} (hβ : ∀ m, (β (m + 1)).comp φ = β m)

include hβ in
/-- If each map is the next one after `φ`, the images of the maps increase. -/
theorem monotone_range_of_comp_eq : Monotone fun m => (β m).range :=
  monotone_nat_of_le_succ fun m => by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, congr($(hβ m) x)⟩

/-- The natural numbers as a category in a larger universe. -/
def natDown : ULift.{u} ℕ ⥤ ℕ := Monotone.functor (f := ULift.down) fun _ _ h => h

/-- The iterations of an endomorphism of an algebra as a diagram. -/
noncomputable def endomorphismDiagram (φ : P →ₐ[k] P) : ULift.{u} ℕ ⥤ CommAlgCat.{u} k :=
  natDown ⋙ Functor.ofSequence (X := fun _ => CommAlgCat.of k P) fun _ => CommAlgCat.ofHom φ

/-- Homomorphisms that are compatible with an endomorphism, as a cocone. -/
noncomputable def endomorphismCocone : Cocone (endomorphismDiagram φ) where
  pt := CommAlgCat.of k B
  ι := Functor.whiskerLeft natDown (NatTrans.ofSequence
    (F := Functor.ofSequence (X := fun _ => CommAlgCat.of k P) fun _ => CommAlgCat.ofHom φ)
    (G := (Functor.const ℕ).obj (CommAlgCat.of k B)) (fun m => CommAlgCat.ofHom (β m)) fun m => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (CommAlgCat.hom_ext (hβ m)).trans (Category.comp_id _).symm)

variable (hinj : ∀ m, Function.Injective (β m)) (hsup : ⨆ m, (β m).range = ⊤)

include hinj hsup

/-- The union of a sequence of subalgebras is a colimit. -/
noncomputable def isColimitEndomorphismCocone : IsColimit (endomorphismCocone hβ) := by
  have : ReflectsColimitsOfShape (ULift.{u} ℕ) (forget (CommAlgCat.{u} k)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget (CommAlgCat.{u} k))
    (Types.FilteredColimit.isColimitOf' _ _ (fun (b : B) => ?_) fun i x y h => ⟨i, 𝟙 i, ?_⟩)
  · have hb : b ∈ (↑(⨆ m, (β m).range) : Set B) := hsup.ge trivial
    rw [Subalgebra.coe_iSup_of_directed (monotone_range_of_comp_eq hβ).directed_le] at hb
    obtain ⟨m, p, h⟩ := Set.mem_iUnion.1 hb
    exact ⟨⟨m⟩, p, h.symm⟩
  · exact congrArg _ (hinj i.down h)

include hβ

/-- Torsion cocycles over the union of a sequence of subalgebras come from a subalgebra. -/
theorem FlasqueComplex.exists_map_eq_of_sequence (J : FlasqueComplex.{u, v} k) {N n : ℕ}
    {x : J.obj n B} (hNx : N • x = 0) (hx : J.d n B x = 0) :
    ∃ (m : ℕ) (y : J.obj n P), N • y = 0 ∧ J.d n P y = 0 ∧ J.map n (β m) y = x := by
  have (n : ℕ) := (J.isFlasque n).preservesFilteredColimits
  have hc := isColimitEndomorphismCocone hβ hinj hsup
  have key (n m : ℕ) (y : J.obj n P) (h : J.map n (β m) y = 0) :
      ∃ (m' : ℕ) (g : P →ₐ[k] P), (β m').comp g = β m ∧ J.map n g y = 0 := by
    obtain ⟨i, f, hf⟩ := exists_map_eq_zero_of_isColimit (F := J.X n) hc (j := ⟨m⟩) h
    exact ⟨i.down, ((endomorphismDiagram φ).map f).hom,
      congrArg CommAlgCat.Hom.hom ((endomorphismCocone hβ).w f), hf⟩
  obtain ⟨⟨m⟩, (y : J.obj n P), (hy : J.map n (β m) y = x)⟩ :=
    exists_map_eq_of_isColimit (F := J.X n) hc x
  obtain ⟨m₁, g₁, h₁, h₁'⟩ := key n m (N • y) (by rw [map_nsmul, hy, hNx])
  obtain ⟨m₂, g₂, h₂, h₂'⟩ := key (n + 1) m₁ (J.d n P (J.map n g₁ y))
    (by rw [← J.d_map, ← J.map_comp, h₁, hy, hx])
  refine ⟨m₂, J.map n g₂ (J.map n g₁ y), ?_, ?_, ?_⟩
  · rw [← map_nsmul, ← map_nsmul, h₁', map_zero]
  · rw [J.d_map, h₂']
  · rw [← J.map_comp, ← J.map_comp, h₂, h₁, hy]

end Sequence

namespace UnitsResolution

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- Classes of `N`-th roots of unity on the punctured line come from the field after a root of
degree `N` of the coordinate has been taken. -/
theorem exists_isTorsionBoundary_map_sub {φ : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹]} (hφ : φ (T 1) = T 1 ^ N)
    {n : ℕ} {x : J.obj n k[T;T⁻¹]} (hNx : N • x = 0) (hx : J.d n _ x = 0) :
    ∃ y : J.obj n k, N • y = 0 ∧ J.d n k y = 0 ∧
      J.IsTorsionBoundary N n (J.map n φ x - J.map n (Algebra.ofId k _) y) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  match n with
  | 0 =>
    obtain ⟨y, hNy, hy, rfl⟩ := exists_map_eq_of_nsmul_eq_zero (f := Algebra.ofId k k[T;T⁻¹]) hN0
      (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq k k
          (Polynomial.monic_X_pow_sub_C 1 hN0) (x := z) (by simp [hz])
        exact ⟨x, by simpa [sub_eq_zero] using hx, rfl⟩) hNx hx
    refine ⟨y, hNy, hy, ?_⟩
    rw [← J.map_comp, Subsingleton.elim (φ.comp _) (Algebra.ofId k _), sub_self]
    exact .zero
  | 1 =>
    let σ : k[T;T⁻¹]ˣ := (isUnit_T 1).unit
    obtain ⟨t, ht⟩ := J.exists_nsmul_eq hN0 (J.ε k[T;T⁻¹] (.ofMul σ))
    have hσ : (σ : k[T;T⁻¹]) = algebraMap (Polynomial k) _ Polynomial.X := by simp [σ]
    obtain ⟨m, y, hNy, rfl⟩ := J.exists_torsion_add_zsmul_eq hN0 hσ ht hNx (J.exists_d_eq_away k hx)
    refine ⟨0, smul_zero _, map_zero _, J.map 0 φ y + m • (J.map 0 φ t - J.ε _ (.ofMul σ)), ?_, ?_⟩
    · have h : J.map 0 φ (J.ε _ (.ofMul σ)) = N • J.ε _ (.ofMul σ) := by
        rw [J.map_ε, ← map_nsmul, ← ofMul_pow]
        exact congrArg (fun u => J.ε _ (.ofMul u)) (Units.ext hφ)
      rw [smul_add, ← map_nsmul, hNy, map_zero, zero_add, smul_comm, smul_sub, ← map_nsmul, ht, h,
        sub_self, smul_zero]
    · rw [map_zero, sub_zero, ← J.d_map, map_add, map_add, map_zsmul, map_zsmul, map_sub,
        (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero, map_add, map_zsmul]
  | n + 2 =>
    refine ⟨0, smul_zero _, map_zero _, ?_⟩
    rw [map_zero, sub_zero]
    exact (J.isTorsionBoundary_of_etale_polynomial hN hNx hx).map φ

section Sequence

variable {B : Type u} [CommRing B] [Algebra k B] {φ : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹]}
  (hφ : φ (T 1) = T 1 ^ N) {β : ℕ → k[T;T⁻¹] →ₐ[k] B} (hβ : ∀ m, (β (m + 1)).comp φ = β m)
  (hinj : ∀ m, Function.Injective (β m)) (hsup : ⨆ m, (β m).range = ⊤) (ε : B →ₐ[k] k)

include hφ hβ hinj hsup ε

/-- The product of a strictly local scheme with the limit of the coverings of the punctured line has
the cohomology of the strictly local scheme. -/
theorem isTorsionEquiv_includeLeft_of_isLocalRing (C : Type u) [CommRing C] [IsLocalRing C]
    [HasEtaleSections C] [Algebra k C] :
    J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[k] B) := by
  let β' (m : ℕ) : C ⊗[k] k[T;T⁻¹] →ₐ[k] C ⊗[k] B := Algebra.TensorProduct.map (.id k C) (β m)
  let φ' : C ⊗[k] k[T;T⁻¹] →ₐ[k] C ⊗[k] k[T;T⁻¹] := Algebra.TensorProduct.map (.id k C) φ
  have hβ' (m : ℕ) : (β' (m + 1)).comp φ' = β' m := by
    change _ = Algebra.TensorProduct.map (.id k C) (β m)
    rw [← hβ m]
    exact (Algebra.TensorProduct.map_comp _ _ _ _).symm
  have hinj' (m : ℕ) : Function.Injective (β' m) :=
    Module.Flat.lTensor_preserves_injective_linearMap (β m).toLinearMap (hinj m)
  have hsup' : ⨆ m, (β' m).range = ⊤ := by
    refine eq_top_iff.2 fun b _ => ?_
    induction b with
    | zero => exact zero_mem _
    | tmul c b =>
      have hb : b ∈ (↑(⨆ m, (β m).range) : Set B) := hsup.ge trivial
      rw [Subalgebra.coe_iSup_of_directed (monotone_range_of_comp_eq hβ).directed_le] at hb
      obtain ⟨m, p, rfl⟩ := Set.mem_iUnion.1 hb
      exact le_iSup (fun m => (β' m).range) m ⟨c ⊗ₜ p, rfl⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  constructor
  · intro n x hNx hx h
    let r : C ⊗[k] B →ₐ[k] C := (Algebra.TensorProduct.rid k k C : C ⊗[k] k →ₐ[k] C).comp
      (Algebra.TensorProduct.map (.id k C) ε)
    have hr : r.comp includeLeft = AlgHom.id k C := AlgHom.ext fun c => by simp [r]
    have h' := h.map r
    rwa [← J.map_comp, hr, J.map_id] at h'
  · intro n y hNy hy
    obtain ⟨m, w, hNw, hw, rfl⟩ := J.exists_map_eq_of_sequence hβ' hinj' hsup' hNy hy
    obtain ⟨x, hNx, hx, h⟩ :=
      (J.isTorsionEquiv_includeRight_laurentPolynomial hN C).surjective n w hNw hw
    obtain ⟨z, hNz, hz, h'⟩ := J.exists_isTorsionBoundary_map_sub hN hφ hNx hx
    refine ⟨J.map n (Algebra.ofId k C) z, by rw [← map_nsmul, hNz, map_zero],
      by rw [J.d_map, hz, map_zero], ?_⟩
    have h₁ := ((h.map φ').add (h'.map (includeRight : k[T;T⁻¹] →ₐ[k] C ⊗[k] k[T;T⁻¹]))).map
      (β' (m + 1))
    have h₂ : φ'.comp includeRight = includeRight.comp φ := AlgHom.ext fun p => by simp [φ']
    rw [map_sub, map_sub, ← J.map_comp, ← J.map_comp, ← J.map_comp, h₂,
      sub_add_sub_cancel, map_sub, ← J.map_comp, ← J.map_comp, hβ'] at h₁
    rwa [← J.map_comp, Subsingleton.elim (includeLeft.comp (Algebra.ofId k C))
      ((β' (m + 1)).comp (includeRight.comp (Algebra.ofId k k[T;T⁻¹])))]

/-- The projection from a product with the limit of the coverings of the punctured line is an
equivalence. -/
theorem isTorsionEquiv_includeLeft_of_sequence (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (includeLeft : A →ₐ[k] A ⊗[k] B) := by
  have h (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C] :=
    J.isTorsionEquiv_includeLeft_of_isLocalRing hN hφ hβ hinj hsup ε C
  have hk : J.IsTorsionEquiv N (Algebra.ofId k B) := by
    rw [show Algebra.ofId k B = (Algebra.TensorProduct.lid k B : k ⊗[k] B →ₐ[k] B).comp includeLeft
      from Subsingleton.elim _ _]
    exact (FlasqueComplex.isTorsionEquiv_algEquiv _).comp (h k)
  refine J.isTorsionEquiv_includeLeft (fun C _ _ _ _ => hk.of_comp_right ?_) hN hk A
  rw [show includeRight.comp (Algebra.ofId k B) = (includeLeft : C →ₐ[k] C ⊗[k] B).comp
    (Algebra.ofId k C) from Subsingleton.elim _ _]
  exact (h C).comp (J.isTorsionEquiv_ofId_of_isLocalRing hN C)

end Sequence

/-- Let `M` be the union of the subgroups generated by elements `γ m` of infinite order with
`N • γ (m + 1) = γ m`. The projection from a product with the spectrum of the group algebra of `M`
is an equivalence. -/
theorem isTorsionEquiv_includeLeft_addMonoidAlgebra {M : Type} [AddCommGroup M] {γ : ℕ → M}
    (hγ : ∀ m, N • γ (m + 1) = γ m) (h0 : ∀ (m : ℕ) (a : ℤ), a • γ m = 0 → a = 0)
    (hM : ∀ x : M, ∃ (m : ℕ) (a : ℤ), a • γ m = x) (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (includeLeft : A →ₐ[k] A ⊗[k] AddMonoidAlgebra k M) := by
  let φ : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainAlgHom k k (zmultiplesHom ℤ (N : ℤ))
  let β (m : ℕ) : k[T;T⁻¹] →ₐ[k] AddMonoidAlgebra k M :=
    AddMonoidAlgebra.mapDomainAlgHom k k (zmultiplesHom M (γ m))
  have hβ (m : ℕ) : (β (m + 1)).comp φ = β m := by
    rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
    congr 1
    ext
    simp [hγ]
  have hinj (m : ℕ) : Function.Injective (β m) :=
    AddMonoidAlgebra.mapDomain_injective fun a b (h : a • γ m = b • γ m) =>
      sub_eq_zero.1 (h0 m _ (by rw [sub_smul, h, sub_self]))
  refine J.isTorsionEquiv_includeLeft_of_sequence hN (φ := φ) ?_ hβ hinj
    (eq_top_iff.2 fun b _ => ?_) (AddMonoidAlgebra.lift k k M 1) A
  · rw [T_pow]
    exact AddMonoidAlgebra.mapDomain_single.trans (by simp [single_eq_C_mul_T])
  · induction b using AddMonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨m, a, rfl⟩ := hM x
      exact le_iSup (fun m => (β m).range) m ⟨T a, AddMonoidAlgebra.mapDomain_single⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul r x hx => exact Subalgebra.smul_mem _ (hx trivial) r

/-- The projection from a product with the spectrum of the group algebra of `ℤ[1/N]` is an
equivalence. -/
theorem isTorsionEquiv_includeLeft_away (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (S := A ⊗[k] AddMonoidAlgebra k (Localization.Away (N : ℤ)))
      includeLeft := by
  have hN0 : (N : ℤ) ≠ 0 := fun h => hN (by simp [Nat.cast_eq_zero.1 h])
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (N : ℤ))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hN0)
  let y : Localization.Away (N : ℤ) := IsLocalization.Away.invSelf (N : ℤ)
  have hy : (N : Localization.Away (N : ℤ)) * y = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ)
  have h (m : ℕ) : y ^ m * (N : Localization.Away (N : ℤ)) ^ m = 1 := by
    rw [← mul_pow, mul_comm, hy, one_pow]
  refine J.isTorsionEquiv_includeLeft_addMonoidAlgebra hN (γ := fun m => y ^ m) (fun m => ?_)
    (fun m a ha => hinj ?_) (fun x => ?_) A
  · rw [nsmul_eq_mul, pow_succ', ← mul_assoc, hy, one_mul]
  · rw [map_zero, eq_intCast, ← mul_one (a : Localization.Away (N : ℤ)), ← h m, ← mul_assoc,
      ← zsmul_eq_mul, ha, zero_mul]
  · obtain ⟨m, a, hx⟩ := IsLocalization.Away.surj (N : ℤ) x
    refine ⟨m, a, ?_⟩
    rw [eq_intCast, eq_intCast, Int.cast_natCast] at hx
    rw [zsmul_eq_mul, ← hx, mul_assoc, mul_comm _ (y ^ m), h, mul_one]

end UnitsResolution

end StatementNotions.EtaleCohomology
