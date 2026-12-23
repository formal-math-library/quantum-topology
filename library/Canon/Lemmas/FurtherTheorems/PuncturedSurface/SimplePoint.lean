/-
The centre and the Azumaya locus of an algebra that is finite and projective over a central domain.
-/
import Canon.Lemmas.Unicity.AzumayaLocus
import Canon.Lemmas.Unicity.Density

/-!
# Simple fibres of an algebra that is finite and projective over a central domain

Let `A` be an algebra over a domain `Z` that is a finitely generated projective module with an
injective structure map.  At a maximal ideal with algebraically closed residue field `A` is an
Azumaya algebra exactly when its fibre is a simple ring, and if there is such a point then `Z` is
the centre of `A`.

* `FurtherTheorems.PuncturedSurface.IsSimplePoint`: the fibre at a point is simple.
* `FurtherTheorems.PuncturedSurface.exists_algEquiv_center_of_isSimplePoint`: if one fibre is simple,
  the domain is the centre, and the Azumaya locus consists of the points with a simple fibre.
-/

open scoped TensorProduct

namespace FurtherTheorems.PuncturedSurface

section Retraction

variable {Z A : Type*} [CommRing Z] [Ring A] [Algebra Z A] [Module.Finite Z A]
  [Module.Projective Z A]

/-- The structure map of a faithful algebra that is a finitely generated projective module has a
linear retraction. -/
theorem exists_dual_apply_one (h : Function.Injective (algebraMap Z A)) :
    ∃ φ : A →ₗ[Z] Z, φ 1 = 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal
    (LinearMap.range (Module.Dual.eval Z A 1)) (by
      rw [Ideal.ne_top_iff_one]
      rintro ⟨φ, hφ⟩
      exact hcon φ hφ)
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective Z A)
  have h1 : (1 : A) ∈ n • (⊤ : Submodule Z A) := by
    have h2 : (1 : A) = Finsupp.linearCombination Z id (s 1) := (LinearMap.congr_fun hs 1).symm
    rw [h2, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem_smul
      (hle ⟨Finsupp.lapply p ∘ₗ s, rfl⟩) Submodule.mem_top
  have htop : (⊤ : Submodule Z A) ≤ n • ⊤ := fun a _ => by
    have h2 : LinearMap.mulLeft Z a 1 ∈ (n • (⊤ : Submodule Z A)).map (LinearMap.mulLeft Z a) :=
      Submodule.mem_map_of_mem h1
    rw [LinearMap.mulLeft_apply, mul_one, Submodule.map_smul''] at h2
    exact Submodule.smul_mono le_rfl le_top h2
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul n ⊤
    (Module.finite_def.1 inferInstance) htop
  have hr0 : r = 0 := h (by
    rw [map_zero, Algebra.algebraMap_eq_smul_one]
    exact hr' 1 Submodule.mem_top)
  rw [hr0, zero_sub, neg_mem_iff] at hr
  exact hn.ne_top ((Ideal.eq_top_iff_one n).2 hr)

/-- If a nonzero multiple of an element of the algebra lies in the domain, so does the element. -/
theorem mem_range_algebraMap_of_smul_mem [IsDomain Z] (h : Function.Injective (algebraMap Z A))
    {s : Z} (hs : s ≠ 0) {a : A} (ha : s • a ∈ Set.range (algebraMap Z A)) :
    a ∈ Set.range (algebraMap Z A) := by
  obtain ⟨φ, hφ⟩ := exists_dual_apply_one h
  obtain ⟨b, hb⟩ := ha
  refine ⟨φ a, smul_right_injective A hs ?_⟩
  have h1 := congrArg φ hb
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hφ, smul_eq_mul, mul_one,
    smul_eq_mul] at h1
  change s • algebraMap Z A (φ a) = s • a
  rw [← hb, h1, map_mul, Algebra.smul_def]

end Retraction

/-- The centre of an Azumaya algebra is the base ring. -/
theorem mem_range_algebraMap_of_isAzumaya {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [h : IsAzumaya R A] {c : A} (hc : ∀ a, c * a = a * c) : c ∈ Set.range (algebraMap R A) := by
  obtain ⟨φ, hφ⟩ := exists_dual_apply_one (FaithfulSMul.algebraMap_injective R A)
  obtain ⟨t, ht⟩ := h.bij.2 (φ.smulRight 1)
  have key : ∀ t : A ⊗[R] Aᵐᵒᵖ,
      AlgHom.mulLeftRight R A t c = c * AlgHom.mulLeftRight R A t 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply, ← hc a, mul_one, mul_assoc]
    | add u v hu hv => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv, mul_add]
  refine ⟨φ c, ?_⟩
  have h1 := key t
  rw [ht, LinearMap.smulRight_apply, LinearMap.smulRight_apply, hφ, one_smul, mul_one] at h1
  rw [Algebra.algebraMap_eq_smul_one, h1]

section Fibre

variable {Z A : Type*} [CommRing Z] [Ring A] [Algebra Z A] [Module.Finite Z A]
  [Module.Projective Z A]

/-- The localisation of a finite projective algebra at a prime with algebraically closed residue
field is an Azumaya algebra exactly when the fibre there is a simple ring. -/
theorem isAzumaya_atPrime_iff_isSimpleRing (p : Ideal Z) [p.IsPrime] [IsAlgClosed p.ResidueField] :
    IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] A) ↔
      IsSimpleRing (p.ResidueField ⊗[Z] A) := by
  refine ⟨IsAzumaya.isSimpleRing_residueField_tensorProduct_of_atPrime p A, fun h => ?_⟩
  obtain ⟨n, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed p.ResidueField
    (p.ResidueField ⊗[Z] A)
  have hfree : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] A) :=
    Module.free_of_flat_of_isLocalRing
  have hmat : IsAzumaya p.ResidueField (Matrix (Fin n) (Fin n) p.ResidueField) :=
    IsAzumaya.matrix _ _
  exact IsAzumaya.of_residueField_tensorProduct _ _
    (IsAzumaya.of_AlgEquiv _ _ _ ((IsAzumaya.residueFieldTensorAtPrimeEquiv p A).trans e).symm)

/-- If one fibre of a finite projective algebra over a domain is a simple ring, the domain is the
centre of the algebra. -/
theorem mem_range_algebraMap_of_isSimpleRing [IsDomain Z]
    (hinj : Function.Injective (algebraMap Z A)) (p : Ideal Z) [p.IsPrime]
    [IsAlgClosed p.ResidueField] (h : IsSimpleRing (p.ResidueField ⊗[Z] A)) {c : A}
    (hc : ∀ a, c * a = a * c) : c ∈ Set.range (algebraMap Z A) := by
  have hA := (isAzumaya_atPrime_iff_isSimpleRing (A := A) p).2 h
  have hc' : ∀ y : Localization.AtPrime p ⊗[Z] A, (1 ⊗ₜ c) * y = y * (1 ⊗ₜ c) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | tmul s a =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hc, one_mul,
        mul_one]
    | add u v hu hv => rw [mul_add, add_mul, hu, hv]
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_isAzumaya (R := Localization.AtPrime p) hc'
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj p.primeCompl r
  have hs : (s : Z) ≠ 0 := fun h0 => s.2 (h0 ▸ p.zero_mem)
  refine mem_range_algebraMap_of_smul_mem hinj hs ⟨b, ?_⟩
  apply Algebra.TensorProduct.includeRight_injective (R := Z) (A := Localization.AtPrime p) (B := A)
    (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)
  rw [map_smul, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    ← hr, Algebra.algebraMap_eq_smul_one b, TensorProduct.tmul_smul,
    ← Algebra.TensorProduct.one_def, Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply Z (Localization.AtPrime p),
    IsScalarTower.algebraMap_apply Z (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] A),
    mul_one, ← map_mul, mul_comm, hbs]

end Fibre

/-- A surjective ring homomorphism has a simple target exactly when its kernel is the greatest of
the proper two-sided ideals that contain it. -/
theorem isSimpleRing_iff_of_surjective {A B : Type*} [Ring A] [Ring B] (π : A →+* B)
    (hπ : Function.Surjective π) :
    IsSimpleRing B ↔ RingHom.ker π ≠ ⊤ ∧ ∀ J : Ideal A, J.IsTwoSided → RingHom.ker π ≤ J →
      J ≠ ⊤ → J ≤ RingHom.ker π := by
  constructor
  · intro h
    refine ⟨RingHom.ker_ne_top π, fun J _ hJ htop a ha => ?_⟩
    have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.2 htop
    let ρ : B →+* A ⧸ J := RingHom.liftOfSurjective π hπ
      ⟨Ideal.Quotient.mk J, fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 (hJ hb)⟩
    have hρ : ∀ b, ρ (π b) = Ideal.Quotient.mk J b := fun b =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ b
    rw [RingHom.mem_ker]
    apply ρ.injective
    rw [hρ, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  · rintro ⟨h1, h2⟩
    have : Nontrivial B := by
      refine ⟨⟨0, 1, fun h => h1 ?_⟩⟩
      rw [Ideal.eq_top_iff_one, RingHom.mem_ker, map_one, h]
    refine IsSimpleRing.of_eq_bot_or_eq_top fun T => ?_
    by_cases hT : T = ⊤
    · exact Or.inr hT
    refine Or.inl (le_antisymm (fun b hb => ?_) bot_le)
    obtain ⟨a, rfl⟩ := hπ b
    have h3 := h2 (T.comap π).asIdeal inferInstance
      (fun x hx => by
        rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, (RingHom.mem_ker).1 hx]
        exact T.zero_mem)
      (fun h => hT (by
        rw [Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h
        exact (T.one_mem_iff).1 h))
      (TwoSidedIdeal.mem_asIdeal.2 ((TwoSidedIdeal.mem_comap π).2 hb))
    rw [(RingHom.mem_ker).1 h3]
    exact TwoSidedIdeal.zero_mem _

section Quotient

variable {Z A : Type*} [CommRing Z] [Ring A] [Algebra Z A] (m : Ideal Z)

/-- The ideal that an ideal `m` of the base ring generates in an algebra `A` is `m • A`. -/
theorem mem_map_algebraMap_iff {a : A} :
    a ∈ m.map (algebraMap Z A) ↔ a ∈ m • (⊤ : Submodule Z A) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨z, hz, rfl⟩ := h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hz Submodule.mem_top
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a b _ hb =>
      have h2 : LinearMap.mulLeft Z a b ∈ (m • (⊤ : Submodule Z A)).map (LinearMap.mulLeft Z a) :=
        Submodule.mem_map_of_mem hb
      rw [LinearMap.mulLeft_apply, Submodule.map_smul''] at h2
      exact Submodule.smul_mono le_rfl le_top h2
  · intro h
    refine Submodule.smul_induction_on h (fun z hz a _ => ?_) fun a b ha hb => Ideal.add_mem _ ha hb
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hz)

/-- The kernel of the map of an algebra to its fibre at a maximal ideal `m` is generated by `m`. -/
theorem ker_includeRight_residueField [m.IsMaximal] :
    RingHom.ker (Algebra.TensorProduct.includeRight : A →ₐ[Z] m.ResidueField ⊗[Z] A) =
      m.map (algebraMap Z A) := by
  let σ : (Z ⧸ m) ≃ₐ[Z] m.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom Z (Z ⧸ m) m.ResidueField)
      m.bijective_algebraMap_quotient_residueField
  let τ : (Z ⧸ m) ⊗[Z] A ≃ₐ[Z] m.ResidueField ⊗[Z] A :=
    Algebra.TensorProduct.congr σ AlgEquiv.refl
  ext a
  have h1 : (1 : m.ResidueField) ⊗ₜ[Z] a = τ (1 ⊗ₜ a) := by
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  rw [RingHom.mem_ker, Algebra.TensorProduct.includeRight_apply, h1, map_eq_zero_iff τ τ.injective,
    mem_map_algebraMap_iff, ← map_eq_zero_iff (TensorProduct.quotTensorEquivQuotSMul A m)
      (LinearEquiv.injective _), ← map_one (Ideal.Quotient.mk m),
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero]

/-- The fibre of an algebra at a maximal ideal `m` is a simple ring exactly when the ideal generated
by `m` is the greatest of the proper two-sided ideals that contain it. -/
theorem isSimpleRing_residueField_tensor_iff [m.IsMaximal] :
    IsSimpleRing (m.ResidueField ⊗[Z] A) ↔
      m.map (algebraMap Z A) ≠ ⊤ ∧ ∀ J : Ideal A, J.IsTwoSided →
        m.map (algebraMap Z A) ≤ J → J ≠ ⊤ → J ≤ m.map (algebraMap Z A) := by
  rw [isSimpleRing_iff_of_surjective
    (Algebra.TensorProduct.includeRight : A →ₐ[Z] m.ResidueField ⊗[Z] A).toRingHom
    (TensorProduct.mk_surjective Z A m.ResidueField m.algebraMap_residueField_surjective)]
  rw [← ker_includeRight_residueField m]
  rfl

end Quotient

/-- The fibre of `f : Z →ₐ[K] A` at the point `x` of `Z` is simple: the ideal of `A` that the
functions vanishing at `x` generate is the greatest of the proper two-sided ideals that contain
these functions. -/
def IsSimplePoint {K Z A : Type*} [CommRing K] [CommRing Z] [Algebra K Z] [Ring A] [Algebra K A]
    (f : Z →ₐ[K] A) (x : Z →ₐ[K] K) : Prop :=
  (RingHom.ker x).map f ≠ ⊤ ∧ ∀ J : Ideal A, J.IsTwoSided → (∀ z, x z = 0 → f z ∈ J) → J ≠ ⊤ →
    J ≤ (RingHom.ker x).map f

/-- A fibre at a point of an affine variety is simple exactly when the base change of the algebra to
the residue field of the point is a simple ring. -/
theorem isSimplePoint_iff_isSimpleRing {K Z A : Type*} [Field K] [CommRing Z] [Algebra K Z] [Ring A]
    [Algebra K A] [Algebra Z A] [IsScalarTower K Z A] (x : Z →ₐ[K] K) (m : Ideal Z) [m.IsMaximal]
    (hm : RingHom.ker x = m) :
    IsSimplePoint (IsScalarTower.toAlgHom K Z A) x ↔ IsSimpleRing (m.ResidueField ⊗[Z] A) := by
  subst hm
  rw [isSimpleRing_residueField_tensor_iff]
  refine and_congr Iff.rfl (forall₂_congr fun J _ => ?_)
  rw [Ideal.map_le_iff_le_comap]
  rfl

section Center

variable {K Z A : Type*} [Field K] [IsAlgClosed K] [CommRing Z] [IsDomain Z] [Algebra K Z]
  [Algebra.FiniteType K Z] [Ring A] [Algebra K A] [Algebra Z A] [IsScalarTower K Z A]
  [Module.Finite Z A] [Module.Projective Z A]

/-- **The centre and the Azumaya locus of an algebra with a simple fibre.**  Let `A` be a finite
projective algebra over a domain `Z` of finite type over an algebraically closed field, with an
injective structure map.  If one fibre of `A` is simple, then `Z` is the centre of `A`, and the
Azumaya locus of `A` consists of the points with a simple fibre. -/
theorem exists_algEquiv_center_of_isSimplePoint (hinj : Function.Injective (algebraMap Z A))
    {x₀ : Z →ₐ[K] K} (h₀ : IsSimplePoint (IsScalarTower.toAlgHom K Z A) x₀) :
    ∃ F : Z ≃ₐ[K] Subalgebra.center K A, (∀ z, (F z : A) = algebraMap Z A z) ∧
      Module.Finite (Subalgebra.center K A) A ∧
      ∀ m : MaximalSpectrum (Subalgebra.center K A), ∃ x : Z →ₐ[K] K,
        (∀ z, F z ∈ m.asIdeal ↔ x z = 0) ∧
        (m ∈ Algebra.azumayaLocus K A ↔ IsSimplePoint (IsScalarTower.toAlgHom K Z A) x) := by
  have hmax : (RingHom.ker x₀).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x₀ fun c => ⟨algebraMap K Z c, x₀.commutes c⟩
  have hclosed := Unicity.isAlgClosed_residueField_of_finiteType K (RingHom.ker x₀)
  have hcenter : ∀ c : A, c ∈ Subalgebra.center K A → c ∈ Set.range (algebraMap Z A) := fun c hc =>
    mem_range_algebraMap_of_isSimpleRing hinj (RingHom.ker x₀)
      ((isSimplePoint_iff_isSimpleRing x₀ _ rfl).1 h₀) fun a =>
        (Subalgebra.mem_center_iff.1 hc a).symm
  let F : Z ≃ₐ[K] Subalgebra.center K A := AlgEquiv.ofBijective
    ((IsScalarTower.toAlgHom K Z A).codRestrict (Subalgebra.center K A) fun z =>
      Subalgebra.mem_center_iff.2 fun a => (Algebra.commutes z a).symm)
    ⟨fun z w h => hinj (congrArg Subtype.val h), fun c => by
      obtain ⟨z, hz⟩ := hcenter c c.2
      exact ⟨z, Subtype.ext hz⟩⟩
  have hF : ∀ z, (F z : A) = algebraMap Z A z := fun z => rfl
  let e : Z ≃+* Subring.center A := F.toRingEquiv
  have he : ∀ z, (e z : A) = algebraMap Z A z := fun z => rfl
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : Z →+* Subring.center A) (e.symm : Subring.center A →+* Z)
  let ι : A ≃ₛₗ[(e : Z →+* Subring.center A)] A :=
    { AddEquiv.refl A with
      map_smul' := fun z a => by
        change z • a = (e z : A) * a
        rw [he, Algebra.smul_def] }
  have hproj : Module.Projective (Subring.center A) A := Module.Projective.of_equiv ι
  have hfin : Module.Finite (Subring.center A) A :=
    Module.Finite.of_surjective ι.toLinearMap ι.surjective
  have hdom : IsDomain (Subring.center A) := e.symm.injective.isDomain (e.symm : _ →+* Z)
  have hft : Algebra.FiniteType K (Subalgebra.center K A) :=
    Algebra.FiniteType.equiv inferInstance F
  refine ⟨F, hF, Module.Finite.subalgebraCenter_of_subringCenter K A, fun m => ?_⟩
  have hm := m.isMaximal
  have hn : (m.asIdeal.comap F).IsMaximal := Ideal.comap_isMaximal_of_surjective F F.surjective
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_ker_eq (k := K) (m.asIdeal.comap F)
  have hxm : ∀ z, F z ∈ m.asIdeal ↔ x z = 0 := fun z => by
    rw [← RingHom.mem_ker, hx, Ideal.mem_comap]
  refine ⟨x, hxm, ?_⟩
  have hm' : IsAlgClosed m.asIdeal.ResidueField :=
    Unicity.isAlgClosed_residueField_of_finiteType K m.asIdeal
  have key : ∀ m : MaximalSpectrum (Subring.center A), IsAlgClosed m.asIdeal.ResidueField →
      (∀ z, e z ∈ m.asIdeal ↔ x z = 0) → (m ∈ RingHom.azumayaLocus (Subring.center A).subtype ↔
        IsSimplePoint (IsScalarTower.toAlgHom K Z A) x) := by
    intro m hm hxm
    have hmax := m.isMaximal
    rw [Unicity.mem_azumayaLocus_iff_isAzumaya_atPrime, isAzumaya_atPrime_iff_isSimpleRing,
      isSimpleRing_residueField_tensor_iff]
    have hmap : m.asIdeal.map (algebraMap (Subring.center A) A) =
        (RingHom.ker x).map (IsScalarTower.toAlgHom K Z A) := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
        (Ideal.map_le_iff_le_comap.2 fun z hz => ?_)
      · obtain ⟨z, rfl⟩ := e.surjective c
        exact Ideal.mem_map_of_mem (IsScalarTower.toAlgHom K Z A) ((hxm z).1 hc)
      · exact Ideal.mem_map_of_mem (algebraMap (Subring.center A) A) ((hxm z).2 hz)
    rw [hmap]
    refine and_congr Iff.rfl (forall₂_congr fun J _ => ?_)
    rw [Ideal.map_le_iff_le_comap]
    rfl
  exact key m hm' hxm

end Center

end FurtherTheorems.PuncturedSurface
