import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Images

/-!
# Quotients with scalars extended

## Main results

* `LanglandsStatement.RelativeDet.isExtendedQuotient_of_quotientEquiv`
* `LanglandsStatement.RelativeDet.isExtendedQuotient_of_extends`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

section Equiv

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N P : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] [AddCommGroup P]
  [Module B P] [Module R P] [IsScalarTower R B P]

/-- A surjection for which one lattice is the preimage of another identifies the quotients. -/
theorem exists_quotientEquiv {π : P →ₗ[R] N} (hπ : Function.Surjective π) {K : Submodule B P}
    {L : Submodule A N} (h : ∀ v, v ∈ K ↔ π v ∈ L) :
    ∃ e : (P ⧸ K) ≃ₗ[R] N ⧸ L, ∀ v, e (K.mkQ v) = L.mkQ (π v) := by
  let q : P →ₗ[R] N ⧸ L := L.mkQ.restrictScalars R ∘ₗ π
  have hq : K.restrictScalars R = LinearMap.ker q := by
    ext v
    exact (h v).trans (Submodule.Quotient.mk_eq_zero L).symm
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv R K).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hq ≪≫ₗ
    q.quotKerEquivOfSurjective (L.mkQ_surjective.comp hπ), fun v => rfl⟩

theorem isExtendedQuotient_of_quotientEquiv {π : P →ₗ[R] N} {K : Submodule B P} {L : Submodule A N}
    (e : (P ⧸ K) ≃ₗ[R] N ⧸ L) (h : ∀ v, e (K.mkQ v) = L.mkQ (π v)) : IsExtendedQuotient π K L :=
  ⟨e.toLinearMap, h, IsBaseChange.ofEquiv e⟩

end Equiv

section Extension

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'} {A A' : Type u} [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] {N N' : Type u} [AddCommGroup N] [Module A N]
  [Module R N] [IsScalarTower R A N] [AddCommGroup N'] [Module A' N'] [Module R' N']
  [IsScalarTower R' A' N']

/-- A quotient is an extension of scalars if semilinear maps extend. -/
theorem isExtendedQuotient_of_extends {f : N →ₛₗ[σ] N'} {L : Submodule A N} {L' : Submodule A' N'}
    (hf : ∀ v ∈ L, f v ∈ L')
    (hspan : Submodule.span R' (Set.range f) ⊔ L'.restrictScalars R' = ⊤)
    (H : ∀ (Q : Type u) [AddCommMonoid Q] [Module R' Q] (h : N →ₛₗ[σ] Q), (∀ v ∈ L, h v = 0) →
      ∃ h' : N' →ₗ[R'] Q, (∀ v ∈ L', h' v = 0) ∧ ∀ v, h' (f v) = h v) :
    IsExtendedQuotient f L L' := by
  let _ : Algebra R R' := σ.toAlgebra
  let _ : Module R (N' ⧸ L') := Module.compHom _ σ
  have _ : IsScalarTower R R' (N' ⧸ L') := ⟨fun r s v => mul_smul (σ r) s v⟩
  let q : N →ₗ[R] N' ⧸ L' :=
    { toFun := fun v => L'.mkQ (f v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun r v => by rw [map_smulₛₗ]; rfl }
  let g : (N ⧸ L) →ₗ[R] N' ⧸ L' :=
    Submodule.liftQ (L.restrictScalars R) q (fun v hv =>
      (Submodule.Quotient.mk_eq_zero _).2 (hf v hv)) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R L).symm.toLinearMap
  refine ⟨g, fun v => rfl, IsBaseChange.of_lift_unique _ fun Q _ _ _ _ h => ?_⟩
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R'
  have hs (r : R) (x : Q) : σ r • x = r • x := algebraMap_smul R' r x
  obtain ⟨h', h0, hh⟩ := H Q
    { toFun := fun v => h (L.mkQ v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' :=
        fun r v => (congrArg h rfl).trans ((map_smul h r (L.mkQ v)).trans (hs r _).symm) }
    fun v hv => (congrArg h ((Submodule.Quotient.mk_eq_zero L).2 hv)).trans (map_zero h)
  let g' : (N' ⧸ L') →ₗ[R'] Q :=
    Submodule.liftQ (L'.restrictScalars R') h' (fun v hv => h0 v hv) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R' L').symm.toLinearMap
  refine ⟨g', LinearMap.ext fun v => ?_, fun k hk => LinearMap.ext fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := L.mkQ_surjective v
    exact hh v
  · obtain ⟨v, rfl⟩ := L'.mkQ_surjective v
    have : (⊤ : Submodule R' N') ≤
        LinearMap.eqLocus (k ∘ₗ L'.mkQ.restrictScalars R') (g' ∘ₗ L'.mkQ.restrictScalars R') := by
      rw [← hspan]
      refine sup_le (Submodule.span_le.2 ?_) fun v hv => ?_
      · rintro _ ⟨v, rfl⟩
        exact (LinearMap.congr_fun hk (L.mkQ v)).trans (hh v).symm
      · have h : L'.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero L').2 hv
        exact (congrArg k h).trans
          ((map_zero k).trans ((map_zero g').symm.trans (congrArg g' h).symm))
    exact this (Submodule.mem_top (x := v))

theorem IsExtendedQuotient.finite_projective {f : N →ₛₗ[σ] N'} {L : Submodule A N}
    {L' : Submodule A' N'} (h : IsExtendedQuotient f L L') (hL : Module.Finite R (N ⧸ L))
    (hL' : Module.Projective R (N ⧸ L)) :
    Module.Finite R' (N' ⧸ L') ∧ Module.Projective R' (N' ⧸ L') := by
  let _ := σ.toAlgebra
  obtain ⟨-, Λ, -, hΛ, -⟩ := h.exists_map
  exact ⟨.equiv (.ofBijective Λ hΛ), .of_equiv (.ofBijective Λ hΛ)⟩

end Extension

end LanglandsStatement.RelativeDet
