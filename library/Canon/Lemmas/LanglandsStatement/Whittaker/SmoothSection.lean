import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothRetraction

/-!
# Retractions of smooth algebras are smooth along the section

Let `U` be a smooth algebra over `k` with a retraction to a subalgebra `C` of finite type. Then `U`
is smooth over `C` near the section: after one inverts an element that is `1` on it. So a smooth
algebra is a retract of a smooth algebra over it that has coordinates.

## Main results

* `Algebra.Smooth.exists_smooth_away_of_retraction`
* `DerivedGeometry.exists_coordinateSystem_smooth_retraction`
-/

noncomputable section

universe u

open KaehlerDifferential TensorProduct

namespace Algebra

/-- An algebra that is formally smooth over `k` is so over `C` if the map of differentials has a
retraction. -/
theorem FormallySmooth.of_leftInverse_mapBaseChange {k C T : Type u} [CommRing k] [CommRing C]
    [CommRing T] [Algebra k C] [Algebra k T] [Algebra C T] [IsScalarTower k C T]
    [FormallySmooth k T] (σ : Ω[T⁄k] →ₗ[T] T ⊗[C] Ω[C⁄k])
    (hσ : σ ∘ₗ mapBaseChange k C T = LinearMap.id) : FormallySmooth C T := by
  have hσ' (x) : σ (mapBaseChange k C T x) = x := LinearMap.congr_fun hσ x
  refine ⟨?_, subsingleton_of_forall_eq 0 fun c => ?_⟩
  · let π := KaehlerDifferential.map k C T T
    have hker : LinearMap.ker π ≤ LinearMap.ker (LinearMap.id - mapBaseChange k C T ∘ₗ σ) := by
      intro x hx
      obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map k C T x).1 hx
      simp [hσ']
    obtain ⟨s, hs⟩ : ∃ s : Ω[T⁄C] →ₗ[T] Ω[T⁄k], ∀ x, s (π x) = x - mapBaseChange k C T (σ x) :=
      ⟨(LinearMap.ker π).liftQ _ hker ∘ₗ
        (π.quotKerEquivOfSurjective (map_surjective k C T)).symm.toLinearMap, fun x => by
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
            show π x = π.quotKerEquivOfSurjective (map_surjective k C T) (Submodule.Quotient.mk x)
              from rfl, LinearEquiv.symm_apply_apply]
          rfl⟩
    refine .of_split s π (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := map_surjective k C T x
    have h0 := (exact_mapBaseChange_map k C T).apply_apply_eq_zero (σ x)
    show π (s (π x)) = π x
    rw [hs, map_sub, h0, sub_zero]
  · have hδ : H1Cotangent.δ k C T c = 0 := by
      rw [← hσ' (H1Cotangent.δ k C T c),
        (H1Cotangent.exact_δ_mapBaseChange k C T).apply_apply_eq_zero c, map_zero]
    obtain ⟨c', rfl⟩ := (H1Cotangent.exact_map_δ k C T c).1 hδ
    rw [Subsingleton.elim c' 0, map_zero]

/-- **A retraction of a smooth algebra is smooth near the section.** -/
theorem Smooth.exists_smooth_away_of_retraction (k : Type u) {C U : Type u} [CommRing k]
    [CommRing C] [CommRing U] [Algebra k C] [Algebra k U] [Algebra C U] [IsScalarTower k C U]
    [FiniteType k C] [Smooth k U] (r : U →ₐ[C] C) :
    ∃ a : U, r a = 1 ∧ Smooth C (Localization.Away a) := by
  let P := U ⊗[C] Ω[C⁄k]
  let φ : P →ₗ[U] Ω[U⁄k] := mapBaseChange k C U
  let _ : Algebra U C := r.toRingHom.toAlgebra
  have hr (c : C) : r (algebraMap C U c) = c := r.commutes c
  have : IsScalarTower k U C := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = r (algebraMap k U x)
    rw [IsScalarTower.algebraMap_apply k C U, hr]
  let ρ : Ω[U⁄k] →ₗ[U] Ω[C⁄k] := KaehlerDifferential.map k k U C
  have hU (u : U) (ω : Ω[C⁄k]) : u • ω = r u • ω := (algebraMap_smul C u ω).symm
  have hq (ω : Ω[C⁄k]) : ρ (φ (1 ⊗ₜ ω)) = ω := by
    have hω : ω ∈ Submodule.span C (Set.range (D k C)) := by simp [span_range_derivation]
    induction hω using Submodule.span_induction with
    | mem ω h =>
      obtain ⟨c, rfl⟩ := h
      have h : φ (1 ⊗ₜ D k C c) = D k U (algebraMap C U c) :=
        (mapBaseChange_tmul k C U 1 _).trans ((one_smul _ _).trans (map_D k k C U c))
      rw [h]
      exact (map_D k k U C _).trans (congrArg (D k C) (hr c))
    | zero => simp
    | add x y _ _ hx hy => rw [tmul_add, map_add, map_add, hx, hy]
    | smul c x _ hx =>
      rw [tmul_smul, ← algebraMap_smul U c, map_smul, map_smul, hx, hU, hr]
  -- the differentials of `U` map to `P`, up to functions that vanish on the section
  obtain ⟨ρ', hρ'⟩ := Module.projective_lifting_property (ρ ∘ₗ φ) ρ fun ω => ⟨_, hq ω⟩
  have hρ (x) : ρ (φ (ρ' x)) = ρ x := LinearMap.congr_fun hρ' x
  let I := RingHom.ker r
  have hI (p : P) : p - 1 ⊗ₜ ρ (φ p) ∈ I • (⊤ : Submodule U P) := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, tmul_add, add_sub_add_comm]
      exact add_mem hx hy
    | tmul u ω =>
      have h : u ⊗ₜ[C] ω - 1 ⊗ₜ ρ (φ (u ⊗ₜ ω)) = (u - algebraMap C U (r u)) • (1 ⊗ₜ[C] ω) := by
        have h1 : u ⊗ₜ[C] ω = u • (1 ⊗ₜ[C] ω) := by rw [smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul, hq, hU, tmul_smul, ← algebraMap_smul U (r u)]
        exact (sub_smul u _ (1 ⊗ₜ[C] ω : P)).symm
      rw [h]
      exact Submodule.smul_mem_smul (by simp [I, RingHom.mem_ker, hr]) Submodule.mem_top
  let ψ := ρ' ∘ₗ φ
  have htop : LinearMap.range ψ ⊔ I • (⊤ : Submodule U P) = ⊤ := by
    refine top_unique fun p _ => ?_
    have h : p - ψ p ∈ I • (⊤ : Submodule U P) := by
      have h := hI (p - ψ p)
      rwa [map_sub, map_sub, show ρ (φ (ψ p)) = ρ (φ p) from hρ _, sub_self, tmul_zero,
        sub_zero] at h
    exact sub_add_cancel p (ψ p) ▸ add_mem (Submodule.mem_sup_right h)
      (Submodule.mem_sup_left ⟨p, rfl⟩)
  obtain ⟨a, ha, haψ⟩ : ∃ a, r a = 1 ∧ ∀ p, a • p ∈ LinearMap.range ψ := by
    have hle : (⊤ : Submodule U (P ⧸ LinearMap.range ψ)) ≤ I • ⊤ := by
      conv_lhs => rw [← (LinearMap.range ψ).range_mkQ, LinearMap.range_eq_map, ← htop]
      rw [Submodule.map_sup, Submodule.map_smul'', Submodule.mkQ_map_self, bot_sup_eq]
      exact Submodule.smul_mono le_rfl le_top
    obtain ⟨a, ha, haM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
      Module.Finite.fg_top hle
    refine ⟨a, by simpa [I, sub_eq_zero] using ha, fun ω => ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact haM _ Submodule.mem_top
  refine ⟨a, ha, ?_⟩
  let T := Localization.Away a
  have : Etale U T := Etale.of_isLocalizationAway a
  have : Smooth k T := Smooth.comp k U T
  have : FinitePresentation C U := .of_restrict_scalars_finitePresentation k C U
  have : FinitePresentation U T := IsLocalization.Away.finitePresentation a
  have hB : IsBaseChange T (KaehlerDifferential.map k k U T) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k U T
  let ι : P →ₗ[U] T ⊗[C] Ω[C⁄k] :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap U T) LinearMap.id
  let Λ : Ω[T⁄k] →ₗ[T] T ⊗[C] Ω[C⁄k] := hB.lift (ι ∘ₗ ρ')
  have hΛ (p : P) : Λ (mapBaseChange k C T (ι p)) = ι (ψ p) := by
    have h : mapBaseChange k C T (ι p) = KaehlerDifferential.map k k U T (φ p) := by
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u ω =>
        have h (u : U) : (algebraMap U T u) • KaehlerDifferential.map k k C T ω =
            KaehlerDifferential.map k k U T (u • KaehlerDifferential.map k k C U ω) := by
          have h : KaehlerDifferential.map k k C T =
              (KaehlerDifferential.map k k U T).restrictScalars C ∘ₗ
                KaehlerDifferential.map k k C U :=
            Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun c => by
              simp [← IsScalarTower.algebraMap_apply])
          rw [map_smul, algebraMap_smul, h]
          rfl
        exact (mapBaseChange_tmul k C T _ _).trans
          ((h u).trans (congrArg _ (mapBaseChange_tmul k C U u ω).symm))
    rw [h]
    exact hB.lift_eq _ _
  have hsurj : Function.Surjective (Λ ∘ₗ mapBaseChange k C T) := by
    refine LinearMap.range_eq_top.1 (top_unique fun x _ => ?_)
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul t ω =>
      obtain ⟨p, hp⟩ := haψ (1 ⊗ₜ ω)
      obtain ⟨b, hb⟩ := (IsLocalization.Away.algebraMap_isUnit (S := T) a).exists_left_inv
      refine ⟨(t * b) • ι p, ?_⟩
      have h1 : ι (1 ⊗ₜ ω) = (1 : T) ⊗ₜ[C] ω :=
        congrArg (· ⊗ₜ[C] ω) (map_one (algebraMap U T))
      rw [map_smul, LinearMap.comp_apply, hΛ, hp, map_smul, h1, ← algebraMap_smul T a, smul_smul,
        mul_assoc, hb, mul_one, smul_tmul', smul_eq_mul, mul_one]
  let e := LinearEquiv.ofBijective _ (OrzechProperty.bijective_of_surjective_endomorphism _ hsurj)
  have := FormallySmooth.of_leftInverse_mapBaseChange (e.symm.toLinearMap ∘ₗ Λ)
    (LinearMap.ext fun x => e.symm_apply_apply x)
  exact ⟨this, .trans C U T⟩

end Algebra

namespace DerivedGeometry

/-- **A smooth algebra is a retract of a smooth algebra over it that has coordinates.** -/
theorem exists_coordinateSystem_smooth_retraction (k C : Type u) [CommRing k] [CommRing C]
    [Algebra k C] [Algebra.Smooth k C] :
    ∃ (N : ℕ) (U : Type u) (_ : CommRing U) (_ : Algebra k U) (_ : Algebra.Smooth k U)
      (i : C →ₐ[k] U) (r : U →ₐ[k] C), i.toRingHom.Smooth ∧ r.comp i = AlgHom.id k C ∧
        Nonempty (CoordinateSystem k U (Fin N)) := by
  obtain ⟨N, U, _, _, _, i, r, hir, ⟨c⟩⟩ := exists_coordinateSystem_retraction k C
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k C U := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let r' : U →ₐ[C] C := { r with commutes' := DFunLike.congr_fun hir }
  obtain ⟨a, ha, h⟩ := Algebra.Smooth.exists_smooth_away_of_retraction k r'
  have : Algebra.Etale U (Localization.Away a) := .of_isLocalizationAway a
  have ha : IsUnit (r a) := ⟨1, ha.symm⟩
  exact ⟨N, Localization.Away a, inferInstance, inferInstance, .comp k U _,
    (IsScalarTower.toAlgHom k U _).comp i,
    IsLocalization.Away.liftAlgHom a (f := r) ha,
    (RingHom.smooth_algebraMap (R := C) (S := Localization.Away a)).2 h,
    AlgHom.ext fun x => (IsLocalization.Away.lift_eq a ha _).trans (DFunLike.congr_fun hir x),
    ⟨c.ofFormallyEtale _⟩⟩

end DerivedGeometry

end
