import Canon.Lemmas.AffineGroup.Torsor.Basic
import Canon.Lemmas.LanglandsStatement.Hecke.GlueFlat
import Canon.Lemmas.LanglandsStatement.Hecke.GlueModules
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal

/-!
# Gluing torsors over a completion and the complement of the divisor

Let `T` have the quotients of `S` by the powers of a regular `f`, and `S'` be `S` with `f`
inverted. A comodule algebra over `S` on which `f` is regular is a torsor as soon as its
localisation is one over `S'` and its base change is one over `T`. With the gluing of modules this
gives a torsor for every pair of torsors off the graphs and on the disc that agree on the
punctured disc.

## Main result

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.isTorsor`
-/

open TensorProduct

namespace BeilinsonDrinfeldGrassmannian

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {f : S}

/-- The retraction to the quotient by `f` is a map of algebras. -/
theorem IsPowerCompletion.nonempty_algHom_retraction (hT : IsPowerCompletion f T) :
    Nonempty (T →ₐ[S] S ⧸ Ideal.span {f}) := by
  obtain ⟨π, hπ⟩ : ∃ π : T →ₗ[S] S ⧸ Ideal.span {f},
      ∀ s, π (algebraMap S T s) = Ideal.Quotient.mk _ s := by
    have h := hT.exists_retraction 1
    rw [pow_one] at h
    exact h
  have key : ∀ t, ∃ s, π t = Ideal.Quotient.mk _ s ∧
      ∃ c, c * algebraMap S T f = t - algebraMap S T s := by
    intro t
    obtain ⟨s, hs⟩ := hT.surjective 1 t
    rw [pow_one] at hs
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hs
    refine ⟨s, ?_, c, hc⟩
    rw [← hπ s, ← sub_eq_zero, ← map_sub, ← hc, mul_comm, ← Algebra.smul_def, map_smul,
      Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), zero_mul]
  have h1 : π 1 = 1 := by rw [← map_one (algebraMap S T), hπ, map_one]
  have hmul : ∀ a b, π (a * b) = π a * π b := by
    intro a b
    obtain ⟨s, hs, c, hc⟩ := key a
    rw [hs, eq_add_of_sub_eq' hc.symm, add_mul, map_add, ← Algebra.smul_def, map_smul,
      show c * algebraMap S T f * b = f • (c * b) by rw [Algebra.smul_def]; ring, map_smul,
      Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), zero_mul, add_zero]
  exact ⟨AlgHom.ofLinearMap π h1 hmul⟩

section

variable {X Y : Type*} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- A map of modules on which `f` is regular is bijective if it is so after inverting `f` and
over `T`. -/
theorem IsPowerCompletion.bijective_of_localisation (hT : IsPowerCompletion f T)
    (S' : Type*) [CommRing S'] [Algebra S S'] [IsLocalization.Away f S'] (hX : IsSMulRegular X f)
    (hY : IsSMulRegular Y f) (φ : X →ₗ[S] Y) (hφ : Function.Bijective (φ.lTensor S'))
    (hφT : Function.Bijective (φ.lTensor T)) : Function.Bijective φ := by
  have hloc : ∀ (Z : Type _) [AddCommGroup Z] [Module S Z],
      IsLocalizedModule (Submonoid.powers f) (TensorProduct.mk S S' Z 1) := fun Z _ _ =>
    inferInstance
  have := hloc
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers f)
      (TensorProduct.mk S S' X 1)).1 (hφ.1 (show φ.lTensor S' (1 ⊗ₜ a) = φ.lTensor S' (1 ⊗ₜ b) by
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hab]))
    exact hX.pow e he
  · obtain ⟨z, hz⟩ := hφ.2 (1 ⊗ₜ y)
    obtain ⟨⟨x, ⟨_, e, rfl⟩⟩, hx⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (TensorProduct.mk S S' X 1) z
    have h1 : (1 : S') ⊗ₜ[S] φ x = (1 : S') ⊗ₜ[S] (f ^ e • y) := by
      rw [tmul_smul, ← hz, ← map_smul, ← LinearMap.lTensor_tmul]
      exact congrArg (φ.lTensor S') hx.symm
    obtain ⟨⟨_, c, rfl⟩, hc⟩ :=
      (IsLocalizedModule.eq_iff_exists (Submonoid.powers f) (TensorProduct.mk S S' Y 1)).1 h1
    replace hc : φ x = f ^ e • y := hY.pow c hc
    obtain ⟨w, hw⟩ := hφT.2 (1 ⊗ₜ y)
    have hxw : f ^ e • w = (1 : T) ⊗ₜ[S] x := hφT.1 <| by
      rw [map_smul, hw, LinearMap.lTensor_tmul, hc, tmul_smul]
    obtain ⟨x', hx'⟩ := hT.exists_smul_eq_of_tensor hxw
    exact ⟨x', hY.pow e (by show f ^ e • φ x' = f ^ e • y; rw [← map_smul, hx', hc])⟩

end

open RightComodule RightComodule.IsAlgebraCoaction

variable {k H A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Algebra k S]
  [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) (hPS : P.IsInvariantOver S)

/-- If an equivariant map exhibits a base change and the target is a torsor, then the shear map
becomes bijective after the base change. -/
theorem bijective_lTensor_relShear {U N : Type*} [CommRing U] [Algebra k U] [Algebra S U]
    [IsScalarTower k S U] [CommRing N] [Algebra k N] [Algebra S N] [Algebra U N]
    [IsScalarTower k U N] [IsScalarTower S U N] [IsScalarTower k S N] {Q : RightComodule k H N}
    {hQ : Q.IsAlgebraCoaction} (hQT : hQ.IsTorsor U) (q : A →ₐ[S] N)
    (hq : P.IsEquivariant Q (q.restrictScalars k).toLinearMap)
    (hbij : Function.Bijective (q.toLinearMap.liftBaseChange U)) :
    Function.Bijective ((hP.relShear hPS).toLinearMap.lTensor U) := by
  let ψ : U ⊗[S] A ≃ₗ[U] N := LinearEquiv.ofBijective _ hbij
  let eX : U ⊗[S] (A ⊗[S] A) ≃ₗ[U] N ⊗[U] N :=
    (AlgebraTensorModule.distribBaseChange S U A A).trans (TensorProduct.congr ψ ψ)
  let eY : U ⊗[S] (A ⊗[k] H) ≃ₗ[U] N ⊗[k] H :=
    (AlgebraTensorModule.assoc k S U U A H).symm.trans
      (AlgebraTensorModule.congr ψ (LinearEquiv.refl k H))
  have hψ : ∀ (u : U) (a : A), ψ (u ⊗ₜ a) = u • q a := fun u a => rfl
  have heY : ∀ (u : U) (z : A ⊗[k] H), eY (u ⊗ₜ z) =
      u • Algebra.TensorProduct.map (q.restrictScalars k) (AlgHom.id k H) z := by
    intro u z
    induction z with
    | zero => simp
    | tmul a h => simp [eY, hψ, TensorProduct.smul_tmul']
    | add y z hy hz => rw [tmul_add, map_add, hy, hz, map_add, smul_add]
  have hsq : eY.toLinearMap ∘ₗ (hP.relShear hPS).toLinearMap.baseChange U =
      (hQ.relShear hQT.isInvariantOver).toLinearMap ∘ₗ eX.toLinearMap := by
    refine AlgebraTensorModule.curry_injective (LinearMap.ext fun u => TensorProduct.ext' fun a b => ?_)
    have hq' : Algebra.TensorProduct.map (q.restrictScalars k) (AlgHom.id k H) (P.coact b) =
        Q.coact (q b) := by
      refine Eq.trans ?_ (LinearMap.congr_fun hq b)
      exact DFunLike.congr_fun (f := ((Algebra.TensorProduct.map (q.restrictScalars k)
        (AlgHom.id k H)).toLinearMap)) (TensorProduct.ext' fun x y => rfl) (P.coact b)
    show eY (u ⊗ₜ hP.relShear hPS (a ⊗ₜ b)) =
      hQ.relShear hQT.isInvariantOver (eX (u ⊗ₜ (a ⊗ₜ b)))
    have hX : eX (u ⊗ₜ (a ⊗ₜ b)) = (u • q a) ⊗ₜ q b := by simp [eX, hψ]
    rw [hX, relShear_tmul, relShear_tmul, heY, map_mul, hq', ← smul_tmul', smul_mul_assoc]
    simp
  have hb : Function.Bijective (eY.toLinearMap ∘ₗ (hP.relShear hPS).toLinearMap.baseChange U) := by
    rw [hsq]
    exact hQT.bijective_relShear.comp eX.bijective
  refine (Function.Bijective.of_comp_iff' eY.bijective _).1 ?_
  exact hb

omit [Algebra k S] [IsScalarTower k S A] [Algebra k A] in
/-- An ideal whose image in a faithfully flat base change is proper does not generate. -/
theorem smul_top_ne_top_of_baseChange {U N : Type*} [CommRing U] [Algebra S U] [CommRing N]
    [Algebra S N] [Algebra U N] [IsScalarTower S U N] [Module.FaithfullyFlat U N] (q : A →ₐ[S] N)
    (hbij : Function.Bijective (q.toLinearMap.liftBaseChange U)) {m : Ideal S}
    (hm : m.map (algebraMap S U) ≠ ⊤) : m • (⊤ : Submodule S A) ≠ ⊤ := by
  obtain ⟨n, hn, hmn⟩ := Ideal.exists_le_maximal _ hm
  intro h
  refine Module.FaithfullyFlat.submodule_ne_top (M := N) hn (Submodule.eq_top_iff'.2 fun y => ?_)
  obtain ⟨z, rfl⟩ := hbij.2 y
  induction z with
  | zero => simp
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | tmul u a =>
    rw [LinearMap.liftBaseChange_tmul]
    refine Submodule.smul_mem _ u ?_
    have ha : a ∈ m • (⊤ : Submodule S A) := by rw [h]; exact Submodule.mem_top
    refine Submodule.smul_induction_on ha (fun r hr x _ => ?_) fun x y hx hy => ?_
    · rw [map_smul, ← algebraMap_smul U r]
      exact Submodule.smul_mem_smul (hmn (Ideal.mem_map_of_mem _ hr)) Submodule.mem_top
    · rw [map_add]
      exact add_mem hx hy

/-- A comodule algebra on which `f` is regular, with localisation and base change torsors, is a
torsor. -/
theorem IsPowerCompletion.isTorsor (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f)
    [Module.Flat k H] (hPS : P.IsInvariantOver S) (hA : IsSMulRegular A f) [Algebra k T] [IsScalarTower k S T]
    {S' C : Type*} [CommRing S'] [Algebra k S'] [Algebra S S'] [IsScalarTower k S S']
    [IsLocalization.Away f S'] [CommRing C] [Algebra k C] [Algebra S C] [Algebra S' C]
    [IsScalarTower k S' C] [IsScalarTower S S' C] [IsScalarTower k S C] {R : RightComodule k H C}
    {hR : R.IsAlgebraCoaction} (hRT : hR.IsTorsor S') (q' : A →ₐ[S] C)
    (hq' : P.IsEquivariant R (q'.restrictScalars k).toLinearMap)
    (hbij' : Function.Bijective (q'.toLinearMap.liftBaseChange S'))
    {N : Type*} [CommRing N] [Algebra k N] [Algebra S N] [Algebra T N] [IsScalarTower k T N]
    [IsScalarTower S T N] [IsScalarTower k S N] {Q : RightComodule k H N}
    {hQ : Q.IsAlgebraCoaction} (hQT : hQ.IsTorsor T) (q : A →ₐ[S] N)
    (hq : P.IsEquivariant Q (q.restrictScalars k).toLinearMap)
    (hbij : Function.Bijective (q.toLinearMap.liftBaseChange T)) : hP.IsTorsor S := by
  have := hRT.faithfullyFlat
  have := hQT.faithfullyFlat
  obtain ⟨π⟩ := hT.nonempty_algHom_retraction
  have : IsLocalizedModule (Submonoid.powers f) q'.toLinearMap := by
    rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S']
    exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hbij') fun a => by simp
  have : Module.Flat S S' := IsLocalization.flat S' (Submonoid.powers f)
  have : Module.Flat S C := Module.Flat.trans S S' C
  have : Module.Flat (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⊗[S] A) := by
    let _ : Algebra T (S ⧸ Ideal.span {f}) := π.toRingHom.toAlgebra
    have : IsScalarTower S T (S ⧸ Ideal.span {f}) :=
      .of_algebraMap_eq fun s => (π.commutes s).symm
    have : SMulCommClass T (S ⧸ Ideal.span {f}) (S ⧸ Ideal.span {f}) := inferInstance
    exact .of_linearEquiv ((AlgebraTensorModule.congr (LinearEquiv.refl _ _)
      (LinearEquiv.ofBijective _ hbij).symm).trans
        (AlgebraTensorModule.cancelBaseChange S T (S ⧸ Ideal.span {f}) _ A)).symm
  have hf' : IsRegular f := Commute.isRegular_iff (Commute.all f) |>.2 hf
  have : Module.Flat S A := Module.Flat.of_isLocalizedModule_of_quotient hf hA q'.toLinearMap
  refine ⟨hPS, { submodule_ne_top := fun m hm => ?_ }, ?_⟩
  · by_cases hfm : f ∈ m
    · refine smul_top_ne_top_of_baseChange q hbij fun h => hm.ne_top ?_
      have h1 := congrArg (Ideal.map π.toRingHom) h
      rw [Ideal.map_map, show π.toRingHom.comp (algebraMap S T) = Ideal.Quotient.mk _ from
        RingHom.ext π.commutes, Ideal.map_top] at h1
      have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {f}))) h1
      rwa [Ideal.comap_top, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 ((Ideal.span_le).2 (by
          simpa using hfm))] at h2
    · refine smul_top_ne_top_of_baseChange q' hbij' ?_
      rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers f)]
      exact (Ideal.disjoint_powers_iff_notMem f hm.isPrime.isRadical).2 hfm
  · exact hT.bijective_of_localisation S'
      (Module.Flat.isSMulRegular_of_isRegular (M := A ⊗[S] A) hf')
      (Module.Flat.isSMulRegular_of_isRegular (M := A ⊗[k] H) hf') (hP.relShear hPS).toLinearMap
      (bijective_lTensor_relShear hP hPS hRT q' hq' hbij')
      (bijective_lTensor_relShear hP hPS hQT q hq hbij)

end BeilinsonDrinfeldGrassmannian
