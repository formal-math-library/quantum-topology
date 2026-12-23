import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Translates
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Equivariant sheaves on the translates of an open part

Let an affine algebraic group act on a variety. An equivariant sheaf that is torsion on an open part
of the variety is torsion on its translates.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isTorsion_restriction_of_fromSpace`
-/

open CategoryTheory DerivedCategory Limits TensorProduct WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let a function on the product of a variety over an algebraically closed field and an affine
scheme of finite type not vanish at a point. Then it does not vanish at the image of the point in
the variety for some value of the second variable. -/
theorem exists_productMap_notMem {k F A H : Type*} [Field k] [Field F] [IsAlgClosed F] [Algebra k F]
    [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A] [Algebra.FiniteType F A]
    [CommRing H] [Algebra k H] [Algebra.FiniteType k H] {z : A ⊗[k] H} {Q : Ideal (A ⊗[k] H)}
    [Q.IsPrime] (hz : z ∉ Q) : ∃ t : H →ₐ[k] F, Algebra.TensorProduct.productMap (.id k A)
      ((IsScalarTower.toAlgHom k F A).comp t) z ∉ Q.comap (algebraMap A (A ⊗[k] H)) := by
  have : Algebra.FiniteType F (A ⊗[k] H) := .trans (S := A) inferInstance inferInstance
  have : IsJacobsonRing (A ⊗[k] H) := isJacobsonRing_of_finiteType (A := F)
  obtain ⟨M, ⟨hQM, hM⟩, hzM⟩ : ∃ M, (Q ≤ M ∧ M.IsMaximal) ∧ z ∉ M := by
    by_contra! h
    refine hz ((IsJacobsonRing.out ‹_› (Ideal.IsPrime.isRadical ‹_›)).le ?_)
    exact Ideal.mem_sInf.2 fun {M} hM ↦ h M hM
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing F ((A ⊗[k] H) ⧸ M)
  let e : F ≃ₐ[F] (A ⊗[k] H) ⧸ M := .ofBijective (Algebra.ofId F _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let σ : A ⊗[k] H →ₐ[F] F := (e.symm : _ →ₐ[F] F).comp (Ideal.Quotient.mkₐ F M)
  have hσ (w : A ⊗[k] H) : σ w = 0 ↔ w ∈ M :=
    (map_eq_zero_iff e.symm e.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem
  let a : A →ₐ[F] F := σ.comp Algebra.TensorProduct.includeLeft
  let t : H →ₐ[k] F := (σ.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have key : (a.restrictScalars k).comp (Algebra.TensorProduct.productMap (.id k A)
      ((IsScalarTower.toAlgHom k F A).comp t)) = σ.restrictScalars k := by
    ext x
    · simp [a]
    · simp [t]
  refine ⟨t, fun h ↦ hzM ((hσ z).1 ((congr($key z)).symm.trans ?_))⟩
  exact (hσ _).2 (hQM h)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic]

/-- The translates of an open subspace `V` of the space form an open substack. A sheaf on the
quotient is torsion on it, if its inverse image is torsion on `V`. -/
theorem exists_isTorsion_restriction_of_fromSpace (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] (V : OpenPart S.spaceStack) :
    ∃ W : OpenPart S, V.1 ≤ (openPreimage S.fromSpace W).1 ∧
      ∀ {R : Type} [CommRing R] {ℓ : ℕ} {Y : Charts.WeilSheaf S F R}, IsTorsion ℓ
        ((Charts.restriction F R V).obj ((inverseImage S.isSmooth_fromSpace R).obj Y)) →
          IsTorsion ℓ ((Charts.restriction F R W).obj Y) := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_group S
  obtain ⟨W, hVW, hW⟩ := exists_translates hg V
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine ⟨W, hVW, fun {R} _ ℓ Y hY ↦ ?_⟩
  rw [isTorsion_restriction_iff] at hY ⊢
  obtain ⟨n, hn⟩ := hY
  refine ⟨n, fun q hq y ↦ ?_⟩
  have hφ : S.fromSpace.IsSmooth := S.isSmooth_fromSpace
  let T : Sieve q :=
    { arrows q' f := ∃ (p : Chart S.spaceStack F) (a : q' ⟶ (chartMap hφ).obj p)
        (b : (chartMap hφ).obj p ⟶ q), Charts.openSubstack F V p ∧ a ≫ b = f
      downward_closed := by
        rintro _ _ _ ⟨p, a, b, hp, rfl⟩ c
        exact ⟨p, c ≫ a, b, hp, Category.assoc _ _ _⟩ }
  let u : S.Points (q.ring ⊗[k] H) :=
    mapGroup (Algebra.TensorProduct.includeRight : H →ₐ[k] q.ring ⊗[k] H) g •
      mapPoint (Algebra.TensorProduct.includeLeft : q.ring →ₐ[k] q.ring ⊗[k] H) q.point
  have hu {C : Type} [CommRing C] [Algebra k C] (f : q.ring ⊗[k] H →ₐ[k] C) : mapPoint f u =
      mapGroup (f.comp Algebra.TensorProduct.includeRight) g •
        mapPoint (f.comp Algebra.TensorProduct.includeLeft) q.point := by
    rw [mapPoint_smul, mapGroup_comp, mapPoint_comp]
  have hT : T ∈ etaleTopology S F q := fun P ↦ by
    obtain ⟨L, _, _, j₀, t', ht'⟩ := hW P.asIdeal.ResidueField _
      (OpenPart.map (IsScalarTower.toAlgHom k q.ring _) hq)
    let ψ : q.ring →ₐ[k] L := j₀.comp (IsScalarTower.toAlgHom k q.ring _)
    have hψ (c : q.ring) : ψ c = 0 ↔ c ∈ P.asIdeal :=
      (map_eq_zero_iff j₀ j₀.toRingHom.injective).trans Ideal.algebraMap_residueField_eq_zero
    rw [← mapPoint_comp] at ht'
    obtain ⟨τ, rfl, -⟩ := hg L t'
    let φ : q.ring ⊗[k] H →ₐ[k] L := Algebra.TensorProduct.productMap ψ τ
    obtain ⟨J, hJ⟩ := V.2 (q.ring ⊗[k] H) u
    have h₁ : mapPoint φ u ∈ V.1 L := by
      rw [hu, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
      exact ht'
    obtain ⟨z, hzJ, hz⟩ := SetLike.not_le_iff_exists.1
      ((map_eq_top_iff_not_le_ker φ.toRingHom J).1 ((hJ L φ).1 h₁))
    have : Algebra.FiniteType k H := inferInstance
    have := RingHom.ker_isPrime φ.toRingHom
    obtain ⟨t, ht⟩ := exists_productMap_notMem (F := F) hz
    let γ : q.ring ⊗[k] H →ₐ[k] q.ring := Algebra.TensorProduct.productMap (.id k q.ring)
      ((IsScalarTower.toAlgHom k F q.ring).comp t)
    have hc : γ z ∉ P.asIdeal := fun h ↦ ht (by
      have h₂ : ψ (γ z) = 0 := (hψ _).2 h
      exact congr($(Algebra.TensorProduct.productMap_left ψ τ) (γ z)).trans h₂)
    have hx := isUniversal_fromSpace hg q.point
    have : Algebra.FiniteType F (q.ring ⊗[k] H) := .trans (S := q.ring) inferInstance inferInstance
    let r : Chart S.spaceStack F := hx.chart
    let z' : r.ring := z
    have : Algebra.Etale r.ring (Localization.Away z') := .of_isLocalizationAway z'
    have : Algebra.Etale q.ring (Localization.Away (γ z)) := .of_isLocalizationAway (γ z)
    let p := r.ofEtale (Localization.Away z')
    let q' := q.ofEtale (Localization.Away (γ z))
    let i : q.ring →ₐ[k] q'.ring := IsScalarTower.toAlgHom k q.ring q'.ring
    let β : q.ring ⊗[k] H →ₐ[k] q'.ring := i.comp γ
    have hβ (w : Submonoid.powers z') : IsUnit (β w.1) := by
      obtain ⟨_, m, rfl⟩ := w
      exact map_pow β z m ▸ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (γ z))
        (γ z)).pow m
    let α₀ : Localization.Away z' →+* q'.ring :=
      IsLocalization.lift (M := Submonoid.powers z') (g := β.toRingHom) hβ
    have hα (w : r.ring) : α₀ (algebraMap r.ring _ w) = β w := IsLocalization.lift_eq hβ w
    let α : p.ring →ₐ[k] q'.ring := ⟨α₀, fun c ↦ (hα _).trans (β.commutes c)⟩
    let j : q.ring ⊗[k] H →ₐ[k] p.ring := IsScalarTower.toAlgHom k r.ring p.ring
    have hj : α.comp j = β := AlgHom.ext hα
    have hi : β.comp Algebra.TensorProduct.includeLeft = i :=
      congrArg i.comp (Algebra.TensorProduct.productMap_left (.id k q.ring) _)
    have h₂ : mapGroup (β.comp Algebra.TensorProduct.includeRight) g • q'.point =
        mapPoint α (mapPoint j u) := by
      rw [← mapPoint_comp, hj, hu, hi]
      rfl
    let a : q' ⟶ (chartMap hφ).obj p := .mk α 0 (fun d ↦ (hα _).trans
      (congr($hi (algebraMap F q.ring d)))) _ h₂ le_rfl
    let b : (chartMap hφ).obj p ⟶ q :=
      (chartMap hφ).map (r.ofEtaleMap (Localization.Away z')) ≫ hx.projection hφ
    have hab : (a ≫ b).algHom = i := by
      rw [← hi, ← hj]
      rfl
    refine ⟨q', a ≫ b, ⟨p, a, b, ?_, rfl⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
    · exact (hJ p.ring j).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hzJ)
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away z') z'))
    · rw [hab]
      exact RingHom.etale_algebraMap.2 inferInstance
    · rw [hab]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (γ z)) (γ z)).ge hc
  refine section_ext Y hT fun q' f hf ↦ ?_
  obtain ⟨p, a, b, hp, rfl⟩ := hf
  have h₁ := hn p hp (Y.obj.map b.op y)
  rw [map_zero, map_nsmul, op_comp, Y.obj.map_comp]
  exact (map_nsmul (Y.obj.map a.op).hom _ _).symm.trans ((congrArg (Y.obj.map a.op).hom h₁).trans
    (map_zero _))

end FurtherNotions.WebsterWilliamson
