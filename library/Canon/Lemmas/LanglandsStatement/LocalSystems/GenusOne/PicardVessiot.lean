/-
The Picard-Vessiot reduction of a bundle with connection on a curve.
-/
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.GaloisGroup
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.Reduction
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed

/-!
# The Picard-Vessiot reduction

Every bundle with connection on a curve has a reduction to a closed subgroup on which the connection
is simple: it has no constants but the scalars and no stable ideals.

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_isSimple_reduction`
-/

noncomputable section

open TensorProduct Polynomial
open Algebra.TensorProduct (includeRight)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (FamilyAlong HomAlong)
open LanglandsStatement.OrbitClosure
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace LanglandsStatement.OrbitClosure

/-- A stable ideal of a curve is zero or everything. -/
theorem eq_top_of_stable {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] {D : Derivation k A A} (hD : D.IsSimple) {I : Ideal (k ⊗[k] A)}
    (hI : ∀ s ∈ I, baseDerivation k D s ∈ I) (h : I ≠ ⊥) : I = ⊤ := by
  have h' := le_map_comap_of_stable hD hI
  rcases Ideal.eq_bot_or_top (I.comap (algebraMap k (k ⊗[k] A))) with e | e
  · exact (h (le_bot_iff.1 (h'.trans (by rw [e, Ideal.map_bot])))).elim
  · exact (Ideal.comap_eq_top_iff (f := algebraMap k (k ⊗[k] A))).1 e

/-- The functions on a curve over the field of scalars form a Dedekind domain. -/
theorem isDedekindDomain_tensor (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [IsDedekindDomain A] : IsDedekindDomain (k ⊗[k] A) := by
  let e : A ≃+* k ⊗[k] A := (Algebra.TensorProduct.lid k A).symm.toRingEquiv
  let _ : Algebra A (k ⊗[k] A) := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid A) (k ⊗[k] A) :=
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  have := e.symm.toMulEquiv.isDomain A
  exact IsLocalization.isDedekindDomain A (M := ⊥) bot_le _

end LanglandsStatement.OrbitClosure

namespace LanglandsSpectral.HomAlong

variable {k H M B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M]
  [HopfAlgebra k M] [CommRing B] [Algebra k B] {π : H →ₐc[k] M} {P : AffineTorsor k H B}
  {Q : AffineTorsor k M B} {r : HomAlong π (AlgHom.id k B) P Q}
  (hr : Function.Surjective r.toAlgHom)

include hr

/-- A linear map of quotients of torsors is equivariant if it comes from an equivariant one. -/
theorem isEquivariant_of_surjective {B' : Type u} [CommRing B'] [Algebra k B']
    {P' : AffineTorsor k H B'} {Q' : AffineTorsor k M B'} (r' : HomAlong π (AlgHom.id k B') P' Q')
    {g : P.A →ₗ[k] P'.A} (hg : P.coaction.IsEquivariant P'.coaction g) {f : Q.A →ₗ[k] Q'.A}
    (hf : ∀ a, f (r.toAlgHom a) = r'.toAlgHom (g a)) : Q.coaction.IsEquivariant Q'.coaction f :=
  LinearMap.ext fun q => by
    obtain ⟨a, rfl⟩ := hr q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, r'.coact_apply, ← hg.apply a, r.coact_apply]
    induction P.coaction.coact a with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [hf]

/-- Maps of torsors pass to quotients. -/
theorem exists_hom {B' : Type u} [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
    {P' : AffineTorsor k H B'} {Q' : AffineTorsor k M B'} (r' : HomAlong π (AlgHom.id k B') P' Q')
    (ι : AffineTorsor.Hom ψ P P') (h : ∀ a, r.toAlgHom a = 0 → r'.toAlgHom (ι.toAlgHom a) = 0) :
    ∃ κ : AffineTorsor.Hom ψ Q Q', r'.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp r.toAlgHom := by
  let f := AlgHom.liftOfSurjective r.toAlgHom hr (r'.toAlgHom.comp ι.toAlgHom) h
  have hf (a : P.A) : f (r.toAlgHom a) = r'.toAlgHom (ι.toAlgHom a) :=
    AlgHom.liftOfSurjective_apply r.toAlgHom hr (r'.toAlgHom.comp ι.toAlgHom) h a
  refine ⟨⟨f, isEquivariant_of_surjective hr r' ι.isEquivariant hf, fun b => ?_⟩,
    AlgHom.ext fun a => (hf a).symm⟩
  rw [show algebraMap B Q.A b = _ from (r.map_algebraMap b).symm, hf, ι.map_algebraMap,
    r'.map_algebraMap, AlgHom.id_apply]

/-- Connections pass to quotients. -/
theorem exists_isConnectionOver_of_surjective {d : Derivation k B B} {δ : Derivation k P.A P.A}
    (hδ : P.IsConnectionOver d δ) (h : ∀ a, r.toAlgHom a = 0 → r.toAlgHom (δ a) = 0) :
    ∃ δ' : Derivation k Q.A Q.A, Q.IsConnectionOver d δ' ∧
      ∀ a, r.toAlgHom (δ a) = δ' (r.toAlgHom a) := by
  let D : Derivation k Q.A Q.A := Derivation.liftOfSurjective hr h
  have hD (a : P.A) : D (r.toAlgHom a) = r.toAlgHom (δ a) :=
    Derivation.liftOfSurjective_apply hr h a
  refine ⟨D, ⟨isEquivariant_of_surjective hr r hδ.isEquivariant hD, fun b => ?_⟩,
    fun a => (hD a).symm⟩
  rw [show algebraMap B Q.A b = _ from (r.map_algebraMap b).symm, hD, hδ.apply_algebraMap,
    r.map_algebraMap, AlgHom.id_apply]

/-- Restrictions of connections pass to quotients. -/
theorem isRestriction_of_surjective {B' : Type u} [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
    {P' : AffineTorsor k H B'} {Q' : AffineTorsor k M B'} {r' : HomAlong π (AlgHom.id k B') P' Q'}
    {ι : AffineTorsor.Hom ψ P P'} {κ : AffineTorsor.Hom ψ Q Q'}
    (hκ : r'.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp r.toAlgHom) {δ : Derivation k P.A P.A}
    {D : Derivation k Q.A Q.A} (hD : ∀ a, r.toAlgHom (δ a) = D (r.toAlgHom a))
    {δ' : Derivation k P'.A P'.A} {D' : Derivation k Q'.A Q'.A}
    (hD' : ∀ a, r'.toAlgHom (δ' a) = D' (r'.toAlgHom a)) {e : B'} (h : ι.IsRestriction e δ δ') :
    κ.IsRestriction e D D' := fun q => by
  have hκ (a : P.A) : r'.toAlgHom (ι.toAlgHom a) = κ.toAlgHom (r.toAlgHom a) :=
    DFunLike.congr_fun hκ a
  obtain ⟨a, rfl⟩ := hr q
  rw [← hκ, ← hD', h, map_mul, r'.map_algebraMap, hκ, hD, AlgHom.id_apply]

end LanglandsSpectral.HomAlong

namespace HopfAlgebra.AffineTorsor

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- **The Galois group of a chart** is that of the overlap. -/
theorem Hom.exists_isReduction {B : Type u} [CommRing B] [Algebra k B] {ψ : k ⊗[k] A →ₐ[k] B}
    {P : AffineTorsor k H (k ⊗[k] A)} {P' : AffineTorsor k H B} (ι : Hom ψ P P')
    [IsDedekindDomain A] (hψ : Function.Injective ψ) {t : k ⊗[k] A} (ht : t ≠ 0) (hu : IsUnit (ψ t))
    (hpow : ∀ b, ∃ n : ℕ, ψ t ^ n * b ∈ ψ.range) {D : Derivation k A A} (hD : D.IsSimple)
    {δ : Derivation k P.A P.A} (hδ : P.IsConnectionOver (baseDerivation k D) δ) {e : B}
    (he : IsUnit e) {δ' : Derivation k P'.A P'.A} (hι : ι.IsRestriction e δ δ') {J : Ideal P'.A}
    (hJ : δ'.IsSimpleModulo J) : δ.IsSimpleModulo (J.comap ι.toAlgHom) ∧
      ∃ I, P.IsReduction (J.comap ι.toAlgHom) I ∧ P'.IsReduction J I := by
  have := isDedekindDomain_tensor k A
  let _ : Algebra P.A P'.A := ι.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k P.A P'.A := .of_algebraMap_eq fun c => (ι.toAlgHom.commutes c).symm
  have hu' : IsUnit (algebraMap P.A P'.A (algebraMap _ P.A t)) :=
    (ι.map_algebraMap t).symm ▸ hu.map (algebraMap B P'.A)
  have : IsLocalization.Away (algebraMap _ P.A t) P'.A := by
    refine TwoChartCurve.isLocalization_away (ι.injective hψ) hu' fun x => ?_
    induction x using ι.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨m, b, hb⟩ := hy
      refine ⟨n + m, algebraMap _ P.A t ^ m * a + algebraMap _ P.A t ^ n * b, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hb]
      ring
    | mul b a =>
      obtain ⟨n, c, hc⟩ := hpow b
      refine ⟨n, algebraMap _ P.A c * a, (map_mul ι.toAlgHom _ _).trans ?_⟩
      rw [ι.map_algebraMap, show ψ c = _ from hc, map_mul, map_pow, mul_assoc]
      exact congrArg (· ^ n * _) (ι.map_algebraMap t).symm
  have hJ₀ : δ.IsSimpleModulo (J.comap ι.toAlgHom) := hJ.comap
    (fun I hI h => eq_top_of_stable hD hI h) hδ.apply_algebraMap (he.map (algebraMap B P'.A)) hι ht
  obtain ⟨I, hI⟩ := P.exists_isReduction hδ.isEquivariant hJ₀
  exact ⟨hJ₀, I, hI, hI.of_hom (IsLocalization.map_under (.powers (algebraMap _ P.A t)) P'.A J).ge⟩

variable [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- The functions on a torsor over an affine curve are finitely generated. -/
theorem finiteType_curve (P : AffineTorsor k H (k ⊗[k] A)) : Algebra.FiniteType k P.A := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := P.isTorsor.finitePresentation
  exact Algebra.FiniteType.trans (S := k ⊗[k] A) inferInstance inferInstance

variable [IsDedekindDomain A] [IsAlgClosed k] [CharZero k]

/-- Quotients of a torsor with connection are faithfully flat. -/
theorem IsConnectionOver.faithfullyFlat {D : Derivation k A A} {φ : k[X] →ₐ[k] A}
    (hφ : φ.toRingHom.Etale) (h : D (φ X) = 1) {P : AffineTorsor k H (k ⊗[k] A)}
    {δ : Derivation k P.A P.A} (hδ : P.IsConnectionOver (baseDerivation k D) δ) {J : Ideal P.A}
    (hJ : J ≠ ⊤) (hs : ∀ a ∈ J, δ a ∈ J) : Module.FaithfullyFlat (k ⊗[k] A) (P.A ⧸ J) := by
  have := isDedekindDomain_tensor k A
  have := P.finiteType_curve
  have := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsNoetherianRing P.A := Algebra.FiniteType.isNoetherianRing k _
  have hD := D.isSimple_of_etale hφ h
  have hq : Function.Surjective (Ideal.Quotient.mkₐ k J) := Ideal.Quotient.mkₐ_surjective k J
  let δ' : Derivation k (P.A ⧸ J) (P.A ⧸ J) := Derivation.liftOfSurjective hq (d := δ) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hs a (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  have hδ' (a : P.A) : δ' (Ideal.Quotient.mkₐ k J a) = Ideal.Quotient.mkₐ k J (δ a) :=
    Derivation.liftOfSurjective_apply hq _ a
  have hb (b : k ⊗[k] A) : δ' (algebraMap _ _ b) = algebraMap _ _ (baseDerivation k D b) :=
    (hδ' (algebraMap _ _ b)).trans (congrArg _ (hδ.apply_algebraMap b))
  have hflat : Module.Flat (k ⊗[k] A) (P.A ⧸ J) :=
    LanglandsSpectral.flat_of_derivation (fun I hI hI' => eq_top_of_stable hD hI' hI) hb
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).2 ⟨hflat, fun I hI hI' => ?_⟩
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨w, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  have hw : valueAt k (w.comp includeRight) = w := Algebra.TensorProduct.ext' fun r a => by
    rw [valueAt_tmul, AlgHom.comp_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
    simp [smul_tmul']
  have hlf := (isLocallyFinite_torsor hδ).of_surjective
    (δ' := ((δ' : (P.A ⧸ J) →ₗ[k] (P.A ⧸ J)) : (P.A ⧸ J) →+ (P.A ⧸ J)))
    (Ideal.Quotient.mkₐ (k ⊗[k] A) J).toLinearMap hq hδ'
  refine one_ne_zero (hlf.eq_zero (fun s x => ?_) hD
    (D.isEulerAt_of_etale hφ h (w.comp includeRight)) ?_ (1 : P.A ⧸ J))
  · rw [Algebra.smul_def]
    refine (δ'.leibniz _ _).trans ?_
    rw [hb, smul_eq_mul, smul_eq_mul, add_comm, mul_comm x, Algebra.smul_def, Algebra.smul_def]
    rfl
  · rw [hw]
    exact hI'.ge.trans (Submodule.smul_mono_left hIm)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {E : C.CoordinateFields}

/-- **The Picard-Vessiot reduction** of a bundle with connection on a curve. -/
theorem Connection.exists_isSimple_reduction (hE : E.IsDual) {T : TwoChartTorsor H C k}
    (D : T.Connection E) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (π : H →ₐc[k] A)
      (U : TwoChartTorsor A C k) (D' : U.Connection E) (r : FamilyAlong π T U),
      Function.Surjective π ∧ r.Carries D D' ∧ D'.conn₀.IsSimple := by
  obtain ⟨φ₀, hφ₀, e₀⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, e₁⟩ := hE.exists₁
  obtain ⟨φ, hφ, e⟩ := hE.exists_overlap
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  have := T.P.finiteType_curve
  have := isDedekindDomain_tensor k C.A
  have := T.P.isTorsor.faithfullyFlat
  have : Nontrivial T.P.A := (FaithfulSMul.algebraMap_injective (k ⊗[k] C.A) T.P.A).nontrivial
  have ht := C.res₀_tmul_t k
  have hs := C.res₁_tmul_s k
  obtain ⟨J, hJ⟩ := D.conn.exists_isSimpleModulo
  obtain ⟨hJ₀, I, hI₀, hI⟩ := T.ι₀.exists_isReduction (C.res₀_injective k) (t := 1 ⊗ₜ C.t)
    (fun h => (C.coord k).ne_zero (ht ▸ h ▸ map_zero _)) ⟨_, ht.symm⟩
    (fun b => by simpa [ht] using C.exists_pow_res₀ k b) (E.D₀.isSimple_of_etale hφ₀ e₀)
    D.isConnection₀ (E.g.isUnit.map includeRight) D.isRestriction₀ hJ
  obtain ⟨hJ₁, I', hI₁, hI'⟩ := T.ι₁.exists_isReduction (C.res₁_injective k) (t := 1 ⊗ₜ C.s)
    (fun h => (C.coord k)⁻¹.ne_zero (hs ▸ h ▸ map_zero _)) ⟨_, hs.symm⟩
    (fun b => by simpa [hs] using C.exists_pow_res₁ k b) (E.D₁.isSimple_of_etale hφ₁ e₁)
    D.isConnection₁ isUnit_one D.isRestriction₁ hJ
  obtain rfl := le_antisymm (hI.le hI' hJ.ne_top) (hI'.le hI hJ.ne_top)
  have := hI.isHopfIdeal hJ.ne_top
  let π : H →ₐc[k] H ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker π = I := Ideal.mk_ker
  rw [← hk] at hI₀ hI₁ hI
  obtain ⟨Q₀, r₀, s₀, k₀⟩ := hI₀.exists_homAlong hπ
    (D.isConnection₀.faithfullyFlat hφ₀ e₀ hJ₀.ne_top hJ₀.mem)
  obtain ⟨Q₁, r₁, s₁, k₁⟩ := hI₁.exists_homAlong hπ
    (D.isConnection₁.faithfullyFlat hφ₁ e₁ hJ₁.ne_top hJ₁.mem)
  obtain ⟨Q, r, s, hQ⟩ := hI.exists_homAlong hπ
    (D.isConnection.faithfullyFlat hφ e hJ.ne_top hJ.mem)
  obtain ⟨κ₀, c₀⟩ := HomAlong.exists_hom s₀ r T.ι₀ fun a ha => hQ.ge (k₀.le ha)
  obtain ⟨κ₁, c₁⟩ := HomAlong.exists_hom s₁ r T.ι₁ fun a ha => hQ.ge (k₁.le ha)
  obtain ⟨δ₀, d₀, f₀⟩ := HomAlong.exists_isConnectionOver_of_surjective s₀ D.isConnection₀
    fun a ha => k₀.ge (hJ₀.mem a (k₀.le ha))
  obtain ⟨δ₁, d₁, f₁⟩ := HomAlong.exists_isConnectionOver_of_surjective s₁ D.isConnection₁
    fun a ha => k₁.ge (hJ₁.mem a (k₁.le ha))
  obtain ⟨δ, d, f⟩ := HomAlong.exists_isConnectionOver_of_surjective s D.isConnection
    fun a ha => hQ.ge (hJ.mem a (hQ.le ha))
  exact ⟨H ⧸ I, inferInstance, inferInstance, π, ⟨Q₀, Q₁, Q, κ₀, κ₁⟩, ⟨δ₀, δ₁, δ, d₀, d₁, d,
    HomAlong.isRestriction_of_surjective s₀ c₀ f₀ f D.isRestriction₀,
    HomAlong.isRestriction_of_surjective s₁ c₁ f₁ f D.isRestriction₁⟩, ⟨r₀, r₁, r, c₀, c₁⟩, hπ,
    ⟨f₀, f₁⟩, hJ₀.isSimple s₀ k₀ fun a => (f₀ a).symm⟩

end ClassicalLanglands.BunG.TwoChartTorsor
