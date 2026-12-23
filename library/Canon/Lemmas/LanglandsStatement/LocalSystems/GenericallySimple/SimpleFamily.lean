import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleConnectionSpace
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConnectionDifference

/-!
# Families of simple torsors with connection

In a family of torsors over a smooth domain consider a member with connection whose adjoint bundle
has only central sections. The members near it have connections, and with each of them they are in
one family with connection over a smooth domain with it.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_forall_smooth_family`.
-/

noncomputable section

universe u

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k H] {n z : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {v ζ : Fin z → Fin n → k}
  {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {E : C.CoordinateFields} {ρ : C.A →ₗ[k] k}

section Simple

variable [CharZero k] [IsDomain R] [Algebra.Smooth k R] [Algebra.Smooth k H]
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) (hρ : E.IsResidue ρ)
  (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k H (ζ p i))
  (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k H (v p j))
  (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0) {a : C.A} (ha : ρ a = 1)

include hb hμ hρ hv hd ha in
/-- A family over a smooth domain on which the central sections span the cohomology has a
connection if a member has one. -/
theorem nonempty_connection
    (hs : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod
      (T.centralMap hζ a))) {K : Type u} [Field K] [Algebra k K] {x : R →ₐ[k] K}
    {T₀ : TwoChartTorsor H C K} (h : Hom x T T₀) (D : T₀.Connection E) :
    Nonempty (T.Connection E) := by
  obtain ⟨A⟩ := nonempty_adjustedConnections (T := T) (hb := hb) E hμ hs
  have h0 : A.shift = 0 := funext fun p ↦ by
    have h1 := A.lTensor_residue_eq_zero hμ hρ h D (hv p)
      ((AffineTorsor.algebraMap_centralPart _).symm.trans
        (congrArg _ (centralPart_centralMap hζ hd a A.shift (hv p))))
    rw [LinearMap.lTensor_tmul, ha] at h1
    simpa using congrArg (TensorProduct.rid k R) h1
  obtain ⟨δ, h, h₀, h₁⟩ := A.exists_isRestriction (v₀ := 0) (v₁ := 0) (by
    rw [h0, map_zero, add_zero]
    exact map_zero (T.scaledCech (fun i l ↦ antipode k (d l i)) E.g))
  exact ⟨⟨_, _, δ, A.isConnection₀.add_row hb 0, A.isConnection₁.add_row hb 0, h, h₀, h₁⟩⟩

include hb hμ hρ hv hd ha in
/-- **Connections on a family through given ones at two points.** -/
theorem exists_connection_carries (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hs : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod
      (T.centralMap hζ a))) {x y : R →ₐ[k] k} (hxy : x ≠ y) {T₀ T₁ : TwoChartTorsor H C k}
    (h₀ : Hom x T T₀) (h₁ : Hom y T T₁) (D₀ : T₀.Connection E) (D₁ : T₁.Connection E) :
    ∃ D : T.Connection E, h₀.Carries D D₀ ∧ h₁.Carries D D₁ := by
  obtain ⟨D⟩ := nonempty_connection hb hμ hρ hζ hv hd ha hs h₀ D₀
  obtain ⟨E₀, hE₀⟩ := h₀.exists_carries D
  obtain ⟨E₁, hE₁⟩ := h₁.exists_carries D
  obtain ⟨v₀, hv₀, e₀, e₀'⟩ := E₀.exists_eq_add hb D₀
  obtain ⟨v₁, hv₁, e₁, e₁'⟩ := E₁.exists_eq_add hb D₁
  have hsurj (z : R →ₐ[k] k) : Function.Surjective z := fun a ↦ ⟨algebraMap k R a, by simp⟩
  have hz (x w) (h : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g x + T.centralMap hζ a w = 0) :
      w = 0 := eq_zero_of_scaledCech_add_eq_zero hζ hd hρ ha hv h
  obtain ⟨w₀, hw₀, rfl⟩ := h₀.exists_mapPair_eq (hsurj x) hc hs hz hv₀
  obtain ⟨w₁, hw₁, rfl⟩ := h₁.exists_mapPair_eq (hsurj y) hc hs hz hv₁
  obtain ⟨r, hr₀, hr₁⟩ : ∃ r, x r = 1 ∧ y r = 0 := by
    obtain ⟨r, hr⟩ := DFunLike.ne_iff.1 hxy
    refine ⟨algebraMap k R (x r - y r)⁻¹ * (r - algebraMap k R (y r)), ?_, ?_⟩
    · simp [sub_ne_zero.2 hr]
    · simp
  let w := T.baseSMul _ r w₀ + T.baseSMul _ (1 - r) w₁
  have hw : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g w = 0 := by
    refine (map_add _ _ _).trans ?_
    have h₀ : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g (T.baseSMul _ r w₀) = 0 :=
      (map_smul (T.scaledCech (fun i l ↦ antipode k (d l i)) E.g) r w₀).trans
        (by rw [hw₀, smul_zero])
    have h₁ : T.scaledCech (fun i l ↦ antipode k (d l i)) E.g (T.baseSMul _ (1 - r) w₁) = 0 :=
      (map_smul (T.scaledCech (fun i l ↦ antipode k (d l i)) E.g) (1 - r) w₁).trans
        (by rw [hw₁, smul_zero])
    rw [h₀, h₁, add_zero]
  have hm₀ : h₀.mapPair w = h₀.mapPair w₀ := by
    refine (map_add _ _ _).trans ?_
    rw [h₀.mapPair_baseSMul, h₀.mapPair_baseSMul, map_sub, map_one, hr₀]
    simp [baseSMul, ← Algebra.TensorProduct.one_def]
  have hm₁ : h₁.mapPair w = h₁.mapPair w₁ := by
    refine (map_add _ _ _).trans ?_
    rw [h₁.mapPair_baseSMul, h₁.mapPair_baseSMul, map_sub, map_one, hr₁]
    simp [baseSMul, ← Algebra.TensorProduct.one_def]
  obtain ⟨D', hD₀, hD₁⟩ := D.exists_add hb hw
  refine ⟨D', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hD₀, e₀, ← hm₀]
    exact (h₀.hom₀.isRestriction_one_add_row_iff hb E₀.isConnection₀ hE₀.isRestriction₀ _ _).2 rfl
  · rw [hD₁, e₀', ← hm₀]
    exact (h₀.hom₁.isRestriction_one_add_row_iff hb E₀.isConnection₁ hE₀.isRestriction₁ _ _).2 rfl
  · rw [hD₀, e₁, ← hm₁]
    exact (h₁.hom₀.isRestriction_one_add_row_iff hb E₁.isConnection₀ hE₁.isRestriction₀ _ _).2 rfl
  · rw [hD₁, e₁', ← hm₁]
    exact (h₁.hom₁.isRestriction_one_add_row_iff hb E₁.isConnection₁ hE₁.isRestriction₁ _ _).2 rfl

end Simple

include hb in
/-- **Near a simple torsor with connection.** The members of a family over a smooth domain near a
simple member with connection have connections, and with each of them they are in one family with
connection over a smooth domain with it. -/
theorem exists_forall_smooth_family [IsAlgClosed k] [CharZero k] [IsDomain R]
    [Algebra.Smooth k R] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (hE : E.IsDual) {x : R →ₐ[k] k} {T₀ : TwoChartTorsor H C k} (h₀ : Hom x T T₀)
    (D₀ : T₀.Connection E)
    (s₀ : finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k H))) :
    ∃ s : R, x s ≠ 0 ∧ ∀ {y : R →ₐ[k] k} {T₁ : TwoChartTorsor H C k}, y s ≠ 0 → Hom y T T₁ →
      Nonempty (T₁.Connection E) ∧ ∀ D₁ : T₁.Connection E,
        ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
          (TS : TwoChartTorsor H C S) (DS : TS.Connection E) (x' y' : S →ₐ[k] k)
          (h₀' : Hom x' TS T₀) (h₁' : Hom y' TS T₁), h₀'.Carries DS D₀ ∧ h₁'.Carries DS D₁ := by
  have := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨ρ, hρ⟩ := TwoChartCurve.CoordinateFields.exists_isResidue hE
  obtain ⟨a, ha⟩ : ∃ a, ρ a = 1 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hρ.ne_zero
    exact ⟨(ρ a)⁻¹ • a, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha]⟩
  have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) := by
    rw [← SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb]
    exact (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H) b).transpose_antipode
  obtain ⟨v, ζ, hv, hζ, hd⟩ := hH.exists_centralFrame hb
  obtain ⟨s, hx, hs⟩ := h₀.exists_forall_smul_mem_range hζ (a := a) hc
    (surjective_coprod_centralMap hζ hd hH hb hE hρ ha hv s₀)
  refine ⟨s, hx, fun {y T₁} hy h₁ ↦ ?_⟩
  -- the line over the part of the base where the central sections span the cohomology
  let L := Localization.Away s
  have hex (z : R →ₐ[k] k) (hz : z s ≠ 0) (t : k) :
      ∃ z' : Polynomial L →ₐ[k] k, z' Polynomial.X = t ∧
        ∀ r, z' (algebraMap R (Polynomial L) r) = z r := by
    let φ : L →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := z) fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow]
      exact (isUnit_iff_ne_zero.2 hz).pow i
    refine ⟨Polynomial.eval₂AlgHom φ t fun _ ↦ .all _ _, ?_, fun r ↦ ?_⟩
    · simp
    · rw [IsScalarTower.algebraMap_apply R L (Polynomial L)]
      simp [φ, IsLocalization.liftAlgHom_apply]
  have hs0 : s ≠ 0 := fun h ↦ hx (by rw [h, map_zero])
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have : Algebra.Smooth k L := .comp k R L
  have : Algebra.Smooth L (Polynomial L) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (Polynomial L) := .comp k L _
  obtain ⟨x', hx₀, hx'⟩ := hex x hx 0
  obtain ⟨y', hy₀, hy'⟩ := hex y hy 1
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (Polynomial L))
  obtain ⟨h₀', -⟩ := h.existsUnique_factor (χ := x') (fun r ↦ (hx' r).symm) h₀
  obtain ⟨h₁', -⟩ := h.existsUnique_factor (χ := y') (fun r ↦ (hy' r).symm) h₁
  have hs' := h.surjective_coprod_of_isUnit hζ hc hs (by
    rw [IsScalarTower.algebraMap_apply R L (Polynomial L)]
    exact (IsLocalization.Away.algebraMap_isUnit s).map _)
  obtain ⟨D⟩ := nonempty_connection hb hμ hρ hζ hv hd ha hs' h₀' D₀
  refine ⟨(h₁'.exists_carries D).nonempty, fun D₁ ↦ ?_⟩
  obtain ⟨D', hD'⟩ := exists_connection_carries hb hμ hρ hζ hv hd ha hc hs' (x := x') (y := y')
    (fun e ↦ zero_ne_one (hx₀.symm.trans ((congrArg (· Polynomial.X) e).trans hy₀))) h₀' h₁' D₀ D₁
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, T', D', x', y', h₀', h₁',
    hD'⟩

end ClassicalLanglands.BunG.TwoChartTorsor
