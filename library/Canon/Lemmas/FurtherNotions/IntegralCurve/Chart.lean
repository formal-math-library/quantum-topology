import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Euler

/-!
# The divisor of a rational section on an affine open set of a curve

On an affine open set `U` of an integral curve over a field let `p` be a rational section of a line
bundle with a multiple `m = a p` that has no poles. The divisor of `p` on `U` has as degree the
difference of the codimensions of the multiples of `m` and of `a`. The curve may be singular.

## Main results

* `FurtherNotions.IntegralCurve.exists_multiple`: such multiples exist.
* `FurtherNotions.IntegralCurve.finsum_mem_eq_index_sub`: the degree on `U`.
* `FurtherNotions.IntegralCurve.index_sub_eq_of_comp_eq`: additivity of the index in a square.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.Picard

noncomputable section

namespace FurtherNotions.IntegralCurve

section Index

variable {K : Type*} [Field K] {M₀ M₁ N₀ N₁ : Type*} [AddCommGroup M₀] [Module K M₀]
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup N₀] [Module K N₀]
  [AddCommGroup N₁] [Module K N₁]

/-- The index of a product of injective maps. -/
theorem index_prodMap {f : M₀ →ₗ[K] N₀} {g : M₁ →ₗ[K] N₁} (hf : Function.Injective f)
    (hg : Function.Injective g) [Module.Finite K (N₀ ⧸ LinearMap.range f)]
    [Module.Finite K (N₁ ⧸ LinearMap.range g)] :
    Module.Finite K ((N₀ × N₁) ⧸ LinearMap.range (f.prodMap g)) ∧
      (f.prodMap g).index = f.index + g.index := by
  let e : ((N₀ × N₁) ⧸ LinearMap.range (f.prodMap g)) ≃ₗ[K]
      (N₀ ⧸ LinearMap.range f) × (N₁ ⧸ LinearMap.range g) :=
    (Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, Submodule.ker_mkQ,
        Submodule.ker_mkQ])) ≪≫ₗ
      ((LinearMap.range f).mkQ.prodMap (LinearMap.range g).mkQ).quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _))
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [LinearMap.index_of_injective hf, LinearMap.index_of_injective hg,
    LinearMap.index_of_injective (hf.prodMap hg), e.finrank_eq, Module.finrank_prod]
  push_cast
  ring

/-- In a square of maps of finite index whose other sides are injective, the indices add up. -/
theorem index_sub_eq_of_comp_eq {D : M₀ →ₗ[K] M₁} {D' : N₀ →ₗ[K] N₁} {f : N₀ →ₗ[K] M₀}
    {g : N₀ →ₗ[K] N₀} {p : N₁ →ₗ[K] M₁} [Module.Finite K (LinearMap.ker D)]
    [Module.Finite K (M₁ ⧸ LinearMap.range D)] [Module.Finite K (LinearMap.ker D')]
    [Module.Finite K (N₁ ⧸ LinearMap.range D')] [Module.Finite K (M₀ ⧸ LinearMap.range f)]
    [Module.Finite K (N₀ ⧸ LinearMap.range g)] [Module.Finite K (M₁ ⧸ LinearMap.range p)]
    (hf : Function.Injective f) (hg : Function.Injective g) (hp : Function.Injective p)
    (h : D ∘ₗ f = p ∘ₗ D' ∘ₗ g) : D.index - D'.index = g.index - f.index + p.index := by
  have : Module.Finite K (LinearMap.ker f) := by rw [LinearMap.ker_eq_bot.2 hf]; infer_instance
  have : Module.Finite K (LinearMap.ker g) := by rw [LinearMap.ker_eq_bot.2 hg]; infer_instance
  have : Module.Finite K (LinearMap.ker p) := by rw [LinearMap.ker_eq_bot.2 hp]; infer_instance
  have : Module.Finite K (LinearMap.ker (D' ∘ₗ g)) := by
    rw [LinearMap.ker_comp]; infer_instance
  have : Module.Finite K (N₁ ⧸ LinearMap.range (D' ∘ₗ g)) := by
    rw [LinearMap.range_comp]; infer_instance
  have h' := congrArg LinearMap.index h
  rw [LinearMap.index_comp, LinearMap.index_comp, LinearMap.index_comp] at h'
  omega

end Index

section Multiples

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R] {M : Type*} [AddCommGroup M]
  [Module R M] [Module K M] [IsScalarTower K R M]

/-- The multiples of an element, as a linear map over the base field. -/
def multiples (m : M) : R →ₗ[K] M := (LinearMap.toSpanSingleton R M m).restrictScalars K

@[simp]
theorem multiples_apply (m : M) (r : R) : multiples K m r = r • m := rfl

variable (R) in
/-- The cokernel of the map that gives the multiples. -/
def cokerMultiples (m : M) :
    (M ⧸ LinearMap.range (multiples K (R := R) m)) ≃ₗ[K] M ⧸ Submodule.span R {m} :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    simp [Submodule.mem_span_singleton])).trans
    (Submodule.Quotient.restrictScalarsEquiv K (Submodule.span R {m}))

end Multiples

variable {K : Type u} [Field K] {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)} [IsIntegral Y]
   {L : Y.Modules} (hL : L.IsInvertible) {U : Y.Opens} (hU : IsAffineOpen U)

include hL hU in
/-- A section over an open subset of an affine open set has a multiple that extends. -/
theorem exists_multiple {V : Y.Opens} (hV : V ≤ U) {p : Γ(L, V)} (hp : p ≠ 0) :
    ∃ (a : Γ(Y, U)) (m : Γ(L, U)), a ≠ 0 ∧ m ≠ 0 ∧
      L.res hV m = Y.presheaf.map (homOfLE hV).op a • p := by
  have := hL.isQuasicoherent
  obtain ⟨y, hy⟩ := nonempty_of_ne_zero hp
  obtain ⟨g, hg, hyg⟩ := hU.exists_basicOpen_le ⟨y, hy⟩ (hV hy)
  have : Nonempty (Y.basicOpen g) := ⟨⟨y, hyg⟩⟩
  obtain ⟨n, m, hm⟩ := (isLocalizingOn_of_isAffineOpen (M := L) hU).exists_lift g (L.res hg p)
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  have hg0 : g ≠ 0 := fun h ↦ by
    have h1 : y ∈ Y.basicOpen g := hyg
    simp [h] at h1
  have ha : Y.presheaf.map (homOfLE hV).op (g ^ n) ≠ 0 := fun h0 ↦
    pow_ne_zero n hg0 (map_injective_of_isIntegral Y _ (h0.trans (map_zero _).symm))
  have key : L.res hV m = Y.presheaf.map (homOfLE hV).op (g ^ n) • p := by
    refine sub_eq_zero.1 (hL.eq_zero_of_map_eq_zero hg ?_)
    rw [map_sub, sub_eq_zero, Scheme.Modules.map_smul]
    refine (map_map_apply L hg hV m).trans (hm.trans ?_)
    congr 1
    rw [map_pow, map_pow]
    congr 1
    exact (ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE hV).op (homOfLE hg).op) g)
  refine ⟨g ^ n, m, pow_ne_zero n hg0, ?_, key⟩
  rintro rfl
  exact hL.smul_ne_zero ha hp (key.symm.trans (map_zero _))

include hL in
/-- The order of a section that restricts to a multiple of another one. -/
theorem orderAt_eq_add [IsLocallyNoetherian Y] {V : Y.Opens} (hV : V ≤ U) {p : Γ(L, V)}
    (hp : p ≠ 0) {a : Γ(Y, U)} (ha : a ≠ 0) {m : Γ(L, U)} (hm : m ≠ 0)
    (h : L.res hV m = Y.presheaf.map (homOfLE hV).op a • p) [Nonempty U] (x : Y) :
    L.orderAt m x = Scheme.ord (Y.germToFunctionField U a) x + L.orderAt p x := by
  have := nonempty_of_ne_zero hp
  have ha' : Y.presheaf.map (homOfLE hV).op a ≠ 0 := fun h0 ↦
    ha (map_injective_of_isIntegral Y _ (h0.trans (map_zero _).symm))
  rw [← hL.orderAt_map hV hm, ← germToFunctionField_map hV a, ← hL.orderAt_smul ha' hp]
  exact congrArg (L.orderAt · x) h

section Chart

variable [Algebra K Γ(Y, U)] [Module K Γ(L, U)] [IsScalarTower K Γ(Y, U) Γ(L, U)]
  (halg : algebraMap K Γ(Y, U) = baseFunctions q U)
  (hfin : ∀ a : Γ(Y, U), a ≠ 0 → Module.Finite K (Γ(Y, U) ⧸ Ideal.span {a}))

include hL in
omit [Module K Γ(L, U)] [IsScalarTower K Γ(Y, U) Γ(L, U)] [Algebra K Γ(Y, U)] in
/-- A non-zero section has different multiples. -/
theorem smul_left_injective {m : Γ(L, U)} (hm : m ≠ 0) :
    Function.Injective fun r : Γ(Y, U) ↦ r • m := fun r r' h ↦ by
  by_contra hne
  exact hL.smul_ne_zero (sub_ne_zero.2 hne) hm (by rw [sub_smul, sub_eq_zero]; exact h)

include hL hU hfin in
/-- The multiples of a non-zero section have finite codimension. -/
theorem finite_coker_multiples {m : Γ(L, U)} (hm : m ≠ 0) :
    Module.Finite K (Γ(L, U) ⧸ LinearMap.range (multiples K (R := Γ(Y, U)) m)) := by
  have := nonempty_of_ne_zero hm
  have := hL.invertible_sections hU
  obtain ⟨a₀, ha₀, hspan⟩ := exists_ne_zero_forall_smul_mem_span (B := Γ(Y, U)) hm
  have := hfin a₀ ha₀
  have := finite_quotient_of_forall_smul_mem (k := K) _ a₀ hspan
  exact .equiv
    ((Submodule.Quotient.restrictScalarsEquiv K _).trans (cokerMultiples K Γ(Y, U) m).symm)

variable [IsLocallyNoetherian Y]

include hL hU halg hfin in
/-- The degree on an affine open set of a rational section `p` with `a p = m`. -/
theorem finsum_mem_eq_index_sub {V : Y.Opens} (hV : V ≤ U) {p : Γ(L, V)} (hp : p ≠ 0)
    {a : Γ(Y, U)} (ha : a ≠ 0) {m : Γ(L, U)} (hm : m ≠ 0)
    (h : L.res hV m = Y.presheaf.map (homOfLE hV).op a • p) :
    (multiples K (R := Γ(Y, U)) a).index - (multiples K (R := Γ(Y, U)) m).index =
        ∑ᶠ x ∈ (U : Set Y), L.orderAt p x * q.residueDegree x ∧
      ((U : Set Y) ∩ Function.support fun x ↦ L.orderAt p x * q.residueDegree x).Finite := by
  have := nonempty_of_ne_zero hp
  have := nonempty_of_ne_zero hm
  have ham : a • m ≠ 0 := hL.smul_ne_zero ha hm
  have hi : ∀ {n : Γ(L, U)}, n ≠ 0 → (multiples K (R := Γ(Y, U)) n).index =
      -Module.finrank K (Γ(L, U) ⧸ Submodule.span Γ(Y, U) {n}) := fun {n} hn ↦ by
    rw [LinearMap.index_of_injective (smul_left_injective hL hn),
      (cokerMultiples K Γ(Y, U) n).finrank_eq]
  have hcomp : (multiples K (R := Γ(Y, U)) (a • m)).index =
      (multiples K (R := Γ(Y, U)) m).index + (multiples K (R := Γ(Y, U)) a).index := by
    have : Module.Finite K (Γ(Y, U) ⧸ LinearMap.range (multiples K (R := Γ(Y, U)) a)) :=
      have := hfin a ha
      .equiv (cokerMultiples K Γ(Y, U) a).symm
    have := finite_coker_multiples hL hU hfin hm
    have : Module.Finite K (LinearMap.ker (multiples K (R := Γ(Y, U)) m)) := by
      rw [LinearMap.ker_eq_bot.2 (smul_left_injective hL hm)]
      infer_instance
    have : Module.Finite K (LinearMap.ker (multiples K (R := Γ(Y, U)) a)) := by
      rw [LinearMap.ker_eq_bot.2 fun r r' h ↦ mul_right_cancel₀ ha h]
      infer_instance
    rw [← LinearMap.index_comp]
    congr 1
    ext r
    exact (smul_smul r a m)
  obtain ⟨e, f⟩ := two_mul_sub_eq_finsum_mem (F := fun x ↦ L.orderAt p x * q.residueDegree x)
    (hL.finrank_quotient_span_singleton_and_finite hU halg hfin hm)
    (hL.finrank_quotient_span_singleton_and_finite hU halg hfin ham) fun x ↦ by
      rw [hL.orderAt_smul ha hm, orderAt_eq_add hL hV hp ha hm h]
      ring
  refine ⟨?_, f⟩
  rw [← e]
  have h₁ := hi hm
  have h₂ := hi ham
  omega

end Chart

include hU in
/-- A function on an affine open set of a curve over a field vanishes on a finite scheme. -/
theorem finite_quotient_span [LocallyOfFiniteType q] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    {a : Γ(Y, U)} (ha : a ≠ 0) :
    letI := (baseFunctions q U).toAlgebra
    Module.Finite K (Γ(Y, U) ⧸ Ideal.span {a}) := by
  let := (baseFunctions q U).toAlgebra
  have : Algebra.FiniteType K Γ(Y, U) :=
    (q.finiteType_appLE (isAffineOpen_top (Spec (.of K))) hU le_top).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)
  have : IsNoetherianRing Γ(Y, U) := Algebra.FiniteType.isNoetherianRing K _
  have : Nonempty U := by
    by_contra h
    exact ha (Y.sheaf.eq_of_locally_eq' (fun j : PEmpty.{u + 1} ↦ j.elim) U (fun j ↦ j.elim)
      (fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim) _ _ fun j ↦ j.elim)
  have : Ring.KrullDimLE 1 Γ(Y, U) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_le_iff_height_le]
    intro p hp
    let y : PrimeSpectrum Γ(Y, U) := ⟨p, hp⟩
    have hy : hU.fromSpec y ∈ U := hU.range_fromSpec.le (Set.mem_range_self y)
    let : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec y, hy⟩ : U)
    have : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec y)) p :=
      hU.isLocalization_stalk' y hy
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Y.presheaf.stalk (hU.fromSpec y)),
      ringKrullDim_stalk_eq_coheight]
    exact_mod_cast hdim _
  have h := isFiniteLength_quotient_span_singleton Γ(Y, U) (mem_nonZeroDivisors_of_ne_zero ha)
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at h
  have : IsArtinianRing (Γ(Y, U) ⧸ Ideal.span {a}) := isArtinian_of_tower Γ(Y, U) h.2
  exact Module.finite_of_isArtinianRing K _

end FurtherNotions.IntegralCurve
