import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.SpreadingOut

/-!
# Normal models of curves

Let `K` be a field, `F` an algebra over `K` and `t` an element of `F`. We study the elements of `F`
that are integral over `V[t]`, for subrings `V` of `K`. If they form a smooth algebra for `V = K`,
then they do so for all large normal subrings `V`.

## Main definitions

* `lineClosure R t`: the elements that are integral over `R[t]`.

## Main results

* `exists_adjoin_eq_lineClosure`: smoothness over large normal subrings.
-/

universe u

open Polynomial Filter

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The elements of an `R`-algebra that are integral over `R[t]`. -/
def lineClosure (R : Type*) {F : Type*} [CommRing R] [CommRing F] [Algebra R F] (t : F) :
    Subalgebra R F :=
  (integralClosure (Algebra.adjoin R {t}) F).restrictScalars R

section

variable (R : Type*) {F : Type*} [CommRing R] [CommRing F] [Algebra R F] (t : F)

/-- The coordinate of the line is integral over the line. -/
theorem self_mem_lineClosure : t ∈ lineClosure R t :=
  isIntegral_algebraMap (x := (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin R {t}))

variable {t} in
/-- An element that is integral over `R[t]` is so over `S[t]` for larger rings `S`. -/
theorem mem_lineClosure_of_tower (S : Type*) [CommRing S] [Algebra R S] [Algebra S F]
    [IsScalarTower R S F] {x : F} (hx : x ∈ lineClosure R t) : x ∈ lineClosure S t := by
  refine isIntegral_of_range_subset hx ?_
  rw [Subalgebra.setRange_algebraMap, Subalgebra.setRange_algebraMap]
  exact Algebra.adjoin_le (S := (Algebra.adjoin S {t}).restrictScalars R) Algebra.subset_adjoin

/-- For algebras over the polynomial ring `R[t]` this is the integral closure. -/
theorem lineClosure_algebraMap_X (F : Type*) [CommRing F] [Algebra R F] [Algebra R[X] F]
    [IsScalarTower R R[X] F] :
    lineClosure R (algebraMap R[X] F X) = (integralClosure R[X] F).restrictScalars R := by
  have h : Set.range (algebraMap (Algebra.adjoin R {algebraMap R[X] F X}) F) =
      Set.range (algebraMap R[X] F) := by
    have e : (aeval (algebraMap R[X] F X) : R[X] →ₐ[R] F) = IsScalarTower.toAlgHom R R[X] F :=
      algHom_ext (by simp)
    rw [Subalgebra.setRange_algebraMap, Algebra.adjoin_singleton_eq_range_aeval, e]
    rfl
  ext x
  exact ⟨fun hx ↦ isIntegral_of_range_subset hx h.le, fun hx ↦ isIntegral_of_range_subset hx h.ge⟩

end

/-- Each element that is integral over a line over `K` is integral over the line over a large
subring. -/
theorem eventually_mem_lineClosure (V : Type*) {K F : Type*} [CommRing V] [CommRing K] [Algebra V K]
    [CommRing F] [Algebra K F] {t x : F} (hx : x ∈ lineClosure K t) :
    ∀ᶠ V' : Subalgebra V K in largeSubalgebras V K, x ∈ lineClosure V' t :=
  eventually_isIntegral V hx

/-- Elements generated over the field of fractions of `V` have nonzero multiples by elements of `V`
that are generated over `V`. -/
theorem exists_smul_mem_adjoin {V K B : Type*} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] [CommRing B] [Algebra K B] [Algebra V B] [IsScalarTower V K B] {T : Set B}
    {x : B} (hx : x ∈ Algebra.adjoin K T) : ∃ v : V, v ≠ 0 ∧ v • x ∈ Algebra.adjoin V T := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap c =>
    obtain ⟨v, w, hw, rfl⟩ := IsFractionRing.div_surjective V c
    refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V K B, ← map_mul, mul_div_cancel₀ _
      ((map_ne_zero_iff _ (IsFractionRing.injective V K)).2 (nonZeroDivisors.ne_zero hw)),
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨w, hw, hy⟩ := hy
    refine ⟨v * w, mul_ne_zero hv hw, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact Subalgebra.smul_mem _ hx w
    · rw [mul_smul]; exact Subalgebra.smul_mem _ hy v
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨w, hw, hy⟩ := hy
    refine ⟨v * w, mul_ne_zero hv hw, ?_⟩
    rw [← smul_mul_smul_comm]
    exact mul_mem hx hy

/-- If the elements that are integral over the line over `K` form a smooth algebra, then so do those
that are integral over the line over a large normal subring, and they have the same generators. -/
theorem exists_adjoin_eq_lineClosure (V : Type*) {K : Type u} {F : Type*} [CommRing V] [Field K]
    [Algebra V K] [CommRing F] [Algebra K F] (t : F) [Algebra.Smooth K (lineClosure K t)] :
    ∃ T : Finset F, Algebra.adjoin K T = lineClosure K t ∧
      ∀ᶠ V' : Subalgebra V K in largeSubalgebras V K, IsIntegrallyClosed V' → IsFractionRing V' K →
        Algebra.adjoin V' (T : Set F) = lineClosure V' t ∧
          Algebra.Smooth V' (lineClosure V' t) := by
  classical
  let B := lineClosure K t
  obtain ⟨T, hT, hsm⟩ := exists_smooth_adjoin V (K := K) (B := B)
  let T' : Finset F := T.image B.val
  have hT' (V' : Subalgebra V K) : (Algebra.adjoin V' (T : Set B)).map (B.val.restrictScalars V') =
      Algebra.adjoin V' (T' : Set F) := by
    rw [AlgHom.map_adjoin, Finset.coe_image]
    rfl
  have hTB : Algebra.adjoin K (T' : Set F) = B := by
    rw [Finset.coe_image, ← AlgHom.map_adjoin, hT, Algebra.map_top, Subalgebra.range_val]
  have h : ∀ᶠ V' : Subalgebra V K in largeSubalgebras V K, ∀ x ∈ T, x.1 ∈ lineClosure V' t :=
    (eventually_all_finset T).2 fun x _ ↦ eventually_mem_lineClosure V x.2
  refine ⟨T', hTB, ?_⟩
  filter_upwards [hsm, h, eventually_mem_adjoin V (hTB.ge (self_mem_lineClosure K t))]
    with V' _ h ht hV _
  have : Algebra.Smooth V' (Algebra.adjoin V' (T' : Set F)) := by
    rw [← hT']
    exact .of_equiv ((Algebra.adjoin V' (T : Set B)).equivMapOfInjective _ Subtype.val_injective)
  suffices Algebra.adjoin V' (T' : Set F) = lineClosure V' t from ⟨this, this ▸ inferInstance⟩
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [← hT']
    exact Subalgebra.map_le.2 (Algebra.adjoin_le h)
  · have : Module.Flat V' K := IsLocalization.flat K (nonZeroDivisors V')
    have : Module.Flat V' F := .trans V' K F
    obtain ⟨v, hv, hvy⟩ := exists_smul_mem_adjoin (V := V')
      (hTB.ge (mem_lineClosure_of_tower V' K hy))
    refine mem_of_isIntegral_of_smooth _ (isIntegral_of_range_subset hy ?_) hv hvy
    rw [Subalgebra.setRange_algebraMap, Subalgebra.setRange_algebraMap]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 ht)

end ComparisonTheorems.GeometricCanonicalBasis
