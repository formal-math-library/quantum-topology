/-
The degree of the inverse image of a vector bundle on the curve of a finite extension.
-/
import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Lemmas.LanglandsStatement.RankOne.TopDeRhamCover
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.InverseImage

/-!
# Degrees of inverse images

On the curve of an extension of degree `n` of a curve field the degrees of vector bundles and of
their subbundles are multiplied by `n`, because the places over one place, counted with their
ramification indices, are `n`.

## Main results

* `CurveField.exists_ord_algebraMap_eq`, `CurveField.finsum_ord_algebraMap`: the places over one
  place.
* `CurveField.bundleDegree_pull`, `CurveField.bundleDegree_restrict_pull`: the degrees.
-/

open AlgebraicSet Module IntermediateField

namespace CurveField

variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k]

/-- The order at a place is that at the place below times the ramification index. -/
theorem exists_ord_algebraMap_eq (y : Place k K') :
    ∃ e : ℤ, 0 < e ∧ ∀ f : K, ord y (algebraMap K K' f) = e * ord (below K y) f := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one (below K y)
  have h0 {f : K} (hf : f ≠ 0) (h : ord (below K y) f = 0) : ord y (algebraMap K K' f) = 0 := by
    have h1 := (mem_ring_iff y ((map_ne_zero _).2 hf)).1
      (mem_ring_below.1 ((mem_ring_iff (below K y) hf).2 h.ge))
    have h2 := (mem_ring_iff y ((map_ne_zero _).2 (inv_ne_zero hf))).1 (mem_ring_below.1
      ((mem_ring_iff (below K y) (inv_ne_zero hf)).2 (by rw [ord_inv, h, neg_zero])))
    rw [map_inv₀, ord_inv] at h2
    omega
  refine ⟨ord y (algebraMap K K' π), ?_, fun f ↦ ?_⟩
  · have h : π⁻¹ ∉ (below K y).ring := notMem_ring_of_ord_neg _ (by rw [ord_inv]; omega)
    rw [mem_ring_below] at h
    have := ord_neg_of_notMem y h
    rw [map_inv₀, ord_inv] at this
    omega
  · rcases eq_or_ne f 0 with rfl | hf
    · simp
    have h := h0 (mul_ne_zero hf (zpow_ne_zero _ hπ0)) (ord_mul_zpow_neg _ hf hπ0 hπ)
    rw [map_mul, map_zpow₀, ord_mul _ ((map_ne_zero _).2 hf)
      (zpow_ne_zero _ ((map_ne_zero _).2 hπ0)), ord_zpow] at h
    linarith

omit [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k] in
variable (k K') in
/-- The degree over a simple subfield in a finite extension. -/
theorem finrank_adjoin_algebraMap (t : K) :
    finrank k⟮algebraMap K K' t⟯ K' = finrank K K' * finrank k⟮t⟯ K := by
  let i : k⟮t⟯ ≃ₐ[k] k⟮algebraMap K K' t⟯ :=
    (k⟮t⟯.equivMap (IsScalarTower.toAlgHom k K K')).trans (equivOfEq (by
      rw [adjoin_map, Set.image_singleton]; rfl))
  rw [mul_comm, finrank_mul_finrank k⟮t⟯ K K']
  exact (Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv (RingEquiv.refl K')
    (RingHom.ext fun c ↦ rfl)).symm

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The inverses of the zeros are the poles. -/
theorem ord_inv_pos_iff (x : Place k K) (f : K) : 0 < x.ord f⁻¹ ↔ f ∉ x.ring := by
  rw [← x.ord_nonneg_iff, Place.ord_inv]
  omega

variable (K') in
/-- **The places over one place count the degree of the extension.** -/
theorem finsum_ord_algebraMap [CharZero k] (x : Place k K) (f : K) :
    ∑ᶠ y ∈ {y : Place k K' | below K y = x}, ord y (algebraMap K K' f) =
      finrank K K' * ord x f := by
  have := isCurveField_of_finiteDimensional k K K'
  obtain ⟨t, ht, htx, hreg⟩ := exists_pole_eq x
  have ht' : Transcendental k t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  obtain ⟨s, hs, h⟩ := Place.exists_sum_ord_eq_finrank
    (IsCurveField.trdeg_eq_one (k := k) (K := K)).le ht'
  obtain ⟨s', hs', h'⟩ := Place.exists_sum_ord_eq_finrank
    (IsCurveField.trdeg_eq_one (k := k) (K := K')).le
    ((transcendental_algebraMap_iff (algebraMap K K').injective).2 ht')
  have hx (z : Place k K) : t ∉ z.ring ↔ z = x :=
    ⟨fun h ↦ by_contra fun hz ↦ h (hreg z hz), fun h ↦ h ▸ htx⟩
  obtain rfl : s = {x} := by
    ext z
    rw [hs, ord_inv_pos_iff, hx, Finset.mem_singleton]
  have hfib : {y : Place k K' | below K y = x} = s' := by
    ext y
    rw [Finset.mem_coe, hs', map_inv₀, ord_inv_pos_iff, ← mem_ring_below, hx]
    rfl
  choose e he heq using exists_ord_algebraMap_eq (k := k) (K := K) (K' := K')
  have hsum (g : K) : ∑ y ∈ s', ord y (algebraMap K K' g) = (∑ y ∈ s', e y) * ord x g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [heq, show below K y = x from hfib.ge hy]
  rw [Finset.sum_singleton] at h
  have hm : 0 < ord x t⁻¹ := (ord_inv_pos_iff x t).2 htx
  rw [hfib, finsum_mem_coe_finset, hsum]
  congr 1
  refine mul_right_cancel₀ hm.ne' ?_
  rw [← hsum]
  refine h'.trans ?_
  rw [finrank_adjoin_algebraMap, Nat.cast_mul, ← h]
  rfl

/-- The degree of the inverse image of a divisor. -/
theorem finsum_ord_algebraMap_below [CharZero k] {d : Place k K → K}
    (hd : (Function.support fun x ↦ ord x (d x)).Finite) :
    ∑ᶠ y : Place k K', ord y (algebraMap K K' (d (below K y))) =
      finrank K K' * ∑ᶠ x, ord x (d x) := by
  have h1 (x : Place k K) : finrank K K' * ord x (d x) =
      ∑ᶠ y ∈ {y : Place k K' | below K y = x}, ord y (algebraMap K K' (d (below K y))) :=
    (finsum_ord_algebraMap K' x (d x)).symm.trans (finsum_mem_congr rfl fun y hy ↦ by
      rw [show below K y = x from hy])
  rw [← finsum_mem_support fun x ↦ ord x (d x), mul_finsum_mem,
    finsum_mem_congr rfl fun x _ ↦ h1 x, ← finsum_mem_biUnion (fun x _ x' _ h ↦ ?_) hd
      fun x _ ↦ finite_setOf_below_eq K' x, ← finsum_mem_univ]
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun y ↦ and_congr_left fun hy ↦
      iff_of_true trivial (Set.mem_biUnion (fun h ↦ hy ?_) rfl))
    obtain ⟨e, -, he⟩ := exists_ord_algebraMap_eq (K := K) y
    exact (he _).trans (mul_eq_zero_of_right e h)
  · exact Set.disjoint_left.2 fun y hy hy' ↦ h (hy.symm.trans hy')

variable {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup V'] [Module k V'] [Module K V'] [Module K' V'] [IsScalarTower k K' V']
  [IsScalarTower K K' V'] [FiniteDimensional K V] {L : Place k K → Submodule k V} {ι : V →ₗ[K] V'}

/-- **The degree of the inverse image of a vector bundle.** -/
theorem bundleDegree_pull [CharZero k] (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι) :
    bundleDegree (pull ι L : Place k K' → Submodule k V') = finrank K K' * bundleDegree L := by
  have := isCurveField_of_finiteDimensional k K K'
  have h : finrank K' V' = finrank K V := by
    simpa using finrank_eq_card_basis (hι.basis (finBasis K V))
  let b := finBasis K V
  choose bx hbx using hL.exists_basis
  obtain ⟨-, h1, h2⟩ := chi_eq b bx hbx (hL.finite_setOf_ne b)
  obtain ⟨-, h3, h4⟩ := chi_eq (hι.basis b) (fun y ↦ hι.basis (bx (below K y)))
    (fun y ↦ pull_eq_basisLattice hι (hbx _)) ((hL.pull hι).finite_setOf_ne _)
  rw [bundleDegree, bundleDegree, h2, h4, h, Fintype.card_fin,
    finsum_congr fun y ↦ by rw [hι.det_basis], finsum_ord_algebraMap_below h1]
  ring

/-- **The degree of the inverse image of a subbundle.** -/
theorem bundleDegree_restrict_pull [CharZero k] (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι)
    (W : Submodule K V) :
    bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') (Submodule.span K' (ι '' W))) =
      finrank K K' * bundleDegree (restrict L W) := by
  rw [← pull_restrict hL hι, bundleDegree_pull (hL.restrict W) (isBaseChange_subspaceMap hι W)]

/-- **The degree of the inverse image of a quotient.** -/
theorem bundleDegree_quotient_pull [CharZero k] (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι)
    (W : Submodule K V) :
    bundleDegree (quotient (pull ι L : Place k K' → Submodule k V') (Submodule.span K' (ι '' W))) =
      finrank K K' * bundleDegree (quotient L W) := by
  rw [← pull_quotient hL hι, bundleDegree_pull (hL.quotient W) (isBaseChange_quotientMap hι W)]

end CurveField
