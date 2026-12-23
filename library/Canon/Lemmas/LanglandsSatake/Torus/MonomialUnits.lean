import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Divisor
import Mathlib.RingTheory.Prime

/-!
# Rational functions which are units off prime equations

On an integral scheme let finitely many functions be prime in the local ring at a point and let an
open set be, near the point, where all of them are units.  A rational function which is a unit on
this open set is near the point a unit times a monomial in the functions; if it is also a unit
somewhere on the zero set of each function away from those of the others, it is a unit near the
point.  No normality is used.

## Main results

* `LanglandsSatake.exists_eq_mul_prod_zpow`: the monomial.
* `LanglandsSatake.exists_isRationalUnit_of_forall_exists`: units on the components are units.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace LanglandsSatake

/-- A factor of a power of a product of primes is associated to a monomial in them. -/
theorem exists_associated_prod_pow {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι]
    {p : ι → R} (hp : ∀ i, Prime (p i)) {a b : R} {N : ℕ} (h : a * b = (∏ i, p i) ^ N) :
    ∃ e : ι → ℕ, Associated a (∏ i, p i ^ e i) := by
  classical
  have h' : a * b = 1 * ∏ x ∈ (Finset.univ : Finset (ι × Fin N)), p x.1 := by
    rw [h, one_mul, Fintype.prod_prod_type]
    simp [Finset.prod_pow]
  obtain ⟨t, v, c, d, -, -, hcd, ha, -⟩ := mul_eq_mul_prime_prod (fun x _ => hp x.1) h'
  refine ⟨fun i => (t.filter fun x => x.1 = i).card, ?_⟩
  have ht : ∏ x ∈ t, p x.1 = ∏ i, p i ^ (t.filter fun x => x.1 = i).card := by
    rw [← Finset.prod_fiberwise t Prod.fst]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl fun x hx => congrArg p (Finset.mem_filter.1 hx).2, Finset.prod_const]
  rw [ha, ht]
  exact (associated_isUnit_mul_left_iff (isUnit_iff_exists_inv.2 ⟨d, hcd.symm⟩)).2 (Associated.refl _)

variable {Y : Scheme.{u}} [IsIntegral Y] {U V : Y.Opens} [Nonempty U]
  {ι : Type*} [Fintype ι] {τ : ι → Γ(Y, V)}

/-- **A unit off prime equations is a monomial** in them times a unit, near the point. -/
theorem exists_eq_mul_prod_zpow {y : Y} (hyV : y ∈ V) {f : Y.functionFieldˣ}
    (hp : ∀ i, Prime (Y.presheaf.germ V y hyV (τ i)))
    (hU : ∀ z (hz : z ∈ V), z ∈ U ↔ ∀ i, IsUnit (Y.presheaf.germ V z hz (τ i)))
    (hf : IsRationalUnit (V ⊓ U) f) {T : ι → Y.functionFieldˣ}
    (hT : ∀ i, haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
      (T i : Y.functionField) = Y.germToFunctionField V (τ i)) :
    ∃ W : Y.Opens, y ∈ W ∧ ∃ (v : Y.functionFieldˣ) (e : ι → ℤ),
      IsRationalUnit W v ∧ f = v * ∏ i, T i ^ e i := by
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV₀, hle⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ (V : Set Y) from hyV) V.2
  have hle' : V₀ ≤ V := hle
  have : Nonempty V₀ := ⟨⟨y, hyV₀⟩⟩
  let P : Γ(Y, V₀) := Y.presheaf.map (homOfLE hle').op (∏ i, τ i)
  have hgermP : ∀ z (hz : z ∈ V₀), Y.presheaf.germ V₀ z hz P =
      ∏ i, Y.presheaf.germ V z (hle' hz) (τ i) := fun z hz =>
    (Y.presheaf.germ_res_apply (homOfLE hle') z hz _).trans (map_prod _ _ _)
  have hD : ∀ z, z ∈ Y.basicOpen P ↔ z ∈ V₀ ∧ z ∈ U := by
    intro z
    constructor
    · intro hz
      have hz₀ : z ∈ V₀ := Y.basicOpen_le P hz
      refine ⟨hz₀, (hU z (hle' hz₀)).2 fun i => ?_⟩
      have hu := (Y.mem_basicOpen P z hz₀).1 hz
      rw [hgermP z hz₀] at hu
      exact IsUnit.prod_iff.1 hu i (Finset.mem_univ i)
    · rintro ⟨hz₀, hzU⟩
      rw [Y.mem_basicOpen P z hz₀, hgermP z hz₀]
      exact IsUnit.prod_iff.2 fun i _ => (hU z (hle' hz₀)).1 hzU i
  have : Nonempty (Y.basicOpen P) := by
    obtain ⟨z, hz⟩ := nonempty_inf V₀ U
    exact ⟨⟨z, (hD z).2 hz⟩⟩
  obtain ⟨s, hs⟩ := IsRationalUnit.mono
    (show Y.basicOpen P ≤ V ⊓ U from fun z hz => ⟨hle' ((hD z).1 hz).1, ((hD z).1 hz).2⟩) hf
  have := hV₀.isLocalization_basicOpen P
  -- clear the denominators
  have hclear : ∀ x : Γ(Y, Y.basicOpen P), ∃ (n : ℕ) (a : Γ(Y, V₀)),
      Y.germToFunctionField (Y.basicOpen P) x * Y.germToFunctionField V₀ P ^ n =
        Y.germToFunctionField V₀ a := by
    intro x
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj P x
    refine ⟨n, a, ?_⟩
    have hres : ∀ c : Γ(Y, V₀), Y.germToFunctionField (Y.basicOpen P)
        (algebraMap Γ(Y, V₀) Γ(Y, Y.basicOpen P) c) = Y.germToFunctionField V₀ c := fun c =>
      germToFunctionField_res (Y.basicOpen_le P) c
    rw [← hres a, ← ha, map_mul, map_pow, hres]
  obtain ⟨n, a₀, ha₀⟩ := hclear (s : Γ(Y, Y.basicOpen P))
  obtain ⟨m, b₀, hb₀⟩ := hclear ((s⁻¹ : Γ(Y, Y.basicOpen P)ˣ) : Γ(Y, Y.basicOpen P))
  have hs' : Y.germToFunctionField (Y.basicOpen P) ((s⁻¹ : Γ(Y, Y.basicOpen P)ˣ) : Γ(Y, _)) =
      ((f⁻¹ : Y.functionFieldˣ) : Y.functionField) := by
    rw [Units.val_inv_eq_inv_val, ← hs]
    exact map_units_inv (Y.germToFunctionField (Y.basicOpen P)).hom s
  rw [hs] at ha₀
  rw [hs'] at hb₀
  let F := algebraMap (Y.presheaf.stalk y) Y.functionField
  have hF : ∀ c : Γ(Y, V₀), F (Y.presheaf.germ V₀ y hyV₀ c) = Y.germToFunctionField V₀ c :=
    fun c => Y.algebraMap_germ_eq_germToFunctionField hyV₀ c
  have hinj : Function.Injective F := IsFractionRing.injective _ _
  have hTF : ∀ i, F (Y.presheaf.germ V y hyV (τ i)) = (T i : Y.functionField) := fun i => by
    rw [hT i]
    exact Y.algebraMap_germ_eq_germToFunctionField hyV _
  have hPy := hgermP y hyV₀
  have hab : Y.presheaf.germ V₀ y hyV₀ a₀ * Y.presheaf.germ V₀ y hyV₀ b₀ =
      (∏ i, Y.presheaf.germ V y hyV (τ i)) ^ (n + m) := by
    refine hinj ?_
    rw [← hPy, map_mul, map_pow, hF, hF, hF, ← ha₀, ← hb₀, mul_mul_mul_comm, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul, pow_add]
  obtain ⟨e, he⟩ := exists_associated_prod_pow hp hab
  obtain ⟨c, hc⟩ := he.symm
  obtain ⟨O, hyO, c₀, hc₀⟩ := Y.presheaf.exists_germ_eq (c : Y.presheaf.stalk y)
  have hyW : y ∈ Y.basicOpen c₀ := (Y.mem_basicOpen c₀ y hyO).2 (hc₀ ▸ c.isUnit)
  have : Nonempty O := ⟨⟨y, hyO⟩⟩
  let v : Y.functionFieldˣ := Units.map F.toMonoidHom c
  refine ⟨Y.basicOpen c₀, hyW, v, fun i => (e i : ℤ) - n, ?_, ?_⟩
  · refine @fun _ => ⟨(Y.toRingedSpace.isUnit_res_basicOpen c₀).unit, ?_⟩
    refine (germToFunctionField_res (Y.basicOpen_le c₀) c₀).trans ?_
    rw [← Y.algebraMap_germ_eq_germToFunctionField hyO]
    exact congrArg F hc₀
  · have hP : Y.germToFunctionField V₀ P = ∏ i, (T i : Y.functionField) := by
      rw [← hF, hPy, map_prod]
      exact Finset.prod_congr rfl fun i _ => hTF i
    have h1 : f * (∏ i, T i) ^ n = v * ∏ i, T i ^ e i := by
      refine Units.ext ?_
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod]
      rw [← hP, ha₀, ← hF a₀, ← hc, map_mul, map_prod, mul_comm]
      simp only [map_pow, hTF]
      rfl
    rw [eq_mul_inv_of_mul_eq h1, mul_assoc, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    simp [zpow_sub, zpow_natCast]

omit [Nonempty U] in
/-- No power but the zeroth of a non-unit is a unit. -/
theorem eq_zero_of_isRationalUnit_zpow {y : Y} (hyV : y ∈ V) (σ : Γ(Y, V))
    (hσ : ¬ IsUnit (Y.presheaf.germ V y hyV σ)) {T : Y.functionFieldˣ}
    (hT : haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
      (T : Y.functionField) = Y.germToFunctionField V σ)
    {W : Y.Opens} (hyW : y ∈ W) {e : ℤ} (he : IsRationalUnit W (T ^ e)) : e = 0 := by
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have : Nonempty W := ⟨⟨y, hyW⟩⟩
  have key : ∀ n : ℕ, IsRationalUnit W (T ^ n) → n = 0 := by
    intro n hn
    obtain ⟨s, hs⟩ := hn
    by_contra h0
    refine hσ ((isUnit_pow_iff h0).1 ?_)
    have hg : Y.presheaf.germ V y hyV σ ^ n = Y.presheaf.germ W y hyW s := by
      refine IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField ?_
      rw [map_pow, Y.algebraMap_germ_eq_germToFunctionField hyV,
        Y.algebraMap_germ_eq_germToFunctionField hyW, hs, Units.val_pow_eq_pow_val, hT]
    exact hg ▸ s.isUnit.map _
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · simpa using key n (by rwa [zpow_natCast] at he)
  · refine neg_eq_zero.2 (Int.ofNat_eq_zero.2 (key n ?_))
    rw [isRationalUnit_iff_mem_range] at he ⊢
    rw [zpow_neg, zpow_natCast] at he
    exact inv_mem_iff.1 he

/-- **Units on the components are units**: a unit off prime equations which is also a unit near
a point of each zero set off the others is a unit near the point. -/
theorem exists_isRationalUnit_of_forall_exists {y : Y} (hyV : y ∈ V) {f : Y.functionFieldˣ}
    (hp : ∀ i, Prime (Y.presheaf.germ V y hyV (τ i)))
    (hU : ∀ z (hz : z ∈ V), z ∈ U ↔ ∀ i, IsUnit (Y.presheaf.germ V z hz (τ i)))
    (hf : IsRationalUnit (V ⊓ U) f)
    (hη : ∀ i, ∃ (η : Y) (hη : η ∈ V), η ⤳ y ∧ ¬ IsUnit (Y.presheaf.germ V η hη (τ i)) ∧
      (∀ j ≠ i, IsUnit (Y.presheaf.germ V η hη (τ j))) ∧
      ∃ W : Y.Opens, η ∈ W ∧ IsRationalUnit W f) :
    ∃ W : Y.Opens, y ∈ W ∧ IsRationalUnit W f := by
  classical
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hne : ∀ i, Y.germToFunctionField V (τ i) ≠ 0 := fun i h0 => (hp i).ne_zero <| by
    refine IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField ?_
    rw [Y.algebraMap_germ_eq_germToFunctionField hyV, map_zero]
    exact h0
  obtain ⟨W, hyW, v, e, hv, hfe⟩ := exists_eq_mul_prod_zpow hyV hp hU hf
    (T := fun i => Units.mk0 _ (hne i)) fun i => rfl
  suffices he : ∀ i, e i = 0 by
    refine ⟨W, hyW, ?_⟩
    have hfv : f = v := hfe.trans (by simp [he])
    exact hfv ▸ @hv
  intro i
  obtain ⟨η, hηV, hspec, hni, hother, Wf, hηWf, hWf⟩ := hη i
  let W' : Y.Opens := Wf ⊓ W ⊓ ⟨⋂ j, (Y.basicOpen (τ (j : {j // j ≠ i}).1) : Set Y),
    isOpen_iInter_of_finite fun j => (Y.basicOpen (τ j.1)).2⟩
  have hηW' : η ∈ W' := ⟨⟨hηWf, hspec.mem_open W.2 hyW⟩,
    Set.mem_iInter.2 fun j => (Y.mem_basicOpen (τ j.1) η hηV).2 (hother j.1 j.2)⟩
  have : Nonempty W' := ⟨⟨η, hηW'⟩⟩
  refine eq_zero_of_isRationalUnit_zpow (W := W') hηV (τ i) hni (T := Units.mk0 _ (hne i)) rfl
    hηW' ?_
  rw [isRationalUnit_iff_mem_range]
  let H := (Units.map (Y.germToFunctionField W').hom.toMonoidHom).range
  have h1 : f ∈ H := isRationalUnit_iff_mem_range.1
    (IsRationalUnit.mono (inf_le_left.trans inf_le_left) hWf)
  have h2 : v ∈ H := isRationalUnit_iff_mem_range.1
    (IsRationalUnit.mono (inf_le_left.trans inf_le_right) @hv)
  have h3 : ∀ j ≠ i, Units.mk0 _ (hne j) ∈ H := fun j hj => by
    have hj' : W' ≤ Y.basicOpen (τ j) := fun z hz => Set.mem_iInter.1 hz.2 ⟨j, hj⟩
    have : Nonempty (Y.basicOpen (τ j)) := ⟨⟨η, hj' hηW'⟩⟩
    refine isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono hj' ?_)
    exact @fun _ => ⟨(Y.toRingedSpace.isUnit_res_basicOpen (τ j)).unit,
      germToFunctionField_res (Y.basicOpen_le (τ j)) (τ j)⟩
  have h4 : ∏ j ∈ Finset.univ.erase i, Units.mk0 _ (hne j) ^ e j ∈ H :=
    prod_mem fun j hj => H.zpow_mem (h3 j (Finset.ne_of_mem_erase hj)) _
  have h5 : Units.mk0 _ (hne i) ^ e i =
      v⁻¹ * f * (∏ j ∈ Finset.univ.erase i, Units.mk0 _ (hne j) ^ e j)⁻¹ := by
    rw [hfe, inv_mul_cancel_left, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      mul_inv_cancel_right]
  rw [h5]
  exact H.mul_mem (H.mul_mem (H.inv_mem h2) h1) (H.inv_mem h4)

end LanglandsSatake
