/-
The object cut out by the antisymmetriser of `N` points is the unit object.
-/
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.EndUnit
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.SkeinFunctorFull
import Canon.TensorCat.IdempotentCompletion

/-!
# The coupon isomorphism

Let `x` be a primitive `2N(N+K)`-th root of unity and `s = x ^ (-N)`.  A coupon out of which `N`
strands come followed by one into which they go is the empty tangle, so the two coupons are an
isomorphism between the unit object and the idempotent `g_N` of `N` points, the value of the other
composite.

* `Homfly.CouponSkeinCategory.couponOut_comp_couponIn`: the closed pair of coupons is `1`.
* `Homfly.CouponSkeinCategory.nonempty_couponIdem_iso_unit`: the isomorphism in the idempotent
  completion.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB VerlindeSL KazhdanWenzl

noncomputable section

namespace Homfly.CouponSkeinCategory

variable {N K : ℕ} {x s : ℂˣ}

/-- **The closed pair of coupons is the empty tangle.** -/
theorem couponOut_comp_couponIn (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    couponOut (k := ℂ) (N := N) x s ≫ couponIn x s =
      𝟙 (𝟙_ (CouponSkeinCategory ℂ N x s)) := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' (eq_inv_of_mul_eq_one_right hc)
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hR⟩ := hF.toIsMultitensor.rigid
  let _ := Ver.braided hc
  let _ : RightRigidCategory (Ver s N).1 := hR.toRightRigidCategory
  obtain ⟨G, hGb, hGa, hGl, -, ⟨e⟩⟩ :=
    Ver.exists_couponSkeinFunctor hc hN (by omega) hR.toRightRigidCategory
  have h1 := one_add_sq_ne_zero (q := s) hN (show N < orderOf (s ^ 2) by omega)
  obtain ⟨ν, ν', hνν', hν, -⟩ :=
    Ver.exists_det_morphisms hc (show N < orderOf (s ^ 2) by omega) h1
  let L : FreeLinear ℂ FT ⥤ (Ver s N).1 := FreeLinear.lift ℂ (inclusion x s) ⋙ G
  have : L.Additive := inferInstanceAs (FreeLinear.lift ℂ (inclusion x s) ⋙ G).Additive
  have : L.Linear ℂ := inferInstanceAs ((FreeLinear.lift ℂ (inclusion x s) ⋙ G).Linear ℂ)
  let _ : L.Braided := inferInstanceAs (FreeLinear.lift ℂ (inclusion x s) ⋙ G).Braided
  let P := powImageIso L (W := wordObj ℂ [false]) (show L.obj _ ≅ _ from e) N
  let g : tensorPow (Ver.vectorObj s N) N ⟶ tensorPow (Ver.vectorObj s N) N :=
    antisymmetriser x s (Ver.vectorObj s N) N
  let p := couponIn (k := ℂ) (N := N) x s ≫ couponOut x s
  have hp : G.map p = P.hom ≫ g ≫ P.inv := by
    rw [← Category.assoc,
      ← map_antisymmetriser L (show L.obj (wordObj ℂ [false]) ≅ _ from e) x s N,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg G.map ((couponIn_comp_couponOut x s).trans (combValue_eq_lift_map x s _))
  obtain ⟨hgg, hg0⟩ : g ≫ g = g ∧ g ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    let R := rightPowIso (Ver.vectorObj s (m + 1)) (m + 1)
    have hg : g = (R.inv ≫ ν') ≫ (ν ≫ R.hom) := by
      refine (Ver.antisymmetriser_eq hc h1 (by omega)).trans ?_
      rw [Category.assoc]
      exact congrArg (R.inv ≫ ·)
        ((congrArg (· ≫ R.hom) hν.symm).trans (Category.assoc _ _ _))
    have hR1 : (ν ≫ R.hom) ≫ R.inv ≫ ν' = 𝟙 _ := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, hνν']
    have hgg : g ≫ g = g := by
      rw [hg, Category.assoc, ← Category.assoc (ν ≫ R.hom), hR1, Category.id_comp]
    refine ⟨hgg, fun h0 => hF.unit_end.1.ne (one_ne_zero (α := ℂ)) ?_⟩
    rw [map_one, map_zero]
    change 𝟙 (𝟙_ (Ver s (m + 1)).1) = 0
    rw [← Category.comp_id (𝟙 (𝟙_ (Ver s (m + 1)).1)), ← hR1]
    calc _ = (ν ≫ R.hom) ≫ ((R.inv ≫ ν') ≫ (ν ≫ R.hom)) ≫ R.inv ≫ ν' := by
          simp only [Category.assoc, reassoc_of% hR1]
      _ = 0 := by rw [← hg, h0, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨c, hout⟩ := exists_smul_id_unit x s (by omega)
    (couponOut (k := ℂ) (N := N) x s ≫ couponIn x s)
  have hpp : p ≫ p = c • p := by
    change (couponIn x s ≫ couponOut x s) ≫ couponIn x s ≫ couponOut x s =
      c • (couponIn x s ≫ couponOut x s)
    rw [Category.assoc, ← Category.assoc (couponOut x s) (couponIn x s), hout, Linear.smul_comp,
      Category.id_comp,
      Linear.comp_smul]
  have hcg : c • g = g := by
    have h := congrArg G.map hpp
    rw [G.map_comp, G.map_smul, hp] at h
    have h' : (P.hom ≫ g ≫ P.inv) ≫ P.hom ≫ g ≫ P.inv = c • (P.hom ≫ g ≫ P.inv) := h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hgg] at h'
    rw [← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono] at h'
    exact h'.symm
  have hc1 : c = 1 := by
    by_contra hne
    refine hg0 ((smul_eq_zero.1 (show (c - 1) • g = 0 by
      rw [sub_smul, one_smul, hcg, sub_self])).resolve_left (sub_ne_zero.2 hne))
  rw [hout, hc1, one_smul]

/-- **The idempotent `g_N` of `N` points cuts out the unit object.** -/
theorem nonempty_couponIdem_iso_unit (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    ∃ h : combValue (N := N) x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N) ≫
          combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N) =
        combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N),
      Nonempty (TensorCat.idempotentCompletion.mk
          ((inclusion (k := ℂ) (N := N) x s).obj (couponPoints ℂ N))
          (combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N)) h ≅
        𝟙_ (TensorCat.idempotentCompletion (CouponSkeinCategory ℂ N x s))) := by
  have h1 := couponOut_comp_couponIn hN hK hxs hx
  have h2 := couponIn_comp_couponOut (k := ℂ) (N := N) x s
  refine ⟨?_, ⟨⟨⟨couponIn x s, ?_⟩, ⟨couponOut x s, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [← h2, Category.assoc, reassoc_of% h1]
  · change combValue x s _ _ _ ≫ couponIn x s ≫ 𝟙 _ = couponIn x s
    rw [Category.comp_id, ← h2, Category.assoc, h1]
    exact Category.comp_id _
  · change 𝟙 _ ≫ couponOut x s ≫ combValue x s _ _ _ = couponOut x s
    rw [Category.id_comp, ← h2, reassoc_of% h1]
  · exact Idempotents.Karoubi.Hom.ext h2
  · exact Idempotents.Karoubi.Hom.ext h1

end Homfly.CouponSkeinCategory

end
