/-
Complexes over the integers whose generators correspond with signs.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap

/-!
# Bijections with signs

Let the generators of two complexes over the integers correspond, and let the coefficients agree up
to signs of the generators.  The correspondence with the signs induces an isomorphism of the
homology.  For hat complexes it restricts to the subcomplexes on corresponding sets of generators.

## Main results

* `FurtherProofs.ContactClass.exists_equiv_of_signedBijection`: the isomorphism.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Function
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {G G' : Type*} {L : Set ℤ}

/-- The chains with the signs `ε` of the generators. -/
private def signChange (ε : G → ℤˣ) (L : Set ℤ) : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ) :=
  Finsupp.lsum ℤ fun p => (ε p.1 : ℤ) • Finsupp.lsingle p

private theorem signChange_single (ε : G → ℤˣ) (p : G × L) (k : ℤ) :
    signChange ε L (Finsupp.single p k) = Finsupp.single p ((ε p.1 : ℤ) * k) := by
  simp [signChange]

private theorem involutive_signChange (ε : G → ℤˣ) : Involutive (signChange ε L) :=
  LinearMap.congr_fun (f := signChange ε L ∘ₗ signChange ε L) (g := .id) <|
    Finsupp.lhom_ext fun p k => by
      rw [LinearMap.comp_apply, signChange_single, signChange_single, ← mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul, LinearMap.id_apply]

/-- The bijection `e` with the signs `ε` of the generators. -/
private def signedBijection (e : G ≃ G') (ε : G → ℤˣ) (L : Set ℤ) :
    (G × L →₀ ℤ) ≃ₗ[ℤ] (G' × L →₀ ℤ) :=
  (LinearEquiv.ofInvolutive _ (involutive_signChange ε)).trans
    (Finsupp.domLCongr (e.prodCongr (Equiv.refl L)))

private theorem signedBijection_single (e : G ≃ G') (ε : G → ℤˣ) (p : G × L) (k : ℤ) :
    signedBijection e ε L (Finsupp.single p k) = Finsupp.single (e p.1, p.2) ((ε p.1 : ℤ) * k) := by
  exact (congrArg (Finsupp.domLCongr (R := ℤ) (e.prodCongr (Equiv.refl L)))
    (signChange_single ε p k)).trans (Finsupp.domLCongr_single _ _ _)

/-- On hat complexes the endomorphism `U` vanishes. -/
private theorem lowerLevel_hat (G : Type*) : lowerLevel ℤ G Flavour.hat.levels = 0 :=
  Finsupp.lhom_ext fun p k => by
    have h : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
      have h1 : (p.2 : ℤ) = 0 := p.2.2
      have h2 : (p.2 : ℤ) - 1 = 0 := h
      omega
    simp [lowerLevel, h]

variable {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {e : G ≃ G'} {ε : G → ℤˣ}

private theorem signedBijection_comp (h : ∀ x y n, c' (e x) (e y) n = ε x * ε y * c x y n) :
    (signedBijection e ε L).toLinearMap ∘ₗ levelDifferential c L =
      levelDifferential c' L ∘ₗ (signedBijection e ε L).toLinearMap := by
  refine Finsupp.lhom_ext fun p k => ?_
  have h1 : ∀ f : G × L → (G × L →₀ ℤ),
      signedBijection e ε L (∑ᶠ q, f q) = ∑ᶠ q, signedBijection e ε L (f q) :=
    (signedBijection e ε L).toAddEquiv.map_finsum
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, signedBijection_single,
    levelDifferential, levelDifferential, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, map_smul, mul_comm, mul_smul, h1]
  refine congrArg (fun v : G' × L →₀ ℤ => k • v) (.trans (finsum_congr fun q => ?_)
    ((smul_finsum _ _).trans (finsum_comp_equiv (e.prodCongr (Equiv.refl L))).symm).symm)
  rw [signedBijection_single]
  show _ = (ε p.1 : ℤ) • Finsupp.single (e q.1, q.2) (c' (e p.1) (e q.1) (p.2 - q.2))
  rw [Finsupp.smul_single, h, smul_eq_mul, mul_assoc, ← mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]

/-- **Coefficients that correspond up to signs** of the generators have isomorphic homology. -/
theorem exists_equiv_of_signedBijection [Finite G'] {r : G → G' → Prop}
    (hr : ∀ x y, r x y ↔ y = e x) (h : ∀ x y n, c' (e x) (e y) n = ε x * ε y * c x y n) :
    ∃ E : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels,
      InducesOnHomology (levelMap (signedPointCoefficient r fun x _ => ε x) _) E.toLinearMap ∧
        ∀ {ι : Type*} [Preorder ι] {T : ι → Set G} {T' : ι → Set G'}, Monotone T →
          (∀ i x, e x ∈ T' i ↔ x ∈ T i) → RestrictsTo T T' E := by
  have := Fintype.ofFinite G'
  have hf x y n (h : signedPointCoefficient r (fun x _ => ε x) x y n ≠ 0) : n = 0 ∧ y = e x := by
    simp only [signedPointCoefficient, ne_eq, ite_eq_right_iff, not_forall] at h
    exact ⟨h.choose.1, (hr x y).1 h.choose.2⟩
  have h1 : levelMap (signedPointCoefficient r fun x _ => ε x) Flavour.hat.levels =
      (signedBijection e ε Flavour.hat.levels).toLinearMap := by
    refine Finsupp.lhom_ext fun p k => ?_
    rw [LinearEquiv.coe_coe, signedBijection_single, ← Finsupp.smul_single_one, map_smul]
    rw [levelMap_signedPointCoefficient_single, Finset.sum_eq_single (e p.1)]
    · simp [signedPointCoefficient, (hr p.1 _).2 rfl, mul_comm]
    · exact fun y _ hy => by
        rw [not_not.1 fun h0 => hy (hf p.1 y 0 h0).2, Finsupp.single_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c') (signedBijection_comp h)
    (L := Flavour.hat.levels) (by simp only [lowerLevel_hat, LinearMap.comp_zero,
      LinearMap.zero_comp])
  have hb := FloerTheory.InducesOnHomology.bijective_of_bijective hm
    (signedBijection e ε Flavour.hat.levels).bijective
  refine ⟨.ofBijective m hb, h1 ▸ hm, fun {ι _ T T'} hT hT' => restrictsTo_of_triangular (e := e)
    (wt := fun _ => (0 : ℕ)) (h1 ▸ hm) (fun x y n hn => by_contra fun h0 => hn.ne (hf x y n h0).1)
    (fun x => ?_) (fun x y h0 => .inl (hf x y 0 h0).2) hT (fun i j hij y hy => ?_)
    (fun i x hx y hy => by_contra fun h0 => hy ((hf x y 0 h0).2 ▸ (hT' i x).2 hx))
    fun i x => (hT' i x).1⟩
  · simp [signedPointCoefficient, (hr x _).2 rfl]
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact (hT' j x).2 (hT hij ((hT' i x).1 hy))

end FurtherProofs.ContactClass

end
