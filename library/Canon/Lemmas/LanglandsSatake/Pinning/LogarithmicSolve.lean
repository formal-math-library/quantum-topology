import Canon.Lemmas.ClassicalLanglands.LocalFrame.Adapted
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsSatake.Pinning.LocusFunctions

/-!
# The twisted constants along a coordinate subspace

On a basic open subset of affine space let a unit `g`, non-constant on a coordinate subspace,
replace one of the coordinates along it. Modulo the ideal of the subspace the constants are the
only functions whose derivatives along the other new coordinates vanish and whose derivative `a'`
along `g` satisfies `(g a')' = 0`: the functions on the subspace form a localisation of a
polynomial ring, so this is the logarithmic equation there.

## Main results

* `LanglandsSatake.exists_sub_algebraMap_mem_of_polynomial`: the statement on a basic open subset.
-/

noncomputable section

open DerivedGeometry MvPolynomial

namespace LanglandsSatake

variable {k : Type*} [Field k] [CharZero k] {B : Type*} [CommRing B] [Algebra k B] {d q : ℕ}

omit [CharZero k] in
/-- The image of a polynomial in the old coordinates of the subspace has as derivatives the images
of its partial derivatives. -/
theorem quotientDeriv_aeval (c : CoordinateSystem k B (Fin d ⊕ Fin q)) (i : Fin d)
    (p : MvPolynomial (Fin d) k) :
    c.quotientDeriv i (aeval (fun j => Ideal.Quotient.mk c.subspaceIdeal (c.coord (.inl j))) p) =
      aeval (fun j => Ideal.Quotient.mk c.subspaceIdeal (c.coord (.inl j))) (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, c.quotientDeriv_mk, c.deriv_coord,
      Derivation.leibniz, pderiv_X]
    rcases eq_or_ne i j with rfl | h
    · simp [mul_comm]
    · simp [h, mul_comm]

section Polynomial

variable {V : Type*} [CommRing V] [Algebra k V]
  (e : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] V)

/-- The restriction of the functions to the subspace. -/
def subspaceRestriction : V →ₐ[k] MvPolynomial (Fin d) k :=
  (aeval (Sum.elim X 0) : MvPolynomial (Fin d ⊕ Fin q) k →ₐ[k] MvPolynomial (Fin d) k).comp
    e.symm.toAlgHom

omit [CharZero k] in
theorem subspaceRestriction_aeval (p : MvPolynomial (Fin d) k) :
    subspaceRestriction e (aeval (fun j => e (X (.inl j))) p) = p := by
  have h : (subspaceRestriction e).comp (aeval fun j => e (X (.inl j))) = AlgHom.id k _ :=
    algHom_ext fun j => by simp [subspaceRestriction]
  exact AlgHom.congr_fun h p

omit [CharZero k] in
/-- The functions vanishing on the subspace are its ideal. -/
theorem subspaceRestriction_eq_zero_iff (v : V) :
    subspaceRestriction e v = 0 ↔
      v ∈ (CoordinateSystem.ofMvPolynomial e).subspaceIdeal := by
  set I := (CoordinateSystem.ofMvPolynomial e).subspaceIdeal
  have hι : (Ideal.Quotient.mkₐ k I).comp ((aeval fun j => e (X (.inl j))).comp
      (subspaceRestriction e)) = Ideal.Quotient.mkₐ k I := by
    refine AlgHom.ext fun w => ?_
    obtain ⟨p, rfl⟩ := e.surjective w
    refine AlgHom.congr_fun (algHom_ext (f := ((Ideal.Quotient.mkₐ k I).comp
      ((aeval fun j => e (X (.inl j))).comp (subspaceRestriction e))).comp e.toAlgHom)
      (g := (Ideal.Quotient.mkₐ k I).comp e.toAlgHom) fun i => ?_) p
    rcases i with i | i
    · simp [subspaceRestriction]
    · simp only [AlgHom.coe_comp, Function.comp_apply]
      simpa [subspaceRestriction] using
        (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩) :
          Ideal.Quotient.mk I (e (X (.inr i))) = 0).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := AlgHom.congr_fun hι v
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, h, map_zero, map_zero, eq_comm,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
  · refine (show I ≤ RingHom.ker (subspaceRestriction e) from Ideal.span_le.2 ?_) h
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, subspaceRestriction, CoordinateSystem.ofMvPolynomial_coord]

variable [Algebra V B] [IsScalarTower k V B] {f : V} [IsLocalization.Away f B]

/-- **The twisted constants on a basic open subset of affine space.** -/
theorem exists_sub_algebraMap_mem_of_polynomial
    (hf : f ∉ (CoordinateSystem.ofMvPolynomial e).subspaceIdeal) {h : V}
    (hG : ∀ r : k, h - algebraMap k V r ∉ (CoordinateSystem.ofMvPolynomial e).subspaceIdeal)
    {n : ℕ} (c' : CoordinateSystem k B (Fin n)) (ι : Fin d ⊕ Fin q ≃ Fin n) (es : Fin q ↪ Fin n)
    (hes : ∀ j, es j = ι (.inr j)) {l : Fin d} (g : Bˣ) (hgh : (g : B) = algebraMap V B h)
    (hl : c'.coord (ι (.inl l)) = g)
    (hne : ∀ i, i ≠ Sum.inl l → c'.coord (ι i) = algebraMap V B (e (X i))) (a : B)
    (h₁ : ∀ j, j ∉ Set.range es → j ≠ ι (.inl l) →
      c'.deriv j a ∈ Ideal.span (Set.range fun j => c'.coord (es j)))
    (h₂ : c'.deriv (ι (.inl l)) (g * c'.deriv (ι (.inl l)) a) ∈
      Ideal.span (Set.range fun j => c'.coord (es j))) :
    ∃ r : k, a - algebraMap k B r ∈ Ideal.span (Set.range fun j => c'.coord (es j)) := by
  classical
  let c := (CoordinateSystem.ofMvPolynomial e).localization (Submonoid.powers f) B
  set J := (CoordinateSystem.ofMvPolynomial e).subspaceIdeal
  have hspan : Ideal.span (c'.coord '' Set.range es) = c.subspaceIdeal := by
    rw [← Set.range_comp]
    refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
    simp only [Function.comp_apply, hes, hne _ Sum.inr_ne_inl]
    rfl
  have hmap : c.subspaceIdeal = J.map (algebraMap V B) := by
    refine Eq.trans ?_ (Ideal.map_span _ _).symm
    rw [← Set.range_comp]
    rfl
  let mkB : B →ₐ[k] B ⧸ c.subspaceIdeal := Ideal.Quotient.mkₐ k c.subspaceIdeal
  let mkV : V →ₐ[k] B ⧸ c.subspaceIdeal := mkB.comp (IsScalarTower.toAlgHom k V B)
  let π : MvPolynomial (Fin d) k →ₐ[k] B ⧸ c.subspaceIdeal :=
    aeval fun j => Ideal.Quotient.mk c.subspaceIdeal (c.coord (.inl j))
  have hπι : π = mkV.comp (aeval fun j => e (X (.inl j))) :=
    algHom_ext fun j => by simp [π, mkV, c]; rfl
  have hπρ : ∀ v, π (subspaceRestriction e v) = mkV v := fun v => by
    rw [hπι, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (hmap.ge (Ideal.mem_map_of_mem _ ?_))
    rw [← subspaceRestriction_eq_zero_iff, map_sub, subspaceRestriction_aeval, sub_self]
  let := π.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) (B ⧸ c.subspaceIdeal) :=
    .of_algebraMap_eq fun r => (π.commutes r).symm
  have : IsLocalization.Away (subspaceRestriction e f) (B ⧸ c.subspaceIdeal) := by
    refine ⟨?_, fun x => ?_, fun {p p'} hp => ?_⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit (π (subspaceRestriction e f ^ n))
      rw [map_pow, hπρ]
      exact ((IsLocalization.Away.algebraMap_isUnit f).map
        (Ideal.Quotient.mk c.subspaceIdeal)).pow n
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨n, v, hv⟩ := IsLocalization.Away.surj f b
      refine ⟨(subspaceRestriction e v, ⟨_, n, rfl⟩), ?_⟩
      change _ * π (subspaceRestriction e f ^ n) = π (subspaceRestriction e v)
      rw [map_pow, hπρ, hπρ, ← map_pow]
      change Ideal.Quotient.mk _ b * Ideal.Quotient.mk _ (algebraMap V B (f ^ n)) =
        Ideal.Quotient.mk _ (algebraMap V B v)
      rw [← map_mul, map_pow, hv]
    · change π p = π p' at hp
      rw [← sub_eq_zero, ← map_sub, hπι, AlgHom.comp_apply] at hp
      have h0 : algebraMap V B (aeval (fun j => e (X (.inl j))) (p - p')) ∈
          J.map (algebraMap V B) := hmap.le (Ideal.Quotient.eq_zero_iff_mem.1 hp)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f)] at h0
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h0
      refine ⟨⟨_, n, rfl⟩, ?_⟩
      have h := (subspaceRestriction_eq_zero_iff e _).2 hn
      rw [map_mul, map_pow, subspaceRestriction_aeval] at h
      change subspaceRestriction e f ^ n * p = subspaceRestriction e f ^ n * p'
      rw [← sub_eq_zero, ← mul_sub]
      exact h
  have hrange : (Set.range fun j => c'.coord (es j)) = c'.coord '' Set.range es :=
    Set.range_comp c'.coord es
  rw [hrange] at h₁ h₂ ⊢
  refine exists_sub_algebraMap_mem c' (mt (subspaceRestriction_eq_zero_iff e f).1 hf)
    c.quotientDeriv (quotientDeriv_aeval c) mkB
    (fun b => by rw [hspan]; exact Ideal.Quotient.eq_zero_iff_mem) (fun i => c.deriv (.inl i))
    (fun i b => (c.quotientDeriv_mk i b).symm) ?_ hl
    (G := subspaceRestriction e h) (fun r hr => hG r ?_) ?_ a h₁ h₂
  · rintro ⟨j, hj⟩
    exact Sum.inr_ne_inl (ι.injective ((hes j).symm.trans hj))
  · rw [← subspaceRestriction_eq_zero_iff, map_sub, AlgHom.commutes, hr]
    exact sub_self _
  · rw [hgh]
    exact (hπρ h).symm

end Polynomial

end LanglandsSatake
