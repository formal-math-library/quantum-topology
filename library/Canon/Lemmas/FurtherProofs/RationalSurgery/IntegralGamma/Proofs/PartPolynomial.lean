/-
Alexander polynomials of the parts of a link and the relations of Torres up to sign.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Lescop.Series
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.ReversedFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.AuxiliaryKnot
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.LinkingClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.StandardForms.Torres.ClosedBraid

/-!
# Alexander polynomials of the parts of a link

The symmetrised Alexander polynomial of a part of a link, in the variables of its components, is
unique up to sign, whatever the numbering of the part, and the polynomials of two parts satisfy
the relation of Torres up to sign.

## Main results

* `FurtherProofs.IntegralGamma.IsPartPolynomial`
-/

noncomputable section

open AddMonoidAlgebra FurtherProofs.RationalSurgery.AddMonoidAlgebra Finset Function Knot
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ}

/-- A homeomorphism of complements carries symmetrised polynomials along. -/
theorem isSymmetrizedAlexanderPolynomial_of_homeomorph {K K' : Link (𝓡 3) S3 n}
    (h : K.complement ≃ₜ K'.complement) (A : (Fin n → ℤ) ≃+ (Fin n → ℤ))
    (hA : ∀ j : Fin n, ∃ M M' : Link (𝓡 3) S3 (n + 1), (∀ i t, M i.castSucc t = K i t) ∧
      (∀ i t, M' i.castSucc t = K' i t) ∧
      (∀ (y : K.complement) t, (y : S3) = M (Fin.last n) t → (h y : S3) = M' (Fin.last n) t) ∧
      (∀ i, M.sphereLinkingNumber i.castSucc (Fin.last n) = Pi.single (M := fun _ => ℤ) j 1 i) ∧
      ∀ i, M'.sphereLinkingNumber i.castSucc (Fin.last n) = A (Pi.single j 1) i)
    (B : (Fin n → ℚ) →+ (Fin n → ℚ))
    (hB : ∀ v : Fin n → ℤ, B (fun i => (v i : ℚ)) = fun i => (A v i : ℚ))
    {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} (hp : K.IsSymmetrizedAlexanderPolynomial p) :
    K'.IsSymmetrizedAlexanderPolynomial (mapDomain B p) := by
  obtain ⟨Δ, s, hΔ, he, hs⟩ := hp
  refine ⟨mapDomainRingEquiv ℤ A Δ, B s,
    isMultivariableAlexanderPolynomial_of_homeomorph h A hA hΔ, ?_, ?_⟩
  · rw [he, ← mapDomainRingHom_apply ℤ B, map_mul, mapDomainRingHom_apply, mapDomainRingHom_apply,
      mapDomain_single, mapDomain_mapDomain']
    refine congrArg _ (Eq.trans ?_ (mapDomain_mapDomain' _ A Δ).symm)
    exact congrArg (fun f => mapDomain f Δ) (funext hB)
  · have hneg : mapDomain (fun v : Fin n → ℚ => -v) (mapDomain B p) =
        mapDomain B (mapDomain (fun v => -v) p) := by
      rw [mapDomain_mapDomain', mapDomain_mapDomain']
      exact congrArg (fun f => mapDomain f p) (funext fun v => (map_neg B v).symm)
    rw [hneg]
    exact hs.imp (congrArg _) fun h => by rw [h, mapDomain_neg']

/-- Beside a link there is a knot that links one component once and no other. -/
theorem exists_snoc_single (K : Link (𝓡 3) S3 n) (j : Fin n) :
    ∃ M : Link (𝓡 3) S3 (n + 1), (∀ i t, M i.castSucc t = K i t) ∧
      ∀ i, M.sphereLinkingNumber i.castSucc (Fin.last n) = Pi.single (M := fun _ => ℤ) j 1 i := by
  obtain ⟨M, hM, hl, -⟩ :=
    exists_snoc_sphereLinkingNumber K (Pi.single j 1) (k := 0) Fin.elim0
  exact ⟨M, hM, fun i => by rw [Link.sphereLinkingNumber_symm, hl]⟩

/-- **Renumbering** the components renames the variables. -/
theorem isSymmetrizedAlexanderPolynomial_sublink_perm {K : Link (𝓡 3) S3 n}
    (π : Equiv.Perm (Fin n)) {p : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (hp : K.IsSymmetrizedAlexanderPolynomial p) :
    (K.sublink π.toEmbedding).IsSymmetrizedAlexanderPolynomial (mapDomain (fun v => v ∘ π) p) := by
  have hc : K.carrier = (K.sublink π.toEmbedding).carrier :=
    (π.surjective.iUnion_comp fun i => Set.range (K i)).symm
  refine isSymmetrizedAlexanderPolynomial_of_homeomorph
    (Homeomorph.setCongr (congrArg compl hc))
    (LinearEquiv.funCongrLeft ℤ ℤ π).toAddEquiv (fun j => ?_) (Lescop.compExponent π)
    (fun v => rfl) hp
  obtain ⟨M, hM, hl⟩ := exists_snoc_single K j
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm
  have hσ : ∀ i : Fin n, σ i.castSucc = (π i).castSucc := fun i => by simp [σ]
  have hσ' : σ (Fin.last n) = Fin.last n := by simp [σ]
  refine ⟨M, M.sublink σ.toEmbedding, hM, fun i t => ?_, fun y t hy => ?_, hl, fun i => ?_⟩
  · show M (σ i.castSucc) t = K (π i) t
    rw [hσ, hM]
  · show (y : S3) = M (σ (Fin.last n)) t
    rw [hσ', hy]
  · rw [Link.sphereLinkingNumber_sublink]
    show M.sphereLinkingNumber (σ i.castSucc) (σ (Fin.last n)) = _
    rw [hσ, hσ', hl]
    rfl

/-- The sign of a component that is reversed or not. -/
def orientSign (ε : Fin n → Bool) (i : Fin n) : ℤ := bif ε i then -1 else 1

theorem orientSign_mul_self (ε : Fin n → Bool) (i : Fin n) :
    orientSign ε i * orientSign ε i = 1 := by
  cases h : ε i <;> simp [orientSign, h]

/-- **Reversing** components inverts their variables. -/
theorem isSymmetrizedAlexanderPolynomial_reorient {K : Link (𝓡 3) S3 n} (ε : Fin n → Bool)
    {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} (hp : K.IsSymmetrizedAlexanderPolynomial p) :
    (K.reorient ε).IsSymmetrizedAlexanderPolynomial
      (mapDomain (Lescop.signExponent (orientSign ε)) p) := by
  refine isSymmetrizedAlexanderPolynomial_of_homeomorph
    (Homeomorph.setCongr (congrArg compl (K.carrier_reorient ε).symm))
    { toFun := fun v i => orientSign ε i * v i
      invFun := fun v i => orientSign ε i * v i
      left_inv := fun v => funext fun i => by
        simp only [← mul_assoc, orientSign_mul_self, one_mul]
      right_inv := fun v => funext fun i => by
        simp only [← mul_assoc, orientSign_mul_self, one_mul]
      map_add' := fun v w => funext fun i => mul_add _ _ _ } (fun j => ?_)
    (Lescop.signExponent (orientSign ε)) (fun v => funext fun i => (Int.cast_mul _ _).symm) hp
  obtain ⟨M, hM, hl⟩ := exists_snoc_single K j
  obtain ⟨η, hη, hη'⟩ : ∃ η : Fin (n + 1) → Bool,
      (∀ i : Fin n, η i.castSucc = ε i) ∧ η (Fin.last n) = false :=
    ⟨Fin.snoc (α := fun _ => Bool) ε false, fun i => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  refine ⟨M, M.reorient η, hM, fun i t => ?_, fun y t hy => ?_, hl, fun i => ?_⟩
  · show M i.castSucc (Link.flip _ t) = K i (Link.flip (ε i) t)
    rw [hη, hM]
  · show (y : S3) = M (Fin.last n) (Link.flip _ t)
    rw [hη', hy]
    rfl
  · rw [Link.sphereLinkingNumber_reorient, hl, hη, hη']
    show _ = orientSign ε i * (Pi.single j 1 : Fin n → ℤ) i
    simp [orientSign]

/-- The symmetrised polynomial is unique up to sign. -/
theorem eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial {K : Link (𝓡 3) S3 n}
    {p p' : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : K.IsSymmetrizedAlexanderPolynomial p)
    (h' : K.IsSymmetrizedAlexanderPolynomial p') : p' = p ∨ p' = -p := by
  have := K.pathConnectedSpace_complement_sphere
  by_cases h0 : p = 0
  · by_cases h0' : p' = 0
    · exact .inl (h0'.trans h0.symm)
    · have := h'.eq_or_eq_neg h h0'
      rw [h0] at this
      exact absurd (this.elim Eq.symm fun e => neg_eq_zero.1 e.symm) h0'
  · exact h.eq_or_eq_neg h' h0

/-- A symmetrised Alexander polynomial of a part of a link, in the variables of its components. -/
def IsPartPolynomial (K : Link (𝓡 3) S3 n) (J : Finset (Fin n))
    (q : AddMonoidAlgebra ℤ (Fin n → ℚ)) : Prop :=
  ∃ (m : ℕ) (σ : Fin m ↪ Fin n) (p : AddMonoidAlgebra ℤ (Fin m → ℚ)), univ.map σ = J ∧
    (K.sublink σ).IsSymmetrizedAlexanderPolynomial p ∧ q = mapDomain (fun v => extend σ v 0) p

/-- Two numberings of a part differ by a permutation. -/
theorem exists_perm_of_map_eq {σ σ' : Fin m ↪ Fin n} (h : univ.map σ' = univ.map σ) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, σ (π i) = σ' i := by
  have hm : ∀ i, ∃ k, σ k = σ' i := fun i => by
    obtain ⟨k, -, hk⟩ := mem_map.1 (h ▸ mem_map_of_mem σ' (mem_univ i))
    exact ⟨k, hk⟩
  choose π hπ using hm
  have hinj : Injective π := fun i j hij => σ'.injective (by rw [← hπ, ← hπ, hij])
  exact ⟨Equiv.ofBijective π hinj.bijective_of_finite, hπ⟩

/-- The polynomial of a part may be read in every numbering. -/
theorem IsPartPolynomial.exists_of_map_eq {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q) {σ : Fin m ↪ Fin n}
    (hσ : univ.map σ = J) : ∃ p : AddMonoidAlgebra ℤ (Fin m → ℚ),
      (K.sublink σ).IsSymmetrizedAlexanderPolynomial p ∧
        q = mapDomain (fun v => extend σ v 0) p := by
  obtain ⟨m', σ', p, hσ', hp, rfl⟩ := h
  obtain rfl : m = m' := by simpa using congrArg card (hσ.trans hσ'.symm)
  obtain ⟨π, hπ⟩ := exists_perm_of_map_eq (hσ.trans hσ'.symm)
  have he : (K.sublink σ').sublink π.toEmbedding = K.sublink σ := Link.ext fun i t =>
    congrArg (fun k => K k t) (hπ i)
  refine ⟨_, he ▸ isSymmetrizedAlexanderPolynomial_sublink_perm π hp, ?_⟩
  rw [mapDomain_mapDomain']
  refine congrArg (fun f => mapDomain f p) (funext fun v => funext fun j => ?_)
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [comp_apply, σ.injective.extend_apply, ← hπ, σ'.injective.extend_apply]
    rfl
  · rw [comp_apply, extend_apply' _ _ _ hj, extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      hj ⟨π.symm i, by rw [← hπ, Equiv.apply_symm_apply, hi]⟩]

/-- The polynomial of a part is unique up to sign. -/
theorem IsPartPolynomial.eq_or_eq_neg {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q q' : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q)
    (h' : IsPartPolynomial K J q') : q' = q ∨ q' = -q := by
  obtain ⟨m, σ, p, hσ, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'.exists_of_map_eq hσ
  exact (eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial hp hp').imp (congrArg _) fun h => by
    rw [h, mapDomain_neg']

/-- Integral exponents as rational ones, as a homomorphism. -/
def ratExponent (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) :=
  AddMonoidHom.mk' (fun u i => (u i : ℚ)) fun _ _ => funext fun _ => Int.cast_add _ _

/-- A link with at least two components has a symmetrised polynomial. -/
theorem exists_isSymmetrizedAlexanderPolynomial_of_two_le (K : Link (𝓡 3) S3 n) (hn : 2 ≤ n) :
    ∃ p, K.IsSymmetrizedAlexanderPolynomial p := by
  obtain ⟨Δ, hΔ⟩ := K.exists_isMultivariableAlexanderPolynomial
  obtain ⟨ν, hν, -⟩ := StandardForms.Torres.exists_symmetry_exponents hn K hΔ
  let s : Fin n → ℚ := fun i => ((ν i : ℚ) - 1) / 2
  refine ⟨_, Δ, s, hΔ, rfl, ?_⟩
  have h1 : mapDomain (fun v : Fin n → ℚ => -v) (single s (1 : ℤ) *
      mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ) =
      (-1) ^ n * (single s (1 : ℤ) *
        mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ) := by
    have h2 := congrArg (mapDomainRingHom ℤ (ratExponent n)) hν
    rw [map_mul, map_mul, map_pow, map_neg, map_one, mapDomainRingHom_apply, mapDomainRingHom_apply,
      mapDomainRingHom_apply, mapDomain_single] at h2
    have h3 := map_mul (mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℚ) →+ (Fin n → ℚ)))
      (single s (1 : ℤ)) (mapDomain (ratExponent n) Δ)
    refine h3.trans ?_
    rw [mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single, mapDomain_mapDomain']
    rw [mapDomain_mapDomain'] at h2
    have h4 : ⇑(negAddMonoidHom : (Fin n → ℚ) →+ (Fin n → ℚ)) ∘ ratExponent n =
        ratExponent n ∘ fun u => -u := funext fun u => funext fun i => (Int.cast_neg _).symm
    rw [h4, h2]
    have h5 : negAddMonoidHom s + ratExponent n (fun i => ν i - 1) = s := funext fun i => by
      show -s i + ((ν i - 1 : ℤ) : ℚ) = s i
      simp only [s]
      push_cast
      ring
    rw [← mul_assoc, ← mul_assoc, mul_comm (single _ _) ((-1) ^ n), mul_assoc ((-1) ^ n),
      single_mul_single, h5, mul_one, mul_assoc]
    rfl
  rcases Nat.even_or_odd n with h | h
  · exact .inl (h1.trans (by rw [h.neg_one_pow, one_mul]))
  · exact .inr (h1.trans (by rw [h.neg_one_pow, neg_one_mul]))

/-- **Knots.**  The normalised Alexander polynomial of a knot is a symmetrised one. -/
theorem isSymmetrizedAlexanderPolynomial_knot {K : Link (𝓡 3) S3 1} {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    K.IsSymmetrizedAlexanderPolynomial (mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ) := by
  have := K.pathConnectedSpace_complement_sphere
  obtain ⟨Δ₀, h₀⟩ := K.exists_isMultivariableAlexanderPolynomial
  let A : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.funUnique (Fin 1) ℤ
  have h1 : Associated (mapDomainRingEquiv ℤ A Δ₀) Δ :=
    (h₀.isAlexanderPolynomial.associated_or hΔ.1).elim id fun h => by rwa [hΔ.2.1] at h
  have h2 : K.IsMultivariableAlexanderPolynomial (mapDomainRingEquiv ℤ A.symm Δ) := by
    refine h₀.of_associated ?_
    have h3 := h1.map (mapDomainRingEquiv ℤ A.symm)
    have h4 : mapDomainRingEquiv ℤ A.symm (mapDomainRingEquiv ℤ A Δ₀) = Δ₀ :=
      (mapDomain_mapDomain' A.symm A Δ₀).trans
        ((congrArg (fun f => mapDomain f Δ₀) (funext A.symm_apply_apply)).trans (mapDomain_id' Δ₀))
    rwa [h4] at h3
  refine ⟨_, 0, h2, ?_, .inl ?_⟩
  · rw [← one_def, one_mul]
    exact (mapDomain_mapDomain' (fun (u : Fin 1 → ℤ) (i : Fin 1) => (u i : ℚ)) A.symm Δ).symm
  · rw [mapDomain_mapDomain']
    conv_rhs => rw [← hΔ.2.1]
    exact (congrArg (fun f => mapDomain f Δ) (funext fun j => funext fun _ =>
      (Int.cast_neg j).symm)).trans
        (mapDomain_mapDomain' (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Neg.neg Δ).symm

/-- Two sums that are symmetric up to sign and differ by a unit agree up to sign. -/
theorem eq_or_eq_neg_of_associated {X Y : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (hX : mapDomain (fun v => -v) X = X ∨ mapDomain (fun v => -v) X = -X)
    (hY : mapDomain (fun v => -v) Y = Y ∨ mapDomain (fun v => -v) Y = -Y) (h : Associated X Y) :
    Y = X ∨ Y = -X := by
  by_cases h0 : X = 0
  · subst h0
    exact .inl (associated_zero_iff_eq_zero Y |>.1 h.symm)
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc⟩ := int_isUnit_iff.1 u.isUnit
  obtain ⟨ε, hε, hc⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (u : AddMonoidAlgebra ℤ (Fin n → ℚ)) = single c ε :=
    hc.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
  rw [hc, mul_comm] at hu
  subst hu
  obtain rfl := eq_zero_of_mapDomain_neg_single_mul (fun d hd => by
    ext i
    have := congrFun hd i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith) h0 hε hX hY
  rcases hε with rfl | rfl
  · exact .inl (by rw [← one_def, one_mul])
  · exact .inr (by rw [single_neg, ← one_def, neg_one_mul])

/-- A bracket differs from `t ^ v - 1` by a unit. -/
theorem associated_bracket (v : Fin n → ℚ) :
    Associated (Lescop.bracket v) (single v (1 : ℤ) - 1) := by
  refine ⟨(int_isUnit_iff.2 ⟨(1 / 2 : ℚ) • v, .inl rfl⟩).unit, ?_⟩
  rw [IsUnit.unit_spec, Lescop.bracket, sub_mul, single_mul_single, single_mul_single,
    neg_add_cancel, ← add_smul, one_mul]
  norm_num
  rfl

end FurtherProofs.RationalSurgery.IntegralGamma

end
