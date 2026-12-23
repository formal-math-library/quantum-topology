/-
The potential family of a link with a component that links all the others once.
-/
import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.Lescop.Components
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.SignedFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.ClosedBraid
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.PartPolynomial

/-!
# The potential family of a link

The symmetrised Alexander polynomials of two parts of a link satisfy the relation of Torres up to
sign.  So, when one component links all the others once, these polynomials, with suitable signs,
are a potential family, and this family is unique.

## Main results

* `FurtherProofs.IntegralGamma.IsPartPolynomial.torres`
-/

noncomputable section

open AddMonoidAlgebra FurtherProofs.RationalSurgery.AddMonoidAlgebra Finset Function Knot
  FurtherProofs.RationalSurgery.Knot
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ}

/-- A sum that is symmetric or antisymmetric. -/
def IsSymmetricUpToSign {ι : Type*} (p : AddMonoidAlgebra ℤ (ι → ℚ)) : Prop :=
  mapDomain (fun v => -v) p = p ∨ mapDomain (fun v => -v) p = -p

theorem IsSymmetricUpToSign.mul {ι : Type*} {p q : AddMonoidAlgebra ℤ (ι → ℚ)}
    (hp : IsSymmetricUpToSign p) (hq : IsSymmetricUpToSign q) : IsSymmetricUpToSign (p * q) := by
  have h : mapDomain (fun v : ι → ℚ => -v) (p * q) =
      mapDomain (fun v => -v) p * mapDomain (fun v => -v) q :=
    map_mul (mapDomainRingHom ℤ (negAddMonoidHom : (ι → ℚ) →+ (ι → ℚ))) p q
  rw [IsSymmetricUpToSign, h]
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq]

theorem IsSymmetricUpToSign.map {ι κ : Type*} {p : AddMonoidAlgebra ℤ (ι → ℚ)}
    (hp : IsSymmetricUpToSign p) (f : (ι → ℚ) →+ (κ → ℚ)) :
    IsSymmetricUpToSign (mapDomain f p) := by
  have h : mapDomain (fun v : κ → ℚ => -v) (mapDomain f p) =
      mapDomain f (mapDomain (fun v => -v) p) := by
    rw [mapDomain_mapDomain', mapDomain_mapDomain']
    exact congrArg (fun g => mapDomain g p) (funext fun v => (map_neg f v).symm)
  rw [IsSymmetricUpToSign, h]
  exact hp.imp (congrArg _) fun h => by rw [h, mapDomain_neg']

theorem isSymmetricUpToSign_bracket {ι : Type*} (v : ι → ℚ) :
    IsSymmetricUpToSign (Lescop.bracket v) := by
  refine .inr ((Lescop.mapDomain_bracket negAddMonoidHom v).trans ?_)
  rw [Lescop.bracket, Lescop.bracket, neg_sub]
  simp

/-- The vector of linking numbers of the last component with the others. -/
def lastVector (L : Link (𝓡 3) S3 (m + 1)) : Fin m → ℚ :=
  fun i => L.sphereLinkingNumber i.castSucc (Fin.last m)

theorem map_ratExponent_bracket (v : Fin n → ℤ) :
    Associated (Lescop.bracket fun i => (v i : ℚ))
      (mapDomainRingHom ℤ (ratExponent n) (single v 1 - 1)) := by
  rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single]
  exact associated_bracket _

theorem associated_single_mul (v : Fin n → ℚ) (X : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    Associated (single v 1 * X) X :=
  (associated_isUnit_mul_left_iff (int_isUnit_iff.2 ⟨v, .inl rfl⟩)).2 (.refl X)

/-- **The relation of Torres** for the last component of a link, up to sign. -/
theorem torres_last {L : Link (𝓡 3) S3 (m + 1)} (hm : 0 < m)
    {p : AddMonoidAlgebra ℤ (Fin (m + 1) → ℚ)} (hp : L.IsSymmetrizedAlexanderPolynomial p)
    {q : AddMonoidAlgebra ℤ (Fin m → ℚ)}
    (hq : (L.sublink Fin.castSuccEmb).IsSymmetrizedAlexanderPolynomial q) :
    mapDomain (Lescop.compExponent Fin.castSucc) p *
        (if m = 1 then Lescop.bracket fun _ => 1 else 1) = Lescop.bracket (lastVector L) * q ∨
      mapDomain (Lescop.compExponent Fin.castSucc) p *
          (if m = 1 then Lescop.bracket fun _ => 1 else 1) =
        -(Lescop.bracket (lastVector L) * q) := by
  obtain ⟨Δ, s, hΔ, rfl, hs⟩ := hp
  obtain ⟨Δ', s', hΔ', rfl, hs'⟩ := hq
  refine eq_or_eq_neg_of_associated ((isSymmetricUpToSign_bracket _).mul hs')
    (IsSymmetricUpToSign.mul (IsSymmetricUpToSign.map hs _) ?_) ?_
  · split_ifs
    · exact isSymmetricUpToSign_bracket _
    · exact .inl (mapDomain_one (negAddMonoidHom : (Fin m → ℚ) →+ (Fin m → ℚ)))
  have e1 : mapDomain (Lescop.compExponent (Fin.castSucc (n := m)))
      (single s 1 * mapDomain (fun (u : Fin (m + 1) → ℤ) (i : Fin (m + 1)) => (u i : ℚ)) Δ) =
      single (s ∘ Fin.castSucc) 1 * mapDomainRingHom ℤ (ratExponent m)
        (mapDomain (fun (u : Fin (m + 1) → ℤ) (i : Fin m) => u i.castSucc) Δ) := by
    rw [← mapDomainRingHom_apply, map_mul, mapDomainRingHom_apply, mapDomainRingHom_apply,
      mapDomainRingHom_apply, mapDomain_single, mapDomain_mapDomain', mapDomain_mapDomain']
    rfl
  rw [e1]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  by_cases h1 : m = 0
  · subst h1
    have hc : L.component 0 = L.sublink Fin.castSuccEmb := Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      rfl
    have h2 := (Link.associated_mapDomain_castSucc_of_eq_one hΔ (hc ▸ hΔ')).map
      (mapDomainRingHom ℤ (ratExponent 1))
    rw [map_mul, map_mul] at h2
    rw [if_pos rfl, mul_comm (_ * _) (Lescop.bracket _)]
    have h3 : Associated (Lescop.bracket fun _ : Fin 1 => 1)
        (mapDomainRingHom ℤ (ratExponent 1) (single (fun _ => 1) 1 - 1)) := by
      simpa using map_ratExponent_bracket (fun _ : Fin 1 => 1)
    have h4 : Associated (Lescop.bracket (lastVector L))
        (mapDomainRingHom ℤ (ratExponent 1)
          (single (fun _ => L.sphereLinkingNumber 0 1) 1 - 1)) := by
      refine Eq.subst (motive := fun v => Associated (Lescop.bracket v) _) (funext fun i => ?_)
        (map_ratExponent_bracket fun _ : Fin 1 => L.sphereLinkingNumber 0 1)
      rw [Subsingleton.elim i 0]
      rfl
    refine ((h4.mul_mul (associated_single_mul _ _)).trans ?_).trans
      (h3.mul_mul (associated_single_mul _ _)).symm
    have h5 : (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) = fun s (i : Fin 1) => s i.castSucc :=
      funext fun s => funext fun i => by
        rw [Subsingleton.elim i 0]
        rfl
    rw [h5] at h2
    exact h2.symm
  · rw [if_neg (by omega), mul_one]
    refine ((((map_ratExponent_bracket _).mul_mul (associated_single_mul _ _)).trans ?_).trans
      (associated_single_mul _ _).symm)
    have h2 := (L.associated_mapDomain_castSucc_of_two_le (by omega) hΔ hΔ').map
      (mapDomainRingHom ℤ (ratExponent (m + 1)))
    rw [map_mul] at h2
    exact h2.symm

/-- Extending exponents by zero, as a homomorphism. -/
def extendExponent {ι κ : Type*} (σ : ι ↪ κ) : (ι → ℚ) →+ (κ → ℚ) :=
  ExtendByZero.hom ℚ σ

theorem extendExponent_apply {ι κ : Type*} (σ : ι ↪ κ) (v : ι → ℚ) :
    extendExponent σ v = extend σ v 0 :=
  rfl

/-- **The relation of Torres** for two parts of a link, up to sign. -/
theorem IsPartPolynomial.torres {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ J) (hJ : J.Nonempty) {q q' : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : IsPartPolynomial K J q) (h' : IsPartPolynomial K (insert i J) q')
    {e : Matrix (Fin n) (Fin n) ℤ} (he : ∀ j ∈ J, e i j = K.sphereLinkingNumber i j) :
    Lescop.setZero i q' * Lescop.denominator J = Lescop.bracket (Lescop.linkVector e i J) * q ∨
      Lescop.setZero i q' * Lescop.denominator J =
        -(Lescop.bracket (Lescop.linkVector e i J) * q) := by
  obtain ⟨m, σ, p, rfl, hp, rfl⟩ := h
  have hiσ : i ∉ Set.range σ := fun ⟨k, hk⟩ => hi (hk ▸ mem_map_of_mem σ (mem_univ k))
  obtain ⟨σ', hσ', hσi⟩ : ∃ σ' : Fin (m + 1) ↪ Fin n, (∀ k : Fin m, σ' k.castSucc = σ k) ∧
      σ' (Fin.last m) = i :=
    ⟨Fin.Embedding.snoc σ hiσ, fun k => Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last⟩
  obtain ⟨p', hp', rfl⟩ := h'.exists_of_map_eq (σ := σ') (by
    ext j
    simp [Fin.exists_fin_succ', hσ', hσi, or_comm, eq_comm])
  have hsub : (K.sublink σ').sublink Fin.castSuccEmb = K.sublink σ := Link.ext fun k t =>
    congrArg (fun a => K a t) (hσ' k)
  have hm : 0 < m := by simpa using hJ.card_pos
  have e1 : Lescop.setZero i (mapDomain (fun v => extend σ' v 0) p') =
      mapDomainRingHom ℤ (extendExponent σ)
        (mapDomain (Lescop.compExponent Fin.castSucc) p') := by
    rw [Lescop.setZero, mapDomainRingHom_apply, mapDomain_mapDomain', mapDomain_mapDomain']
    refine congrArg (fun f => mapDomain f p') (funext fun v => funext fun j => ?_)
    rw [comp_apply, comp_apply, extendExponent_apply]
    by_cases hj : ∃ k, σ k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [σ.injective.extend_apply, update_of_ne fun h => hiσ ⟨k, h⟩, ← hσ',
        σ'.injective.extend_apply]
      rfl
    · rw [extend_apply' _ _ _ hj]
      by_cases hji : j = i
      · rw [hji, update_self]
        rfl
      · refine (update_of_ne hji _ _).trans (extend_apply' _ _ _ ?_)
        rintro ⟨k, hk⟩
        rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
        · exact hj ⟨k, (hσ' k).symm.trans hk⟩
        · exact hji (hk.symm.trans hσi)
  have e2 : Lescop.denominator (univ.map σ) = mapDomainRingHom ℤ (extendExponent σ)
      (if m = 1 then Lescop.bracket fun _ => 1 else 1) := by
    rw [Lescop.denominator, card_map, card_fin]
    split_ifs
    · rw [mapDomainRingHom_apply, Lescop.mapDomain_bracket]
      refine congrArg _ (funext fun j => ?_)
      rw [extendExponent_apply]
      by_cases hj : ∃ k, σ k = j
      · obtain ⟨k, rfl⟩ := hj
        simp [Lescop.indicatorVector, σ.injective.extend_apply]
      · rw [extend_apply' _ _ _ hj]
        simp_all [Lescop.indicatorVector]
    · exact (map_one _).symm
  have e3 : Lescop.bracket (Lescop.linkVector e i (univ.map σ)) =
      mapDomainRingHom ℤ (extendExponent σ) (Lescop.bracket (lastVector (K.sublink σ'))) := by
    rw [mapDomainRingHom_apply, Lescop.mapDomain_bracket]
    refine congrArg _ (funext fun j => ?_)
    rw [extendExponent_apply]
    by_cases hj : ∃ k, σ k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [σ.injective.extend_apply, Lescop.linkVector, if_pos (mem_map_of_mem σ (mem_univ k)),
        he _ (mem_map_of_mem σ (mem_univ k)), lastVector, Link.sphereLinkingNumber_sublink, hσ',
        hσi, Link.sphereLinkingNumber_symm]
    · rw [extend_apply' _ _ _ hj]
      simp_all [Lescop.linkVector]
  have e4 : mapDomain (fun v => extend σ v 0) p = mapDomainRingHom ℤ (extendExponent σ) p := rfl
  rw [e1, e2, e3, e4, ← map_mul, ← map_mul, ← map_neg]
  exact (torres_last hm hp' (hsub ▸ hp)).imp (congrArg _) (congrArg _)

/-- The polynomial of a part involves its variables only. -/
theorem IsPartPolynomial.supported {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q) :
    ∀ v ∈ q.coeff.support, ∀ i ∉ J, v i = 0 := by
  classical
  obtain ⟨m, σ, p, rfl, -, rfl⟩ := h
  intro v hv i hi
  rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff] at hv
  obtain ⟨w, -, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hv)
  exact extend_apply' _ _ _ fun ⟨k, hk⟩ => hi (hk ▸ mem_map_of_mem σ (mem_univ k))

/-- The polynomial of a part is symmetric up to sign. -/
theorem IsPartPolynomial.isSymmetricUpToSign {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q) :
    IsSymmetricUpToSign q := by
  obtain ⟨m, σ, p, -, ⟨Δ, s, -, rfl, hs⟩, rfl⟩ := h
  exact IsSymmetricUpToSign.map hs (extendExponent σ)

/-- Every part but the empty one has a polynomial. -/
theorem exists_isPartPolynomial (K : Link (𝓡 3) S3 n) {J : Finset (Fin n)} (hJ : J.Nonempty) :
    ∃ q, IsPartPolynomial K J q := by
  suffices h : ∀ (m : ℕ) (L : Link (𝓡 3) S3 m), 0 < m → ∃ p, L.IsSymmetrizedAlexanderPolynomial p by
    obtain ⟨p, hp⟩ := h _ (K.sublink (J.orderEmbOfFin rfl).toEmbedding) hJ.card_pos
    exact ⟨_, _, _, p, map_orderEmbOfFin_univ J rfl, hp, rfl⟩
  intro m L hm
  rcases Nat.lt_or_ge 1 m with h | h
  · exact exists_isSymmetrizedAlexanderPolynomial_of_two_le L h
  · obtain rfl : m = 1 := le_antisymm h hm
    obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized L
    exact ⟨_, isSymmetrizedAlexanderPolynomial_knot hΔ⟩

/-- The normalised polynomial of a knot has total one. -/
theorem total_knot {Δ : ℤ[T;T⁻¹]} (h : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1) :
    ((mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ).coeff.sum fun _ c => c) = 1 := by
  rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  exact (LaurentPolynomial.eval₂_one_eq_sum Δ).symm.trans h

/-- The polynomial of a component is `1` or `-1` at the origin. -/
theorem IsPartPolynomial.total {K : Link (𝓡 3) S3 n} {i : Fin n}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K {i} q) :
    (q.coeff.sum fun _ c => c) = 1 ∨ (q.coeff.sum fun _ c => c) = -1 := by
  obtain ⟨p, hp, rfl⟩ := h.exists_of_map_eq (σ := ⟨fun _ : Fin 1 => i, injective_of_subsingleton _⟩)
    (by simp)
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized
    (K.sublink ⟨fun _ : Fin 1 => i, injective_of_subsingleton _⟩)
  rw [Lescop.sum_coeff_mapDomain]
  rcases eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial
    (isSymmetrizedAlexanderPolynomial_knot hΔ) hp with h | h
  · exact .inl (h ▸ total_knot hΔ.2.2)
  · exact .inr (by rw [h, Lescop.total_neg, total_knot hΔ.2.2])

theorem IsPartPolynomial.neg {K : Link (𝓡 3) S3 n} {J : Finset (Fin n)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K J q) :
    IsPartPolynomial K J (-q) := by
  obtain ⟨m, σ, p, hσ, hp, rfl⟩ := h
  exact ⟨m, σ, -p, hσ, hp.neg, (mapDomain_neg' _ p).symm⟩

/-- A potential family made of symmetrised Alexander polynomials of the parts of a link. -/
def IsFamily (K : Link (𝓡 3) S3 n) {e : Matrix (Fin n) (Fin n) ℤ} (F : Lescop.PotentialFamily e) :
    Prop :=
  (∀ i j, i ≠ j → e i j = K.sphereLinkingNumber i j) ∧
    ∀ J : Finset (Fin n), J.Nonempty → IsPartPolynomial K J (F.poly J)

/-- **A link with a component that links all the others once has a potential family.** -/
theorem exists_isFamily (K : Link (𝓡 3) S3 n) {d : Fin n}
    (hd : ∀ i, i ≠ d → K.sphereLinkingNumber i d = 1) {e : Matrix (Fin n) (Fin n) ℤ}
    (he : ∀ i j, i ≠ j → e i j = K.sphereLinkingNumber i j) :
    ∃ F : Lescop.PotentialFamily e, IsFamily K F := by
  have hP : ∀ J : Finset (Fin n), ∃ q : AddMonoidAlgebra ℤ (Fin n → ℚ),
      (J.Nonempty → IsPartPolynomial K J q) ∧ ∀ v ∈ q.coeff.support, ∀ i ∉ J, v i = 0 := by
    intro J
    by_cases hJ : J.Nonempty
    · obtain ⟨q, hq⟩ := exists_isPartPolynomial K hJ
      exact ⟨q, fun _ => hq, hq.supported⟩
    · exact ⟨0, fun h => absurd h hJ, fun v hv => by simp at hv⟩
  choose P hP hs using hP
  obtain ⟨F, hF⟩ := Lescop.exists_potentialFamily_of_torres (e := e) (a := d)
    (fun i hi => (he i d hi).trans (hd i hi))
    (fun i hi => (he d i hi.symm).trans ((K.sphereLinkingNumber_symm _ _).trans (hd i hi))) P hs
    (hP {d} (singleton_nonempty d)).total
    (fun i => (hP {i} (singleton_nonempty i)).isSymmetricUpToSign)
    fun J i hi hJ => (hP J hJ).torres hi hJ (hP _ (insert_nonempty i J)) fun j hj =>
      he i j fun h => hi (h ▸ hj)
  refine ⟨F, he, fun J hJ => ?_⟩
  rcases hF J with h | h <;> rw [h]
  · exact hP J hJ
  · exact (hP J hJ).neg

/-- **This family is unique.** -/
theorem IsFamily.poly_eq {K : Link (𝓡 3) S3 n} {d : Fin n}
    (hd : ∀ i, i ≠ d → K.sphereLinkingNumber i d = 1) {e : Matrix (Fin n) (Fin n) ℤ}
    {F G : Lescop.PotentialFamily e} (hF : IsFamily K F) (hG : IsFamily K G)
    {J : Finset (Fin n)} (hJ : J.Nonempty) : F.poly J = G.poly J :=
  Lescop.PotentialFamily.poly_eq_of_eq_or_eq_neg (a := d)
    (fun i hi => (hF.1 i d hi).trans (hd i hi))
    (fun i hi => (hF.1 d i hi.symm).trans ((K.sphereLinkingNumber_symm _ _).trans (hd i hi)))
    (fun J hJ => (hG.2 J hJ).eq_or_eq_neg (hF.2 J hJ)) hJ

/-- A part of a part of a link is a part of the link. -/
theorem IsPartPolynomial.sublink {K : Link (𝓡 3) S3 n} (σ : Fin m ↪ Fin n) {J : Finset (Fin m)}
    {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : IsPartPolynomial K (J.map σ) q) :
    IsPartPolynomial (K.sublink σ) J (mapDomain (Lescop.compExponent σ) q) := by
  have hJ := map_orderEmbOfFin_univ J rfl
  obtain ⟨p, hp, rfl⟩ := h.exists_of_map_eq
    (σ := (J.orderEmbOfFin rfl).toEmbedding.trans σ) (by rw [← map_map, hJ])
  refine ⟨_, _, p, hJ, hp, ?_⟩
  rw [mapDomain_mapDomain']
  refine congrArg (fun f => mapDomain f p) (funext fun v => funext fun j => ?_)
  rw [comp_apply, Lescop.compExponent_apply, comp_apply]
  by_cases hj : ∃ k, J.orderEmbOfFin rfl k = j
  · obtain ⟨k, rfl⟩ := hj
    exact (((J.orderEmbOfFin rfl).toEmbedding.trans σ).injective.extend_apply v 0 k).trans
      ((J.orderEmbOfFin rfl).injective.extend_apply v 0 k).symm
  · exact (extend_apply' v (0 : Fin n → ℚ) (σ j) fun ⟨k, hk⟩ => hj ⟨k, σ.injective hk⟩).trans
      (extend_apply' v (0 : Fin m → ℚ) j hj).symm

/-- The family of a part of a link. -/
theorem IsFamily.exists_sublink {K : Link (𝓡 3) S3 n} {e : Matrix (Fin n) (Fin n) ℤ}
    {F : Lescop.PotentialFamily e} (hF : IsFamily K F) (σ : Fin m ↪ Fin n)
    {e' : Matrix (Fin m) (Fin m) ℤ} (he : ∀ i j, i ≠ j → e' i j = e (σ i) (σ j)) :
    ∃ G : Lescop.PotentialFamily e', IsFamily (K.sublink σ) G ∧
      ∀ J, G.zeta J = F.zeta (J.map σ) := by
  obtain ⟨G, hG⟩ := F.exists_comap σ e' he
  refine ⟨G, ⟨fun i j h => ?_, fun J hJ => ?_⟩, fun J => ?_⟩
  · rw [he i j h, hF.1 _ _ (σ.injective.ne h), Link.sphereLinkingNumber_sublink]
  · rw [hG]
    exact (hF.2 _ hJ.map).sublink σ
  · rw [Lescop.PotentialFamily.zeta, hG, Lescop.linkZeta_mapDomain_comp]
    rfl

end FurtherProofs.RationalSurgery.IntegralGamma

end
