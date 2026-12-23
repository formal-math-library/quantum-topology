import Canon.Knot.Hyperbolic
import Canon.Knot.Torus
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Hyperbolic.CentraliserSquares
import Canon.Lemmas.Knot.ClosedBraidPresentation
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.HomogeneousKnot
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.Nonvanishing
import Canon.Lemmas.FurtherNotions.GukovManolescu.ConvergentSum

/-!
# The sum of two positive trefoils

The closure of the braid `σ₁³ σ₂³` is a sum of two trefoils.  It is neither a torus knot nor
hyperbolic, and as the braid is homogeneous, it has a series whose coefficients have finitely many
terms.

The group of the knot has three generators, of which the first two satisfy the braid relation, and
so do the last two.  Therefore it has more than twelve homomorphisms to the symmetric group on three
letters, which the group of a torus knot has not; and the second generator commutes with the full
twists of the two pairs, which do not commute with each other.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.not_isotopicB_torusKnot`
* `FurtherTheorems.KnotSurgeryConjecture.not_isHyperbolic`
* `FurtherTheorems.KnotSurgeryConjecture.trefoilSum_series`
-/

open GukovManolescu LaurentPolynomial
open scoped LaurentPolynomial Manifold

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The word `σ₁³ σ₂³` on three strands; its closure is a sum of two trefoils. -/
def trefoilSumWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (1, true), (1, true), (1, true)]

section Group

variable {G : Type*} [Group G]

/-- The tuples that the Artin relators of the word kill: the first two elements satisfy the braid
relation, and so do the last two. -/
theorem lift_artinRelator_iff {f : Fin 3 → G} :
    (∀ k, FreeGroup.lift f (Braid.artinRelator trefoilSumWord k) = 1) ↔
      f 0 * f 1 * f 0 = f 1 * f 0 * f 1 ∧ f 1 * f 2 * f 1 = f 2 * f 1 * f 2 := by
  have h0 (g : FreeGroup (Fin 3)) : Braid.artinLetterEquiv ((0 : Fin (3 - 1)), true) g =
      FreeGroup.artinHom 0 1 g := rfl
  have h1 (g : FreeGroup (Fin 3)) : Braid.artinLetterEquiv ((1 : Fin (3 - 1)), true) g =
      FreeGroup.artinHom 1 2 g := rfl
  have h02 : FreeGroup.artinHom (0 : Fin 3) 1 (FreeGroup.of 2) = FreeGroup.of 2 :=
    FreeGroup.artinHom_of_ne (by decide) (by decide)
  have h10 : FreeGroup.artinHom (1 : Fin 3) 2 (FreeGroup.of 0) = FreeGroup.of 0 :=
    FreeGroup.artinHom_of_ne (by decide) (by decide)
  have h01 : FreeGroup.artinHom (0 : Fin 3) 1 (FreeGroup.of 1) = FreeGroup.of 0 :=
    FreeGroup.artinHom_of_right (by decide)
  have h12 : FreeGroup.artinHom (1 : Fin 3) 2 (FreeGroup.of 2) = FreeGroup.of 1 :=
    FreeGroup.artinHom_of_right (by decide)
  obtain ⟨b, hb⟩ : ∃ b, f 1 * f 2 * f 1 * f 2 * (f 1)⁻¹ * (f 2)⁻¹ * (f 1)⁻¹ = b := ⟨_, rfl⟩
  have key : (∀ k, FreeGroup.lift f (Braid.artinRelator trefoilSumWord k) = 1) ↔
      f 0 = f 0 * b * f 0 * b * (f 0)⁻¹ * b⁻¹ * (f 0)⁻¹ ∧ f 1 = f 0 * b * f 0 * b⁻¹ * (f 0)⁻¹ ∧
        f 2 = f 1 * f 2 * f 1 * (f 2)⁻¹ * (f 1)⁻¹ := by
    rw [← hb, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Braid.artinRelator, map_mul, map_inv,
      FreeGroup.lift_apply_of, inv_mul_eq_one]
    simp only [trefoilSumWord, Braid.artinWordEquiv_cons, Braid.artinWordEquiv_nil, h0, h1, h02,
      h10, h01, h12, FreeGroup.artinHom_of_left, map_mul, map_inv, FreeGroup.lift_apply_of,
      mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have hrel {x y : G} : y = x * y * x * y⁻¹ * x⁻¹ ↔ x * y * x = y * x * y := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, eq_comm]
  have hfix {x y : G} (hxy : x * y * x = y * x * y) : x * y * x * y * x⁻¹ * y⁻¹ * x⁻¹ = x := by
    rw [show x * y * x * y * x⁻¹ * y⁻¹ * x⁻¹ = x * (y * x * y) * (x * y * x)⁻¹ by group, hxy,
      mul_inv_cancel_right]
  rw [key, hrel]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rwa [← hb, hfix h2, hrel] at h1
  · rw [← hb, hfix h2, hrel]
    exact ⟨(hfix h1).symm, h1, h2⟩

/-- The full twist of two elements that satisfy the braid relation commutes with both. -/
theorem commute_mul_pow_three {a b : G} (h : a * b * a = b * a * b) :
    Commute a ((a * b) ^ 3) ∧ Commute b ((a * b) ^ 3) := by
  have h1 : SemiconjBy (a * b * a) b a := by
    rw [SemiconjBy, mul_assoc a b a, mul_assoc a, ← h, mul_assoc a b a]
  have h2 : SemiconjBy (a * b * a) a b := by
    rw [SemiconjBy, h, mul_assoc, ← h]
    group
  rw [show (a * b) ^ 3 = a * b * a * (b * a * b) by simp only [pow_three, mul_assoc], ← h]
  exact ⟨(h1.mul_left h2).symm, (h2.mul_left h1).symm⟩

end Group

/-- A torus knot has at most twelve homomorphisms to the symmetric group on three letters. -/
theorem card_zpow_eq_zpow_le {p q : ℤ} (h : Int.gcd p q = 1) :
    Nat.card {g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // g.1 ^ p = g.2 ^ q} ≤ 12 := by
  have key : ∀ r s : Fin 6, ¬ (2 ∣ r.1 ∧ 2 ∣ s.1) → ¬ (3 ∣ r.1 ∧ 3 ∣ s.1) →
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
        g.1 ^ r.1 = g.2 ^ s.1).card ≤ 12 := by decide +kernel
  have hmod (n : ℤ) : ∃ (r : Fin 6) (m : ℤ), n = r.1 + 6 * m :=
    ⟨⟨(n % 6).toNat, by omega⟩, n / 6, by simp only; omega⟩
  have h6 : ∀ x : Equiv.Perm (Fin 3), x ^ 6 = 1 := by decide +kernel
  obtain ⟨r, a, rfl⟩ := hmod p
  obtain ⟨s, b, rfl⟩ := hmod q
  simp only [zpow_add, zpow_mul, zpow_ofNat, h6, one_zpow, mul_one, zpow_natCast]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine key r s (fun hd => ?_) fun hd => ?_
  · have := Int.dvd_coe_gcd (show (2 : ℤ) ∣ r.1 + 6 * a by omega)
      (show (2 : ℤ) ∣ s.1 + 6 * b by omega)
    rw [h] at this
    omega
  · have := Int.dvd_coe_gcd (show (3 : ℤ) ∣ r.1 + 6 * a by omega)
      (show (3 : ℤ) ∣ s.1 + 6 * b by omega)
    rw [h] at this
    omega

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The sum of two trefoils is not a torus knot: its group has more homomorphisms to the symmetric
group on three letters. -/
theorem not_isotopicB_torusKnot (hL : Braid.IsClosedBraid trefoilSumWord L)
    (p q : ℤ) (h : Int.gcd p q = 1) : ¬ (Knot.torusKnot p q h).IsotopicB L.toSphere := by
  intro hiso
  obtain ⟨⟨x⟩⟩ := Knot.pathConnectedSpace_complement_torusKnot p q h
  obtain ⟨e⟩ := hL.nonempty_mulEquiv_presentedGroup_complement (by simp [trefoilSumWord]) hiso x
  have := (Knot.torusKnot p q h).finite_monoidHom_fundamentalGroup_complement_knot x
    (Equiv.Perm (Fin 3))
  let P (f : Fin 3 → Equiv.Perm (Fin 3)) : Prop :=
    f 0 * f 1 * f 0 = f 1 * f 0 * f 1 ∧ f 1 * f 2 * f 1 = f 2 * f 1 * f 2
  have hP {f} (hf : P f) : ∀ r ∈ Set.range (Braid.artinRelator trefoilSumWord),
      FreeGroup.lift f r = 1 := Set.forall_mem_range.2 (lift_artinRelator_iff.2 hf)
  have h1 := Nat.card_le_card_of_injective
    (fun f : {f // P f} => (PresentedGroup.toGroup (hP f.2)).comp e.symm.toMonoidHom)
    fun f f' hff => Subtype.ext (funext fun k => by
      simpa using DFunLike.congr_fun hff (e (PresentedGroup.of k)))
  rw [Knot.card_monoidHom_fundamentalGroup_complement_torusKnot, Nat.card_eq_fintype_card,
    Fintype.card_subtype] at h1
  have h2 : 12 < (Finset.univ.filter P).card := by decide
  exact absurd (h1.trans (card_zpow_eq_zpow_le h)) h2.not_ge

/-- The sum of two trefoils is not hyperbolic: the meridian commutes with the full twists of both
trefoils, which do not commute with each other. -/
theorem not_isHyperbolic (hL : Braid.IsClosedBraid trefoilSumWord L) (hK : K.IsotopicB L.toSphere) :
    ¬ K.IsHyperbolic := by
  rintro ⟨S, -⟩
  obtain ⟨⟨x⟩⟩ := K.pathConnectedSpace_complement_knot
  obtain ⟨e⟩ := hL.nonempty_mulEquiv_presentedGroup_complement (by simp [trefoilSumWord]) hK x
  obtain ⟨f, hf, hf1, hf6⟩ : ∃ f : Fin 3 → (Matrix (Fin 3) (Fin 3) (ZMod 5))ˣ,
      (f 0 * f 1 * f 0 = f 1 * f 0 * f 1 ∧ f 1 * f 2 * f 1 = f 2 * f 1 * f 2) ∧ f 1 ≠ 1 ∧
        (f 0 * f 1) ^ 6 * (f 1 * f 2) ^ 6 ≠ (f 1 * f 2) ^ 6 * (f 0 * f 1) ^ 6 := by
    refine ⟨![⟨!![3, 1, 0; 0, 1, 0; 0, 0, 1], !![2, 3, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩,
      ⟨!![1, 0, 0; 2, 3, 1; 0, 0, 1], !![1, 0, 0; 1, 2, 3; 0, 0, 1], by decide, by decide⟩,
      ⟨!![1, 0, 0; 0, 1, 0; 0, 2, 3], !![1, 0, 0; 0, 1, 0; 0, 1, 2], by decide, by decide⟩], ?_⟩
    decide
  let ρ := PresentedGroup.toGroup (rels := Set.range (Braid.artinRelator trefoilSumWord))
    (Set.forall_mem_range.2 (lift_artinRelator_iff.2 hf))
  let g (k : Fin 3) : PresentedGroup (Set.range (Braid.artinRelator trefoilSumWord)) :=
    PresentedGroup.of k
  have hg : FreeGroup.lift g = PresentedGroup.mk _ :=
    FreeGroup.ext_hom _ _ fun k => FreeGroup.lift_apply_of
  have hρ (k : Fin 3) : ρ (g k) = f k := PresentedGroup.toGroup.of _
  obtain ⟨h1, h2⟩ := (lift_artinRelator_iff (f := g)).1 fun k =>
    hg ▸ PresentedGroup.one_of_mem ⟨k, rfl⟩
  have h3 : g 1 ≠ 1 := fun h => hf1 (by rw [← hρ, h, map_one])
  have h4 := S.fundamentalGroup_mul_self_comm (a := e (g 1)) (fun h => h3 (e.map_eq_one_iff.1 h))
    ((commute_mul_pow_three h1).2.map e) ((commute_mul_pow_three h2).1.map e)
  have h5 := congrArg (fun y => ρ (e.symm y)) h4.eq
  simp only [map_mul, map_pow, e.symm_apply_apply, hρ, ← pow_add] at h5
  exact hf6 h5

/-- The word has a closed braid with one component. -/
theorem exists_isClosedBraid_trefoilSumWord :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, Braid.IsClosedBraid trefoilSumWord L := by
  have hperm : ∀ i j, (Braid.strandPerm trefoilSumWord).SameCycle i j := by decide
  simp only [Braid.strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv] at hperm
  obtain ⟨K₀, w, L, hw, hL, -⟩ := Braid.exists_isClosure_of_sameCycle (by norm_num) hperm
  obtain ⟨L', hL', -⟩ := hL.exists_isotopic_of_mk_eq hw
  exact ⟨L', hL'⟩

/-- **The series of the sum of two positive trefoils.**  The knot is neither a torus knot nor
hyperbolic, and it has a series other than zero with integral Laurent polynomials as coefficients
that the recurrence polynomials kill and that has the balanced expansion. -/
theorem trefoilSum_series (hL : Braid.IsClosedBraid trefoilSumWord L) :
    ¬ ((∃ p q h, (Knot.torusKnot p q h).IsotopicB L.toSphere) ∨ L.toSphere.IsHyperbolic) ∧
    ∃ f : ℤ → HahnSeries ℚ ℚ, (∀ j, IsTwoPowerIntegral 0 0 (f j) ∧ (f j).support.Finite) ∧
      (∀ (t : ℚ[T;T⁻¹]ˣ) (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
        (t : ℚ[T;T⁻¹]) = T 1 →
        ColoredJones.IsJonesFunction L.toSphere
          (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
        QHolonomic.IsRecurrencePolynomial t J α →
          ∀ k, operatorAction α (antisymmetrization f) k = 0) ∧
      (∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion L.toSphere Δ P →
        ∀ k, HasExpExpansion (antisymmetrization f k) fun j => boundaryCoeff Δ P j k) ∧
      ∃ k, antisymmetrization f k ≠ 0 := by
  obtain ⟨⟨P, hP⟩, f, hf, hkill, hexp⟩ := exists_series_of_isHomogeneous
    (by unfold Braid.IsHomogeneous; decide) ⟨trefoilSumWord, L, rfl, hL, .refl L⟩
      (Knot.Link.IsotopicB.refl L.toSphere)
  obtain ⟨k, hk⟩ := exists_boundaryCoeff_ne_zero hP
  refine ⟨?_, f, hf, hkill, hexp, k, fun h => hk ?_⟩
  · rintro (⟨p, q, h, hiso⟩ | h)
    · exact not_isotopicB_torusKnot hL p q h hiso
    · exact not_isHyperbolic hL (.refl _) h
  · have h0 := hexp _ P hP k
    rw [h, ← HahnSeries.single_eq_zero (a := 0)] at h0
    have h1 := FurtherNotions.BorelRay.eq_of_hasExpExpansion h0 (hasExpExpansion_monomial 0 0)
    simpa using congrFun h1 0

end FurtherTheorems.KnotSurgeryConjecture
