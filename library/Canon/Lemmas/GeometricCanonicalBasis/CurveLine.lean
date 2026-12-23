/-
Two points of an affine curve and a finite cover of the affine line.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CurveLine.Function
import Canon.Lemmas.GeometricCanonicalBasis.CurveLine.IntegralClosure
import Canon.Lemmas.GeometricCanonicalBasis.CurveLine.Norm

/-!
# Points of a curve and the affine line

Let `S` be the ring of an affine curve over an algebraically closed field `k`, and `N` an integer
invertible in `k`. For two points of the curve there is a finite cover `R` of the affine line with
a map from `S` to `R`, such that the points come from simple points of the fibres over `0` and `1`,
and the other points of these fibres have multiplicities divisible by `N`. So the norm of a root of
unity of order `N` in the two fibres is its value at the two points.

## Main results

* `CurveLine.exists_cover`: the cover.
* `CurveLine.exists_cover_norm`: the norms of the roots of unity.
-/

universe u v w x

open AlgebraicSet CurveField Polynomial TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis.CurveLine

section Place

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A constant that vanishes at a place is zero. -/
theorem eq_zero_of_algebraMap_mem {Q : Place k L} {c : k} (h : algebraMap k L c ∈ ordGE Q 1) :
    c = 0 := by
  rw [mem_ordGE, ord_algebraMap] at h
  exact (map_eq_zero _).1 (h.resolve_right (by omega))

variable [IsAlgClosed k] [IsCurveField k L]

/-- **The value at a place** of the elements of a ring of functions regular there. -/
theorem exists_value {R : Type*} [CommRing R] [Algebra R L] [Algebra k R] [IsScalarTower k R L]
    {Q : Place k L} (hR : ∀ r : R, algebraMap R L r ∈ Q.ring) :
    ∃ z : R →ₐ[k] k, ∀ r, z r = 0 ↔ algebraMap R L r ∈ ordGE Q 1 := by
  have h1 : ∀ r : R, ∃ c : k, algebraMap R L r - algebraMap k L c ∈ ordGE Q 1 := fun r => by
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos Q (hR r)
    exact ⟨c, hc.imp sub_eq_zero.2 fun h => by omega⟩
  choose z hz using h1
  have huniq : ∀ {r : R} {c : k}, algebraMap R L r - algebraMap k L c ∈ ordGE Q 1 → z r = c :=
    fun {r c} h => by
      have h2 := sub_mem h (hz r)
      rw [sub_sub_sub_cancel_left, ← map_sub] at h2
      exact sub_eq_zero.1 (eq_zero_of_algebraMap_mem h2)
  have hreg : ∀ r : R, algebraMap R L r ∈ ordGE Q 0 := fun r => by
    rw [ordGE_zero]
    exact hR r
  let Z : R →ₐ[k] k :=
    { toFun := z
      map_one' := huniq (by simp)
      map_mul' := fun r s => huniq (by
        have h1 := mul_mem_ordGE (hz r) (hreg s)
        rw [add_zero] at h1
        convert add_mem h1 (Submodule.smul_mem _ (z r) (hz s)) using 1
        rw [Algebra.smul_def, map_mul, map_mul]
        ring)
      map_zero' := huniq (by simp)
      map_add' := fun r s => huniq (by
        have h1 := add_mem (hz r) (hz s)
        convert h1 using 1
        rw [map_add, map_add]
        ring)
      commutes' := fun c => huniq (by
        rw [← IsScalarTower.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        exact zero_mem _) }
  refine ⟨Z, fun r => ⟨fun h => ?_, fun h => huniq (by rwa [map_zero, sub_zero])⟩⟩
  have h1 := hz r
  rwa [show z r = 0 from h, map_zero, sub_zero] at h1

/-- **A place over a point** of an affine curve. -/
theorem exists_place {S : Type*} [CommRing S] [Algebra S L] [FaithfulSMul S L] [Algebra k S]
    [IsScalarTower k S L] (y : S →ₐ[k] k) (hy : RingHom.ker y ≠ ⊥) :
    ∃ Q : Place k L, ∀ a : S, algebraMap S L a - algebraMap k L (y a) ∈ ordGE Q 1 := by
  let A := (algebraMap S L).range
  let e : S ≃+* A := RingEquiv.ofBijective (algebraMap S L).rangeRestrict
    ⟨(algebraMap S L).injective_codRestrict.2 (FaithfulSMul.algebraMap_injective S L),
      (algebraMap S L).rangeRestrict_surjective⟩
  obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring
    ((RingHom.ker y).comap e.symm.toRingHom) (Ideal.comap_ne_top _ (RingHom.ker_ne_top y))
  have hB' : ∀ a ∈ RingHom.ker y, algebraMap S L a ∈ B.nonunits := fun a ha =>
    hB ⟨e a, by simpa using ha, rfl⟩
  have hk : ∀ c : k, algebraMap k L c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply k S L]
    exact hAB ⟨_, rfl⟩
  have hne : B ≠ ⊤ := by
    rintro rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 (hB' a ha) with h | h
    · exact ha0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective S L)).1 h)
    · exact h (ValuationSubring.mem_top _)
  obtain ⟨Q, rfl⟩ := exists_place_ring_eq B hk hne
  refine ⟨Q, fun a => ?_⟩
  have h1 := (ValuationSubring.mem_nonunits_iff_or _).1 (hB' (a - algebraMap k S (y a)) (by simp))
  rw [map_sub, ← IsScalarTower.algebraMap_apply] at h1
  refine h1.imp_right fun h => ?_
  have h2 := ord_neg_of_notMem Q h
  rw [ord_inv] at h2
  omega

/-- **A simple point of a fibre** of the line whose other points have multiplicities divisible by
`N`. -/
theorem exists_point [Algebra k[X] L] [IsScalarTower k k[X] L] [FaithfulSMul k[X] L]
    [IsDedekindDomain (integralClosure k[X] L)] {N : ℕ} {c : k} {Q : Place k L}
    (hQ : ord Q (algebraMap k[X] L X - algebraMap k L c) = 1)
    (h : ∀ x : Place k L, algebraMap k[X] L X ∈ x.ring → x ≠ Q →
      (N : ℤ) ∣ ord x (algebraMap k[X] L X - algebraMap k L c)) :
    ∃ z : integralClosure k[X] L →ₐ[k] k, (∀ r, z r = 0 ↔ (r : L) ∈ ordGE Q 1) ∧
      z (algebraMap k[X] _ X) = c ∧
        ∃ J, Ideal.span {algebraMap k[X] (integralClosure k[X] L) (X - C c)} =
          RingHom.ker z * J ^ N := by
  have := isFractionRing_integralClosure (k := k) (L := L)
  have hf : algebraMap (integralClosure k[X] L) L (algebraMap k[X] _ (X - C c)) =
      algebraMap k[X] L X - algebraMap k L c := by
    rw [← IsScalarTower.algebraMap_apply, map_sub, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  have hXQ : algebraMap k[X] L X ∈ Q.ring := by
    rw [← sub_add_cancel (algebraMap k[X] L X) (algebraMap k L c)]
    exact add_mem (mem_ring_of_ord_nonneg Q (by omega)) (Q.algebraMap_mem c)
  have hR : ∀ r : integralClosure k[X] L, algebraMap _ L r ∈ Q.ring := fun r =>
    isIntegral_iff.1 r.2 Q hXQ
  obtain ⟨z, hz⟩ := exists_value hR
  refine ⟨z, hz, ?_, exists_span_singleton_eq hR hz (by rw [hf, hQ]) fun x hx hxQ => ?_⟩
  · have h1 : z (algebraMap k[X] _ X - algebraMap k _ c) = 0 := (hz _).2 (Or.inr hQ.ge)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h1
  · rw [hf]
    exact h x (hx (algebraMap k[X] _ X)) hxQ

end Place

section Cover

variable {k : Type u} {S : Type v} [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
  [Algebra.FiniteType k S]

/-- **Two points of an affine curve over the line**: simple points of the fibres over `0` and `1`
whose other points have multiplicities divisible by `N`. -/
theorem exists_cover (L : Type w) [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
    [FaithfulSMul S L] [IsCurveField k L] {N : ℕ} (hN : (N : k) ≠ 0) {y₀ y₁ : S →ₐ[k] k}
    (hy : y₀ ≠ y₁) :
    ∃ (R : Type w) (_ : CommRing R) (_ : IsDedekindDomain R) (_ : Algebra k R) (_ : Algebra k[X] R)
      (_ : IsScalarTower k k[X] R) (_ : Module.Finite k[X] R) (_ : Module.Free k[X] R)
      (φ : S →ₐ[k] R) (z₀ z₁ : R →ₐ[k] k), z₀.comp φ = y₀ ∧ z₁.comp φ = y₁ ∧
        z₀ (algebraMap k[X] R X) = 0 ∧ z₁ (algebraMap k[X] R X) = 1 ∧
        (∃ J, Ideal.span {algebraMap k[X] R (X - C 0)} = RingHom.ker z₀ * J ^ N) ∧
        ∃ J, Ideal.span {algebraMap k[X] R (X - C 1)} = RingHom.ker z₁ * J ^ N := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, y₀ a ≠ y₁ a := by
    by_contra! h
    exact hy (AlgHom.ext h)
  have hker : ∀ {y y' : S →ₐ[k] k}, y a ≠ y' a → RingHom.ker y ≠ ⊥ := fun {y y'} h h0 => by
    have h1 : a - algebraMap k S (y a) ∈ RingHom.ker y := by simp
    rw [h0, Ideal.mem_bot] at h1
    have h2 := congrArg y' h1
    rw [map_sub, AlgHom.commutes, map_zero, sub_eq_zero] at h2
    exact h h2.symm
  obtain ⟨Q₀, hQ₀⟩ := exists_place (L := L) y₀ (hker ha)
  obtain ⟨Q₁, hQ₁⟩ := exists_place (L := L) y₁ (hker ha.symm)
  have hQ : Q₀ ≠ Q₁ := by
    rintro rfl
    have h1 := sub_mem (hQ₁ a) (hQ₀ a)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h1
    exact ha (sub_eq_zero.1 (eq_zero_of_algebraMap_mem h1))
  -- the places at infinity of the affine curve
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := S)
  have hfin : {x : Place k L | ∃ b ∈ s, algebraMap S L b ∉ x.ring}.Finite :=
    (s.finite_toSet.biUnion fun b _ => finite_setOf_notMem (k := k) (algebraMap S L b)).subset
      fun x ⟨b, hb, hx⟩ => Set.mem_biUnion hb hx
  have hreg : ∀ x : Place k L, x ∉ hfin.toFinset → ∀ b : S, algebraMap S L b ∈ x.ring :=
    fun x hx b => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hx
      induction (hs ▸ Algebra.mem_top : b ∈ Algebra.adjoin k (s : Set S)) using
        Algebra.adjoin_induction with
      | mem b hb => exact hx b hb
      | algebraMap c => exact IsScalarTower.algebraMap_apply k S L c ▸ x.algebraMap_mem c
      | add b b' _ _ h h' => exact map_add (algebraMap S L) b b' ▸ add_mem h h'
      | mul b b' _ _ h h' => exact map_mul (algebraMap S L) b b' ▸ mul_mem h h'
  have hQs : ∀ {y : S →ₐ[k] k} {Q : Place k L},
      (∀ b : S, algebraMap S L b - algebraMap k L (y b) ∈ ordGE Q 1) → Q ∉ hfin.toFinset :=
    fun {y Q} h hQ => by
      obtain ⟨b, -, hb⟩ := hfin.mem_toFinset.1 hQ
      refine hb ?_
      rw [← sub_add_cancel (algebraMap S L b) (algebraMap k L (y b))]
      exact add_mem ((h b).elim (fun h => h ▸ zero_mem _)
        fun h => mem_ring_of_ord_nonneg Q (by omega)) (Q.algebraMap_mem _)
  obtain ⟨t, ht₀, ht₁, hts, ht⟩ := exists_function hN hQ (hQs hQ₀) (hQs hQ₁)
  -- the functions integral over the line
  have htr : Transcendental k t :=
    exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne fun c hc => by
      rw [hc, ord_algebraMap] at ht₀
      omega
  let : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  have : IsScalarTower k k[X] L := .of_algebraMap_eq fun c => ((aeval t).commutes c).symm
  have : FaithfulSMul k[X] L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 htr)
  have hX : algebraMap k[X] L X = t := aeval_X t
  have := finite_integralClosure (k := k) (L := L)
  have := isDedekindDomain_integralClosure (k := k) (L := L)
  obtain ⟨z₀, hz₀, hz₀X, hJ₀⟩ := exists_point (N := N) (c := (0 : k)) (Q := Q₀)
    (by rw [hX, map_zero, sub_zero, ht₀]) fun x hx hxQ => by
      rw [hX] at hx ⊢
      rw [map_zero, sub_zero]
      exact (ht x hx).1 hxQ
  obtain ⟨z₁, hz₁, hz₁X, hJ₁⟩ := exists_point (N := N) (c := (1 : k)) (Q := Q₁)
    (by rw [hX, map_one, ht₁]) fun x hx hxQ => by
      rw [hX] at hx ⊢
      rw [map_one]
      exact (ht x hx).2 hxQ
  let φ : S →ₐ[k] integralClosure k[X] L :=
    (IsScalarTower.toAlgHom k S L).codRestrict ((integralClosure k[X] L).restrictScalars k)
      fun b => isIntegral_iff.2 fun x hx => hreg x (fun h => hts x h (hX ▸ hx)) b
  have hφ : ∀ {y : S →ₐ[k] k} {Q : Place k L} {z : integralClosure k[X] L →ₐ[k] k},
      (∀ b : S, algebraMap S L b - algebraMap k L (y b) ∈ ordGE Q 1) →
      (∀ r, z r = 0 ↔ (r : L) ∈ ordGE Q 1) → z.comp φ = y := fun {y Q z} hy hz =>
    AlgHom.ext fun b => by
      have h1 : z (φ b - algebraMap k _ (y b)) = 0 := (hz _).2 (hy b)
      rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h1
  exact ⟨integralClosure k[X] L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, φ, z₀, z₁, hφ hQ₀ hz₀, hφ hQ₁ hz₁, hz₀X, hz₁X, hJ₀,
    hJ₁⟩

/-- **Two points of an affine curve** over a finite cover of the line by which norms of roots of
unity are their values at the two points. -/
theorem exists_cover_norm (L : Type w) [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
    [FaithfulSMul S L] [IsCurveField k L] {N : ℕ} (hN : (N : k) ≠ 0) {y₀ y₁ : S →ₐ[k] k}
    (hy : y₀ ≠ y₁) :
    ∃ (R : Type w) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra k[X] R)
      (_ : IsScalarTower k k[X] R) (_ : Module.Finite k[X] R) (_ : Module.Free k[X] R)
      (φ : S →ₐ[k] R) (z₀ z₁ : R →ₐ[k] k), z₀.comp φ = y₀ ∧ z₁.comp φ = y₁ ∧
        z₀ (algebraMap k[X] R X) = 0 ∧ z₁ (algebraMap k[X] R X) = 1 ∧
        ∀ (E : Type x) [CommRing E] [Algebra k E] [Algebra k[X] E] [IsScalarTower k k[X] E]
          (g : E ⊗[k[X]] R →ₐ[E] E) (ζ : E ⊗[k[X]] R), ζ ^ N = 1 →
          (algebraMap k[X] E X = 0 → (∀ r, g (1 ⊗ₜ r) = algebraMap k E (z₀ r)) →
            Algebra.norm E ζ = g ζ) ∧
          (algebraMap k[X] E X = 1 → (∀ r, g (1 ⊗ₜ r) = algebraMap k E (z₁ r)) →
            Algebra.norm E ζ = g ζ) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  obtain ⟨R, _, _, _, _, _, _, _, φ, z₀, z₁, h₀, h₁, hX₀, hX₁, ⟨J₀, hJ₀⟩, J₁, hJ₁⟩ :=
    exists_cover L hN hy
  exact ⟨R, _, _, _, inferInstance, inferInstance, inferInstance, φ, z₀, z₁, h₀, h₁, hX₀, hX₁,
    fun E _ _ _ _ g ζ hζ => ⟨fun hE hg => norm_eq_of_pow_eq_one E (by rwa [map_zero]) hN0 hJ₀ hg hζ,
      fun hE hg => norm_eq_of_pow_eq_one E (by rwa [map_one]) hN0 hJ₁ hg hζ⟩⟩

end Cover

end ComparisonTheorems.GeometricCanonicalBasis.CurveLine
