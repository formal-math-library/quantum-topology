import Canon.Lemmas.GeometricCanonicalBasis.Recollement.EtaleSections
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral

/-!
# Integral algebras over rings where étale covers split

If all étale covers of a ring split, then so do the étale covers of the integral algebras over it.

## Main results

* `ComparisonTheorems.GeometricCanonicalBasis.idempotent_induction`: a property of idempotents that holds
  near every maximal ideal holds for `1`.
* `ComparisonTheorems.GeometricCanonicalBasis.hasEtaleSections_of_isIntegral`
-/

universe u v

open StatementNotions TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- **Induction on idempotents.**  If a property of idempotents passes to smaller idempotents and to
orthogonal sums and holds for an idempotent outside every maximal ideal, then it holds for `1`. -/
theorem idempotent_induction {C : Type*} [CommRing C] {P : C → Prop} (h₀ : P 0)
    (hmul : ∀ e f : C, IsIdempotentElem e → IsIdempotentElem f → P f → P (e * f))
    (hadd : ∀ e f : C, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → P e → P f → P (e + f))
    (h : ∀ m : Ideal C, m.IsMaximal → ∃ e, IsIdempotentElem e ∧ e ∉ m ∧ P e) : P 1 := by
  let S : Set C := {e | IsIdempotentElem e ∧ P e}
  have h1 : (1 : C) ∈ Ideal.span S := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 hne)
    obtain ⟨e, he, hem, hPe⟩ := h m hm
    exact hem (hle (Ideal.subset_span ⟨he, hPe⟩))
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  have key : ∀ T : Finset C, (∀ e ∈ T, e ∈ S) → ∃ u ∈ S, ∀ e ∈ T, (1 - u) * e = 0 := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, ⟨IsIdempotentElem.zero, h₀⟩, by simp⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨u, ⟨hu, hPu⟩, h⟩ := ih fun e he => hT e (Finset.mem_insert_of_mem he)
      obtain ⟨ha, hPa⟩ := hT a (Finset.mem_insert_self a T)
      have hua : IsIdempotentElem ((1 - u) * a) := hu.one_sub.mul ha
      have h0 : u * ((1 - u) * a) = 0 := by rw [← mul_assoc, hu.mul_one_sub_self, zero_mul]
      refine ⟨u + (1 - u) * a, ⟨?_, hadd _ _ hu hua h0 hPu (hmul _ _ hu.one_sub ha hPa)⟩,
        fun e he => ?_⟩
      · rw [IsIdempotentElem, add_mul, mul_add, mul_add, h0, mul_comm ((1 - u) * a) u, h0, hu.eq,
          hua.eq, add_zero, zero_add]
      · have h2 : 1 - (u + (1 - u) * a) = (1 - u) * (1 - a) := by ring
        rw [h2]
        rcases Finset.mem_insert.1 he with rfl | he
        · rw [mul_assoc, ha.one_sub_mul_self, mul_zero]
        · rw [mul_right_comm, h e he, zero_mul]
  obtain ⟨u, ⟨-, hPu⟩, hu⟩ := key T fun e he => hT he
  have h2 : ∀ x ∈ Ideal.span (T : Set C), (1 - u) * x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hu x hx
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have h3 := h2 1 h1T
  rw [mul_one, sub_eq_zero] at h3
  rwa [h3]

variable (C : Type u) [CommRing C] [HasEtaleSections C]

/-- If all étale covers of a ring split, then outside a maximal ideal every element divides an
idempotent outside the ideal. -/
theorem exists_isIdempotentElem_notMem {m : Ideal C} (hm : m.IsMaximal) {c : C} (hc : c ∉ m) :
    ∃ e : C, IsIdempotentElem e ∧ e ∉ m ∧ c ∣ e := by
  obtain ⟨t, g, hg, h⟩ := hm.exists_inv hc
  obtain ⟨e, he, h1, h2⟩ := exists_isIdempotentElem_dvd h
  refine ⟨e, he, fun hem => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_),
    (dvd_mul_left c t).trans h1⟩
  have := add_mem hem (m.mem_of_dvd h2 hg)
  rwa [add_sub_cancel] at this

/-- If all étale covers of a ring split, then the ring maps onto its localisations at the maximal
ideals. -/
theorem surjective_algebraMap_atPrime (m : Ideal C) [hm : m.IsMaximal] :
    Function.Surjective (algebraMap C (Localization.AtPrime m)) := fun x => by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
  obtain ⟨e, he, hem, b, hb⟩ := exists_isIdempotentElem_notMem C hm s.2
  have h1 : algebraMap C (Localization.AtPrime m) e = 1 :=
    (IsLocalization.map_units (Localization.AtPrime m) (⟨e, hem⟩ : m.primeCompl)).mul_left_cancel
      (by rw [mul_one, ← map_mul, he.eq])
  refine ⟨a * b, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
  rw [← map_mul, mul_assoc, mul_comm b, ← hb, map_mul, h1, mul_one]

/-- If all étale covers of a ring split, then so do the étale covers of the integral algebras over
it. -/
theorem hasEtaleSections_of_isIntegral (D : Type v) [CommRing D] [Algebra C D]
    [Algebra.IsIntegral C D] : HasEtaleSections D where
  nonempty_algHom F _ _ _ _ := by
    have key := idempotent_induction (C := C)
      (P := fun e => ∃ σ : F →ₗ[D] D, (∀ x y, σ (x * y) = σ x * σ y) ∧ σ 1 = algebraMap C D e)
      ⟨0, by simp⟩ (fun e f he _ ⟨σ, h, hσ⟩ => ⟨algebraMap C D e • σ, fun x y => ?_, ?_⟩)
      (fun e f _ _ h0 ⟨σ, h, hσ⟩ ⟨τ, h', hτ⟩ => ⟨σ + τ, fun x y => ?_, ?_⟩) fun m hm => ?_
    · obtain ⟨σ, h, hσ⟩ := key
      exact ⟨.ofLinearMap σ (hσ.trans (map_one _)) h⟩
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [h, mul_mul_mul_comm, (he.map _).eq]
    · rw [LinearMap.smul_apply, hσ, smul_eq_mul, map_mul]
    · have h1 (x y : F) : σ x * τ y = 0 := by
        have h2 : σ x = σ x * algebraMap C D e := by rw [← hσ, ← h, mul_one]
        have h3 : τ y = algebraMap C D f * τ y := by rw [← hτ, ← h', one_mul]
        rw [h2, h3, mul_assoc, ← mul_assoc (algebraMap C D e), ← map_mul, h0, map_zero, zero_mul,
          mul_zero]
      simp only [LinearMap.add_apply]
      rw [h, h', add_mul, mul_add, mul_add, h1, add_zero, mul_comm (τ x) (σ y), h1, zero_add]
    · rw [LinearMap.add_apply, hσ, hτ, map_add]
    · let L := Localization.AtPrime m
      let D' := Localization (Algebra.algebraMapSubmonoid D m.primeCompl)
      have : HasEtaleSections L :=
        hasEtaleSections_of_surjective L (surjective_algebraMap_atPrime C m)
      have : Algebra.IsIntegral L D' := ⟨isIntegral_localization⟩
      have := HasEtaleSections.of_isIntegral L D'
      obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := D') (D' ⊗[D] F)
      let φ : F →ₐ[D] D' := (s.restrictScalars D).comp Algebra.TensorProduct.includeRight
      obtain ⟨n, π, hπ, T, hT⟩ := Algebra.FinitePresentation.out (R := D) (A := F)
      have hone {e : C} (he : IsIdempotentElem e) (hem : e ∉ m) :
          algebraMap D D' (algebraMap C D e) = 1 :=
        (IsLocalization.map_units D' (⟨_, e, hem, rfl⟩ :
          Algebra.algebraMapSubmonoid D m.primeCompl)).mul_left_cancel
            (by rw [mul_one, ← map_mul, ← map_mul, he.eq])
      have hsurj : Function.Surjective (algebraMap D D') := fun x => by
        obtain ⟨a, ⟨_, c, hc, rfl⟩, rfl⟩ :=
          IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid D m.primeCompl) x
        obtain ⟨e, he, hem, b, hb⟩ := exists_isIdempotentElem_notMem C hm hc
        refine ⟨a * algebraMap C D b, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
        rw [← map_mul, mul_assoc, ← map_mul, mul_comm b, ← hb, map_mul, hone he hem, mul_one]
      choose d hd using fun i => hsurj (φ (π (.X i)))
      let ψ : MvPolynomial (Fin n) D →ₐ[D] D := MvPolynomial.aeval d
      have hψ (p) : algebraMap D D' (ψ p) = φ (π p) := by
        have : (Algebra.ofId D D').comp ψ = φ.comp π := by
          ext i
          simpa [ψ] using hd i
        exact DFunLike.congr_fun this p
      obtain ⟨c, hc, hcT⟩ : ∃ c ∉ m, ∀ t ∈ T, algebraMap C D c * ψ t = 0 := by
        have (t : MvPolynomial (Fin n) D) (ht : t ∈ T) : ∃ c ∉ m, algebraMap C D c * ψ t = 0 := by
          have h1 : π t = 0 := (hT.le (Ideal.subset_span ht) :)
          have h2 := hψ t
          rw [h1, map_zero, IsLocalization.map_eq_zero_iff
            (Algebra.algebraMapSubmonoid D m.primeCompl)] at h2
          obtain ⟨⟨_, c, hc, rfl⟩, h⟩ := h2
          exact ⟨c, hc, h⟩
        choose! c hc h using this
        refine ⟨∏ t ∈ T, c t, fun h => ?_, fun t ht => ?_⟩
        · obtain ⟨t, ht, h⟩ := (hm.isPrime.prod_mem_iff).1 h
          exact hc t ht h
        · obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem c ht
          rw [hb, map_mul, mul_right_comm, h t ht, zero_mul]
      obtain ⟨e, he, hem, b, rfl⟩ := exists_isIdempotentElem_notMem C hm hc
      have hzero : ∀ x ∈ Ideal.span (T : Set (MvPolynomial (Fin n) D)),
          algebraMap C D (c * b) * ψ x = 0 := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx => rw [map_mul, mul_right_comm, hcT x hx, zero_mul]
        | zero => rw [map_zero, mul_zero]
        | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]
        | smul a x _ hx => rw [smul_eq_mul, map_mul ψ, mul_left_comm, hx, mul_zero]
      have hker (p q) (h : π p = π q) :
          algebraMap C D (c * b) * ψ p = algebraMap C D (c * b) * ψ q := by
        rw [← sub_eq_zero, ← mul_sub, ← map_sub]
        exact hzero _ (hT.ge ((map_sub π p q).trans (sub_eq_zero.2 h)))
      let r := Function.surjInv hπ
      have hr (x) : π (r x) = x := Function.surjInv_eq hπ x
      refine ⟨c * b, he, hem, { toFun x := algebraMap C D (c * b) * ψ (r x)
                                map_add' x y := ?_
                                map_smul' a x := ?_ }, fun x y => ?_, ?_⟩
      · rw [← mul_add, ← map_add]
        exact hker _ _ (by rw [map_add, hr, hr, hr])
      · rw [RingHom.id_apply, ← mul_smul_comm, ← map_smul]
        exact hker _ _ (by rw [map_smul, hr, hr])
      · refine (hker (r (x * y)) (r x * r y) (by rw [map_mul, hr, hr, hr])).trans ?_
        rw [map_mul ψ]
        exact ((mul_mul_mul_comm _ _ _ _).trans (by rw [(he.map _).eq])).symm
      · refine (hker (r 1) 1 (by rw [map_one, hr])).trans ?_
        rw [map_one, mul_one]

end ComparisonTheorems.GeometricCanonicalBasis
