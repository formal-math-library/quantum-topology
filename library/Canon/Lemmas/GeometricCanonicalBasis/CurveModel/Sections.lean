import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.LineClosure
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Sections of models of curves

A function `η` on a smooth curve over an algebraically closed field `K` has finitely many zeros.
Over every large normal subring of `K` they become disjoint sections, which are together the closed
set of zeros of `η`.

## Main results

* `exists_sections`: the zeros of `η` over large normal subrings.
-/

universe u

open Filter Polynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A finite algebra over an algebraically closed field is, modulo nilpotent elements, a power of
the field. -/
theorem exists_surjective_pi (K R : Type*) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [Module.Finite K R] : ∃ (n : ℕ) (σ : R →ₐ[K] (Fin n → K)), Function.Surjective σ ∧
      RingHom.ker σ = nilradical R := by
  let S := R ⧸ nilradical R
  have : IsArtinianRing S := IsArtinianRing.of_finite K S
  have : IsReduced S := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum S)
  let ε (I : MaximalSpectrum S) : K ≃ₐ[K] S ⧸ I.asIdeal :=
    .ofBijective (Algebra.ofId K _) (by
      have := I.isMaximal
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let e : S ≃ₐ[K] (Fin n → K) := ((IsArtinianRing.equivPi S).restrictScalars K).trans
    ((AlgEquiv.piCongrRight fun I ↦ (ε I).symm).trans (AlgEquiv.piCongrLeft K (fun _ ↦ K) f))
  refine ⟨n, e.toAlgHom.comp (Ideal.Quotient.mkₐ K _), e.surjective.comp
    Ideal.Quotient.mk_surjective, ?_⟩
  ext x
  rw [RingHom.mem_ker]
  exact (map_eq_zero_iff e e.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- A homomorphism `s` to a power of the base ring is injective modulo an ideal `J` if modulo `J`
the generators are the combinations given by `s` of orthogonal idempotents `e i` with sum `1`. -/
theorem ker_le_of_adjoin_eq_top {R C : Type*} [CommRing R] [CommRing C] [Algebra R C] {T : Set C}
    (hT : Algebra.adjoin R T = ⊤) {n : ℕ} (s : C →ₐ[R] (Fin n → R)) (e : Fin n → C) (J : Ideal C)
    (h1 : 1 - ∑ i, e i ∈ J) (he : ∀ i j, e i * e j - (if i = j then e i else 0) ∈ J)
    (hx : ∀ x ∈ T, x - ∑ i, s x i • e i ∈ J) : RingHom.ker s ≤ J := by
  let q := Ideal.Quotient.mkₐ R J
  have hq {x y : C} : q x = q y ↔ x - y ∈ J := Ideal.Quotient.eq
  have key (x : C) : q x = ∑ i, s x i • q (e i) := by
    have hx' : x ∈ Algebra.adjoin R T := hT ▸ Algebra.mem_top
    induction hx' using Algebra.adjoin_induction with
    | mem x h => rw [hq.2 (hx x h), map_sum]; simp
    | algebraMap r =>
      have h := hq.2 h1
      rw [map_one, map_sum] at h
      simp [Algebra.algebraMap_eq_smul_one, h, Finset.smul_sum]
    | add x y _ _ hx hy => simp [hx, hy, add_smul, Finset.sum_add_distrib]
    | mul x y _ _ hx hy =>
      have h (i j) : q (e i) * q (e j) = if i = j then q (e i) else 0 := by
        rw [← map_mul, hq.2 (he i j)]
        split_ifs <;> simp
      rw [map_mul, hx, hy, Finset.sum_mul_sum]
      simpa [h, mul_smul] using Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  intro x hx
  have h := key x
  rw [show s x = 0 from hx] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h.trans (by simp))

/-- A homomorphism from the closure of the line over a normal domain to the field of fractions has
values in the domain if the coordinate does. -/
theorem apply_mem_range_of_lineClosure {V K F : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [Field K] [Algebra V K] [IsFractionRing V K] [CommRing F] [Algebra V F]
    {t : F} (f : lineClosure V t →ₐ[V] K)
    (ht : f ⟨t, self_mem_lineClosure V t⟩ ∈ Set.range (algebraMap V K)) (x : lineClosure V t) :
    f x ∈ Set.range (algebraMap V K) := by
  have hle : Algebra.adjoin V {t} ≤ lineClosure V t :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (self_mem_lineClosure V t))
  let g := f.comp (Subalgebra.inclusion hle)
  have hg (a : Algebra.adjoin V {t}) : g a ∈ Set.range (algebraMap V K) := by
    have h : (⊤ : Subalgebra V (Algebra.adjoin V {t})) ≤ (⊥ : Subalgebra V K).comap g := by
      rw [← Algebra.adjoin_adjoin_coe_preimage]
      refine Algebra.adjoin_le ?_
      rintro ⟨y, hy⟩ (rfl : y = t)
      exact Algebra.mem_bot.2 ht
    exact h Algebra.mem_top
  obtain ⟨p, hp, hx⟩ := x.2
  refine IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_coeff_mem_range (hp.map g.toRingHom) ?_
    fun i ↦ (coeff_map g.toRingHom i).symm ▸ hg _)
  have h : p.eval₂ (Subalgebra.inclusion hle).toRingHom x = 0 :=
    Subtype.ext ((hom_eval₂ p _ (algebraMap (lineClosure V t) F) x).trans hx)
  rw [eval_map]
  exact (hom_eval₂ p (Subalgebra.inclusion hle).toRingHom f.toRingHom x).symm.trans
    ((congrArg f h).trans (map_zero f))

/-- Let `η` be an element with finitely many zeros on the closure of the line over `K`. Over every
large normal subring of `K` the zeros of `η` on the closure of the line are a disjoint union of
sections. -/
theorem exists_sections (V : Type*) {K : Type u} {F : Type*} [CommRing V] [Field K]
    [IsAlgClosed K] [Algebra V K] [CommRing F] [Algebra K F] (t : F)
    [Algebra.Smooth K (lineClosure K t)] (η : lineClosure K t)
    [Module.Finite K (lineClosure K t ⧸ Ideal.span {η})] : ∃ n : ℕ,
    ∀ᶠ V' : Subalgebra V K in largeSubalgebras V K, IsIntegrallyClosed V' → IsFractionRing V' K →
      ∀ hη : η.1 ∈ lineClosure V' t, ∃ s : lineClosure V' t →ₐ[V'] (Fin n → V'),
        Function.Surjective s ∧
        RingHom.ker s = (Ideal.span {(⟨η, hη⟩ : lineClosure V' t)}).radical := by
  classical
  obtain ⟨n, σ₀, hσ₀, hker₀⟩ := exists_surjective_pi K (lineClosure K t ⧸ Ideal.span {η})
  let σ : lineClosure K t →ₐ[K] (Fin n → K) := σ₀.comp (Ideal.Quotient.mkₐ K _)
  have hσ : Function.Surjective σ := hσ₀.comp Ideal.Quotient.mk_surjective
  have hker {x : lineClosure K t} : σ x = 0 ↔ ∃ m b, x ^ m = η * b := by
    rw [show σ x = σ₀ (Ideal.Quotient.mk _ x) from rfl, ← RingHom.mem_ker, hker₀, mem_nilradical]
    refine exists_congr fun m ↦ ?_
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rfl
  choose e he using fun i ↦ hσ (Pi.single i 1)
  obtain ⟨T, hT, hA⟩ := exists_adjoin_eq_lineClosure V (K := K) t
  -- an element of the kernel has a power that is a multiple of `η`
  have key (z : lineClosure K t) (hz : σ z = 0) :
      ∀ᶠ V' : Subalgebra V K in largeSubalgebras V K, ∀ (hη : η.1 ∈ lineClosure V' t)
        (y : lineClosure V' t), (y : F) = z →
          y ∈ (Ideal.span {(⟨η, hη⟩ : lineClosure V' t)}).radical := by
    obtain ⟨m, b, h⟩ := hker.1 hz
    filter_upwards [eventually_mem_lineClosure V b.2] with V' hb hη y hy
    refine ⟨m, Ideal.mem_span_singleton.2 ⟨⟨b, hb⟩, Subtype.ext ?_⟩⟩
    exact (congrArg (· ^ m) hy).trans (congrArg (Subalgebra.val _) h)
  let τ (x : T) : lineClosure K t := ⟨x, hT.le (Algebra.subset_adjoin x.2)⟩
  have h₁ := eventually_all.2 fun i ↦ eventually_mem_lineClosure V (e i).2
  have h₂ := key (1 - ∑ i, e i) (by
    rw [map_sub, map_one, map_sum]
    simp_rw [he]
    exact sub_eq_zero.2 (Finset.univ_sum_single (1 : Fin n → K)).symm)
  have h₃ := eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    key (e i * e j - if i = j then e i else 0) (by
      rw [map_sub, map_mul, he, he]
      split_ifs with h
      · rw [he, h, ← Pi.single_mul, mul_one, sub_self]
      · rw [map_zero, sub_zero, ← Pi.single_mul_left, Pi.single_eq_of_ne h, mul_zero,
          Pi.single_zero])
  have h₄ := eventually_all.2 fun x : T ↦ key (τ x - ∑ i, σ (τ x) i • e i) (by
    rw [map_sub, map_sum, sub_eq_zero]
    simp_rw [map_smul, he, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Finset.univ_sum_single _).symm)
  have h₅ := eventually_all.2 fun i ↦ eventually_mem V (σ ⟨t, self_mem_lineClosure K t⟩ i)
  refine ⟨n, ?_⟩
  filter_upwards [hA, h₁, h₂, h₃, h₄, h₅] with V' hA h₁ h₂ h₃ h₄ h₅ hV _ hη
  let incl : lineClosure V' t →ₐ[V'] (lineClosure K t).restrictScalars V' :=
    Subalgebra.inclusion fun x hx ↦ mem_lineClosure_of_tower V' K hx
  let f (i : Fin n) : lineClosure V' t →ₐ[V'] K :=
    (((Pi.evalAlgHom K _ i).comp σ).restrictScalars V').comp incl
  have hf (i : Fin n) (x : lineClosure V' t) : f i x ∈ V' := by
    obtain ⟨v, hv⟩ := apply_mem_range_of_lineClosure (f i) ⟨⟨_, h₅ i⟩, rfl⟩ x
    exact hv ▸ v.2
  let s : lineClosure V' t →ₐ[V'] (Fin n → V') := AlgHom.pi fun i ↦
    { toFun x := ⟨f i x, hf i x⟩
      map_one' := Subtype.ext (map_one (f i))
      map_mul' x y := Subtype.ext (map_mul (f i) x y)
      map_zero' := Subtype.ext (map_zero (f i))
      map_add' x y := Subtype.ext (map_add (f i) x y)
      commutes' v := Subtype.ext ((f i).commutes v) }
  let eC (i : Fin n) : lineClosure V' t := ⟨e i, h₁ i⟩
  have hs (i : Fin n) : s (eC i) = Pi.single i 1 := by
    refine funext fun j ↦ Subtype.ext ((congrFun (he i) j).trans ?_)
    obtain rfl | h := eq_or_ne j i
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      rfl
  have hT' (S : Subalgebra V' F) (h : Algebra.adjoin V' (T : Set F) = S) :
      Algebra.adjoin V' ((↑) ⁻¹' (T : Set F) : Set S) = ⊤ := by
    subst h
    exact Algebra.adjoin_adjoin_coe_preimage
  refine ⟨s, fun v ↦ ⟨∑ i, v i • eC i, ?_⟩, le_antisymm ?_ ?_⟩
  · rw [map_sum]
    simp_rw [map_smul, hs, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single v
  · refine ker_le_of_adjoin_eq_top (hT' _ (hA hV inferInstance).1) s eC _
      (h₂ hη _ ?_) (fun i j ↦ h₃ i j hη _ ?_) fun x hx ↦ h₄ ⟨x, hx⟩ hη _ ?_
    · simp [eC]
    · split_ifs <;> simp [eC]
    · rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum]
      rfl
  · rintro x ⟨m, hm⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hm
    have h0 : σ η = 0 := hker.2 ⟨1, 1, by rw [pow_one, mul_one]⟩
    have h0' : s ⟨η, hη⟩ = 0 := funext fun i ↦ Subtype.ext (congrFun h0 i)
    exact IsReduced.eq_zero (s x) ⟨m, by rw [← map_pow, hb, map_mul, h0', zero_mul]⟩

end ComparisonTheorems.GeometricCanonicalBasis
