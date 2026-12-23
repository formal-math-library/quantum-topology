import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Algebras of locally constant functions

Let `X` be a compact topological space and `A` a commutative ring. The locally constant functions
from `X` to `A` form a weakly étale `A`-algebra, and every prime ideal of it belongs to a point of
`X`. We use this algebra to extend continuous functions to ultrametric spaces from the spectrum of
an `A`-algebra to that of a weakly étale `A`-algebra.

## Main results

* `exists_ringHom_locallyConstant`: a ring homomorphism from `A` to `C` extends to the locally
  constant functions from the spectrum of `C` to `A`.
* `apply_pointOfPrime_comap`: continuous functions on the spectrum of `C` extend to the spectrum of
  the ring of locally constant functions.
* `exists_weaklyEtale_quotient`: the set of the zeros of a continuous function on the spectrum of
  `A` is the spectrum of a weakly étale quotient.
-/

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Type*} [CommRing A]

/-- The characteristic function of a fibre of a locally constant function. -/
noncomputable def fibreFn {Z : Type*} (A : Type*) [CommRing A] (g : LocallyConstant X Z) (t : Z) :
    LocallyConstant X A :=
  LocallyConstant.charFn A (g.isLocallyConstant.isClopen_fiber t)

omit [CompactSpace X] in
/-- The characteristic function of the fibre through a point is `1` there. -/
@[simp]
theorem fibreFn_apply_self {Z : Type*} (g : LocallyConstant X Z) (x : X) :
    fibreFn A g (g x) x = 1 := by
  simp [fibreFn, LocallyConstant.coe_charFn]

omit [CompactSpace X] in
/-- The characteristic function of a fibre is `0` outside the fibre. -/
theorem fibreFn_apply_ne {Z : Type*} (g : LocallyConstant X Z) {x : X} {t : Z} (h : g x ≠ t) :
    fibreFn A g t x = 0 := by
  simp [fibreFn, LocallyConstant.coe_charFn, h]

/-- A locally constant function on a compact space is a combination of characteristic functions. -/
theorem map_eq_sum_fibreFn {Z : Type*} (g : LocallyConstant X Z) (F : Z → A) :
    g.map F = ∑ t ∈ g.range_finite.toFinset, F t • fibreFn A g t := by
  ext x
  rw [← LocallyConstant.evalₗ_apply A x, ← LocallyConstant.evalₗ_apply A x, map_sum]
  rw [Finset.sum_eq_single (g x)]
  · simp
  · intro t _ ht
    simp [fibreFn_apply_ne g (Ne.symm ht)]
  · intro h
    simp at h

instance : Module.Flat A (LocallyConstant X A) := by
  refine Module.Flat.iff_forall_isTrivialRelation.2 fun {l f x} h ↦ ?_
  let g := LocallyConstant.unflip x
  let T := g.range_finite.toFinset
  refine ⟨T.card, fun i j ↦ (T.equivFin.symm j).1 i, fun j ↦ fibreFn A g (T.equivFin.symm j).1,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have : x i = g.map fun t ↦ t i := LocallyConstant.ext fun _ ↦ rfl
    rw [this, map_eq_sum_fibreFn, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp T.equivFin.symm (fun t : T ↦ t.1 i • fibreFn A g t.1)).symm
  · obtain ⟨p, hp⟩ := (Set.Finite.mem_toFinset _).1 (T.equivFin.symm j).2
    have : ∑ i, f i * x i p = 0 := by simpa using congrArg (LocallyConstant.evalₗ A p) h
    simp only [← hp]
    exact this

omit [CompactSpace X] in
/-- On a fibre, a function of a locally constant function is a constant. -/
theorem mul_fibreFn {Z : Type*} (g : LocallyConstant X Z) (F : Z → A) (x : X) :
    g.map F * fibreFn A g (g x) = F (g x) • fibreFn A g (g x) := by
  ext y
  by_cases h : g y = g x
  · simp [h]
  · simp [fibreFn_apply_ne g h]

instance : Algebra.WeaklyEtale A (LocallyConstant X A) where
  flat_lmul' := by
    refine flat_of_surjective (fun c ↦ ⟨c ⊗ₜ 1, by simp⟩) fun z hz ↦ ?_
    obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    let g := LocallyConstant.unflip (Sum.elim a b)
    have ha (i : Fin n) : a i = g.map fun t ↦ t (.inl i) := LocallyConstant.ext fun _ ↦ rfl
    have hb (i : Fin n) : b i = g.map fun t ↦ t (.inr i) := LocallyConstant.ext fun _ ↦ rfl
    refine ⟨∑ t ∈ g.range_finite.toFinset, fibreFn A g t ⊗ₜ fibreFn A g t, ?_, ?_⟩
    · have : (1 : LocallyConstant X A) = g.map fun _ ↦ 1 := LocallyConstant.ext fun _ ↦ rfl
      rw [map_sum, this, map_eq_sum_fibreFn]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨p, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
      refine (Algebra.TensorProduct.lmul'_apply_tmul _ _).trans (LocallyConstant.ext fun y ↦ ?_)
      by_cases h : g y = g p
      · simp [← h]
      · simp [fibreFn_apply_ne g h]
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨p, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
      simp_rw [Finset.sum_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_fibreFn,
        TensorProduct.smul_tmul_smul, ← Finset.sum_smul]
      have : ∑ i, a i p * b i p = 0 := by simpa using congrArg (LocallyConstant.evalₗ A p) hz
      exact (congrArg (· • _) this).trans (zero_smul _ _)

section Point

open LocallyConstant

/-- A prime ideal of the ring of locally constant functions on a compact space belongs to a point:
it contains the characteristic functions of the open and closed subsets without this point, and no
others. -/
theorem exists_mem_iff_charFn_notMem (p : Ideal (LocallyConstant X A)) [p.IsPrime] :
    ∃ x : X, ∀ (Z : Set X) (hZ : IsClopen Z), x ∈ Z ↔ charFn A hZ ∉ p := by
  by_contra! h
  have h' (x : X) : ∃ (Z : Set X) (hZ : IsClopen Z), x ∈ Z ∧ charFn A hZ ∈ p := by
    obtain ⟨Z, hZ, h | h⟩ := h x
    · exact ⟨Z, hZ, h⟩
    · refine ⟨Zᶜ, hZ.compl, h.1, (Ideal.IsPrime.mem_or_mem ‹_› (x := charFn A hZ) ?_).resolve_left
        h.2⟩
      convert p.zero_mem
      ext y
      by_cases hy : y ∈ Z <;> simp [coe_charFn, hy]
  choose Z hZ hx hp using h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover Z fun x _ ↦ (hZ x).isOpen.mem_nhds (hx x)
  have : ∏ x ∈ t, (1 - charFn A (hZ x)) ∈ p := by
    convert p.zero_mem
    ext y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
    exact (map_prod (evalMonoidHom y : LocallyConstant X A →* A) _ _).trans
      (Finset.prod_eq_zero hx (by simp [LocallyConstant.sub_apply, coe_charFn, hy]))
  obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff).1 this
  exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem hx (hp x)))

variable (X A) in
/-- The point of a compact space to which a prime ideal of the ring of locally constant functions
belongs. -/
noncomputable def pointOfPrime (p : PrimeSpectrum (LocallyConstant X A)) : X :=
  (exists_mem_iff_charFn_notMem p.asIdeal).choose

/-- The point of a prime ideal lies in a clopen set exactly if the ideal does not contain its
characteristic function. -/
theorem pointOfPrime_mem_iff (p : PrimeSpectrum (LocallyConstant X A)) {Z : Set X}
    (hZ : IsClopen Z) : pointOfPrime X A p ∈ Z ↔ charFn A hZ ∉ p.asIdeal :=
  (exists_mem_iff_charFn_notMem p.asIdeal).choose_spec Z hZ

/-- A continuous function to an ultrametric space becomes a continuous function on the spectrum of
the ring of locally constant functions. -/
theorem continuous_comp_pointOfPrime {E : Type*} [PseudoMetricSpace E] [IsUltrametricDist E]
    {s : X → E} (hs : Continuous s) : Continuous (s ∘ pointOfPrime X A) := by
  refine Metric.continuous_iff'.2 fun p ε hε ↦ ?_
  have hZ := (IsUltrametricDist.isClopen_ball (s (pointOfPrime X A p)) ε).preimage hs
  have hp := (pointOfPrime_mem_iff p hZ).1 (Metric.mem_ball_self hε)
  filter_upwards [(PrimeSpectrum.basicOpen (charFn A hZ)).isOpen.mem_nhds hp] with q hq
  exact (pointOfPrime_mem_iff q hZ).2 hq

end Point

section Spectrum

open LocallyConstant PrimeSpectrum

variable {C : Type*} [CommRing C] (φ : A →+* C)

omit [CommRing A] in
/-- The germ of an idempotent element is one at the points where it does not vanish. -/
theorem toPiLocalization_eq_one {e : C} (he : IsIdempotentElem e) {x : PrimeSpectrum C}
    (hx : e ∉ x.asIdeal) : toPiLocalization C e x = 1 := by
  have h : IsUnit (toPiLocalization C e x) :=
    IsLocalization.map_units (M := x.asIdeal.primeCompl) _ ⟨e, hx⟩
  have h' : IsIdempotentElem (toPiLocalization C e x) :=
    he.map (algebraMap C (Localization.AtPrime x.asIdeal))
  exact (IsIdempotentElem.iff_eq_one_of_isUnit h).1 h'

/-- The values of a locally constant function from the spectrum of `C` to `A` glue to an element of
`C`, for a ring homomorphism from `A` to `C`. -/
theorem exists_toPiLocalization_eq (g : LocallyConstant (PrimeSpectrum C) A) :
    ∃ c : C, ∀ x, toPiLocalization C c x = toPiLocalization C (φ (g x)) x := by
  choose e he h using fun t ↦
    exists_idempotent_basicOpen_eq_of_isClopen (g.isLocallyConstant.isClopen_fiber t)
  have h' (t : A) (x : PrimeSpectrum C) : g x = t ↔ e t ∉ x.asIdeal :=
    Set.ext_iff.1 (h t) x
  refine ⟨∑ t ∈ g.range_finite.toFinset, φ t * e t, fun x ↦ ?_⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (g x)]
  · simp [toPiLocalization_eq_one (he _) ((h' _ x).1 rfl)]
  · intro t _ ht
    have h₁ : e t ∈ x.asIdeal := not_not.1 fun h ↦ ht ((h' t x).2 h).symm
    have h₂ := toPiLocalization_eq_one (he t).one_sub (x := x) fun h₂ ↦ x.2.ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h₂ h₁))
    simp only [map_sub, map_one, Pi.sub_apply, Pi.one_apply, sub_eq_self] at h₂
    simp [h₂]
  · intro h
    simp at h

/-- A ring homomorphism from `A` to `C` extends to the ring of locally constant functions from the
spectrum of `C` to `A`. -/
theorem exists_ringHom_locallyConstant : ∃ ψ : LocallyConstant (PrimeSpectrum C) A →+* C,
    ∀ g x, toPiLocalization C (ψ g) x = toPiLocalization C (φ (g x)) x := by
  choose c hc using exists_toPiLocalization_eq φ
  have h := toPiLocalization_injective C
  refine ⟨⟨⟨⟨c, h (funext fun x ↦ ?_)⟩, fun f g ↦ h (funext fun x ↦ ?_)⟩, h (funext fun x ↦ ?_),
    fun f g ↦ h (funext fun x ↦ ?_)⟩, hc⟩ <;>
    simp [hc]

variable {φ}

/-- The map from the spectrum of `C` to that of the ring of locally constant functions does not
change the values of continuous functions. -/
theorem apply_pointOfPrime_comap {ψ : LocallyConstant (PrimeSpectrum C) A →+* C}
    (hψ : ∀ g x, toPiLocalization C (ψ g) x = toPiLocalization C (φ (g x)) x) {E : Type*}
    [MetricSpace E] [IsUltrametricDist E] {s : PrimeSpectrum C → E} (hs : Continuous s)
    (x : PrimeSpectrum C) : s (pointOfPrime (PrimeSpectrum C) A (comap ψ x)) = s x := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hZ := (IsUltrametricDist.isClopen_ball (s x) ε).preimage hs
  refine (Metric.mem_ball.1 ((pointOfPrime_mem_iff (comap ψ x) hZ).2 fun h ↦ ?_)).le
  have h₁ : toPiLocalization C (ψ (charFn A hZ)) x = 1 := by
    rw [hψ, coe_charFn, Set.indicator_of_mem (by simpa using hε)]
    simp
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime x.asIdeal) x.asIdeal _).1
    (.of_mul_eq_one 1 ((mul_one _).trans h₁)) h

end Spectrum

section Zeros

open PrimeSpectrum

variable {A C : Type*} [CommRing A] [CommRing C] {φ : A →+* C} {E : Type*} [MetricSpace E]
  [IsUltrametricDist E]

/-- An idempotent element that vanishes at every point is zero. -/
theorem eq_zero_of_forall_mem {e : A} (he : IsIdempotentElem e)
    (h : ∀ x : PrimeSpectrum A, e ∈ x.asIdeal) : e = 0 := by
  obtain ⟨n, hn⟩ := nilpotent_iff_mem_prime.2 fun J hJ ↦ h ⟨J, hJ⟩
  rw [← he.pow_succ_eq n, pow_succ, hn, zero_mul]

/-- The subset of the spectrum of `A` where a continuous function has a given value is the spectrum
of a weakly étale quotient of `A`. -/
theorem exists_weaklyEtale_quotient {r : PrimeSpectrum A → E} (hr : Continuous r) {z : E}
    (hφ : ∀ x, r (comap φ x) = z) : ∃ I : Ideal A, Algebra.WeaklyEtale A (A ⧸ I) ∧
      I ≤ RingHom.ker φ ∧ ∀ x, r (comap (Ideal.Quotient.mk I) x) = z := by
  choose e he h using fun ε ↦ exists_idempotent_basicOpen_eq_of_isClopen
    ((IsUltrametricDist.isClopen_ball z ε).preimage hr).compl
  have h' (ε : ℝ) (x : PrimeSpectrum A) : e ε ∈ x.asIdeal ↔ dist (r x) z < ε :=
    not_iff_not.1 (Set.ext_iff.1 (h ε) x).symm
  have hdvd {ε ε' : ℝ} (hε : ε' ≤ ε) : e ε' ∣ e ε := by
    refine ⟨e ε, ?_⟩
    have := eq_zero_of_forall_mem ((he ε').one_sub.mul (he ε)) fun x ↦ ?_
    · linear_combination this
    · by_cases hx : e ε ∈ x.asIdeal
      · exact Ideal.mul_mem_left _ _ hx
      · refine Ideal.mul_mem_right _ _ ?_
        have h₁ : (1 - e ε') * e ε' ∈ x.asIdeal := by
          rw [(he ε').one_sub_mul_self]
          exact zero_mem _
        exact (x.2.mem_or_mem h₁).resolve_right fun h₂ ↦
          hx ((h' ε x).2 (((h' ε' x).1 h₂).trans_le hε))
  let I : Ideal A := ⨆ ε : {ε : ℝ // 0 < ε}, Ideal.span {e ε}
  have hI (a : A) : a ∈ I ↔ ∃ ε, 0 < ε ∧ e ε ∣ a := by
    have : Nonempty {ε : ℝ // 0 < ε} := ⟨1, one_pos⟩
    rw [Submodule.mem_iSup_of_directed]
    · simp [Ideal.mem_span_singleton]
    · exact fun ε ε' ↦ ⟨⟨min ε ε', lt_min ε.2 ε'.2⟩,
        Ideal.span_singleton_le_span_singleton.2 (hdvd (min_le_left _ _)),
        Ideal.span_singleton_le_span_singleton.2 (hdvd (min_le_right _ _))⟩
  refine ⟨I, ⟨?_, ?_⟩, fun a ha ↦ ?_, fun x ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  · refine RingHom.flat_algebraMap_iff.1 (flat_of_surjective Ideal.Quotient.mk_surjective
      fun a ha ↦ ?_)
    obtain ⟨ε, hε, b, rfl⟩ := (hI a).1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    refine ⟨1 - e ε, ?_, ?_⟩
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 ((hI _).2 ⟨ε, hε, dvd_rfl⟩)]
    · linear_combination b * (he ε).mul_one_sub_self
  · have : Algebra.IsEpi A (A ⧸ I) :=
      Algebra.isEpi_of_surjective_algebraMap A (A ⧸ I) Ideal.Quotient.mk_surjective
    exact .of_bijective ⟨this.1, fun a ↦ ⟨a ⊗ₜ 1, by simp⟩⟩
  · obtain ⟨ε, hε, b, rfl⟩ := (hI a).1 ha
    rw [RingHom.mem_ker, map_mul, eq_zero_of_forall_mem ((he ε).map φ) fun x ↦ ?_, zero_mul]
    exact (h' ε (comap φ x)).2 (by simpa [hφ] using hε)
  · refine ((h' ε _).1 ?_).le
    exact (congrArg (· ∈ x.asIdeal) (Ideal.Quotient.eq_zero_iff_mem.2
      ((hI _).2 ⟨ε, hε, dvd_rfl⟩))).mpr x.asIdeal.zero_mem

end Zeros

end ComparisonTheorems.GeometricCanonicalBasis
