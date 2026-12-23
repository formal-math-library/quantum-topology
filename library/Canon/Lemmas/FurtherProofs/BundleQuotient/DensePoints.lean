/-
The complex points of an open part of an affine variety are dense.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.IntegralExtension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Complex points near a point

Let `R` be a domain of finite type over the complex numbers.  Every point of `R` is a limit, in the
topology of pointwise convergence, of points at which a given function `s ≠ 0` does not vanish, and
of images of points of any domain of finite type over `R` that contains `R`.

By Noether normalisation `R` is finite over a polynomial ring.  On a line through the image of the
point on which the norm of `s` is not zero, one root of the minimal polynomial of a function `r`
tends to its value at the point; choose `r` so that it separates the point from the others over
the same image.

## Main results

* `BundleQuotient.exists_ultrafilter_ne_zero`: points at which `s` is not zero.
* `BundleQuotient.exists_ultrafilter_of_injective`: images of points.
-/

open Filter Topology Polynomial

namespace BundleQuotient

/-- A monic polynomial has a root that is small if the constant coefficient is. -/
theorem exists_mem_roots_norm_pow_le {P : ℂ[X]} (hP : P.Monic) (h0 : P.natDegree ≠ 0) :
    ∃ τ ∈ P.roots, ‖τ‖ ^ P.natDegree ≤ ‖P.coeff 0‖ := by
  classical
  have hs : P.Splits := IsAlgClosed.splits P
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, ← hs.natDegree_eq_card_roots]
    exact Nat.pos_of_ne_zero h0
  obtain ⟨τ, hτ, hmin⟩ := P.roots.toFinset.exists_min_image (fun x ↦ ‖x‖) hne
  refine ⟨τ, Multiset.mem_toFinset.1 hτ, ?_⟩
  have h := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ ↦ ‖τ‖) (fun x ↦ ‖x‖)
    (fun _ _ ↦ norm_nonneg _) fun x hx ↦ hmin x (Multiset.mem_toFinset.2 hx)
  rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at h
  refine h.trans_eq ?_
  rw [hs.coeff_zero_eq_prod_roots_of_monic hP, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) P.roots).symm

/-- Over every point of an integrally closed ring there is a point of an integral extension at which
a given element is small, if the constant coefficient of its minimal polynomial is. -/
theorem exists_algHom_norm_pow_le {A R : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra ℂ A] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
    [Algebra.IsIntegral A R] [Module.IsTorsionFree A R] (r : R) (b : A →ₐ[ℂ] ℂ) :
    ∃ q : R →ₐ[ℂ] ℂ, (∀ a, q (algebraMap A R a) = b a) ∧
      ‖q r‖ ^ (minpoly A r).natDegree ≤ ‖b ((minpoly A r).coeff 0)‖ := by
  have hr : IsIntegral A r := Algebra.IsIntegral.isIntegral r
  have hm := minpoly.monic hr
  obtain ⟨τ, hτ, hle⟩ := exists_mem_roots_norm_pow_le (hm.map (b : A →+* ℂ))
    (by rw [hm.natDegree_map]; exact (minpoly.natDegree_pos hr).ne')
  rw [hm.natDegree_map, coeff_map] at hle
  let f : A[X] →ₐ[ℂ] R := (aeval r).restrictScalars ℂ
  let z : A[X] →ₐ[ℂ] ℂ := eval₂AlgHom b τ fun _ ↦ Commute.all _ _
  have hz : RingHom.ker f ≤ RingHom.ker z := fun P hP ↦ by
    obtain ⟨c, rfl⟩ := minpoly.isIntegrallyClosed_dvd hr hP
    have h : z (minpoly A r) = 0 := by
      have h := (mem_roots'.1 hτ).2
      rwa [IsRoot, eval_map] at h
    rw [RingHom.mem_ker, map_mul, h, zero_mul]
  obtain ⟨q, hq⟩ := exists_algHom_comp_eq_of_isIntegral (f := f)
    (RingHom.IsIntegral.tower_top (algebraMap A A[X]) _ (by
      rw [show f.toRingHom.comp (algebraMap A A[X]) = algebraMap A R from
        (aeval r).comp_algebraMap]
      exact algebraMap_isIntegral_iff.2 inferInstance)) hz
  refine ⟨q, fun a ↦ by simpa [f, z] using AlgHom.congr_fun hq (C a), ?_⟩
  rwa [show q r = τ by simpa [f, z] using AlgHom.congr_fun hq X]

/-- In a finite extension `R` of `A` one element separates a point from the other points with the
same restriction to `A`. -/
theorem exists_separating_of_finite {K A R : Type*} [Field K] [CommRing A] [CommRing R]
    [Algebra K R] [Algebra A R] [Module.Finite A R] (p : R →ₐ[K] K) :
    ∃ r, p r = 0 ∧ ∀ q : R →ₐ[K] K, (∀ a : A, q (algebraMap A R a) = p (algebraMap A R a)) →
      q r = 0 → q = p := by
  classical
  have hmax (q : R →ₐ[K] K) : (RingHom.ker q).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective q fun c ↦ ⟨algebraMap K R c, q.commutes c⟩
  let P := (RingHom.ker p).comap (algebraMap A R)
  have hfin : (P.primesOver R).Finite := Algebra.QuasiFinite.finite_primesOver P
  let T := hfin.toFinset.erase (RingHom.ker p)
  have key : ¬ (RingHom.ker p : Set R) ⊆ ⋃ I ∈ (T : Set (Ideal R)), I := by
    rw [Ideal.subset_union_prime (RingHom.ker p) (RingHom.ker p) fun I hI _ _ ↦
      (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hI)).1]
    rintro ⟨I, hI, h⟩
    exact Finset.ne_of_mem_erase hI ((hmax p).eq_of_le
      (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hI)).1.ne_top h).symm
  obtain ⟨r, hr, hrT⟩ := Set.not_subset.1 key
  refine ⟨r, hr, fun q hq hqr ↦ ?_⟩
  have hker : RingHom.ker q = RingHom.ker p := by
    by_contra h
    refine hrT (Set.mem_biUnion (x := RingHom.ker q) ?_ hqr)
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hfin.mem_toFinset.2 ⟨(hmax q).isPrime, ⟨?_⟩⟩⟩)
    ext a
    simp [P, RingHom.mem_ker, hq]
  ext x
  have hx : x - algebraMap K R (p x) ∈ RingHom.ker q := by
    rw [hker]
    simp [RingHom.mem_ker]
  simpa [RingHom.mem_ker, sub_eq_zero] using hx

/-- Values of integral elements have a limit along an ultrafilter if those of the base ring do. -/
theorem exists_tendsto_of_isIntegral {A R X : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.IsIntegral A R] (F : Ultrafilter X) (q : X → R →+* ℂ)
    (h : ∀ a : A, ∃ c, Tendsto (fun t ↦ q t (algebraMap A R a)) F (𝓝 c)) (r : R) :
    ∃ c, Tendsto (fun t ↦ q t r) F (𝓝 c) := by
  obtain ⟨P, hP, hr⟩ := Algebra.IsIntegral.isIntegral (R := A) r
  choose c hc using h
  obtain ⟨M, hM⟩ : ∃ M : NNReal, ∀ i ∈ Finset.range P.natDegree, ‖c (P.coeff i)‖₊ < M :=
    ⟨(Finset.range P.natDegree).sup (fun i ↦ ‖c (P.coeff i)‖₊) + 1, fun i hi ↦
      (Finset.le_sup (f := fun i ↦ ‖c (P.coeff i)‖₊) hi).trans_lt (lt_add_one _)⟩
  have hev : ∀ᶠ t in (F : Filter X), ∀ i ∈ Finset.range P.natDegree,
      ‖q t (algebraMap A R (P.coeff i))‖₊ < M :=
    (Finset.eventually_all _).2 fun i hi ↦ (hc (P.coeff i)).nnnorm.eventually_lt_const (hM i hi)
  have hb : ∀ᶠ t in (F : Filter X), q t r ∈ Metric.closedBall (0 : ℂ) (M + 1) := by
    refine hev.mono fun t ht ↦ ?_
    have hm : (P.map ((q t).comp (algebraMap A R))).Monic := hP.map _
    have hroot : (P.map ((q t).comp (algebraMap A R))).IsRoot (q t r) := by
      rw [IsRoot, eval_map, ← hom_eval₂, hr, map_zero]
    have h₁ := hroot.norm_lt_cauchyBound hm.ne_zero
    rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hP.natDegree_map] at h₁
    rw [mem_closedBall_zero_iff]
    refine (NNReal.coe_le_coe.2 (h₁.le.trans (add_le_add_left (Finset.sup_le fun i hi ↦ ?_) 1)))
    rw [coeff_map]
    exact (ht i hi).le
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (M + 1)).ultrafilter_le_nhds
    (F.map fun t ↦ q t r) (le_principal_iff.2 hb)
  exact ⟨c, hc⟩

/-- **The points where a non-zero function does not vanish are dense** in the points of a domain of
finite type over the complex numbers. -/
theorem exists_ultrafilter_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (p : R →ₐ[ℂ] ℂ) {s : R} (hs : s ≠ 0) :
    ∃ F : Ultrafilter (R →ₐ[ℂ] ℂ), (∀ᶠ q in (F : Filter (R →ₐ[ℂ] ℂ)), q s ≠ 0) ∧
      ∀ r, Tendsto (fun q : R →ₐ[ℂ] ℂ ↦ q r) F (𝓝 (p r)) := by
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ R
  let A := MvPolynomial (Fin d) ℂ
  algebraize [g.toRingHom]
  have : IsScalarTower ℂ A R := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : Module.Finite A R := hfin
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).2 hg
  -- a function on affine space whose zeros contain those of `s`
  obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := A) hs (Ideal.mem_span_singleton_self s)
      (Algebra.IsIntegral.isIntegral s))
  obtain ⟨r, hr, hsep⟩ := exists_separating_of_finite (A := A) p
  -- a line through the image of `p` on which it is not zero
  let a : Fin d → ℂ := fun i ↦ p (g (MvPolynomial.X i))
  obtain ⟨e, he⟩ : ∃ e : Fin d → ℂ, MvPolynomial.aeval e a₀ ≠ 0 := by
    by_contra! h
    refine ha₀0 (MvPolynomial.funext fun x ↦ ?_)
    rw [← MvPolynomial.coe_aeval_eq_eval, map_zero]
    exact h x
  let b (t : ℂ) : A →ₐ[ℂ] ℂ := MvPolynomial.aeval fun i ↦ a i + t * (e i - a i)
  have hb (x : A) : Tendsto (fun t ↦ b t x) (𝓝 0) (𝓝 (p (algebraMap A R x))) := by
    have h₀ : b 0 = p.comp g := MvPolynomial.algHom_ext fun i ↦ by simp [b, a]
    have h₁ : Continuous fun t ↦ b t x := (MvPolynomial.continuous_eval x).comp (by fun_prop)
    have h₂ := h₁.tendsto 0
    rwa [h₀] at h₂
  have hb0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), b t a₀ ≠ 0 := by
    let Q : ℂ[X] := MvPolynomial.aeval (fun i ↦ C (a i) + X * C (e i - a i)) a₀
    have hQ (t : ℂ) : aeval t Q = b t a₀ := by
      have h : (aeval t).comp (MvPolynomial.aeval fun i ↦ C (a i) + X * C (e i - a i)) = b t :=
        MvPolynomial.algHom_ext fun i ↦ by simp [b]
      exact AlgHom.congr_fun h a₀
    have hQ0 : Q ≠ 0 := fun h ↦ he (by
      have h₁ : b 1 = MvPolynomial.aeval e := MvPolynomial.algHom_ext fun i ↦ by simp [b]
      rw [← h₁, ← hQ, h, map_zero])
    refine nhdsNE_le_cofinite 0 (Q.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_)
    have ht' : b t a₀ = 0 := by simpa using ht
    simpa [hQ0, ← coe_aeval_eq_eval, hQ] using ht'
  -- points over the line at which `r` is small
  choose q hq hqr using fun t ↦ exists_algHom_norm_pow_le r (b t)
  let F : Ultrafilter ℂ := Ultrafilter.of (𝓝[≠] 0)
  have hF : (F : Filter ℂ) ≤ 𝓝 0 := (Ultrafilter.of_le _).trans nhdsWithin_le_nhds
  have hqA (x : A) : Tendsto (fun t ↦ q t (algebraMap A R x)) F (𝓝 (p (algebraMap A R x))) := by
    simpa only [hq] using (hb x).mono_left hF
  choose z hz using exists_tendsto_of_isIntegral (A := A) F (fun t ↦ (q t : R →+* ℂ))
    fun x ↦ ⟨_, hqA x⟩
  let w : R →ₐ[ℂ] ℂ :=
    { toFun := z
      map_one' := tendsto_nhds_unique (hz 1) (by simp)
      map_zero' := tendsto_nhds_unique (hz 0) (by simp)
      map_mul' x y := tendsto_nhds_unique (hz (x * y)) (by simpa using (hz x).mul (hz y))
      map_add' x y := tendsto_nhds_unique (hz (x + y)) (by simpa using (hz x).add (hz y))
      commutes' c := tendsto_nhds_unique (hz (algebraMap ℂ R c)) (by simp) }
  have hc : p (algebraMap A R ((minpoly A r).coeff 0)) = 0 := by
    have h := congrArg (fun P ↦ p (aeval r P)) (divX_mul_X_add (minpoly A r))
    simpa [hr, minpoly.aeval] using h
  have hzr : z r = 0 := by
    have h := le_of_tendsto_of_tendsto ((hz r).norm.pow (minpoly A r).natDegree)
      ((hb ((minpoly A r).coeff 0)).mono_left hF).norm (.of_forall hqr)
    rw [hc, norm_zero] at h
    exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero (h.antisymm (by positivity)))
  have hw : w = p := hsep w (fun x ↦ tendsto_nhds_unique (hz _) (hqA x)) hzr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha₀
  have hF0 : ∀ᶠ t in (F : Filter ℂ), b t a₀ ≠ 0 := Ultrafilter.of_le _ hb0
  refine ⟨F.map q, hF0.mono fun t ht h ↦ ht ?_, fun x ↦ hw ▸ hz x⟩
  rw [← hq, ← hc, map_mul, h, mul_zero]

/-- **The image of a dominant map is dense** in the complex points: every point of the subring `R`
of a domain `S` of finite type is a limit of restrictions of points of `S`. -/
theorem exists_ultrafilter_of_injective {R S : Type} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    {φ : R →ₐ[ℂ] S} (hφ : Function.Injective φ) (p : R →ₐ[ℂ] ℂ) :
    ∃ F : Ultrafilter (S →ₐ[ℂ] ℂ), ∀ r, Tendsto (fun q : S →ₐ[ℂ] ℂ ↦ q (φ r)) F (𝓝 (p r)) := by
  obtain ⟨T, _, _, _, f, s, g, hf, hfin, hs, hg⟩ := exists_finite_algHom_away φ hφ
  obtain ⟨p', rfl⟩ := exists_algHom_comp_eq_of_isIntegral (f := f) (z := p) hfin.to_isIntegral
    (((RingHom.injective_iff_ker_eq_bot f).1 hf).trans_le bot_le)
  have : Algebra.FiniteType ℂ T := by
    rw [← RingHom.finiteType_algebraMap, ← f.comp_algebraMap]
    exact hfin.finiteType.comp (RingHom.finiteType_algebraMap.2 ‹_›)
  obtain ⟨F, hF, hFp⟩ := exists_ultrafilter_ne_zero p' hs
  have hex (q : T →ₐ[ℂ] ℂ) (hq : q s ≠ 0) : ∃ q' : S →ₐ[ℂ] ℂ, ∀ r, q' (φ r) = q (f r) := by
    let l : Localization.Away s →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := .powers s) (f := q)
      fun ⟨_, n, hn⟩ ↦ by
        subst hn
        simpa using fun h ↦ (hq h).elim
    exact ⟨l.comp g, fun r ↦ (congrArg l (hg r)).trans (IsLocalization.lift_eq _ _)⟩
  have : Nonempty (S →ₐ[ℂ] ℂ) :=
    have ⟨q, hq⟩ := hF.exists
    ⟨(hex q hq).choose⟩
  choose! Ψ hΨ using hex
  refine ⟨F.map Ψ, fun r ↦ ?_⟩
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  exact (hFp (f r)).congr' (hF.mono fun q hq ↦ (hΨ q hq r).symm)

end BundleQuotient
