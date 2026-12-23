/-
Completing an algebra along a family of modules: finite series and the weak topology.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Completing an algebra along a family of modules

Let `A` be an algebra over a field `K` and `V x` a family of finite-dimensional `A`-modules.  Two
completions of `A` are compared with the product `∏ End_K (V x)`.

* The series `∑ X_k` of elements of `A` such that every `V x` is killed by all but finitely many of
  the terms form a ring `seriesRing K A V`, which acts on each `V x` by `seriesAct K A V x`.  The
  quotient by the ideal `nullIdeal K A V` of the series acting as zero is a completion of `A`.
* The matrix elements `a ↦ φ (a • v)` of the modules `V x` generate the weak topology of `A`, with
  the uniform structure `weakUniformSpace K A V`, and `A` has a completion for it.

Both are the product `∏ End_K (V x)` as soon as every family of endomorphisms of finitely many of
the modules comes from `A` (for the series, if there are countably many modules).  This is so if
the modules are simple, pairwise non-isomorphic, and have only scalar endomorphisms.

## Main results

* `FurtherNotions.SeriesCompletion.exists_smul_eq`: the density theorem for such modules.
* `FurtherNotions.SeriesCompletion.surjective_seriesAct`: every family of endomorphisms is given by a
  series.
* `FurtherNotions.SeriesCompletion.exists_ringEquiv_completion`: the completion of `A` in the weak
  topology is the product of the discrete algebras `End_K (V x)`.
-/

open Filter PowerSeries Topology Uniformity

namespace FurtherNotions

namespace SeriesCompletion

variable {ι : Type*} (K A : Type*) [Field K] [Ring A] [Algebra K A]
variable (V : ι → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)] [∀ x, Module A (V x)]
  [∀ x, IsScalarTower K A (V x)]

section Density

variable {K A V}

/-- Density: for finitely many pairwise non-isomorphic simple modules `V x` that are
finite-dimensional over `K` and have only scalar endomorphisms, every family of `K`-linear
endomorphisms of them is given by one element of `A`. -/
theorem exists_smul_eq [∀ x, IsSimpleModule A (V x)] [∀ x, FiniteDimensional K (V x)]
    (hend : ∀ (x : ι) (g : V x →ₗ[A] V x), ∃ a : K, ∀ v, g v = a • v)
    (hne : ∀ x y, Nonempty (V x ≃ₗ[A] V y) → x = y) (s : Finset ι)
    (f : ∀ x, Module.End K (V x)) : ∃ a : A, ∀ x ∈ s, ∀ v : V x, a • v = f x v := by
  classical
  let M := (x : s) → V x
  have hfin : Module.Finite K M := inferInstanceAs (Module.Finite K ((x : s) → V x))
  have hfin' : Module.Finite (Module.End A M) M :=
    Module.Finite.of_restrictScalars_finite K _ _
  -- an `A`-linear endomorphism of the product is diagonal with scalar entries
  have hdiag : ∀ g : Module.End A M, ∀ y : s, ∃ a : K, ∀ m : M, g m y = a • m y := by
    intro g y
    obtain ⟨a, ha⟩ := hend y (LinearMap.proj y ∘ₗ g ∘ₗ LinearMap.single A (fun x : s => V x) y)
    refine ⟨a, fun m => ?_⟩
    have hm : m = ∑ x : s, Pi.single x (m x) := (Finset.univ_sum_single m).symm
    have hz : ∀ x : s, x ≠ y → g (Pi.single x (m x)) y = 0 := by
      intro x hxy
      rcases LinearMap.bijective_or_eq_zero
        (LinearMap.proj y ∘ₗ g ∘ₗ LinearMap.single A (fun x : s => V x) x) with h | h
      · exact absurd (Subtype.ext (hne x y ⟨LinearEquiv.ofBijective _ h⟩)) hxy
      · exact congrArg (fun φ => φ (m x)) h
    conv_lhs => rw [hm]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single y (fun x _ => hz x) (by simp)]
    exact ha (m y)
  let F : Module.End (Module.End A M) M :=
    { toFun := fun m x => f x (m x)
      map_add' := fun m m' => funext fun x => map_add _ _ _
      map_smul' := fun g m => funext fun x => by
        obtain ⟨a, ha⟩ := hdiag g x
        rw [RingHom.id_apply, Module.End.smul_def, Module.End.smul_def, ha, ha, map_smul] }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := M) F
  refine ⟨a, fun x hx v => ?_⟩
  have h : a • (Pi.single ⟨x, hx⟩ v : (x : s) → V x) ⟨x, hx⟩ =
      f x ((Pi.single ⟨x, hx⟩ v : (x : s) → V x) ⟨x, hx⟩) :=
    congrArg (fun φ => φ (Pi.single ⟨x, hx⟩ v) ⟨x, hx⟩) ha
  rwa [Pi.single_eq_same] at h

end Density

section Series

variable {V}

/-- A formal series is finite on the module `V x` exactly when its image in the formal series over
the endomorphisms of `V x` is a polynomial. -/
theorem finite_iff_exists_polynomial (x : ι) (X : PowerSeries A) :
    {k | ∃ v : V x, coeff k X • v ≠ 0}.Finite ↔
      ∃ p : Polynomial (Module.End K (V x)),
        (p : PowerSeries (Module.End K (V x))) = map (Algebra.lsmul K K (V x)).toRingHom X := by
  have hset : {k | ∃ v : V x, coeff k X • v ≠ 0} =
      {k | Algebra.lsmul K K (V x) (coeff k X) ≠ 0} := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Ne, LinearMap.ext_iff, not_forall]
    rfl
  rw [hset]
  refine ⟨fun h => ⟨∑ k ∈ h.toFinset, Polynomial.monomial k (Algebra.lsmul K K (V x) (coeff k X)),
    PowerSeries.ext fun n => ?_⟩, fun ⟨p, hp⟩ => p.support.finite_toSet.subset fun k hk => ?_⟩
  · rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, coeff_map]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · by_contra h'
      exact hn (h.mem_toFinset.2 (Ne.symm h'))
  · have h := congrArg (coeff k) hp
    rw [Polynomial.coeff_coe, coeff_map] at h
    rw [Finset.mem_coe, Polynomial.mem_support_iff, h]
    exact hk

variable (V) in
/-- The ring of series: the formal series `∑ X_k` of elements of `A` such that, for each fixed
`x`, all but finitely many of the `X_k` act as zero on `V x`.  The product of two series is the
series of the sums `∑ X_i Y_j` over `i + j = k`. -/
def seriesRing : Subalgebra K (PowerSeries A) where
  carrier := {X | ∀ x, {k | ∃ v : V x, coeff k X • v ≠ 0}.Finite}
  mul_mem' {X Y} hX hY x := by
    obtain ⟨p, hp⟩ := (finite_iff_exists_polynomial K A x X).1 (hX x)
    obtain ⟨r, hr⟩ := (finite_iff_exists_polynomial K A x Y).1 (hY x)
    exact (finite_iff_exists_polynomial K A x _).2
      ⟨p * r, by rw [Polynomial.coe_mul, hp, hr, map_mul]⟩
  add_mem' {X Y} hX hY x := by
    obtain ⟨p, hp⟩ := (finite_iff_exists_polynomial K A x X).1 (hX x)
    obtain ⟨r, hr⟩ := (finite_iff_exists_polynomial K A x Y).1 (hY x)
    exact (finite_iff_exists_polynomial K A x _).2
      ⟨p + r, by rw [Polynomial.coe_add, hp, hr, map_add]⟩
  algebraMap_mem' a x := (finite_iff_exists_polynomial K A x _).2
    ⟨Polynomial.C (algebraMap K _ a), by
      rw [Polynomial.coe_C, algebraMap_apply, map_C]
      exact congrArg _ (AlgHom.commutes (Algebra.lsmul K K (V x)) a).symm⟩

variable {K A} in
/-- If the image of a series over the endomorphisms of `V x` is the polynomial `p`, the sum of the
actions of its terms on `V x` is the value of `p` at `1`. -/
theorem finsum_lsmul_eq_eval {x : ι} {X : PowerSeries A} {p : Polynomial (Module.End K (V x))}
    (hp : (p : PowerSeries (Module.End K (V x))) = map (Algebra.lsmul K K (V x)).toRingHom X) :
    ∑ᶠ k, Algebra.lsmul K K (V x) (coeff k X) = p.eval 1 := by
  have h : ∀ k, Algebra.lsmul K K (V x) (coeff k X) = p.coeff k := fun k => by
    rw [← Polynomial.coeff_coe, hp, coeff_map]
    rfl
  rw [finsum_congr h, Polynomial.eval_eq_sum, Polynomial.sum,
    finsum_eq_sum_of_support_subset _ (s := p.support) (fun k hk => by simpa using hk)]
  exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]

variable (V) in
/-- The action of the ring of series on the module `V x`: the series `∑ X_k` acts as the sum of
the finitely many non-zero actions of the terms `X_k`. -/
noncomputable def seriesAct (x : ι) : seriesRing K A V →ₐ[K] Module.End K (V x) :=
  AlgHom.ofLinearMap
    { toFun := fun X => ∑ᶠ k, Algebra.lsmul K K (V x) (coeff k X.1)
      map_add' := fun X Y => by
        obtain ⟨p, hp⟩ := (finite_iff_exists_polynomial K A x _).1 (X.2 x)
        obtain ⟨r, hr⟩ := (finite_iff_exists_polynomial K A x _).1 (Y.2 x)
        rw [finsum_lsmul_eq_eval hp, finsum_lsmul_eq_eval hr, ← Polynomial.eval_add]
        exact finsum_lsmul_eq_eval (by rw [Polynomial.coe_add, hp, hr, ← map_add]; rfl)
      map_smul' := fun a X => by
        rw [RingHom.id_apply, smul_finsum]
        exact finsum_congr fun k => map_smul _ _ _ }
    ((finsum_lsmul_eq_eval (p := 1) (Polynomial.coe_one.trans (map_one _).symm)).trans
      Polynomial.eval_one)
    fun X Y => by
      obtain ⟨p, hp⟩ := (finite_iff_exists_polynomial K A x _).1 (X.2 x)
      obtain ⟨r, hr⟩ := (finite_iff_exists_polynomial K A x _).1 (Y.2 x)
      have h := Polynomial.eval₂_mul_noncomm (RingHom.id (Module.End K (V x))) (p := p) (q := r) 1
        fun k => Commute.one_right _
      refine (finsum_lsmul_eq_eval (p := p * r) ?_).trans (h.trans ?_)
      · rw [Polynomial.coe_mul, hp, hr, ← map_mul]
        rfl
      · exact congrArg₂ _ (finsum_lsmul_eq_eval hp).symm (finsum_lsmul_eq_eval hr).symm

variable {K A} in
/-- A series acts on a vector of `V x` by the finite sum of the actions of its terms. -/
theorem seriesAct_apply (x : ι) (X : seriesRing K A V) (v : V x) :
    seriesAct K A V x X v = ∑ᶠ k, coeff k X.1 • v := by
  refine AddMonoidHom.map_finsum (LinearMap.applyₗ v : Module.End K (V x) →ₗ[K] V x).toAddMonoidHom
    ((X.2 x).subset fun k hk => ?_)
  by_contra h
  rw [Set.mem_ofPred_eq, not_exists] at h
  exact hk (LinearMap.ext fun v => not_not.1 (h v))

variable {K A} in
/-- If the terms of a series from the index `N` on act as zero on `V x`, the series acts as the
sum of the terms before. -/
theorem seriesAct_eq_sum {x : ι} {X : seriesRing K A V} {N : ℕ}
    (h : ∀ k, N ≤ k → ∀ v : V x, coeff k X.1 • v = 0) (v : V x) :
    seriesAct K A V x X v = (∑ k ∈ Finset.range N, coeff k X.1) • v := by
  rw [seriesAct_apply, Finset.sum_smul, finsum_eq_sum_of_support_subset]
  intro k hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hk'
  exact hk (h k (not_lt.1 hk') v)

variable (V) in
/-- The two-sided ideal of the series that act as zero on every `V x`. -/
noncomputable abbrev nullIdeal : Ideal (seriesRing K A V) :=
  RingHom.ker (AlgHom.pi (seriesAct K A V))

variable {K A} in
/-- If finitely many of the modules can be treated at once by elements of `A` and there are
countably many of them, every family of endomorphisms of the modules `V x` is given by a series. -/
theorem surjective_seriesAct [Countable ι]
    (hd : ∀ (s : Finset ι) (f : ∀ x, Module.End K (V x)),
      ∃ a : A, ∀ x ∈ s, ∀ v : V x, a • v = f x v) :
    Function.Surjective (AlgHom.pi (seriesAct K A V)) := by
  intro f
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hu : ∀ n : ℕ, ∃ a : A, ∀ x, e x < n → ∀ v : V x, a • v = f x v := fun n => by
    have hfin : {x | e x < n}.Finite := (Set.finite_Iio n).preimage he.injOn
    obtain ⟨a, ha⟩ := hd hfin.toFinset f
    exact ⟨a, fun x hx => ha x (hfin.mem_toFinset.2 hx)⟩
  choose u hu using hu
  have hz : ∀ x, ∀ k, e x + 2 ≤ k → ∀ v : V x,
      coeff k (PowerSeries.mk fun k => u k - if k = 0 then 0 else u (k - 1)) • v = 0 := by
    intro x k hk v
    rw [coeff_mk, if_neg (by omega), sub_smul, hu k x (by omega), hu (k - 1) x (by omega), sub_self]
  refine ⟨⟨PowerSeries.mk fun k => u k - if k = 0 then 0 else u (k - 1), fun x =>
    (Set.finite_Iio (e x + 2)).subset fun k => ?_⟩, funext fun x => LinearMap.ext fun v => ?_⟩
  · rintro ⟨v, hv⟩
    rw [Set.mem_Iio]
    by_contra hk
    exact hv (hz x k (not_lt.1 hk) v)
  · refine (seriesAct_eq_sum (hz x) v).trans ?_
    have hsum : ∀ n, ∑ k ∈ Finset.range (n + 1), coeff k
        (PowerSeries.mk fun k => u k - if k = 0 then 0 else u (k - 1)) = u n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, coeff_mk]; simp
    rw [hsum, hu _ x (by omega)]

end Series

section Weak

variable {K A}

variable (K A) in
/-- The uniform structure of the weak topology on `A` generated by the matrix elements
`a ↦ φ (a • v)` of the modules `V x`, with values in the discrete field `K`. -/
abbrev weakUniformSpace : UniformSpace A :=
  ⨅ (x : ι) (v : V x) (φ : Module.Dual K (V x)), UniformSpace.comap (fun a : A => φ (a • v)) ⊥

/-- The uniform structure induced by a map to a discrete space. -/
theorem uniformity_comap_bot {X Y : Type*} (f : X → Y) :
    𝓤[UniformSpace.comap f ⊥] = 𝓟 {p : X × X | f p.1 = f p.2} := by
  rw [@uniformity_comap _ _ ⊥ f]
  exact comap_principal

/-- For finite-dimensional modules the weak uniform structure is generated by the relations that
two elements act in the same way on `V x`. -/
theorem uniformity_weak [∀ x, FiniteDimensional K (V x)] :
    𝓤[weakUniformSpace K A V] = ⨅ x, 𝓟 {p : A × A | ∀ v : V x, p.1 • v = p.2 • v} := by
  simp only [iInf_uniformity, uniformity_comap_bot]
  refine iInf_congr fun x => le_antisymm ?_ ?_
  · let b := Module.finBasis K (V x)
    refine (le_iInf fun i => le_iInf fun j => (iInf_le _ (b i)).trans (iInf_le _ (b.coord j)) :
      _ ≤ ⨅ i, ⨅ j, 𝓟 {p : A × A | b.coord j (p.1 • b i) = b.coord j (p.2 • b i)}).trans ?_
    simp only [iInf_principal]
    refine principal_mono.2 fun p hp v => ?_
    have h1 : ∀ i, p.1 • b i = p.2 • b i := fun i => b.ext_elem fun j =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hp i) j
    have h2 : Algebra.lsmul K K (V x) p.1 = Algebra.lsmul K K (V x) p.2 := b.ext h1
    exact congrArg (fun φ => φ v) h2
  · refine le_iInf fun v => le_iInf fun φ => principal_mono.2 fun p hp => ?_
    exact congrArg φ (hp v)

/-- Elements of `A` that are close in the weak topology act in the same way on a given `V x`. -/
theorem eventually_smul_eq [∀ x, FiniteDimensional K (V x)] (x : ι) :
    ∀ᶠ p in 𝓤[weakUniformSpace K A V], ∀ v : V x, p.1 • v = p.2 • v := by
  rw [uniformity_weak]
  exact mem_iInf_of_mem x (mem_principal_self _)

variable (K) in
/-- The uniform structure of the product of the discrete algebras of endomorphisms. -/
abbrev piUniformSpace : UniformSpace (∀ x, Module.End K (V x)) :=
  @Pi.uniformSpace ι (fun x => Module.End K (V x)) fun _ => ⊥

variable (K A) in
/-- The action of `A` on all the modules `V x`. -/
noncomputable abbrev actHom : A →ₐ[K] (∀ x, Module.End K (V x)) :=
  AlgHom.pi fun x => Algebra.lsmul K K (V x)

/-- The weak uniform structure of `A` is the one induced from the product of the discrete algebras
of endomorphisms of the modules. -/
theorem isUniformInducing_actHom [∀ x, FiniteDimensional K (V x)] :
    @IsUniformInducing A (∀ x, Module.End K (V x)) (weakUniformSpace K A V) (piUniformSpace K V)
      (actHom K A V) := by
  let := weakUniformSpace K A V
  let := piUniformSpace K V
  refine ⟨?_⟩
  rw [uniformity_weak, Pi.uniformity, Filter.comap_iInf]
  refine iInf_congr fun x => ?_
  rw [Filter.comap_comap]
  refine (comap_principal).trans (congrArg _ (Set.ext fun p => ?_))
  exact LinearMap.ext_iff

/-- If every family of endomorphisms of finitely many of the modules comes from `A`, the image of
`A` is dense in the product of the discrete algebras of endomorphisms. -/
theorem denseRange_actHom (hd : ∀ (s : Finset ι) (f : ∀ x, Module.End K (V x)),
      ∃ a : A, ∀ x ∈ s, ∀ v : V x, a • v = f x v) :
    @DenseRange _ (piUniformSpace K V).toTopologicalSpace _ (actHom K A V) := by
  let : ∀ x, UniformSpace (Module.End K (V x)) := fun _ => ⊥
  intro f
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨s, hs, u, hu, hsu⟩ := ht
  obtain ⟨a, ha⟩ := hd hs.toFinset f
  refine ⟨_, hsu fun x hx => ?_, ⟨a, rfl⟩⟩
  have : actHom K A V a x = f x := LinearMap.ext (ha x (hs.mem_toFinset.2 hx))
  rw [this]
  exact mem_of_mem_nhds (hu x)

/-- If every family of endomorphisms of finitely many of the modules comes from `A`, the completion
of `A` in the weak topology is the product of the discrete algebras of endomorphisms of the
`V x`: there is an isomorphism of topological rings that carries `a` to its actions. -/
theorem exists_ringEquiv_completion [∀ x, FiniteDimensional K (V x)]
    (hd : ∀ (s : Finset ι) (f : ∀ x, Module.End K (V x)),
      ∃ a : A, ∀ x ∈ s, ∀ v : V x, a • v = f x v) :
    let _ := weakUniformSpace K A V
    let _ := piUniformSpace K V
    ∃ (_ : IsTopologicalRing A) (_ : IsUniformAddGroup A)
      (e : UniformSpace.Completion A ≃+* (∀ x, Module.End K (V x))),
      UniformContinuous e ∧ UniformContinuous e.symm ∧
        ∀ (a : A) (x : ι) (v : V x), e (a : UniformSpace.Completion A) x v = a • v := by
  intro u1 u2
  let _ : ∀ x, UniformSpace (Module.End K (V x)) := fun _ => ⊥
  have hdu : ∀ x, DiscreteUniformity (Module.End K (V x)) := fun x => ⟨rfl⟩
  have hd' : ∀ x, DiscreteTopology (Module.End K (V x)) := fun x => inferInstance
  have h1 : IsTopologicalRing (∀ x, Module.End K (V x)) := inferInstance
  have h2 : IsUniformAddGroup (∀ x, Module.End K (V x)) := inferInstance
  have h3 : CompleteSpace (∀ x, Module.End K (V x)) := inferInstance
  have h4 : T0Space (∀ x, Module.End K (V x)) := inferInstance
  have hind : IsUniformInducing (actHom K A V) := isUniformInducing_actHom V
  have hde : DenseRange (actHom K A V) := denseRange_actHom V hd
  have h5 : IsUniformAddGroup A := by
    have := IsUniformAddGroup.comap (u := u2) (actHom K A V)
    rwa [hind.comap_uniformSpace] at this
  have h6 : ContinuousMul A := hind.isInducing.continuousMul (actHom K A V)
  have h7 : IsTopologicalRing A := { }
  let P : AbstractCompletion A := ⟨_, actHom K A V, u2, h3, h4, hind, hde⟩
  let e : UniformSpace.Completion A ≃ᵤ (∀ x, Module.End K (V x)) :=
    UniformSpace.Completion.cPkg.compareEquiv P
  have he : ∀ a : A, e (a : UniformSpace.Completion A) = actHom K A V a :=
    UniformSpace.Completion.cPkg.compare_coe P
  refine ⟨h7, h5, { e.toEquiv with
    map_mul' := fun a b => ?_
    map_add' := fun a b => ?_ }, e.uniformContinuous, e.symm.uniformContinuous, fun a x v => ?_⟩
  · refine UniformSpace.Completion.induction_on₂ a b (isClosed_eq ?_ ?_) fun a b => ?_
    · exact e.continuous.comp continuous_mul
    · exact (e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd)
    · change e (a * b) = e a * e b
      rw [← UniformSpace.Completion.coe_mul, he, he, he, map_mul]
  · refine UniformSpace.Completion.induction_on₂ a b (isClosed_eq ?_ ?_) fun a b => ?_
    · exact e.continuous.comp continuous_add
    · exact (e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd)
    · change e (a + b) = e a + e b
      rw [← UniformSpace.Completion.coe_add, he, he, he, map_add]
  · exact congrArg (fun f => f x v) (he a)

end Weak

end SeriesCompletion

end FurtherNotions
