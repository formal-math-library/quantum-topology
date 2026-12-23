/-
Points of a generically finite algebra over large normal subrings of an algebraic closure.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.Sections
import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Generically finite covers over large normal subrings

Let `B` be an algebra of finite type over a domain `A` that becomes finite over an algebraic closure
`K` of the fraction field of `A`. Over every large subring of `K` that is integrally closed in `K`,
the algebra `B` is a finite product of copies of this ring, up to nilpotent elements.

## Main results

* `eventually_mem_range_map`, `eventually_isNilpotent_map`: elements of a base change to `K` and
  their relations come from large subalgebras.
* `exists_surjective_pi_tensorProduct`: the points of `B` over large normal subrings of `K`.
-/

universe u

open Filter TensorProduct Algebra.TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {A K B : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [Algebra A B]

/-- What holds for all large subalgebras holds for one of finite type. -/
theorem exists_fg_of_eventually {P : Subalgebra A K → Prop}
    (h : ∀ᶠ V in largeSubalgebras A K, P V) : ∃ A₀ : Subalgebra A K, A₀.FG ∧ P A₀ := by
  obtain ⟨T, hT⟩ := (mem_iInf_finite _).1 h
  rw [iInf_principal_finset, mem_principal] at hT
  exact ⟨Algebra.adjoin A T, ⟨T, rfl⟩, hT (Set.mem_iInter₂.2 fun x hx ↦ Algebra.subset_adjoin hx)⟩

/-- The base change of an inclusion of subalgebras, followed by the base change of a homomorphism
`f`, is the base change of the restriction of `f`. -/
lemma map_inclusion_map {A₀ V : Subalgebra A K} (h : A₀ ≤ V) {C : Type*} [CommRing C] [Algebra A C]
    (f : V →ₐ[A] C) (z : A₀ ⊗[A] B) :
    map f (AlgHom.id A B) (map (Subalgebra.inclusion h) (AlgHom.id A B) z) =
      map (f.comp (Subalgebra.inclusion h)) (AlgHom.id A B) z :=
  (AlgHom.congr_fun (Algebra.TensorProduct.map_comp f (Subalgebra.inclusion h) (AlgHom.id A B)
    (AlgHom.id A B)) z).symm

/-- Each element of a base change to `K` comes from every large subalgebra. -/
theorem eventually_mem_range_map (z : K ⊗[A] B) : ∀ᶠ V : Subalgebra A K in largeSubalgebras A K,
    z ∈ (map V.val (AlgHom.id A B)).range := by
  obtain ⟨A₀, hA₀, w, rfl⟩ := TensorProduct.Algebra.exists_of_fg z
  exact (eventually_ge hA₀).mono fun V hV ↦ ⟨map (Subalgebra.inclusion hV) (AlgHom.id A B) w,
    map_inclusion_map hV V.val w⟩

/-- An element over a subalgebra of finite type that is nilpotent over `K` is nilpotent over every
large subalgebra. -/
theorem eventually_isNilpotent_map {A₀ : Subalgebra A K} (hA₀ : A₀.FG) {z : A₀ ⊗[A] B}
    (hz : IsNilpotent (map A₀.val (AlgHom.id A B) z)) :
    ∀ᶠ V : Subalgebra A K in largeSubalgebras A K, ∀ h : A₀ ≤ V,
      IsNilpotent (map (Subalgebra.inclusion h) (AlgHom.id A B) z) := by
  obtain ⟨m, hm⟩ := hz
  rw [← map_pow] at hm
  obtain ⟨A₁, h₁, hA₁, h⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hA₀ (t := z ^ m) (t' := 0)
    (hm.trans (map_zero _).symm)
  replace h : map (Subalgebra.inclusion h₁) (AlgHom.id A B) (z ^ m) = 0 := h.trans (map_zero _)
  refine (eventually_ge hA₁).mono fun V hV h' ↦ ⟨m, ?_⟩
  rw [← map_pow, ← map_zero (map (Subalgebra.inclusion hV) (AlgHom.id A B)), ← h, map_inclusion_map]
  rfl

end

/-- **Points of a generically finite cover.** Let `B` be an algebra of finite type over a domain `A`
that becomes finite over an algebraic closure `K` of the fraction field of `A`. There are `a ≠ 0` in
`A` and `n` such that for every `V` between `A` and `K` that contains the inverse of `a` and is
integrally closed in `K`, the reduction of `V ⊗ B` is the product of `n` copies of `V`. -/
theorem exists_surjective_pi_tensorProduct (A K B : Type u) [CommRing A] [IsDomain A] [Field K]
    [IsAlgClosed K] [Algebra A K] [FaithfulSMul A K] [Algebra.IsAlgebraic A K] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [Module.Finite K (K ⊗[A] B)] :
    ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ, ∀ V : Subalgebra A K, (algebraMap A K a)⁻¹ ∈ V →
      IsIntegrallyClosedIn V K → ∃ s : V ⊗[A] B →ₐ[V] (Fin n → V), Function.Surjective s ∧
        RingHom.ker s = nilradical (V ⊗[A] B) := by
  classical
  obtain ⟨n, σ, hσ, hker⟩ := exists_surjective_pi K (K ⊗[A] B)
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType A B).out
  choose e he using fun i ↦ hσ (Pi.single i 1)
  -- the idempotents and the coordinates of the generators come from one subalgebra of finite type
  obtain ⟨A₀, hA₀, h₁, h₂⟩ := exists_fg_of_eventually
    ((eventually_all.2 fun i ↦ eventually_mem_range_map (e i)).and ((eventually_all_finset T).2
      fun b _ ↦ eventually_all.2 fun i ↦ eventually_mem A (σ (1 ⊗ₜ b) i)))
  choose e₀ he₀ using h₁
  let c (b : T) (i : Fin n) : A₀ := ⟨σ (1 ⊗ₜ b.1) i, h₂ b.1 b.2 i⟩
  let τ : A₀ ⊗[A] B →ₐ[A₀] (Fin n → K) :=
    (σ.restrictScalars A₀).comp (map (Algebra.ofId A₀ K) (AlgHom.id A B))
  have hτ (i : Fin n) : τ (e₀ i) = Pi.single i 1 := (congrArg σ (he₀ i)).trans (he i)
  -- their relations hold up to nilpotent elements over `K`, so over every large subalgebra
  have key (z : A₀ ⊗[A] B) (hz : τ z = 0) :=
    eventually_isNilpotent_map hA₀ (z := z) (mem_nilradical.1 (hker.le hz))
  have h₃ := key (1 - ∑ i, e₀ i) (by
    rw [map_sub, map_one, map_sum]
    simp_rw [hτ]
    exact sub_eq_zero.2 (Finset.univ_sum_single (1 : Fin n → K)).symm)
  have h₄ := eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    key (e₀ i * e₀ j - if i = j then e₀ i else 0) (by
      rw [map_sub, map_mul, hτ, hτ]
      split_ifs with h
      · rw [hτ, h, ← Pi.single_mul, mul_one, sub_self]
      · rw [map_zero, sub_zero, ← Pi.single_mul_left, Pi.single_eq_of_ne h, mul_zero,
          Pi.single_zero])
  have h₅ := eventually_all.2 fun b : T ↦ key (1 ⊗ₜ b.1 - ∑ i, c b i • e₀ i) (by
    rw [map_sub, map_sum, sub_eq_zero]
    simp_rw [map_smul, hτ, ← Pi.single_smul, Algebra.smul_def, mul_one]
    exact (Finset.univ_sum_single (σ (1 ⊗ₜ b.1))).symm)
  obtain ⟨a, ha, h⟩ := exists_of_eventually ((eventually_ge hA₀).and (h₃.and (h₄.and h₅)))
  refine ⟨a, ha, n, fun V hV hV' ↦ ?_⟩
  obtain ⟨hA₀V, h₃, h₄, h₅⟩ := h V hV hV'
  let ι := map (Subalgebra.inclusion hA₀V) (AlgHom.id A B)
  -- the points of `B` over `K` have values in `V`
  let f (i : Fin n) : B →ₐ[A] K :=
    (((Pi.evalAlgHom K _ i).comp σ).restrictScalars A).comp includeRight
  have hf (i : Fin n) : ⊤ ≤ V.comap (f i) :=
    hT.ge.trans (Algebra.adjoin_le fun b hb ↦ hA₀V (h₂ b hb i))
  let s : V ⊗[A] B →ₐ[V] (Fin n → V) := lift (Algebra.ofId V _)
    (AlgHom.pi fun i ↦ (f i).codRestrict V fun _ ↦ hf i Algebra.mem_top) fun _ _ ↦ .all _ _
  have hs (z : V ⊗[A] B) (i : Fin n) : (s z i : K) = σ (map V.val (AlgHom.id A B) z) i := by
    induction z with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul v b =>
      have h : map V.val (AlgHom.id A B) (v ⊗ₜ b) = (v : K) • (1 ⊗ₜ b) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [h, map_smul]
      exact congrArg Subtype.val (congrFun (lift_tmul (Algebra.ofId V (Fin n → V)) _ _ v b) i)
  have hse (i : Fin n) : s (ι (e₀ i)) = Pi.single i 1 := by
    refine funext fun j ↦ Subtype.ext ((hs _ j).trans ?_)
    rw [map_inclusion_map]
    refine (congrFun (hτ i) j).trans ?_
    obtain rfl | h := eq_or_ne j i
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      rfl
  refine ⟨s, fun v ↦ ⟨∑ i, v i • ι (e₀ i), ?_⟩, le_antisymm ?_ ?_⟩
  · rw [map_sum]
    simp_rw [map_smul, hse, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single v
  · refine ker_le_of_adjoin_eq_top (adjoin_one_tmul_image_eq_top _ hT) s (fun i ↦ ι (e₀ i)) _
      ?_ (fun i j ↦ ?_) ?_
    · have := h₃ hA₀V
      rwa [map_sub, map_one, map_sum] at this
    · have := h₄ i j hA₀V
      rw [map_sub, map_mul] at this
      split_ifs at this ⊢ with h
      · exact this
      · rwa [map_zero] at this
    · rintro _ ⟨b, hb, rfl⟩
      have := h₅ ⟨b, hb⟩ hA₀V
      rw [map_sub, map_sum] at this
      have hι (c : A₀) (z : A₀ ⊗[A] B) : ι (c • z) = Subalgebra.inclusion hA₀V c • ι z := by
        rw [Algebra.smul_def c z, map_mul, Algebra.smul_def]
        rfl
      have hsc (i : Fin n) : s (1 ⊗ₜ b) i = Subalgebra.inclusion hA₀V (c ⟨b, hb⟩ i) :=
        Subtype.ext (hs _ i)
      simp_rw [hsc, ← hι]
      exact this
  · rintro x ⟨m, hm⟩
    exact IsReduced.eq_zero (s x) ⟨m, by rw [← map_pow, hm, map_zero]⟩

end ComparisonTheorems.GeometricCanonicalBasis
