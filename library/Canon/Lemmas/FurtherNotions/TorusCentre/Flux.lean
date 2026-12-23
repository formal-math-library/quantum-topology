/-
Points of a torus that an element of the Weyl group fixes, and the trace of this element.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.GermInvariants
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate

/-!
# Flux

Let `c` be a point of a torus above `s = c ^ ℓ`, and let an element of the Weyl group fix `c` up to
the Weyl group of the centraliser of `s`.  An element `v` of the same coset fixes `c`, regular
points near `s` and, for every large prime `p`, a regular point whose `p`-th power is `s`.  Its
trace on the functions near `c` over the invariants of the Weyl group of the centraliser of `c` is
not zero.

## Main results

* `FurtherNotions.TorusCentre.exists_fixesRegular`: the element `v`.
* `FurtherNotions.TorusCentre.exists_basis_smul_eq`: the trace.
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum StatementNotions.GenusOne

namespace FurtherNotions.TorusCentre

section Germs

variable {k Λ : Type*} [Field k] [AddCommGroup Λ]

/-- Characters have the value `1` at the unit. -/
theorem char_sub_one_mem_maximalIdeal (x : Λ) :
    torusGerm.char k Λ (.ofAdd x) - 1 ∈ IsLocalRing.maximalIdeal (torusGerm k Λ) := by
  have h : algebraMap _ (torusGerm k Λ) ((.single x 1 : AddMonoidAlgebra k Λ) - 1) ∈
      IsLocalRing.maximalIdeal (torusGerm k Λ) ^ 1 :=
    torusGerm.algebraMap_mem_maximalIdeal_pow.2 (by simp [RingHom.mem_ker])
  rwa [pow_one, map_sub, map_one] at h

/-- Algebra homomorphisms from the germs that agree on the characters are equal. -/
theorem torusGerm_algHom_ext {R : Type*} [CommRing R] [Algebra k R] {φ ψ : torusGerm k Λ →ₐ[k] R}
    (h : ∀ x, φ (torusGerm.char k Λ x) = ψ (torusGerm.char k Λ x)) : φ = ψ :=
  AlgHom.coe_ringHom_injective <| torusGerm.hom_ext <| DFunLike.congr_fun <|
    (AddMonoidAlgebra.lift k R Λ).symm.injective
      (a₁ := φ.comp (IsScalarTower.toAlgHom k (AddMonoidAlgebra k Λ) _))
      (a₂ := ψ.comp (IsScalarTower.toAlgHom k (AddMonoidAlgebra k Λ) _)) (MonoidHom.ext h)

/-- A homomorphism of tori gives a homomorphism of germs. -/
theorem exists_algHom_char {Λ' : Type*} [AddCommGroup Λ'] (f : Λ →+ Λ') :
    ∃ φ : torusGerm k Λ →ₐ[k] torusGerm k Λ', ∀ x,
      φ (torusGerm.char k Λ (.ofAdd x)) = torusGerm.char k Λ' (.ofAdd (f x)) := by
  let ψ : AddMonoidAlgebra k Λ →ₐ[k] torusGerm k Λ' :=
    (IsScalarTower.toAlgHom k (AddMonoidAlgebra k Λ') _).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k f)
  have hψ (a : AddMonoidAlgebra k Λ) :
      Bialgebra.counitAlgHom k _ (AddMonoidAlgebra.mapDomainAlgHom k k f a) =
        Bialgebra.counitAlgHom k _ a := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single x r => simp
  have hu (a : (unitIdeal k Λ).primeCompl) : IsUnit (ψ a) :=
    IsLocalization.map_units (torusGerm k Λ') (⟨AddMonoidAlgebra.mapDomainAlgHom k k f a,
      fun h => a.2 ((hψ a).symm.trans h)⟩ : (unitIdeal k Λ').primeCompl)
  refine ⟨IsLocalization.liftAlgHom hu, fun x => ?_⟩
  rw [torusGerm.char_apply, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact congrArg (algebraMap (AddMonoidAlgebra k Λ') _) AddMonoidAlgebra.mapDomain_single

end Germs

/-- A fixed vector of an element of the Weyl group is not orthogonal to a root if the sum over the
powers of the element does not kill the root. -/
theorem coroot'_sum_pow_ne_zero {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} {w : M ≃ₗ[ℤ] M}
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) {i : ι}
    (h0 : ∑ k ∈ Finset.range (orderOf w), (w ^ k) (P.root i) ≠ 0) :
    P.coroot' i (∑ k ∈ Finset.range (orderOf w), (w ^ k) (P.root i)) ≠ 0 := by
  have := Fintype.ofFinite ι
  intro h
  have hs : ∑ k ∈ Finset.range (orderOf w), (w ^ k) (P.root i) ∈ P.rootSpan ℤ :=
    sum_mem fun k _ => by
      obtain ⟨j, hj⟩ := exists_apply_root_eq (pow_mem hw k) i
      exact hj ▸ Submodule.subset_span ⟨j, rfl⟩
  have hws := apply_sum_pow w (P.root i)
  set s := ∑ k ∈ Finset.range (orderOf w), (w ^ k) (P.root i) with hsdef
  have hk (k : ℕ) : (w ^ k) s = s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, hws, ih]
  have h1 := rootForm_self_mul_coroot' (P := P) i s
  rw [h, mul_zero, eq_comm] at h1
  refine (P.rootForm_pos_of_ne_zero hs h0).ne' ?_
  nth_rewrite 2 [hsdef]
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 := rootForm_apply_apply (pow_mem hw k) s (P.root i)
  rw [hk] at h2
  exact h2.trans ((P.rootForm_symmetric.eq _ _).trans
    ((mul_eq_zero.1 h1).resolve_left two_ne_zero))

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {s c : Multiplicative Λ →* ℂˣ}
  {v w : Λ ≃ₗ[ℤ] Λ}

/-- **Flux.** Let `c ^ ℓ = s`, and let an element `w` of the Weyl group fix `c` up to the Weyl group
of the centraliser of `s`.  An element `v` of the coset of `w` fixes `c` and regular points near
`s`, and for every large prime `p` a regular point `c'` with `c' ^ p = s`. -/
theorem exists_fixesRegular (hGq : SatisfiesRootOfUnityAssumption G q)
    (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (hc : ∀ x, c x ^ orderOf q = s x)
    (hwc : ∃ u ∈ pointWeylGroup G s, ∀ x, c (.ofAdd (w x)) = c (.ofAdd (u x))) :
    ∃ v, v * w⁻¹ ∈ pointWeylGroup G s ∧ FixesRegular G s v ∧ FixesRegular G c v ∧
      ∃ B : ℕ, ∀ p, p.Prime → B < p → ∃ c' : Multiplicative Λ →* ℂˣ,
        (∀ x, c' (.ofAdd (v x)) = c' (.ofAdd x)) ∧ (∀ x, c' x ^ p = s x) ∧
        ∀ β, c' (.ofAdd ((rootDatum G).root β)) ≠ 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨u, hu, hwu⟩ := hwc
  have hW (s) : pointWeylGroup G s ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  have hcs : pointWeylGroup G c ≤ pointWeylGroup G s :=
    Subgroup.closure_mono (Set.image_mono fun β (hβ : c _ = 1) => by
      rw [Set.mem_ofPred_eq, ← hc, hβ, one_pow])
  have hws (x : Λ) : s (.ofAdd (w x)) = s (.ofAdd x) := by
    rw [← hc, hwu, hc, apply_point_of_mem_pointWeylGroup hu]
  have hw' : w * u⁻¹ ∈ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    mul_mem hw (inv_mem (hW _ hu))
  have hcw' (x : Λ) : c (.ofAdd ((w * u⁻¹) x)) = c (.ofAdd x) :=
    (hwu _).trans (congrArg (fun x => c (.ofAdd x)) (u.apply_symm_apply x))
  obtain ⟨t, ht, -, B, hB⟩ := exists_regular_root hGq hw' hcw'
  have hv : t * (w * u⁻¹) ∈ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    mul_mem (hW c ht) hw'
  have hcv (x : Λ) : c (.ofAdd ((t * (w * u⁻¹)) x)) = c (.ofAdd x) :=
    (apply_point_of_mem_pointWeylGroup (G := G) ht _).trans (hcw' x)
  have hvs (β) (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
      ∃ l, (t * (w * u⁻¹)) l = l ∧ (rootDatum G).coroot' β l ≠ 0 := by
    set v := t * (w * u⁻¹)
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + orderOf v + 1)
    obtain ⟨c', hc'v, hc'p, hc'⟩ := hB p hp (by omega)
    refine ⟨_, apply_sum_pow v _, coroot'_sum_pow_ne_zero hv (i := β) fun h0 => hc' β ?_⟩
    have hk (k : ℕ) : c' (.ofAdd ((v ^ k) ((rootDatum G).root β))) =
        c' (.ofAdd ((rootDatum G).root β)) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact (hc'v _).trans ih
    have h1 : c' (.ofAdd ((rootDatum G).root β)) ^ orderOf v = 1 := by
      have h := congrArg (fun x => c' (.ofAdd x)) h0
      simpa [ofAdd_sum, map_prod, hk] using h
    have h2 : c' (.ofAdd ((rootDatum G).root β)) ^ p = 1 := by rw [hc'p, hc, hβ]
    have h3 : (orderOf v).Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
      absurd (Nat.le_of_dvd (isOfFinOrder_of_mem_closure hv).orderOf_pos h) (by omega)).symm
    exact (pow_one _).symm.trans (h3.gcd_eq_one ▸ pow_gcd_eq_one.2 ⟨h1, h2⟩)
  refine ⟨t * (w * u⁻¹), ?_, ⟨hv, fun x => by rw [← hc, hcv, hc], hvs⟩,
    ⟨hv, hcv, fun β hβ => hvs β (by rw [← hc, hβ, one_pow])⟩, B, fun p hp hBp => ?_⟩
  · simpa [mul_assoc] using mul_mem (hcs ht) (conj_mem_pointWeylGroup hw hws (inv_mem hu))
  · obtain ⟨c', h, hp, h'⟩ := hB p hp hBp
    exact ⟨c', h, fun x => (hp x).trans (hc x), h'⟩

/-- **The trace on the coinvariants.** Let `v` fix the point `c` and regular points near it.  The
germs of functions at the unit have a basis over the invariants of the Weyl group of the centraliser
of `c` on which `v` acts by a matrix of scalars, and the trace of this matrix is not zero. -/
theorem exists_basis_smul_eq (hGq : SatisfiesRootOfUnityAssumption G q) (hv : FixesRegular G c v)
    (A : Type*) [CommRing A] [IsLocalRing A] [Algebra ℂ A] [Algebra A (torusGerm ℂ Λ)]
    [IsScalarTower ℂ A (torusGerm ℂ Λ)] [FaithfulSMul A (torusGerm ℂ Λ)]
    [Module.Finite A (torusGerm ℂ Λ)] [IsGaloisGroup (pointWeylGroup G c) A (torusGerm ℂ Λ)] :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) A (torusGerm ℂ Λ)) (M : Matrix (Fin n) (Fin n) ℂ),
      (∀ j, v • e j = ∑ i, M i j • e i) ∧ M.trace ≠ 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  have := finite_closure_reflection (P := rootDatum G)
  have hW : pointWeylGroup G c ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  have : Finite (pointWeylGroup G c) := Finite.of_injective _ (Subgroup.inclusion_injective hW)
  -- a general one-parameter subgroup that the element fixes
  obtain ⟨l, hl, hlβ⟩ := hv.exists_fixed_forall
  let f : Λ →+ ℤ := ((rootDatum G).RootForm l).toAddMonoidHom
  obtain ⟨φ, hφ⟩ := exists_algHom_char (k := ℂ) f
  let ι := algebraMap (torusGerm ℂ ℤ) (FractionRing (torusGerm ℂ ℤ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let σ : torusGerm ℂ Λ ≃ₐ[ℂ] torusGerm ℂ Λ := MulSemiringAction.toAlgAut (Λ ≃ₗ[ℤ] Λ) ℂ _ v
  have hσ (x) : σ x = v • x := rfl
  have hφσ : φ.comp σ.toAlgHom = φ := torusGerm_algHom_ext fun x => by
    have h : (rootDatum G).RootForm l (v x.toAdd) = (rootDatum G).RootForm l x.toAdd := by
      rw [← rootForm_apply_apply hv.mem l x.toAdd, hl]
    change φ (v • torusGerm.char ℂ Λ (.ofAdd x.toAdd)) = φ (torusGerm.char ℂ Λ (.ofAdd x.toAdd))
    rw [torusGerm.smul_char, hφ, hφ]
    exact congrArg (fun n : ℤ => torusGerm.char ℂ ℤ (.ofAdd n)) h
  -- no other element of the group fixes it
  have hu {u : Λ ≃ₗ[ℤ] Λ} (hu : u ∈ pointWeylGroup G c)
      (h : ∀ x, φ (u • x) = φ x) : u = 1 := by
    have h1 (x : Λ) : (rootDatum G).RootForm l (u x) = (rootDatum G).RootForm l x := by
      have h2 := h (torusGerm.char ℂ Λ (.ofAdd x))
      rw [torusGerm.smul_char, hφ, hφ] at h2
      exact congrArg Multiplicative.toAdd (char_injective h2)
    refine eq_one_of_mem_pointWeylGroup hu (m := l) ?_ hlβ
    by_contra h0
    refine ((rootDatum G).rootForm_pos_of_ne_zero (apply_sub_mem_rootSpan (hW hu) l)
      (sub_ne_zero.2 h0)).ne' ?_
    have h2 : (rootDatum G).RootForm (u l) l = (rootDatum G).RootForm l l :=
      ((rootDatum G).rootForm_symmetric.eq _ _).trans (h1 l)
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, rootForm_apply_apply (hW hu),
      h1, h2, sub_self]
  have hrefl : ∀ s ∈ ((↑) : pointWeylGroup G c → Λ ≃ₗ[ℤ] Λ) ⁻¹' ((rootDatum G).reflection ''
      {β | c (.ofAdd ((rootDatum G).root β)) = 1}),
      ∃ l ∈ IsLocalRing.maximalIdeal (torusGerm ℂ Λ), ∀ x, ∃ y, s • x - x = l * y := by
    rintro s ⟨β, -, hs⟩
    refine ⟨_, char_sub_one_mem_maximalIdeal ((rootDatum G).root β), fun x => ?_⟩
    rw [Subgroup.smul_def, ← hs]
    exact torusGerm.exists_smul_sub_eq (fun x => (rootDatum G).reflection_apply β x) x
  have hres (a : A) : ∃ z : ℂ, a - algebraMap ℂ A z ∈ IsLocalRing.maximalIdeal A := by
    obtain ⟨z, hz⟩ := exists_sub_algebraMap_mem_maximalIdeal (algebraMap A (torusGerm ℂ Λ) a)
    refine ⟨z, fun h => hz ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ A, ← map_sub]
    exact h.map _
  have hS : Subgroup.closure (((↑) : pointWeylGroup G c → Λ ≃ₗ[ℤ] Λ) ⁻¹'
      ((rootDatum G).reflection '' {β | c (.ofAdd ((rootDatum G).root β)) = 1})) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  exact exists_basis_trace_ne_zero (σ := σ) (φ := ι.comp (φ : _ →+* _))
    (c := fun u => ⟨v * u * v⁻¹, conj_mem_pointWeylGroup hv.mem hv.apply_point u.2⟩)
    hS hrefl hres ((MulSemiringAction.toAlgAut (Λ ≃ₗ[ℤ] Λ) ℂ (torusGerm ℂ Λ)).isOfFinOrder
      (isOfFinOrder_of_mem_closure hv.mem)) (fun u x => by
        rw [hσ, hσ, Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul]
        simp)
    (fun x => congrArg ι (DFunLike.congr_fun hφσ x))
    fun u h => Subtype.ext (hu u.2 fun x => hι (h x))

end FurtherNotions.TorusCentre
