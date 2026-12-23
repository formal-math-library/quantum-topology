import Canon.Lemmas.GeometricCanonicalBasis.MonomialSpan
import Canon.Lemmas.QuantumGroup.WeightGrading

/-!
# Members of two frames at a sink

Let `b` be a member of the canonical basis of weight `n i + w`, and let `n` be the greatest number
with `b ∈ θ_i^n f`. Then `b` is congruent to `θ_i^(n) c` modulo `θ_i^(n+1) f` for a member `c` of
the canonical basis of weight `w`. Let two families of objects be indexed by the members of the
canonical basis of these weights. If they decompose the same objects for `θ_i^(n) θ_ν` and `θ_ν`,
and if the objects for `θ_i^(n+1) θ_ν` vanish, then the objects for `b` and `c` are isomorphic.

## Main results

* `exists_canonicalMember_dvd_sub`: the member `c`.
* `nonempty_iso_of_dvd_sub`: the objects for `b` and `c`.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

open FurtherTheorems.CanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} {C : CartanDatum I} {d w : I → ℕ} {i : I} {n : ℕ}

/-- The divided power `θ_i^(n)` has weight `n i`. -/
theorem dividedPower_mem_weightSpace (C : CartanDatum I) (i : I) (n : ℕ) :
    (dividedPower C (i, n) : LusztigAlgebraB C) ∈ weightSpace C (Finsupp.single i n) :=
  dividedPower_theta_mem_weightSpace C _ i n

/-- The product of a single divided power is this divided power. -/
theorem dividedMonomial_single (C : CartanDatum I) (p : I × ℕ) :
    dividedMonomial C ![p] = dividedPower C p := by
  simp [dividedMonomial]

/-- Joining two sequences multiplies the products of their divided powers. -/
theorem dividedMonomial_append (C : CartanDatum I) {m m' : ℕ} (ν : Fin m → I × ℕ)
    (ν' : Fin m' → I × ℕ) :
    dividedMonomial C (Fin.append ν ν') = dividedMonomial C ν * dividedMonomial C ν' := by
  rw [dividedMonomial_eq, dividedMonomial_eq, dividedMonomial_eq, List.ofFn_fin_append,
    List.map_append, List.prod_append]
  rfl

/-- The sequences of pairs of weight `d` that begin with a given pair. -/
abbrev FlagSequenceFrom (d : I → ℕ) (p : I × ℕ) : Type u :=
  {ν : Σ m : ℕ, (Fin m → I × ℕ) // ∑ r, flagType (Fin.append ![p] ν.2) r = d}

/-- The dimension vector of a sequence is that of its first pair plus that of the rest. -/
theorem sum_flagType_append_single (p : I × ℕ) {m : ℕ} (ν : Fin m → I × ℕ) :
    ∑ r, flagType (Fin.append ![p] ν) r = flagType ![p] 0 + ∑ r, flagType ν r := by
  simp [Fin.sum_univ_add, flagType]

variable [Finite I]

/-- The elements of weight `d` in the right ideal of `θ_i^n` are combinations of products of divided
powers that begin with `θ_i^(n)`. -/
theorem mem_span_of_theta_pow_dvd {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (Finsupp.equivFunOnFinite.symm d)) (h : theta C i ^ n ∣ x) :
    x ∈ Submodule.span (RatFunc ℚ) (Set.range fun ν : FlagSequenceFrom d (i, n) =>
      dividedMonomial C (Fin.append ![(i, n)] ν.1.2)) := by
  set S := Submodule.span (RatFunc ℚ) (Set.range fun ν : FlagSequenceFrom d (i, n) =>
    dividedMonomial C (Fin.append ![(i, n)] ν.1.2))
  obtain ⟨y, rfl⟩ := dividedPower_dvd h
  have key (y : LusztigAlgebraB C) : ∃ q ∈ ⨆ ν, ⨆ (_ : ν ≠ Finsupp.equivFunOnFinite.symm d),
      weightSpace C ν, (dividedPower C (i, n) : LusztigAlgebraB C) * y - q ∈
        ⨆ ν, weightSpace C ν ⊓ S := by
    have hy : y ∈ Submodule.span (RatFunc ℚ) (canonicalBasis C) := span_canonicalBasis C ▸ trivial
    induction hy using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨μ, hμ⟩ := (canonicalBasis_subset_signedBasis _ hc).1
      have h₁ := mul_mem_weightSpace C (dividedPower_mem_weightSpace C i n) hμ
      by_cases h₂ : Finsupp.single i n + μ = Finsupp.equivFunOnFinite.symm d
      · refine ⟨0, zero_mem _, ?_⟩
        rw [sub_zero]
        refine Submodule.mem_iSup_of_mem _ ⟨h₁, ?_⟩
        have h₃ := mem_span_dividedMonomial (C := C) (d := μ) (x := c) (by simpa using hμ)
        have h₄ := Submodule.mem_map_of_mem
          (f := LinearMap.mulLeft (RatFunc ℚ) (dividedPower C (i, n) : LusztigAlgebraB C)) h₃
        rw [Submodule.map_span, ← Set.range_comp] at h₄
        refine Submodule.span_mono ?_ h₄
        rintro _ ⟨ν, rfl⟩
        refine ⟨⟨⟨ν.1, ν.2.1⟩, ?_⟩, ?_⟩
        · classical
          rw [sum_flagType_append_single, ν.2.2, ← Finsupp.coe_equivFunOnFinite_symm d, ← h₂,
            Finsupp.coe_add, Finsupp.single_eq_pi_single]
          rfl
        · exact (dividedMonomial_append ..).trans (congrArg (· * _) (dividedMonomial_single ..))
      · exact ⟨_, Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h₂ h₁), by
          rw [sub_self]; exact zero_mem _⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨q, hq, hq'⟩ := hy
      obtain ⟨r, hr, hr'⟩ := hy'
      exact ⟨q + r, add_mem hq hr, by rw [mul_add, add_sub_add_comm]; exact add_mem hq' hr'⟩
    | smul a y _ hy =>
      obtain ⟨q, hq, hq'⟩ := hy
      exact ⟨a • q, Submodule.smul_mem _ _ hq, by
        rw [mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ hq'⟩
  obtain ⟨q, hq, hq'⟩ := key y
  exact (iSupIndep_weightSpace C).mem_of_sub_mem_iSup_inf S hx hq hq'

/-- For the greatest number `n` with `b ∈ θ_i^n f` there is a member `c` of the canonical basis with
`b - θ_i^(n) c ∈ θ_i^(n+1) f`. -/
theorem exists_canonicalMember_dvd_sub {t : I → ℕ} (ht : flagType ![(i, n)] 0 = t)
    (b : CanonicalMember C (t + w)) (h : theta C i ^ n ∣ b.1) (h' : ¬ theta C i ^ (n + 1) ∣ b.1) :
    ∃ c : CanonicalMember C w, theta C i ^ (n + 1) ∣ b.1 - dividedPower C (i, n) * c.1 := by
  obtain ⟨c, hc⟩ := exists_coord_dividedPower_mul (b := ⟨b.1, b.2.1⟩) h h'
  have h₁ : (basis C).coord ⟨b.1, b.2.1⟩ (dividedPower C (i, n) * c) ≠ 0 := by
    rw [hc, coord_self]
    exact one_ne_zero
  have h₂ : ¬ theta C i ∣ (c : LusztigAlgebraB C) := by
    rintro ⟨y, hy⟩
    refine h' (theta_pow_dvd_of_coord_ne_zero (b := ⟨b.1, b.2.1⟩) ?_ h₁)
    refine (dvd_smul_of_dvd _ ?_).trans (smul_mul_assoc _ (theta C i ^ n) _).symm.dvd
    rw [hy, ← mul_assoc, ← pow_succ]
    exact dvd_mul_right _ _
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_mem_canonicalBasis_sub_eq i n c.2 h₂
  obtain rfl : b.1 = g := by
    refine congrArg Subtype.val (eq_of_coord_ne_zero (b := ⟨b.1, b.2.1⟩) (c := ⟨g, hg⟩) ?_).symm
    intro h₃
    refine h' (theta_pow_dvd_of_coord_ne_zero (b := ⟨b.1, b.2.1⟩) hg' ?_)
    rw [map_sub, h₃, zero_sub]
    exact neg_ne_zero.2 h₁
  obtain ⟨μ, hμ⟩ := (canonicalBasis_subset_signedBasis _ c.2).1
  refine ⟨⟨c, c.2, ?_⟩, hg'⟩
  have h₄ := LusztigAlgebraB.eq_of_mem_weightSpace C
    (fun h₀ => h' (by rw [h₀]; exact dvd_zero _)) (mem_weightSpace_of_coord_ne_zero
      (mul_mem_weightSpace C (dividedPower_mem_weightSpace C i n) hμ) h₁) b.2.2
  convert hμ
  classical
  refine add_left_cancel (a := Finsupp.single i n) (Eq.trans ?_ h₄.symm)
  ext j
  simp [← ht, flagType, Finsupp.single_eq_pi_single]

section

variable {D E B V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {v : B → V} [Category* D]
  [Preadditive D] [HasFiniteBiproducts D] [HasShift D ℤ] [Category* E] [Preadditive E]
  [HasFiniteBiproducts E] [HasShift E ℤ] {M : B → D} {X : D} {x : V}

/-- Additive functors that commute with shifts respect classes. -/
theorem HasClass.map (h : HasClass v M X x) (F : D ⥤ E) [F.Additive] [F.CommShift ℤ] :
    HasClass v (fun b => F.obj (M b)) (F.obj X) x := by
  obtain ⟨n, b, s, ⟨e⟩, hx⟩ := h
  exact ⟨n, b, s, ⟨F.mapIso e ≪≫ F.mapBiproduct _ ≪≫
    biproduct.mapIso fun r => (F.commShiftIso (s r)).app (M (b r))⟩, hx⟩

/-- The class of a zero object. -/
theorem hasClass_zero (h : IsZero X) : HasClass v M X 0 :=
  ⟨0, Fin.elim0, Fin.elim0, ⟨h.iso ((IsZero.iff_id_eq_zero _).2
    (biproduct.hom_ext _ _ fun r => r.elim0))⟩, by simp⟩

/-- The class of a member of the family. -/
theorem hasClass_of_iso {b : B} (e : X ≅ M b) : HasClass v M X (v b) := by
  convert hasClass_of_iso_biproduct (v := v) (M := M) (J := Unit) (fun _ => b) (fun _ => 0)
    (e ≪≫ (shiftFunctorZero D ℤ).symm.app _ ≪≫ (biproductUniqueIso fun _ : Unit => _).symm) using 1
  simp

/-- Only the zero object has the class zero. -/
theorem HasClass.isZero (hv : LinearIndependent (RatFunc ℚ) v) (h : HasClass v M X 0) :
    IsZero X := by
  obtain ⟨n, b, s, ⟨e⟩, hb⟩ := h
  obtain _ | n := n
  · exact ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun r => r.elim0)).of_iso e
  · have := eq_of_sum_smul_eq hv (b := Fin.cons (b 0) b) (s := Fin.cons 0 s) (c := b 0) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_succ, ← hb]
      simp)
    omega

/-- The classes with respect to a second family that decomposes the first one. -/
theorem HasClass.trans {B' V' : Type*} [AddCommGroup V'] [Module (RatFunc ℚ) V'] {v' : B' → V'}
    {M' : B' → D} [∀ n : ℤ, (shiftFunctor D n).Additive] (h : HasClass v M X x)
    (Φ : V →ₗ[RatFunc ℚ] V') (hΦ : ∀ b, HasClass v' M' (M b) (Φ (v b))) :
    HasClass v' M' X (Φ x) := by
  obtain ⟨n, b, s, ⟨e⟩, rfl⟩ := h
  simp only [map_sum, map_smul]
  exact (hasClass_biproduct (fun r => hΦ (b r)) s).of_iso e

end

variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- Let `R` and `N` be families of objects that are indexed by the members of the canonical basis of
the weights `n i + w` and `w`. Suppose that they decompose the same objects for `θ_i^(n) θ_ν` and
`θ_ν`, and that the objects for `θ_i^(n+1) θ_ν` vanish. If `b - θ_i^(n) c ∈ θ_i^(n+1) f`, then `R b`
is isomorphic to `N c`. -/
theorem nonempty_iso_of_dvd_sub {t : I → ℕ} (ht : flagType ![(i, n)] 0 = t)
    {R : CanonicalMember C (t + w) → D} {N : CanonicalMember C w → D}
    (hN : ∀ c, ¬ IsZero (N c) → IsLocalRing (End (N c)))
    (hN' : ∀ c c' (s : ℤ), ¬ IsZero (N c) → Nonempty (N c ≅ (N c')⟦s⟧) → s = 0)
    (h : ∀ ν : FlagSequence w, ∃ X,
      HasClass (fun b => b.1) R X (dividedMonomial C (Fin.append ![(i, n)] ν.2.1)) ∧
      HasClass (fun c => c.1) N X (dividedMonomial C ν.2.1))
    (h₀ : ∀ ν : FlagSequenceFrom (t + w) (i, n + 1), ∃ X, IsZero X ∧
      HasClass (fun b => b.1) R X (dividedMonomial C (Fin.append ![(i, n + 1)] ν.1.2)))
    {b : CanonicalMember C (t + w)} {c : CanonicalMember C w}
    (hbc : theta C i ^ (n + 1) ∣ b.1 - dividedPower C (i, n) * c.1) : Nonempty (R b ≅ N c) := by
  classical
  let r : Setoid {c // ¬ IsZero (N c)} :=
    { r := fun c c' => Nonempty (N c ≅ N c')
      iseqv := ⟨fun c => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩ }
  let M₀ (q : Quotient r) : D := N q.out
  let v₀ (q : Quotient r) : Quotient r →₀ RatFunc ℚ := Finsupp.single q 1
  have hv₀ : LinearIndependent (RatFunc ℚ) v₀ := Finsupp.linearIndependent_single_one _ _
  let A (c : CanonicalMember C w) : Quotient r →₀ RatFunc ℚ :=
    if hc : IsZero (N c) then 0 else v₀ (Quotient.mk r ⟨c, hc⟩)
  have hA (c) : HasClass v₀ M₀ (N c) (A c) := by
    by_cases hc : IsZero (N c)
    · rw [show A c = 0 from dif_pos hc]
      exact hasClass_zero hc
    · rw [show A c = _ from dif_neg hc]
      obtain ⟨e⟩ := Quotient.mk_out (s := r) ⟨c, hc⟩
      exact hasClass_of_iso e.symm
  let π : LusztigAlgebraB C →ₗ[RatFunc ℚ] Quotient r →₀ RatFunc ℚ :=
    (basis C).constr (RatFunc ℚ) fun c => if hc : c.1 ∈ weightSpace C _ then A ⟨c.1, c.2, hc⟩ else 0
  have hπ (c : CanonicalMember C w) : π c.1 = A c := by
    have h := (basis C).constr_basis (RatFunc ℚ)
      (fun c => if hc : c.1 ∈ weightSpace C _ then A ⟨c.1, c.2, hc⟩ else 0) ⟨c.1, c.2.1⟩
    rw [basis_apply, dif_pos c.2.2] at h
    exact h
  choose X hX hX' using h
  choose X₀ hX₀ hX₀' using h₀
  obtain ⟨Φ, h₁, h₂⟩ := exists_linearMap_of_hasClass (v := v₀) (M := M₀)
    (fun q => hN _ q.out.2) (fun q q' s ⟨e⟩ => by
      obtain rfl := hN' _ _ s q.out.2 ⟨e⟩
      refine ⟨?_, rfl⟩
      rw [← q.out_eq, ← q'.out_eq]
      exact Quotient.sound ⟨e ≪≫ (shiftFunctorZero D ℤ).app _⟩)
    (linearIndependent_canonicalMember (C := C) (d := t + w)) (N := R)
    (ι := FlagSequence w ⊕ FlagSequenceFrom (t + w) (i, n + 1))
    (L := Sum.elim X X₀) (θ := Sum.elim (fun ν => π (dividedMonomial C ν.2.1)) 0)
    (θ' := Sum.elim (fun ν => dividedMonomial C (Fin.append ![(i, n)] ν.2.1))
      fun ν => dividedMonomial C (Fin.append ![(i, n + 1)] ν.1.2))
    (by
      rintro (ν | ν)
      · exact (hX' ν).trans π fun c => hπ c ▸ hA c
      · exact hasClass_zero (hX₀ ν))
    (by
      rintro (ν | ν)
      · exact hX ν
      · exact hX₀' ν)
  set θ' := Sum.elim (fun ν : FlagSequence w => dividedMonomial C (Fin.append ![(i, n)] ν.2.1))
    fun ν : FlagSequenceFrom (t + w) (i, n + 1) =>
      dividedMonomial C (Fin.append ![(i, n + 1)] ν.1.2)
  have hθ (y : FlagSequence w) : (dividedPower C (i, n) : LusztigAlgebraB C) *
      dividedMonomial C y.2.1 = θ' (.inl y) := by
    rw [← dividedMonomial_single]
    exact (dividedMonomial_append ..).symm
  have h₃ : (dividedPower C (i, n) : LusztigAlgebraB C) * c.1 ∈
      weightSpace C (Finsupp.equivFunOnFinite.symm (t + w)) := by
    convert mul_mem_weightSpace C (dividedPower_mem_weightSpace C i n) c.2.2
    ext j
    simp [← ht, flagType, Finsupp.single_eq_pi_single]
  have h₄ := mem_span_of_theta_pow_dvd (sub_mem b.2.2 h₃) hbc
  have h₅ : Φ (b.1 - dividedPower C (i, n) * c.1) = 0 := LinearMap.mem_ker.1 <|
    Submodule.span_le.2 (by rintro _ ⟨ν, rfl⟩; exact h₁ (.inr ν)) h₄
  have h₆ : (dividedPower C (i, n) : LusztigAlgebraB C) * c.1 ∈
      Submodule.span (RatFunc ℚ) (Set.range θ') ∧ Φ (dividedPower C (i, n) * c.1) = A c := by
    rw [← hπ]
    have hc := mem_span_dividedMonomial c.2.2
    generalize c.1 = y at hc ⊢
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, rfl⟩ := hy
      exact hθ ν ▸ ⟨Submodule.subset_span ⟨_, rfl⟩, h₁ (.inl ν)⟩
    | zero => simp
    | add y y' _ _ hy hy' =>
      rw [mul_add, map_add, map_add, hy.2, hy'.2]
      exact ⟨add_mem hy.1 hy'.1, rfl⟩
    | smul a y _ hy =>
      rw [mul_smul_comm, map_smul, map_smul, hy.2]
      exact ⟨Submodule.smul_mem _ _ hy.1, rfl⟩
  have h₇ : Φ b.1 = A c := by rw [← sub_add_cancel b.1 (dividedPower C (i, n) * c.1), map_add, h₅,
    h₆.2, zero_add]
  obtain ⟨ν, hν⟩ : ∃ ν, θ' ν ∉
      Submodule.span (RatFunc ℚ) ((fun b : CanonicalMember C (t + w) => b.1) '' {b}ᶜ) := by
    by_contra! h
    refine (linearIndependent_canonicalMember (C := C) (d := t + w)).notMem_span_image
      (s := {b}ᶜ) (x := b) (by simp) (Submodule.span_le.2 (by rintro _ ⟨ν, rfl⟩; exact h ν)
        (?_ : b.1 ∈ Submodule.span (RatFunc ℚ) (Set.range θ')))
    rw [← sub_add_cancel b.1 (dividedPower C (i, n) * c.1)]
    exact add_mem (Submodule.span_mono (by rintro _ ⟨ν, rfl⟩; exact ⟨.inr ν, rfl⟩) h₄) h₆.1
  have h₈ := h₇ ▸ h₂ ν b hν
  by_cases hc : IsZero (N c)
  · rw [show A c = 0 from dif_pos hc] at h₈
    exact ⟨(h₈.isZero hv₀).iso hc⟩
  · rw [show A c = _ from dif_neg hc] at h₈
    obtain ⟨e⟩ := Quotient.mk_out (s := r) ⟨c, hc⟩
    obtain ⟨f⟩ := h₈.nonempty_iso hv₀
    exact ⟨f ≪≫ e⟩

end ComparisonTheorems.GeometricCanonicalBasis
