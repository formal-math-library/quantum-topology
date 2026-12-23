/-
Unrolling a complex over Laurent polynomials along a grading.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent

/-!
# Unrolled complexes

A finite complex over Laurent polynomials, with a differential that is odd for a parity of its
generators, unrolls to a graded complex over the integers: the basis is that of the generators times
the monomials, once in each degree of the parity of the generator.  When the first complex has one
line, on which the monomials act trivially, the homology of the second one is `ℤ[U, U⁻¹]`, with `U`
of degree minus two.

## Main definitions and results

* `FloerTheory.TwistedInfinity.exists_parity`: the homology `ℤ` of an odd differential has one parity.
* `FloerTheory.TwistedInfinity.unroll κ`: the vectors of Laurent polynomials of the unrolled complex.
* `FloerTheory.TwistedInfinity.HasOneLine.hasLaurentHomology`: the homology.
-/

open Function Matrix Set

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {G : Type*} [Fintype G]

section Parity

variable {A : Type*} [CommRing A] {D : Matrix G G A} {m : G → ℤ}

open scoped Classical in
/-- A differential of odd degree changes the parity of the parts of a vector. -/
theorem mulVec_ite_even (hm : ∀ y x, D y x ≠ 0 → Odd (m y + m x)) (n : ℤ) (v : G → A) :
    D *ᵥ (fun x => if Even (n + m x) then v x else 0) =
      fun y => if Even (n + 1 + m y) then (D *ᵥ v) y else 0 := by
  refine funext fun y => ?_
  have h1 (x : G) (hx : D y x ≠ 0) : Even (n + m x) ↔ Even (n + 1 + m y) := by
    have := hm y x hx
    rw [Int.odd_iff] at this
    rw [Int.even_iff, Int.even_iff]
    omega
  split_ifs with h <;> simp only [mulVec, dotProduct]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : D y x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [if_pos ((h1 x hx).2 h)]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : D y x = 0
    · rw [hx, zero_mul]
    · rw [if_neg fun h' => h ((h1 x hx).1 h'), mul_zero]

/-- The homology `ℤ` of a differential of odd degree has one parity. -/
theorem exists_parity {χ : A →+* ℤ} (hm : ∀ y x, D y x ≠ 0 → Odd (m y + m x))
    {e : ↥(LinearMap.ker D.mulVecLin) →ₛₗ[χ] ℤ} (he : Surjective e)
    (he0 : ∀ v, e v = 0 ↔ ∃ w, D *ᵥ w = v) :
    ∃ (n : ℤ) (c : LinearMap.ker D.mulVecLin), e c = 1 ∧ (∀ y, Odd (n + m y) → c.1 y = 0) ∧
      ∀ v : LinearMap.ker D.mulVecLin, (∀ y, Even (n + m y) → v.1 y = 0) → e v = 0 := by
  classical
  obtain ⟨c, hc⟩ := he 1
  let P (n : ℤ) (v : LinearMap.ker D.mulVecLin) : LinearMap.ker D.mulVecLin :=
    ⟨fun y => if Even (n + m y) then v.1 y else 0, (mulVec_ite_even hm n v.1).trans
      (funext fun y => ite_eq_right_iff.2 fun _ => congrFun v.2 y)⟩
  have hP (n : ℤ) (v) : e (P n v) = e v * e (P n c) := by
    obtain ⟨w, hw⟩ := (he0 (v - e v • c)).1 (by simp [hc])
    have h : e (P n v - e v • P n c) = 0 := by
      refine (he0 _).2 ⟨fun y => if Even (n - 1 + m y) then w y else 0, ?_⟩
      rw [mulVec_ite_even hm, hw, sub_add_cancel]
      refine funext fun y => ?_
      change (if Even (n + m y) then v.1 y - e v • c.1 y else 0) =
        (if Even (n + m y) then v.1 y else 0) - e v • (if Even (n + m y) then c.1 y else 0)
      split_ifs
      · rfl
      · rw [smul_zero, sub_zero]
    rwa [map_sub, map_zsmul, sub_eq_zero] at h
  obtain ⟨n, hn⟩ : ∃ n, e (P n c) = 1 := by
    have h0 : P 0 (P 0 c) = P 0 c := Subtype.ext (funext fun y => by
      simp only [P]
      split_ifs <;> rfl)
    have h1 : P 0 c + P 1 c = c := Subtype.ext (funext fun y => by
      simp only [P, Submodule.coe_add, Pi.add_apply, zero_add, add_comm (1 : ℤ),
        Int.even_add_one]
      split_ifs <;> simp)
    have h2 := hP 0 (P 0 c)
    rw [h0] at h2
    have h3 := congrArg e h1
    rw [map_add, hc] at h3
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2.symm with h | h
    · exact ⟨1, by linarith⟩
    · exact ⟨0, h⟩
  refine ⟨n, P n c, hn, fun y hy => if_neg (Int.not_even_iff_odd.2 hy), fun v hv => ?_⟩
  have h0 : P n v = 0 := Subtype.ext (funext fun y => ite_eq_right_iff.2 (hv y))
  have h1 := hP n v
  rwa [h0, map_zero, hn, mul_one, eq_comm] at h1

end Parity

section Unrolled

variable [DecidableEq G]

/-- For a basis whose elements have a degree, a place and an exponent, given by `κ`: the vectors of
Laurent polynomials of a combination of basis elements, one in each degree. -/
def unroll {B Γ : Type*} (κ : B → ℤ × G × Γ) :
    (B →₀ ℤ) →ₗ[ℤ] ℤ →₀ G → AddMonoidAlgebra ℤ Γ :=
  Finsupp.linearCombination ℤ fun v =>
    Finsupp.single (κ v).1 (Pi.single (κ v).2.1 (AddMonoidAlgebra.single (κ v).2.2 1))

variable {B Γ : Type*} {κ : B → ℤ × G × Γ} {V : Set B} {m : G → ℤ}

omit [Fintype G] in
/-- The coefficients of the vectors of a combination. -/
theorem coeff_unroll (x : B →₀ ℤ) (n : ℤ) (y : G) (g : Γ) :
    (unroll κ x n y).coeff g = Finsupp.mapDomain κ x (n, y, g) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
  | single v r =>
    rw [unroll, Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    obtain ⟨n', y', g'⟩ := κ v
    by_cases hn : n' = n
    · subst hn
      by_cases hy : y' = y
      · subst hy
        simp [Finsupp.single_apply]
      · simp [hy]
    · simp [hn]

omit [Fintype G] in
/-- Combinations are determined by their vectors when degrees, places and exponents determine the
basis elements. -/
theorem eq_of_unroll_eq (hκ : InjOn κ V) {x y : B →₀ ℤ} (hx : x ∈ Finsupp.supported ℤ ℤ V)
    (hy : y ∈ Finsupp.supported ℤ ℤ V) (h : unroll κ x = unroll κ y) : x = y := by
  refine Finsupp.mapDomain_injOn V hκ hx hy (Finsupp.ext fun ⟨n, u, g⟩ => ?_)
  rw [← coeff_unroll, ← coeff_unroll, h]

/-- Vectors whose parities fit their degrees come from combinations. -/
theorem exists_unroll_eq (hκ : ∀ u, u ∈ κ '' V ↔ Even (u.1 + m u.2.1))
    {f : ℤ →₀ G → AddMonoidAlgebra ℤ Γ} (hf : ∀ n y, Odd (n + m y) → f n y = 0) :
    ∃ x ∈ Finsupp.supported ℤ ℤ V, unroll κ x = f := by
  classical
  suffices h : f ∈ (Finsupp.supported ℤ ℤ V).map (unroll κ) from h
  rw [← f.sum_single]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [← Finset.univ_sum_single (f n), ← Finsupp.singleAddHom_apply, map_sum]
  refine Submodule.sum_mem _ fun y _ => ?_
  by_cases h : Even (n + m y)
  · choose v hv hκv using fun g => (hκ (n, y, g)).2 h
    induction f n y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Pi.single_add, map_add]
      exact add_mem ha hb
    | single g r =>
      refine ⟨Finsupp.single (v g) r, Finsupp.single_mem_supported ℤ r (hv g), ?_⟩
      rw [unroll, Finsupp.linearCombination_single, hκv, Finsupp.smul_single, ← Pi.single_smul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, Finsupp.singleAddHom_apply]
  · rw [hf n y (Int.not_even_iff_odd.1 h), Pi.single_zero, map_zero]
    exact zero_mem _

variable [AddCommGroup Γ] {D : Matrix G G (AddMonoidAlgebra ℤ Γ)} {δ : Module.End ℤ (B →₀ ℤ)}

/-- The vectors of a combination fit their degrees, and those of its differential are their images
under the matrix, in the degrees below. -/
theorem unroll_differential (hκ : ∀ u, u ∈ κ '' V ↔ Even (u.1 + m u.2.1))
    (hδ : ∀ v ∈ V, δ (Finsupp.single v 1) ∈ Finsupp.supported ℤ ℤ V ∧
      unroll κ (δ (Finsupp.single v 1)) = Finsupp.single ((κ v).1 - 1)
        (D *ᵥ Pi.single (κ v).2.1 (AddMonoidAlgebra.single (κ v).2.2 1))) {x : B →₀ ℤ}
    (hx : x ∈ Finsupp.supported ℤ ℤ V) :
    δ x ∈ Finsupp.supported ℤ ℤ V ∧ (∀ n, unroll κ (δ x) n = D *ᵥ unroll κ x (n + 1)) ∧
      ∀ n y, Odd (n + m y) → unroll κ x n y = 0 := by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [(hδ v hv).2, unroll, Finsupp.linearCombination_single, one_smul]
    refine ⟨(hδ v hv).1, fun n => ?_, fun n y hy => ?_⟩
    · simp only [Finsupp.single_apply, sub_eq_iff_eq_add]
      split_ifs
      · rfl
      · rw [mulVec_zero]
    · rw [Finsupp.single_apply]
      split_ifs with h
      · refine Pi.single_eq_of_ne (fun h' => Int.not_even_iff_odd.2 hy ?_) _
        rw [← h, h']
        exact (hκ _).1 ⟨v, hv, rfl⟩
      · rfl
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, Finsupp.add_apply, Pi.add_apply, mulVec_add, ha.2.1, hb.2.1]
    exact ⟨add_mem ha.1 hb.1, fun _ => trivial, fun n y h => by
      rw [ha.2.2 n y h, hb.2.2 n y h, add_zero]⟩
  | smul r a _ ha =>
    simp only [map_smul, Finsupp.smul_apply, Pi.smul_apply, mulVec_smul, ha.2.1]
    exact ⟨Submodule.smul_mem _ r ha.1, fun _ => trivial, fun n y h => by
      rw [ha.2.2 n y h, smul_zero]⟩

omit [Fintype G] in
/-- A map of the basis that adds an exponent multiplies the vectors by a monomial. -/
theorem unroll_mapDomain {t : B → B} {k : ℤ} {g : Γ}
    (ht : ∀ v ∈ V, κ (t v) = ((κ v).1 - k, (κ v).2.1, g + (κ v).2.2)) {x : B →₀ ℤ}
    (hx : x ∈ Finsupp.supported ℤ ℤ V) (n : ℤ) :
    unroll κ (Finsupp.mapDomain t x) n =
      (AddMonoidAlgebra.single g 1 : AddMonoidAlgebra ℤ Γ) • unroll κ x (n + k) := by
  classical
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Finsupp.mapDomain_single, unroll, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, ht v hv]
    simp only [Finsupp.single_apply, sub_eq_iff_eq_add]
    split_ifs
    · rw [← Pi.single_smul, smul_eq_mul, AddMonoidAlgebra.single_mul_single, one_mul]
    · rw [smul_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Finsupp.mapDomain_add, map_add, Finsupp.add_apply, ha, hb, smul_add]
  | smul r a _ ha =>
    rw [Finsupp.mapDomain_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ha,
      smul_comm]

/-- **A complex with one line unrolls to the Laurent polynomials**: the homology is `ℤ[U, U⁻¹]`, and
a map of the basis that lowers the degrees by `2 * k` acts as `U ^ k`. -/
theorem HasOneLine.hasLaurentHomology {χ : AddMonoidAlgebra ℤ Γ →+* ℤ} (h : HasOneLine χ D)
    (hχ : ∀ g, χ (AddMonoidAlgebra.single g 1) = 1) (hm : ∀ y x, D y x ≠ 0 → Odd (m y + m x))
    (hinj : InjOn κ V) (hκ : ∀ u, u ∈ κ '' V ↔ Even (u.1 + m u.2.1))
    (hδ : ∀ v ∈ V, δ (Finsupp.single v 1) ∈ Finsupp.supported ℤ ℤ V ∧
      unroll κ (δ (Finsupp.single v 1)) = Finsupp.single ((κ v).1 - 1)
        (D *ᵥ Pi.single (κ v).2.1 (AddMonoidAlgebra.single (κ v).2.2 1)))
    {R : (B → B) → ℤ → Prop} (hR : ∀ t k, R t k → ∃ g, ∀ v ∈ V,
      κ (t v) = ((κ v).1 - 2 * k, (κ v).2.1, g + (κ v).2.2)) :
    HeegaardFloer.HasLaurentHomology δ V R := by
  have hδ (x : B →₀ ℤ) (hx : x ∈ Finsupp.supported ℤ ℤ V) := unroll_differential hκ hδ hx
  classical
  obtain ⟨e, he, he0⟩ := h
  obtain ⟨n₀, c, hc, hc', hodd⟩ := exists_parity hm he he0
  let K := LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V
  let u (n : ℤ) : K →+ LinearMap.ker D.mulVecLin := AddMonoidHom.mk'
    (fun x => ⟨unroll κ (x : B →₀ ℤ) n, by
      have h1 := (hδ _ x.2.2).2.1 (n - 1)
      rw [sub_add_cancel, LinearMap.mem_ker.1 x.2.1, map_zero] at h1
      exact h1.symm⟩)
    fun x y => Subtype.ext (by simp)
  have hinj₀ : Injective fun k : ℤ => n₀ - 2 * k := fun a b h => by
    simp only at h
    omega
  have hfin (x : K) : (support fun k => e (u (n₀ - 2 * k) x)).Finite := by
    refine ((unroll κ (x : B →₀ ℤ)).support.finite_toSet.preimage hinj₀.injOn).subset fun k hk => ?_
    refine Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h0 => hk ?_)
    exact (congrArg e (Subtype.ext h0 : u (n₀ - 2 * k) x = 0)).trans (map_zero e)
  let E : K →ₗ[ℤ] ℤ →₀ ℤ := (AddMonoidHom.mk' (fun x => Finsupp.ofSupportFinite _ (hfin x))
    fun x y => Finsupp.ext fun k =>
      (congrArg e (map_add _ x y)).trans (map_add e _ _)).toIntLinearMap
  have hE (x : K) (k : ℤ) : E x k = e (u (n₀ - 2 * k) x) := rfl
  refine ⟨E, fun p => ?_, fun x => ⟨fun h => ?_, ?_⟩, fun t k ht v w hvw => ?_⟩
  · let f : ℤ →₀ G → AddMonoidAlgebra ℤ Γ :=
      (p.mapRange (· • c.1) (zero_smul ℤ c.1)).mapDomain fun k => n₀ - 2 * k
    have hf (k : ℤ) : f (n₀ - 2 * k) = p k • c.1 :=
      (Finsupp.mapDomain_apply hinj₀ _ k).trans Finsupp.mapRange_apply
    have hf' (n : ℤ) : (∃ k, n = n₀ - 2 * k) ∨ f n = 0 := by
      by_cases h : n ∈ range fun k => n₀ - 2 * k
      · exact .inl (h.imp fun _ => Eq.symm)
      · exact .inr (Finsupp.mapDomain_of_notMem_range _ _ h)
    obtain ⟨x, hx, hxf⟩ := exists_unroll_eq hκ (f := f) fun n y hy => by
      obtain ⟨k, rfl⟩ | h := hf' n
      · rw [hf, Pi.smul_apply, hc', smul_zero]
        rw [Int.odd_iff] at hy ⊢
        omega
      · rw [h, Pi.zero_apply]
    have hδx : δ x = 0 := by
      refine eq_of_unroll_eq hinj (hδ x hx).1 (zero_mem _) (Finsupp.ext fun n => ?_)
      rw [(hδ x hx).2.1, hxf, map_zero, Finsupp.zero_apply]
      obtain ⟨k, hk⟩ | h := hf' (n + 1)
      · rw [hk, hf, mulVec_smul]
        exact (congrArg _ c.2).trans (smul_zero _)
      · rw [h, mulVec_zero]
    refine ⟨⟨x, hδx, hx⟩, Finsupp.ext fun k => ?_⟩
    rw [hE, show u (n₀ - 2 * k) ⟨x, hδx, hx⟩ = p k • c from
      Subtype.ext ((DFunLike.congr_fun hxf _).trans (hf k)), map_zsmul, hc, smul_eq_mul, mul_one]
  · have hw (n : ℤ) : ∃ w, D *ᵥ w = unroll κ (x : B →₀ ℤ) n ∧
        ∀ y, Odd (n + 1 + m y) → w y = 0 := by
      have h0 : e (u n x) = 0 := by
        rcases Int.even_or_odd' (n₀ - n) with ⟨k, hk | hk⟩
        · rw [show n = n₀ - 2 * k by omega, ← hE, h, Finsupp.zero_apply]
        · refine hodd _ fun y hy => (hδ x x.2.2).2.2 n y ?_
          rw [Int.even_iff] at hy
          rw [Int.odd_iff]
          omega
      obtain ⟨w, hw⟩ := (he0 _).1 h0
      refine ⟨fun y => if Even (n + 1 + m y) then w y else 0, ?_, fun y hy =>
        if_neg (Int.not_even_iff_odd.2 hy)⟩
      rw [mulVec_ite_even hm, hw]
      refine funext fun y => ite_eq_left_iff.2 fun hy => ((hδ x x.2.2).2.2 n y ?_).symm
      rw [Int.not_even_iff] at hy
      rw [Int.odd_iff]
      omega
    choose w hw hw' using hw
    obtain ⟨y, hy, hyw⟩ := exists_unroll_eq hκ (f := Finsupp.ofSupportFinite
        (fun n => if unroll κ (x : B →₀ ℤ) (n - 1) = 0 then 0 else w (n - 1))
        (((unroll κ (x : B →₀ ℤ)).support.finite_toSet.preimage (sub_left_injective.injOn)).subset
          fun n hn => Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h0 => hn (if_pos h0))))
      fun n y hy => by
        change (if unroll κ (x : B →₀ ℤ) (n - 1) = 0 then 0 else w (n - 1)) y = 0
        split_ifs
        · rfl
        · exact hw' _ y (by rwa [sub_add_cancel])
    refine ⟨y, hy, eq_of_unroll_eq hinj (hδ y hy).1 x.2.2 (Finsupp.ext fun n => ?_)⟩
    rw [(hδ y hy).2.1, hyw]
    change D *ᵥ (if unroll κ (x : B →₀ ℤ) (n + 1 - 1) = 0 then 0 else w (n + 1 - 1)) = _
    rw [add_sub_cancel_right]
    split_ifs with h0
    · rw [mulVec_zero, h0]
    · exact hw n
  · rintro ⟨y, hy, hyx⟩
    refine Finsupp.ext fun k => (he0 _).2 ⟨unroll κ y (n₀ - 2 * k + 1), ?_⟩
    rw [← (hδ y hy).2.1, hyx]
    rfl
  · obtain ⟨g, hg⟩ := hR t k ht
    refine Finsupp.ext fun j => ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by ring⟩
    rw [Finsupp.mapDomain_apply (add_left_injective k), hE, hE]
    have h1 : u (n₀ - 2 * (i + k)) w =
        (AddMonoidAlgebra.single g 1 : AddMonoidAlgebra ℤ Γ) • u (n₀ - 2 * i) v := by
      refine Subtype.ext ((congrArg (unroll κ · _) hvw).trans
        ((unroll_mapDomain hg v.2.2 _).trans ?_))
      rw [show n₀ - 2 * (i + k) + 2 * k = n₀ - 2 * i by ring]
      rfl
    rw [h1, map_smulₛₗ, hχ, one_smul]

end Unrolled

end FloerTheory.TwistedInfinity
