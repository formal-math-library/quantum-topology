/-
A knot complex whose column and row have the homology of the three-sphere has a flip equivalence.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapBasepoints
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The existence of flip equivalences

A finitely generated free complex over `F₂[U]` whose complex at `U = 0` has the homology of the
three-sphere receives a chain map of degree zero from `F₂[U]` that lifts the non-zero class, and
this is a chain homotopy equivalence.  So the two complexes `C{i ≥ 0}` and `C{j ≥ 0}` of a knot
complex are equivalent as soon as the column and the row have that homology.

## Main results

* `KnotFloer.KnotComplex.exists_cycle_lift`: the lift of the class of the column.
* `KnotFloer.KnotComplex.filteredHomotopyEquivalent_unit`: the equivalence with `F₂[U]`.
* `KnotFloer.KnotComplex.exists_isFlipEquivalence`: the flip equivalence.
-/

noncomputable section

namespace KnotFloer

open Finsupp FloerAnalysis HeegaardFloer

variable {G : Type*}

/-- An element whose monomials all have exponent at least `n` is `U ^ n` times another. -/
theorem exists_eq_pow_smul {v : G →₀ MvPolynomial (Fin 1) (ZMod 2)} {n : ℕ}
    (h : ∀ y, ∀ m ∈ (v y).support, n ≤ m 0) :
    ∃ w : G →₀ MvPolynomial (Fin 1) (ZMod 2), v = (MvPolynomial.X 0 ^ n : MvPolynomial (Fin 1)
        (ZMod 2)) • w := by
  classical
  refine ⟨v.mapRange (fun p => p.divMonomial (single 0 n)) (by simp), Finsupp.ext fun y => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, MvPolynomial.X_pow_eq_monomial]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · rw [one_mul, MvPolynomial.coeff_divMonomial, add_tsub_cancel_of_le hle]
  · by_contra hne
    exact hle (Finsupp.single_le_iff.2 (h y m (MvPolynomial.mem_support_iff.2 hne)))

/-- The monomials of a multiple by `U ^ n`. -/
theorem mem_support_pow_smul_iff {w : G →₀ MvPolynomial (Fin 1) (ZMod 2)} {n : ℕ} {y : G} {m
    : Fin 1 →₀ ℕ} :
    m ∈ (((MvPolynomial.X 0 ^ n : MvPolynomial (Fin 1) (ZMod 2)) • w) y).support ↔
      ∃ m' ∈ (w y).support, single 0 n + m' = m := by
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul']
  refine ⟨fun h => ?_, ?_⟩
  · split_ifs at h with hle
    · exact ⟨m - single 0 n, MvPolynomial.mem_support_iff.2 (by simpa using h),
        add_tsub_cancel_of_le hle⟩
    · exact absurd rfl h
  · rintro ⟨m', hm', rfl⟩
    simpa using hm'

/-- An element has zero constant terms exactly when it is a multiple of `U`. -/
theorem one_le_of_constantTerms_eq_zero {v : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (h
    : constantTerms v = 0) :
    ∀ y, ∀ m ∈ (v y).support, 1 ≤ m 0 := by
  intro y m hm
  by_contra hlt
  have hm0 : m = 0 := Finsupp.ext fun j => by
    rw [Subsingleton.elim j 0, Finsupp.zero_apply]
    omega
  subst hm0
  have := DFunLike.congr_fun h y
  rw [constantTerms, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply] at this
  exact MvPolynomial.mem_support_iff.1 hm (by simpa [MvPolynomial.constantCoeff_eq] using this)

/-- The constant terms of an element with constant entries. -/
theorem constantTerms_mapRange_C (v : G →₀ ZMod 2) :
    constantTerms (v.mapRange (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (map_zero _)) = v := by
  ext y
  simp [constantTerms]

/-- An element with constant entries supported in one grading has that degree. -/
theorem mapRange_C_mem_maslovPiece {M : G → ℤ} {e : ℤ} {v : G →₀ ZMod 2}
    (hv : ∀ y, v y ≠ 0 → M y = e) :
    v.mapRange (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (map_zero _) ∈ maslovPiece M e := by
  classical
  rw [MinusLaws.mem_maslovPiece_iff]
  intro y m hm
  rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0
    simpa using hv y hm
  · exact absurd rfl hm

/-- With one level for all generators every entry is kept. -/
theorem sameLevel_const {B B' : Type*} (F : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    HS.sameLevel (fun _ => (0 : Fin 1 → ℚ)) (fun _ => (0 : Fin 1 → ℚ)) F = F :=
  HS.projEntries_eq_self fun _ _ _ => rfl

namespace KnotComplex

variable (C : KnotComplex G)

/-- The differential lowers every Maslov piece by one. -/
theorem differential_mem_maslovPiece {e : ℤ} {v : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hv
    : v ∈ maslovPiece C.maslov e) :
    C.differential v ∈ maslovPiece C.maslov (e + -1) := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  refine MinusCriterion.map_mem_maslovPiece (fun x y m hm => ?_) hv
  simpa [← sub_eq_add_neg] using C.maslov_differential x y m hm

/-- The part of degree `e` of a boundary of the column is the boundary of the part of degree
`e + 1`. -/
theorem filter_constantPart_differential (e : ℤ) (u : G →₀ ZMod 2) :
    (constantPart C.differential u).filter (fun y => C.maslov y = e) =
      constantPart C.differential (u.filter fun y => C.maslov y = e + 1) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add u w hu hw => simp only [map_add, Finsupp.filter_add, hu, hw]
  | single x c =>
    rw [← smul_single_one x c, map_smul, Finsupp.filter_smul, Finsupp.filter_smul, map_smul]
    refine congrArg (c • ·) ?_
    have hdeg : ∀ y ∈ (constantPart C.differential (single x 1)).support,
        C.maslov y = C.maslov x + -1 := fun y hy =>
      maslov_eq_of_mem_support_constantPart (fun e' c hc => C.differential_mem_maslovPiece hc) hy
    by_cases hx : C.maslov x = e + 1
    · rw [filter_single_of_pos (fun y => C.maslov y = e + 1) hx, (filter_eq_self_iff _ _).2]
      exact fun y hy => by have := hdeg y (mem_support_iff.2 hy); omega
    · rw [filter_single_of_neg (fun y => C.maslov y = e + 1) hx, map_zero, filter_eq_zero_iff]
      intro y hy
      by_contra hne
      have := hdeg y (mem_support_iff.2 hne)
      omega

/-- A boundary of the column in one degree is the boundary of an element of the next degree. -/
theorem exists_column_preimage {e : ℤ} {w : G →₀ ZMod 2}
    (hw : w ∈ LinearMap.range (constantPart C.differential))
    (hdeg : ∀ y, w y ≠ 0 → C.maslov y = e) :
    ∃ v : G →₀ ZMod 2, constantPart C.differential v = w ∧
      ∀ y, v y ≠ 0 → C.maslov y = e + 1 := by
  classical
  obtain ⟨u, rfl⟩ := hw
  refine ⟨u.filter fun y => C.maslov y = e + 1, ?_, fun y hy => ?_⟩
  · rw [← C.filter_constantPart_differential]
    exact (filter_eq_self_iff _ _).2 hdeg
  · rw [Finsupp.filter_apply] at hy
    split_ifs at hy with h
    · exact h
    · exact absurd rfl hy

/-- A cycle of degree zero over `F₂[U]` lifts the class of a column with the homology of the
three-sphere. -/
theorem exists_cycle_lift (h : IsKnotFilteredComplex.IsSphereHomology
    (constantPart C.differential) C.maslov) :
    ∃ z : G →₀ MvPolynomial (Fin 1) (ZMod 2), z ∈ maslovPiece C.maslov 0 ∧ C.differential z = 0 ∧
      constantTerms z ∉ LinearMap.range (constantPart C.differential) ∧
      ∀ c, constantPart C.differential c = 0 → c ∈ LinearMap.range (constantPart C.differential) ∨
        c - constantTerms z ∈ LinearMap.range (constantPart C.differential) := by
  classical
  obtain ⟨c, hc, hdc, hcn, hall⟩ := h
  rw [Finsupp.mem_supported'] at hc
  have hdd : ∀ v, C.differential (C.differential v) = 0 := fun v =>
    LinearMap.congr_fun C.differential_sq v
  suffices key : ∀ n : ℕ, ∃ (z w : G →₀ MvPolynomial (Fin 1)
      (ZMod 2)), z ∈ maslovPiece C.maslov 0 ∧ constantTerms z = c ∧
      C.differential z = (MvPolynomial.X 0 ^ (n + 1) : MvPolynomial (Fin 1) (ZMod 2)) • w by
    have := C.finite_generator
    obtain ⟨b, hb⟩ := (Set.finite_range C.maslov).bddAbove
    obtain ⟨z, w, hz, hzc, hw⟩ := key b.toNat
    refine ⟨z, hz, Finsupp.ext fun y => ?_, by rw [hzc]; exact hcn,
      fun v hv => by rw [hzc]; exact hall v hv⟩
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
    by_contra hne
    have hm := MvPolynomial.mem_support_iff.2 hne
    have h1 := (MinusLaws.mem_maslovPiece_iff.1 (C.differential_mem_maslovPiece hz) y m hm)
    rw [hw, mem_support_pow_smul_iff] at hm
    obtain ⟨m', -, rfl⟩ := hm
    have h2 := hb ⟨y, rfl⟩
    simp at h1
    omega
  intro n
  induction n with
  | zero =>
    have hz : c.mapRange (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (map_zero _) ∈ maslovPiece C.maslov 0 :=
      mapRange_C_mem_maslovPiece fun y hy => not_not.1 fun hne => hy (hc y hne)
    have h0 : constantTerms (C.differential (c.mapRange (MvPolynomial.C
        : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (map_zero _))) = 0 := by
      rw [← constantPart_constantTerms, constantTerms_mapRange_C, hdc]
    obtain ⟨w, hw⟩ := exists_eq_pow_smul (one_le_of_constantTerms_eq_zero h0)
    exact ⟨_, w, hz, constantTerms_mapRange_C c, hw⟩
  | succ n ih =>
    obtain ⟨z, w, hz, hzc, hw⟩ := ih
    have hwdeg : w ∈ maslovPiece C.maslov (2 * (n + 1) - 1) := by
      rw [MinusLaws.mem_maslovPiece_iff]
      intro y m hm
      have h1 := MinusLaws.mem_maslovPiece_iff.1 (C.differential_mem_maslovPiece hz) y
        (single 0 (n + 1) + m) (by rw [hw]; exact mem_support_pow_smul_iff.2 ⟨m, hm, rfl⟩)
      simp at h1 ⊢
      omega
    have hdw : C.differential w = 0 := by
      have h1 := hdd z
      rw [hw, map_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    have hcyc : constantPart C.differential (constantTerms w) = 0 := by
      rw [constantPart_constantTerms, hdw, map_zero]
    have hsupp : ∀ y, constantTerms w y ≠ 0 → C.maslov y = 2 * (n + 1) - 1 := fun y hy =>
      maslov_eq_of_constantTerms_ne_zero hwdeg hy
    have hbd : constantTerms w ∈ LinearMap.range (constantPart C.differential) := by
      refine (hall _ hcyc).resolve_right fun ⟨u, hu⟩ => hcn ?_
      have e0 := congrArg (fun t => Finsupp.filter (fun y => C.maslov y = (0 : ℤ)) t) hu
      simp only [filter_constantPart_differential, Finsupp.filter_sub] at e0
      rw [(filter_eq_zero_iff (fun y => C.maslov y = (0 : ℤ)) (constantTerms w)).2 fun y hy =>
          not_not.1 fun h => by have := hsupp y h; omega,
        (filter_eq_self_iff (fun y => C.maslov y = (0 : ℤ)) c).2 fun y hy =>
          not_not.1 fun h => hy (hc y h), zero_sub] at e0
      exact ⟨-_, by rw [map_neg, e0, neg_neg]⟩
    obtain ⟨v, hv, hvdeg⟩ := C.exists_column_preimage hbd hsupp
    have h0 : constantTerms (w - C.differential (v.mapRange (MvPolynomial.C
        : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (map_zero _))) = 0 := by
      rw [map_sub, ← constantPart_constantTerms C.differential, constantTerms_mapRange_C, hv,
        sub_self]
    obtain ⟨w', hw'⟩ := exists_eq_pow_smul (one_le_of_constantTerms_eq_zero h0)
    refine ⟨z - (MvPolynomial.X 0 ^ (n + 1) : MvPolynomial (Fin 1) (ZMod 2)) • v.mapRange
        (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
      (map_zero _), w', sub_mem hz ?_, ?_, ?_⟩
    · have hv' := MinusLaws.mem_maslovPiece_iff.1
        (mapRange_C_mem_maslovPiece (M := C.maslov) fun y hy => hvdeg y hy)
      rw [MinusLaws.mem_maslovPiece_iff]
      intro y m hm
      obtain ⟨m', hm', rfl⟩ := mem_support_pow_smul_iff.1 hm
      have h1 := hv' y m' hm'
      simp at h1 ⊢
      omega
    · rw [map_sub, hzc, constantTerms_smul]
      simp
    · rw [map_sub, map_smul, hw, ← smul_sub, hw', smul_smul, ← pow_add]

/-- A complex whose column has the homology of the three-sphere is chain homotopy equivalent over
`F₂[U]`, by maps that keep the degree, to `F₂[U]` in degree zero. -/
theorem filteredHomotopyEquivalent_unit (h : IsKnotFilteredComplex.IsSphereHomology
    (constantPart C.differential) C.maslov) :
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece fun _ : Fin 1 => (0 : ℤ)) (alexanderLevel id fun _ : Fin 1 => 0)
      (0 : (Fin 1 →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (Fin 1
          →₀ MvPolynomial (Fin 1) (ZMod 2)))
      (maslovPiece C.maslov) (alexanderLevel id fun _ : G => 0) C.differential := by
  classical
  have := C.finite_generator
  have := Fintype.ofFinite G
  obtain ⟨z, hz, hdz, hzn, hall⟩ := C.exists_cycle_lift h
  let f : (Fin 1 →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
      →₀ MvPolynomial (Fin 1) (ZMod 2)) := linearCombination (MvPolynomial (Fin 1)
      (ZMod 2)) fun _ => z
  have hf1 : ∀ x, f (single x 1) = z := fun x => by simp [f]
  have hA : ∀ (s : Fin 1 → ℚ), ∀ a ∈ alexanderLevel id (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) s,
      f a ∈ alexanderLevel id (fun _ : G => (0 : Fin 1 → ℚ)) s := fun s a ha => by
    rw [MinusLaws.mem_alexanderLevel_iff] at ha ⊢
    intro y m hm j
    obtain ⟨x, m₁, h₁, m₂, -, rfl⟩ := MinusLaws.exists_of_mem_support_map f hm
    have := ha x m₁ h₁ j
    simp only [Pi.zero_apply, zero_sub, Finsupp.add_apply, Nat.cast_add,
      Finset.sum_add_distrib] at this ⊢
    have : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => id i = j), (m₂ i : ℚ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    linarith
  refine FilteredHomotopyEquivalent.of_sameLevel_bijective (comp := id)
    (MinusLaws.isFilteredComplex _ id _ 0 (by simp) (by simp) (by simp))
    (MinusLaws.isFilteredComplex _ id _ C.differential
      (fun x y m hm => by simpa using C.maslov_differential x y m hm)
      (fun x y m hm j => by simp; positivity) C.differential_sq)
    f (fun e a ha => ?_) hA ?_ ?_
  · rw [MinusLaws.mem_maslovPiece_iff] at ha ⊢
    intro y m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map f hm
    rw [hf1] at h₂
    have e₁ := ha x m₁ h₁
    have e₂ := MinusLaws.mem_maslovPiece_iff.1 hz y m₂ h₂
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    omega
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [f, hdz]
  · have hfz : ∀ u : Fin 1 →₀ ZMod 2, constantPart f u = u 0 • constantTerms z := fun u => by
      have hu : u = u 0 • single 0 1 := by
        rw [smul_single_one]
        exact Finsupp.unique_single u
      conv_lhs => rw [hu, map_smul, constantPart_single, hf1]
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
    · obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ a
      rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
      simp only [sameLevel_const, hfz] at ha
      refine homologyMk_eq_zero_iff.2 ⟨0, ?_⟩
      rw [map_zero]
      refine Finsupp.ext fun j => ?_
      rw [Subsingleton.elim j 0, Finsupp.zero_apply]
      rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (u 0) with h' | h'
      · exact h'.symm
      · rw [h', one_smul] at ha
        exact absurd ha hzn
    · obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ b
      have hv' : constantPart C.differential v = 0 := by
        simpa only [LinearMap.mem_ker, sameLevel_const] using hv
      have hcyc : ∀ t : ZMod 2, single (0 : Fin 1) t ∈ LinearMap.ker
          (HS.sameLevel (fun _ => (0 : Fin 1 → ℚ)) (fun _ => (0 : Fin 1 → ℚ))
            (constantPart (0 : (Fin 1 →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
                (ZMod 2)] (Fin 1 →₀ MvPolynomial (Fin 1) (ZMod 2))))) := fun t => by
        simp [sameLevel_const, constantPart]
      obtain ⟨t, ht⟩ : ∃ t : ZMod 2,
          v - t • constantTerms z ∈ LinearMap.range (constantPart C.differential) := by
        rcases hall v hv' with h' | h'
        · exact ⟨0, by simpa using h'⟩
        · exact ⟨1, by simpa using h'⟩
      refine ⟨homologyMk _ ⟨single 0 t, hcyc t⟩, ?_⟩
      rw [homologyMap_homologyMk, homologyMk_eq_iff]
      simp only [sameLevel_const, hfz, single_eq_same]
      rw [← neg_sub]
      exact neg_mem ht

/-- A map over `F₂[U]` of degree `c` is homogeneous of that degree on the full complex. -/
theorem mem_support_infinityDifferential_of_mem_maslovPiece {M M' : G → ℤ} {c : ℤ}
    {f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
        →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (hf : ∀ e, ∀ a ∈ maslovPiece M e, f a ∈ maslovPiece M' (e + c)) {p q : G × ℤ}
    (hq : q ∈ (infinityDifferential f (single p 1)).support) :
    q.2 ≤ p.2 ∧ infinityGrading M' q = infinityGrading M p + c := by
  obtain ⟨m, hm, e⟩ := exists_of_mem_support_infinityDifferential f hq
  have := MinusLaws.mem_maslovPiece_iff.1 (hf _ _ (single_mem_maslovPiece p.1)) q.1 m hm
  simp [infinityGrading] at this ⊢
  omega

/-- An induced map with the differentials over `F₂[U]` on both sides is a chain map. -/
theorem infinityDifferential_comm {f δ δ' : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial
    (Fin 1) (ZMod 2)] (G →₀ MvPolynomial (Fin 1) (ZMod 2))} (h : f ∘ₗ δ = δ' ∘ₗ f)
    (v : G × ℤ →₀ ZMod 2) :
    infinityDifferential f (infinityDifferential δ v) =
      infinityDifferential δ' (infinityDifferential f v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← infinityDifferential_comp,
    ← infinityDifferential_comp, h]

/-- A homotopy over `F₂[U]` to the identity induces one. -/
theorem infinityDifferential_homotopy {f δ H : (G →₀ MvPolynomial (Fin 1) (ZMod 2))
    →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : δ ∘ₗ H + H ∘ₗ δ = f - LinearMap.id) (v : G × ℤ →₀ ZMod 2) :
    infinityDifferential f v + v = infinityDifferential H (infinityDifferential δ v) +
      infinityDifferential δ (infinityDifferential H v) := by
  have h' : f + LinearMap.id = H ∘ₗ δ + δ ∘ₗ H := by
    rw [add_comm (H ∘ₗ δ), h]
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.add_apply, LinearMap.sub_apply, sub_eq_add_neg]
    exact congrArg (f u + ·) (HS.add_eq_zero_iff_eq_of_two.1 (neg_add_cancel _)).symm
  have := LinearMap.congr_fun (congrArg infinityDifferential h') v
  simpa [infinityDifferential_add, infinityDifferential_comp, infinityDifferential_id] using this

/-- **A chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` exists** when the column and the row
of the knot complex have the homology of the three-sphere. -/
theorem exists_isFlipEquivalence
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart C.differential) C.maslov)
    (h' : IsKnotFilteredComplex.IsSphereHomology (constantPart C.swap.differential)
      C.swap.maslov) :
    ∃ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e := by
  classical
  obtain ⟨-, -, φ, ψ, H, H', hφ, hψ, hH, hH', -, -, -, -, hφd, hψd, eH, eH'⟩ :=
    (C.swap.filteredHomotopyEquivalent_unit h').symm.trans (C.filteredHomotopyEquivalent_unit h)
  let A := C.alexander
  let A' : G → ℤ := fun x => -A x
  have hττv : ∀ v, levelShift A (levelShift A' v) = v := fun v =>
    LinearMap.congr_fun (levelShift_comp_neg A A' fun _ => rfl) v
  have hττv' : ∀ v, levelShift A' (levelShift A v) = v := fun v =>
    LinearMap.congr_fun (levelShift_comp_neg A' A fun _ => (neg_neg _).symm) v
  have hτD : ∀ v, levelShift A (infinityDifferential C.differential v) =
      infinityDifferential C.swap.differential (levelShift A v) := fun v =>
    LinearMap.congr_fun C.levelShift_comp_infinityDifferential v
  have hτ'D : ∀ v, levelShift A' (infinityDifferential C.swap.differential v) =
      infinityDifferential C.differential (levelShift A' v) := fun v => by
    conv_lhs => rw [← hττv v, ← hτD, hττv']
  have hU : ∀ (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
      →₀ MvPolynomial (Fin 1) (ZMod 2))) v, infinityDifferential f (infinityShift G 1 v) =
      infinityShift G 1 (infinityDifferential f v) := fun f v =>
    (LinearMap.congr_fun (infinityShift_comp_infinityMap f 1) v).symm
  have hUτ : ∀ (B : G → ℤ) v, levelShift B (infinityShift G 1 v) =
      infinityShift G 1 (levelShift B v) := fun B v =>
    (LinearMap.congr_fun (infinityShift_comp_levelShift B 1) v).symm
  have hgτ : ∀ p : G × ℤ, infinityGrading C.swap.maslov (p.1, p.2 + A p.1) =
      infinityGrading C.maslov p := fun p => C.infinityGrading_swap p.1 p.2
  -- the entries of the renamed maps
  have hin : ∀ {f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
      →₀ MvPolynomial (Fin 1) (ZMod 2))} {p r : G × ℤ},
      r ∈ (infinityDifferential f (levelShift A (single p 1))).support →
      r ∈ (infinityDifferential f (single (p.1, p.2 + A p.1) 1)).support := fun {f p r} hr => by
    rwa [levelShift_single] at hr
  have hout : ∀ {v : G × ℤ →₀ ZMod 2} {r : G × ℤ}, r ∈ (levelShift A' v).support →
      (r.1, r.2 + A r.1) ∈ v.support := fun {v r} hr => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    simpa [A'] using hq
  have hφe := fun p q => mem_support_infinityDifferential_of_mem_maslovPiece (p := p) (q := q)
    (fun e a ha => (add_zero e).symm ▸ hφ e a ha : ∀ e, ∀ a ∈ maslovPiece C.swap.maslov e,
      φ a ∈ maslovPiece C.maslov (e + 0))
  have hψe := fun p q => mem_support_infinityDifferential_of_mem_maslovPiece (p := p) (q := q)
    (fun e a ha => (add_zero e).symm ▸ hψ e a ha : ∀ e, ∀ a ∈ maslovPiece C.maslov e,
      ψ a ∈ maslovPiece C.swap.maslov (e + 0))
  have hHe := fun p q =>
    mem_support_infinityDifferential_of_mem_maslovPiece (p := p) (q := q) hH
  have hH'e := fun p q =>
    mem_support_infinityDifferential_of_mem_maslovPiece (p := p) (q := q) hH'
  have hbs := isUpperSet_bRegion
  have hbs' := isUpperSet_bRegion'
  have cφ : ∀ q ∉ regionBasis A bRegion', ∀ r ∈ regionBasis A bRegion,
      (infinityDifferential φ ∘ₗ levelShift A) (single q 1) r = 0 := fun q hq r hr =>
    by_contra fun hne => hq (show (0 : ℤ) ≤ q.2 + A q.1 from le_trans (show (0 : ℤ) ≤ r.2 from hr)
      (hφe _ r (hin (mem_support_iff.2 hne))).1)
  refine ⟨projection (infinityDifferential φ ∘ₗ levelShift A) _ _,
    C.isGradedChainMap_projection hbs' hbs cφ ?_ ?_ ?_,
    projection (levelShift A' ∘ₗ infinityDifferential ψ) _ _,
    C.isGradedChainMap_projection hbs hbs' ?_ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun v => by
      simp only [LinearMap.comp_apply, hτD, infinityDifferential_comm hφd]
  · exact fun v => by simp only [LinearMap.comp_apply, hUτ, hU]
  · intro p q hq
    rw [← hgτ p]
    exact (hφe _ q (hin hq)).2
  · exact fun q hq r hr => by_contra fun hne => hq (show (0 : ℤ) ≤ q.2 from
      le_trans (show (0 : ℤ) ≤ r.2 + A r.1 from hr)
        (hψe q _ (hout (mem_support_iff.2 hne))).1)
  · exact fun v => by
      simp only [LinearMap.comp_apply, infinityDifferential_comm hψd, hτ'D]
  · exact fun v => by simp only [LinearMap.comp_apply, hU, hUτ]
  · intro p q hq
    rw [← hgτ q]
    exact (hψe p _ (hout hq)).2
  · rw [projection_comp_of_closed cφ]
    refine C.isHomotopic_projection (u := infinityDifferential H') hbs ?_ (hU H') ?_ fun v => ?_
    · exact fun q hq r hr => by_contra fun hne => hq (show (0 : ℤ) ≤ q.2 from
        le_trans (show (0 : ℤ) ≤ r.2 from hr) (hH'e q r (mem_support_iff.2 hne)).1)
    · exact fun p q hq => by simpa using (hH'e p q hq).2
    · have := infinityDifferential_homotopy eH' v
      simpa [infinityDifferential_comp, hττv] using this
  · have cψ : ∀ q ∉ regionBasis A bRegion, ∀ r ∈ regionBasis A bRegion',
        (levelShift A' ∘ₗ infinityDifferential ψ) (single q 1) r = 0 := fun q hq r hr =>
      by_contra fun hne => hq (show (0 : ℤ) ≤ q.2 from le_trans (show (0 : ℤ) ≤ r.2 + A r.1 from hr)
        (hψe q _ (hout (mem_support_iff.2 hne))).1)
    rw [projection_comp_of_closed cψ]
    refine C.isHomotopic_projection (u := levelShift A' ∘ₗ infinityDifferential H ∘ₗ levelShift A)
      hbs' ?_ (fun v => by simp only [LinearMap.comp_apply, hU, hUτ]) ?_ fun v => ?_
    · exact fun q hq r hr => by_contra fun hne => hq (show (0 : ℤ) ≤ q.2 + A q.1 from
        le_trans (show (0 : ℤ) ≤ r.2 + A r.1 from hr)
          (hHe _ _ (hin (hout (mem_support_iff.2 hne)))).1)
    · intro p q hq
      rw [← hgτ p, ← hgτ q]
      simpa using (hHe _ _ (hin (hout hq))).2
    · have := congrArg (levelShift A') (infinityDifferential_homotopy eH (levelShift A v))
      simpa [infinityDifferential_comp, map_add, hττv', hτ'D, hτD] using this

end KnotComplex

end KnotFloer

end
