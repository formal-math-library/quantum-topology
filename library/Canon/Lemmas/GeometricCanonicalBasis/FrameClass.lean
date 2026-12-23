import Canon.Lemmas.GeometricCanonicalBasis.FrameSheaves

/-!
# Classes of direct sums of shifts

Let `M` be a family of objects of a category with shifts, and let `v` be a linearly independent
family of vectors over `ℚ(q)` with the same index set. A direct sum of shifts of members of `M` has
a class: the sum of the vectors `q^(-s) v b` for the summands `(M b)⟦s⟧`. If the members of `M` have
local endomorphism rings and are not isomorphic to shifts of each other, the class of an object is
unique. Objects with given classes with respect to two families compare the families.

## Main definitions

* `HasClass v M X x`: the object `X` is a direct sum of shifts with the class `x`.

## Main results

* `HasClass.unique`: an object has at most one class.
* `exists_linearMap_of_hasClass`: two families that decompose the same objects.
-/

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {v : B → V} {D : Type*} [Category* D]
  [Preadditive D] [HasFiniteBiproducts D] [HasShift D ℤ] {M : B → D} {X Y : D} {x y : V}

/-- The object `X` is a finite direct sum of shifts of members of the family `M`, and `x` is the sum
of the vectors `q^(-s) v b` for the summands `(M b)⟦s⟧`. -/
def HasClass (v : B → V) (M : B → D) (X : D) (x : V) : Prop :=
  ∃ (n : ℕ) (b : Fin n → B) (s : Fin n → ℤ), Nonempty (X ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
    x = ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • v (b r)

/-- Isomorphic objects have the same classes. -/
theorem HasClass.of_iso (h : HasClass v M X x) (e : Y ≅ X) : HasClass v M Y x := by
  obtain ⟨n, b, s, ⟨e'⟩, hx⟩ := h
  exact ⟨n, b, s, ⟨e ≪≫ e'⟩, hx⟩

/-- The summands may be indexed by any finite type. -/
theorem hasClass_of_iso_biproduct {J : Type} [Fintype J] (b : J → B) (s : J → ℤ)
    (e : X ≅ ⨁ fun j => (M (b j))⟦s j⟧) :
    HasClass v M X (∑ j, (RatFunc.X : RatFunc ℚ) ^ (-s j) • v (b j)) := by
  let e' := Fintype.equivFin J
  refine ⟨Fintype.card J, b ∘ e'.symm, s ∘ e'.symm, ⟨e ≪≫ (biproduct.whiskerEquiv
    (f := fun r => (M (b (e'.symm r)))⟦s (e'.symm r)⟧) e'.symm fun r => Iso.refl _).symm⟩, ?_⟩
  exact (e'.symm.sum_comp fun j => (RatFunc.X : RatFunc ℚ) ^ (-s j) • v (b j)).symm

/-- A combination of linearly independent vectors with powers of `q` as coefficients is one of the
vectors only if it has one summand. -/
theorem eq_of_sum_smul_eq (hv : LinearIndependent (RatFunc ℚ) v) {n : ℕ} {b : Fin n → B}
    {s : Fin n → ℤ} {c : B} (h : ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • v (b r) = v c) :
    n = 1 ∧ ∀ r, b r = c ∧ s r = 0 := by
  classical
  have h₁ (a : B) :
      ∑ r, (if b r = a then LaurentPolynomial.T (-s r) else 0 : LaurentPolynomial ℤ) =
        if c = a then LaurentPolynomial.T (-0) else 0 := by
    refine KLRAlgebra.laurentEquiv.injective (Subtype.ext ?_)
    have h₂ : ∑ r, Finsupp.single (b r) ((RatFunc.X : RatFunc ℚ) ^ (-s r)) = Finsupp.single c 1 :=
      hv (by simpa [map_sum] using h)
    have h₃ := DFunLike.congr_fun h₂ a
    rw [Finsupp.coe_finsetSum, Finset.sum_apply] at h₃
    simp only [Finsupp.single_apply] at h₃
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    convert h₃ using 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · exact KLRAlgebra.coe_laurentEquiv_T _
      · rw [map_zero]; rfl
    · split_ifs
      · rw [neg_zero, LaurentPolynomial.T_zero, map_one]; rfl
      · rw [map_zero]; rfl
  have h₂ (a : B) (m : ℤ) :
      ∑ r, (if b r = a ∧ s r = m then 1 else 0 : ℤ) = if c = a ∧ m = 0 then 1 else 0 := by
    have h₃ (p : Prop) [Decidable p] (k : ℤ) :
        (if p then LaurentPolynomial.T (-k) else 0 : LaurentPolynomial ℤ).coeff (-m) =
          if p ∧ k = m then 1 else 0 := by
      by_cases hp : p <;> simp [hp]
    have h₄ := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-m)) (h₁ a)
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, h₃] at h₄
    simpa only [eq_comm (a := (0 : ℤ))] using h₄
  have h₃ (r : Fin n) : b r = c ∧ s r = 0 := by
    by_contra hr
    have := h₂ (b r) (s r)
    rw [if_neg fun h => hr ⟨h.1.symm, h.2⟩] at this
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> simp)).1 this r
      (Finset.mem_univ r)
    simp at this
  exact ⟨by simpa [h₃] using h₂ c 0, h₃⟩

/-- An object whose class is the vector `v b` is isomorphic to `M b`. -/
theorem HasClass.nonempty_iso (hv : LinearIndependent (RatFunc ℚ) v) {b : B}
    (h : HasClass v M X (v b)) : Nonempty (X ≅ M b) := by
  obtain ⟨n, b', s, ⟨e⟩, hb⟩ := h
  obtain ⟨rfl, hs⟩ := eq_of_sum_smul_eq hv hb.symm
  exact ⟨e ≪≫ biproductUniqueIso _ ≪≫ eqToIso (by rw [(hs default).1, (hs default).2]) ≪≫
    (shiftFunctorZero D ℤ).app _⟩

variable [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- The class of a direct sum of shifts of objects that have classes. -/
theorem hasClass_biproduct {J : Type} [Fintype J] {A : J → D} {a : J → V}
    (h : ∀ j, HasClass v M (A j) (a j)) (s : J → ℤ) :
    HasClass v M (⨁ fun j => (A j)⟦s j⟧) (∑ j, (RatFunc.X : RatFunc ℚ) ^ (-s j) • a j) := by
  choose n b t e ha using h
  convert hasClass_of_iso_biproduct (v := v) (M := M) (J := Σ j, Fin (n j)) (fun p => b p.1 p.2)
    (fun p => t p.1 p.2 + s p.1) (biproduct.mapIso (fun j =>
      (shiftFunctor D (s j)).mapIso (e j).some ≪≫
      (shiftFunctor D (s j)).mapBiproduct _ ≪≫ biproduct.mapIso fun r =>
        (shiftAdd (M (b j r)) (t j r) (s j)).symm) ≪≫ biproductBiproductIso _ _) using 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_rev]

/-- If the members of the family have local endomorphism rings and are not isomorphic to shifts of
each other, then an object has at most one class. -/
theorem HasClass.unique (hM : ∀ b, IsLocalRing (End (M b)))
    (hM' : ∀ b b' (n : ℤ), Nonempty (M b ≅ (M b')⟦n⟧) → b = b' ∧ n = 0) (h : HasClass v M X x)
    (h' : HasClass v M X y) : x = y := by
  obtain ⟨n, b, s, ⟨e⟩, rfl⟩ := h
  obtain ⟨n', b', s', ⟨e'⟩, rfl⟩ := h'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_iso_biproduct_of_isLocalRing _ _
    (fun r => isLocalRing_end_shift (M (b r)) (s r))
    (fun r => isLocalRing_end_shift (M (b' r)) (s' r)) (e.symm ≪≫ e')
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨f⟩ := hσ r
  obtain ⟨h₁, h₂⟩ := hM' (b r) (b' (σ r)) (s' (σ r) + -s r) ⟨(shiftShiftNeg _ (s r)).symm ≪≫
    (shiftFunctor D (-s r)).mapIso f ≪≫ (shiftAdd (M (b' (σ r))) (s' (σ r)) (-s r)).symm⟩
  rw [h₁, add_neg_eq_zero.1 h₂]

/-- Direct summands of objects with a class have a class. -/
theorem exists_hasClass_of_biprod_iso (hM : ∀ b, IsLocalRing (End (M b))) {Z : D} {z : V}
    (h : HasClass v M Z z) (e : X ⊞ Y ≅ Z) : ∃ x, HasClass v M X x := by
  obtain ⟨n, b, s, ⟨e'⟩, -⟩ := h
  obtain ⟨J, _, f, ⟨e''⟩⟩ := exists_iso_biproduct_of_biprod_iso _
    (fun r => isLocalRing_end_shift (M (b r)) (s r)) (e ≪≫ e')
  exact ⟨_, hasClass_of_iso_biproduct (fun j => b (f j)) (fun j => s (f j)) e''⟩

/-- Let two families decompose the same objects. If the members of the first family have local
endomorphism rings and are not isomorphic to shifts of each other, then a linear map takes the
classes with respect to the second family to the classes with respect to the first one, also for the
members of the second family that occur in the objects. -/
theorem exists_linearMap_of_hasClass (hM : ∀ b, IsLocalRing (End (M b)))
    (hM' : ∀ b b' (n : ℤ), Nonempty (M b ≅ (M b')⟦n⟧) → b = b' ∧ n = 0) {B' V' : Type*}
    [AddCommGroup V'] [Module (RatFunc ℚ) V'] {v' : B' → V'}
    (hv' : LinearIndependent (RatFunc ℚ) v') {N : B' → D} {ι : Type*} {L : ι → D} {θ : ι → V}
    {θ' : ι → V'} (h : ∀ i, HasClass v M (L i) (θ i)) (h' : ∀ i, HasClass v' N (L i) (θ' i)) :
    ∃ Φ : V' →ₗ[RatFunc ℚ] V, (∀ i, Φ (θ' i) = θ i) ∧
      ∀ i c, θ' i ∉ Submodule.span (RatFunc ℚ) (v' '' {c}ᶜ) → HasClass v M (N c) (Φ (v' c)) := by
  classical
  let A (c : B') : V := if hc : ∃ a, HasClass v M (N c) a then hc.choose else 0
  have hA {c : B'} (hc : ∃ a, HasClass v M (N c) a) : HasClass v M (N c) (A c) := by
    rw [show A c = hc.choose from dif_pos hc]
    exact hc.choose_spec
  obtain ⟨Φ, hΦ⟩ :=
    LinearMap.exists_extend ((Finsupp.linearCombination (RatFunc ℚ) A).comp hv'.repr)
  have hΦ' (c : B') : Φ (v' c) = A c := by
    have h₁ := LinearMap.congr_fun hΦ ⟨v' c, Submodule.subset_span (Set.mem_range_self c)⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv'.repr_eq_single c _ rfl,
      Finsupp.linearCombination_single, one_smul] at h₁
    exact h₁
  choose n b s e he using h'
  have h₁ (i : ι) (r : Fin (n i)) : ∃ a, HasClass v M (N (b i r)) a := by
    obtain ⟨f⟩ := nonempty_biprod_biproduct_iso (fun r => (N (b i r))⟦s i r⟧) r
    obtain ⟨a, ha⟩ := exists_hasClass_of_biprod_iso hM (h i) (f ≪≫ (e i).some.symm)
    exact ⟨_, (hasClass_biproduct (fun _ : Unit => ha) fun _ => -s i r).of_iso
      ((shiftShiftNeg _ (s i r)).symm ≪≫ (biproductUniqueIso fun _ : Unit => _).symm)⟩
  refine ⟨Φ, fun i => HasClass.unique hM hM' (X := L i) ?_ (h i), fun i c hc => ?_⟩
  · rw [he, map_sum]
    simp only [map_smul, hΦ']
    exact (hasClass_biproduct (fun r => hA (h₁ i r)) (s i)).of_iso (e i).some
  · obtain ⟨r, rfl⟩ : ∃ r, b i r = c := by
      by_contra! hb
      refine hc (he i ▸ sum_mem fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      exact ⟨b i r, hb r, rfl⟩
    exact hΦ' _ ▸ hA (h₁ i r)

end ComparisonTheorems.GeometricCanonicalBasis
