import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideLinear

/-!
# The differentials of a marked diagram by the matrices of its factors

Both differentials of the complex of a marked link diagram are sums over the tensor factors of maps
given by matrices, whose entries are polynomials in the marks at the ends of the factor.  A map that
is linear over the outside of a disc passes the matrices of the matched factors, so that only the
factors inside the disc remain in its commutator with a differential.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsNatural`: matrices for every kind of factors given by polynomials.
* `FurtherTheorems.TangleCobordism.matrixMap`: the map that they give in one factor.

## Main results

* `FurtherTheorems.TangleCobordism.factorDifferential_eq_sum_matrixMap`,
  `FurtherTheorems.TangleCobordism.edgeDifferential_eq_sum_matrixMap`: the differentials.
* `FurtherTheorems.TangleCobordism.IsNatural.comp_sub_comp`: the commutator.
* `FurtherTheorems.TangleCobordism.map_edgeDifferential`: the differentials of the complexes commute
  with a map that is the identity on all crossings.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial

namespace FurtherTheorems.TangleCobordism

variable {n : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A map linear over matched marks takes a polynomial in some of them to that in the others. -/
theorem map_rename_smul {ι ι' κ M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (MvPolynomial ι ℚ) M] [Module (MvPolynomial ι' ℚ) N] [Module ℚ M] [Module ℚ N]
    [IsScalarTower ℚ (MvPolynomial ι ℚ) M] [IsScalarTower ℚ (MvPolynomial ι' ℚ) N]
    {f : M →ₗ[ℚ] N} {x : κ → ι} {y : κ → ι'}
    (h : ∀ i v, f ((MvPolynomial.X (x i) : MvPolynomial ι ℚ) • v) =
      (MvPolynomial.X (y i) : MvPolynomial ι' ℚ) • f v)
    (p : MvPolynomial κ ℚ) (v : M) : f (rename x p • v) = rename y p • f v := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [rename_C, rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, mul_smul, mul_smul, hp, rename_X, rename_X, h]

/-- A matrix for every kind of tensor factors, at four elements of a ring. -/
abbrev KindMatrix (n : ℕ) : Type 1 :=
  ∀ {A : Type} [CommRing A] (k : Bool ⊕ (Unit ⊕ Unit)), (Fin 4 → A) →
    FactorGen n k → FactorGen n k → A

/-- The matrices are given by polynomials in the four elements, and their entries change the parity
and the cohomological degree by `δ`. -/
structure IsNatural (Φ : KindMatrix n) (δ : ZMod 2 × ZMod 2) : Prop where
  map : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (k : Bool ⊕ (Unit ⊕ Unit))
    (y : Fin 4 → A) (a b : FactorGen n k), Φ k (fun i => f (y i)) a b = f (Φ k y a b)
  bidegree_add : ∀ {A : Type} [CommRing A] (k : Bool ⊕ (Unit ⊕ Unit)) (y : Fin 4 → A)
    (a b : FactorGen n k), Φ k y a b ≠ 0 → bidegree n k a + bidegree n k b = δ

theorem isNatural_factorMatrix : IsNatural (factorMatrix n) (1, 0) :=
  ⟨fun f => ClosureDatum.factorMatrix_map f n, factorMatrix_ne_zero n⟩

theorem isNatural_edgeMatrix : IsNatural (edgeMatrix n) (0, 1) :=
  ⟨fun f => ClosureDatum.edgeMatrix_map f n, edgeMatrix_ne_zero n⟩

/-- The map that matrices give in one factor, tensored with the identities of the others. -/
def matrixMap (Φ : KindMatrix n) (m : LinkMarking X) (r : m.Position) :
    m.Chain n →ₗ[ℚ] m.Chain n :=
  (∑ y, ∑ x, Φ (m.kind r) (endValues (m.ends r)) y x • m.replaceGen n r x y).restrictScalars ℚ

theorem matrixMap_apply (Φ : KindMatrix n) (m : LinkMarking X) (r : m.Position) (v : m.Chain n) :
    matrixMap Φ m r v =
      ∑ y, ∑ x, Φ (m.kind r) (endValues (m.ends r)) y x • m.replaceGen n r x y v := by
  simp [matrixMap]

variable {Φ : KindMatrix n} {δ : ZMod 2 × ZMod 2}

namespace IsNatural

variable (hΦ : IsNatural Φ δ)

include hΦ

/-- Changes of one choice by the matrices as a sum over the factors. -/
theorem eq_sum_matrixMap (m : LinkMarking X) {v w : m.Chain n}
    (hw : ⇑w = changeOne (passingSign (placeOrder m.positionEquiv)
      (fun r => bidegree n (m.kind r)) δ) (fun r => Φ (m.kind r) (endValues (m.ends r))) ⇑v) :
    w = ∑ r, matrixMap Φ m r v := by
  refine DFunLike.coe_injective ?_
  rw [hw, Finsupp.coe_finsetSum]
  funext γ
  rw [changeOne_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [matrixMap_apply, Finsupp.finsetSum_apply]
  refine Eq.trans ?_ (Finset.sum_eq_single (γ r) ?_ fun h => absurd (Finset.mem_univ _) h).symm
  · rw [Finsupp.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.smul_apply, replaceGen_eq_changeOne, changeOne_unitMatrix, if_pos rfl]
    by_cases h : Φ (m.kind r) (endValues (m.ends r)) (γ r) x = 0
    · rw [h, zero_smul, zero_smul, smul_zero]
    · rw [smul_comm, add_comm (bidegree n (m.kind r) x), hΦ.bidegree_add _ _ _ _ h]
  · intro y _ hy
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finsupp.smul_apply, replaceGen_eq_changeOne, changeOne_unitMatrix, if_neg (Ne.symm hy),
      smul_zero]

/-- The entries at the ends of a factor are polynomials in the marks there. -/
theorem apply_endValues_map {κ V : Type} (g : κ → V) (l : List κ) (k : Bool ⊕ (Unit ⊕ Unit))
    (a b : FactorGen n k) : Φ k (endValues (l.map g)) a b = rename g (Φ k (endValues l) a b) := by
  rw [endValues_map]
  exact hΦ.map (rename g : MvPolynomial κ ℚ →ₐ[ℚ] _).toRingHom k _ a b

end IsNatural

/-- The differential of the factorizations is the sum of the matrices of the factors. -/
theorem factorDifferential_eq_sum_matrixMap (m : LinkMarking X) :
    (m.factorDifferential n).restrictScalars ℚ = ∑ r, matrixMap (factorMatrix n) m r := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply]
  refine isNatural_factorMatrix.eq_sum_matrixMap m ?_
  simp only [← dEntry_eq_factorMatrix]
  exact factorDifferential_eq_changeOne m n v

/-- The differential of the complex is the sum of the matrices of the factors. -/
theorem edgeDifferential_eq_sum_matrixMap (m : LinkMarking X) :
    (m.edgeDifferential n).restrictScalars ℚ = ∑ r, matrixMap (edgeMatrix n) m r := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply]
  refine isNatural_edgeMatrix.eq_sum_matrixMap m ?_
  simp only [← eEntry_eq_edgeMatrix]
  exact edgeDifferential_eq_changeOne m n v

/-- Lists of related elements are the two sides of a list of pairs. -/
theorem exists_list_pairs {V W : Type} {R : V → W → Prop} {l : List V} {l' : List W}
    (h : List.Forall₂ R l l') :
    ∃ L : List {z : V × W // R z.1 z.2}, l = L.map (·.1.1) ∧ l' = L.map (·.1.2) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨L, rfl, rfl⟩ := ih
    exact ⟨⟨(_, _), h⟩ :: L, rfl, rfl⟩

open Classical in
/-- In the difference of two sums the terms at matched indices cancel. -/
theorem sum_sub_sum_of_matched {P P' M : Type} [Fintype P] [Fintype P'] [AddCommGroup M]
    (σ : P ≃. P') {F : P → M} {F' : P' → M} (h : ∀ r r', r' ∈ σ r → F' r' = F r) :
    ∑ r', F' r' - ∑ r, F r =
      ∑ r' with σ.symm r' = none, F' r' - ∑ r with σ r = none, F r := by
  have key : ∑ r with ¬σ r = none, F r = ∑ r' with ¬σ.symm r' = none, F' r' := by
    refine Finset.sum_bij
      (fun r hr => (σ r).get (Option.isSome_iff_ne_none.2 (Finset.mem_filter.1 hr).2))
      (fun r hr => ?_) (fun r _ s _ e => σ.inj (Option.get_mem _) (e.symm ▸ Option.get_mem _))
      (fun r' hr' => ?_) fun r _ => (h r _ (Option.get_mem _)).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.ne_none_iff_exists'.2
        ⟨r, σ.mem_iff_mem.2 (Option.get_mem _)⟩⟩
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hr').2
      have hr := σ.mem_iff_mem.1 hr
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.ne_none_iff_exists'.2 ⟨r', hr⟩⟩,
        Option.get_of_mem _ hr⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => σ r = none), key,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r' => σ.symm r' = none) F',
    add_sub_add_right_eq_sub]

namespace IsNatural

variable (hΦ : IsNatural Φ δ) {L : DiscMatching X Y} {p : ZMod 2} {h : ℤ}
  {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsOutsideLinear n p h f)

include hΦ hf

/-- A map that is linear over the outside passes the matrices of a matched factor. -/
theorem map_matrixMap {r : L.marking.Position} {r' : L.marking'.Position} (hr : r' ∈ L.positions r)
    (e : L.marking.kind r = L.marking'.kind r')
    (hm : List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (v : L.marking.Chain n) :
    f (matrixMap Φ L.marking r v) =
      paritySign (koszul δ (p, h)) • matrixMap Φ L.marking' r' (f v) := by
  obtain ⟨l, h₁, h₂⟩ := exists_list_pairs hm
  have hc : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (x y : FactorGen n k)
      (u : Fin 4 → MvPolynomial {z : _ × _ // z.2 ∈ L.marks z.1} ℚ),
      Φ k' u (e ▸ x) (e ▸ y) = Φ k u x y := by
    rintro k _ rfl x y u
    rfl
  rw [matrixMap_apply, matrixMap_apply, h₁, h₂, map_sum, Finset.smul_sum,
    ← (Equiv.cast (congrArg (FactorGen n) e)).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, Finset.smul_sum, ← (Equiv.cast (congrArg (FactorGen n) e)).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hΦ.apply_endValues_map, hΦ.apply_endValues_map, Equiv.cast_apply, Equiv.cast_apply,
    ← factorGen_cast e, ← factorGen_cast e, hc e, map_rename_smul (fun z v => hf.1 _ _ z.2 v),
    hf.2 _ _ hr e, ClosureDatum.koszul_bidegree_add]
  by_cases h₀ : Φ (L.marking.kind r) (endValues l) y x = 0
  · rw [h₀, map_zero, zero_smul, zero_smul, smul_zero]
  · rw [add_comm, hΦ.bidegree_add _ _ _ _ h₀, smul_comm]

open Classical in
/-- The commutator of a map that is linear over the outside with the matrices of all factors is that
with the matrices of the factors inside. -/
theorem comp_sub_comp
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) :
    (∑ r', matrixMap Φ L.marking' r') ∘ₗ f -
        paritySign (koszul δ (p, h)) • f ∘ₗ ∑ r, matrixMap Φ L.marking r =
      (∑ r' with L.positions.symm r' = none, matrixMap Φ L.marking' r') ∘ₗ f -
        paritySign (koszul δ (p, h)) •
          f ∘ₗ ∑ r with L.positions r = none, matrixMap Φ L.marking r := by
  refine LinearMap.ext fun v => ?_
  have key := sum_sub_sum_of_matched L.positions
    (F := fun r => paritySign (koszul δ (p, h)) • f (matrixMap Φ L.marking r v))
    (F' := fun r' => matrixMap Φ L.marking' r' (f v)) fun r r' hr => by
      rw [hΦ.map_matrixMap hf hr (hL r r' hr).1 (hL r r' hr).2, smul_smul, paritySign_mul_self,
        one_smul]
  simp only [← Finset.smul_sum, ← map_sum] at key
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply] using key

end IsNatural

/-- When all crossings lie outside, a map linear over the outside commutes with the differentials of
the complexes. -/
theorem map_edgeDifferential (L : DiscMatching X Y)
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (h : ∀ c, L.positions (.inl c) ≠ none) (h' : ∀ c, L.positions.symm (.inl c) ≠ none) {p : ZMod 2}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsOutsideLinear n p 0 f)
    (v : L.marking.Chain n) :
    L.marking'.edgeDifferential n (f v) = f (L.marking.edgeDifferential n v) := by
  classical
  have h₀ : ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking Z) (s : Finset m.Position),
      (∀ c, Sum.inl c ∉ s) → ∑ r ∈ s, matrixMap (edgeMatrix n) m r = 0 := by
    refine fun m s hs => Finset.sum_eq_zero fun r hr => LinearMap.ext fun v => ?_
    rw [matrixMap_apply]
    rcases r with c | r | r
    · exact absurd hr (hs c)
    all_goals exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => zero_smul _ _
  have key := isNatural_edgeMatrix.comp_sub_comp hf hL
  rw [h₀ _ _ fun c hc => h c (Finset.mem_filter.1 hc).2,
    h₀ _ _ fun c hc => h' c (Finset.mem_filter.1 hc).2, ← edgeDifferential_eq_sum_matrixMap,
    ← edgeDifferential_eq_sum_matrixMap] at key
  have h₁ : paritySign (koszul (0, 1) (p, ((0 : ℤ) : ZMod 2))) = 1 := by simp [koszul, paritySign]
  rw [h₁, one_smul, one_smul, LinearMap.zero_comp, LinearMap.comp_zero] at key
  exact sub_eq_zero.1 ((LinearMap.congr_fun key v).trans (sub_zero _))

end FurtherTheorems.TangleCobordism
