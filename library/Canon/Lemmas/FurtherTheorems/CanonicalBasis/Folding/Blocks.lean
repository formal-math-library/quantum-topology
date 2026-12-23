import Canon.Lemmas.QuantumGroup.Positivity.Operators.DemazureBlock
import Mathlib.Data.Real.Basic

/-!
# Polynomials over those symmetric in rotated blocks of variables

For disjoint blocks of variables that a permutation of the variables rotates in cycles, the
polynomials have a finite homogeneous basis over those symmetric in every block that is permuted as
well. The degrees of the basis, and those of the members that do not change, are counted by
products.

* `QuantumGroup.PositivityRoute.IsSymmetricBasis`: bases over polynomials with given symmetries.
* `QuantumGroup.PositivityRoute.IsSymmetricBasis.exists_pi`: products over disjoint blocks.
* `QuantumGroup.PositivityRoute.exists_rotated_basis`: blocks rotated in cycles.
-/

open MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {σ : Type*} [DecidableEq σ] {R : Type*} [CommRing R]

/-- A polynomial fixed by the exchanges outside a set of variables is fixed by every permutation
that fixes the variables of the set. -/
theorem rename_eq_of_rename_swap {p : MvPolynomial σ R} {B : Set σ}
    (hp : ∀ x ∉ B, ∀ y ∉ B, rename (Equiv.swap x y) p = p) {τ : Equiv.Perm σ}
    (hτ : ∀ x ∈ B, τ x = x) : rename τ p = p := by
  induction h : (p.vars.filter fun x => τ x ≠ x).card using Nat.strong_induction_on
    generalizing τ with
  | _ n ih =>
    by_cases h0 : ∀ x ∈ p.vars, τ x = x
    · conv_rhs => rw [← rename_id_apply p]
      exact MvPolynomial.hom_congr_vars (by ext; simp) (fun i hi _ => by simp [h0 i hi]) rfl
    · push Not at h0
      obtain ⟨x, hx, hne⟩ := h0
      have hxB : x ∉ B := fun h => hne (hτ x h)
      have hyB : τ x ∉ B := fun h => hne (τ.injective (hτ _ h))
      have h1 : ∀ z, τ z = z → (Equiv.swap x (τ x) * τ) z = z := fun z hz => by
        rw [Equiv.Perm.mul_apply, hz, Equiv.swap_apply_of_ne_of_ne]
        · rintro rfl; exact hne hz
        · rintro rfl; exact hne (τ.injective hz)
      have h2 : rename (Equiv.swap x (τ x) * τ) p = p := by
        refine ih _ ?_ (fun z hz => h1 z (hτ z hz)) rfl
        rw [← h]
        refine Finset.card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, fun hz' => hz.2 (h1 z hz')⟩
        · exact (Finset.mem_filter.1 (hh (Finset.mem_filter.2 ⟨hx, hne⟩))).2 (by simp)
      have h3 : rename τ p = rename (Equiv.swap x (τ x)) (rename (Equiv.swap x (τ x) * τ) p) := by
        rw [rename_rename, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self_mul]
      rw [h3, h2, hp x hxB _ hyB]

/-- The polynomials fixed by some exchanges of variables. -/
def exchangeFixed (R : Type*) [CommRing R] (E : Set (σ × σ)) : Set (MvPolynomial σ R) :=
  {p | ∀ z ∈ E, rename (Equiv.swap z.1 z.2) p = p}

/-- A permutation of the variables that permutes the exchanges keeps the polynomials they fix. -/
theorem rename_mem_exchangeFixed {E : Set (σ × σ)} {τ : Equiv.Perm σ}
    (hτ : ∀ z ∈ E, (τ⁻¹ z.1, τ⁻¹ z.2) ∈ E) {p : MvPolynomial σ R} (hp : p ∈ exchangeFixed R E) :
    rename τ p ∈ exchangeFixed R E := fun z hz => by
  rw [rename_rename, ← Equiv.Perm.coe_mul, Equiv.swap_mul_eq_mul_swap, Equiv.Perm.coe_mul,
    ← rename_rename, hp _ (hτ z hz)]

/-- A homogeneous basis `U` of the polynomials, of degrees `e` and with coordinates `c`, over those
fixed by the exchanges in `E`. The exchanges of variables outside `V` fix the basis. -/
structure IsSymmetricBasis (E : Set (σ × σ)) (V : Set σ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → MvPolynomial σ R) (e : ι → ℕ) (c : ι → Module.End R (MvPolynomial σ R)) :
    Prop where
  sum_mul (f : MvPolynomial σ R) : ∑ j, U j * c j f = f
  coord_basis (i j : ι) : c i (U j) = if i = j then 1 else 0
  coord_mem (j : ι) (f : MvPolynomial σ R) : c j f ∈ exchangeFixed R E
  coord_mul (j : ι) {p : MvPolynomial σ R} (hp : p ∈ exchangeFixed R E) (f : MvPolynomial σ R) :
    c j (p * f) = p * c j f
  rename_swap (j : ι) {x y : σ} (hx : x ∉ V) (hy : y ∉ V) : rename (Equiv.swap x y) (U j) = U j
  homogeneous (j : ι) : IsWeightedHomogeneous (1 : σ → ℤ) (U j) (e j)
  coord_homogeneous (j : ι) {f : MvPolynomial σ R} {m : ℤ}
    (hf : IsWeightedHomogeneous (1 : σ → ℤ) f m) :
    IsWeightedHomogeneous (1 : σ → ℤ) (c j f) (m - e j)

namespace IsSymmetricBasis

variable {E E' : Set (σ × σ)} {V V' : Set σ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {U : ι → MvPolynomial σ R} {e : ι → ℕ}
  {c : ι → Module.End R (MvPolynomial σ R)} {U' : ι' → MvPolynomial σ R} {e' : ι' → ℕ}
  {c' : ι' → Module.End R (MvPolynomial σ R)}

/-- The coordinates are unique. -/
theorem coord_sum (h : IsSymmetricBasis E V U e c) {a : ι → MvPolynomial σ R}
    (ha : ∀ j, a j ∈ exchangeFixed R E) (i : ι) : c i (∑ j, U j * a j) = a i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [mul_comm, h.coord_mul i (ha i), h.coord_basis, if_pos rfl, mul_one]
  · intro j _ hj
    rw [mul_comm, h.coord_mul i (ha j), h.coord_basis, if_neg hj.symm, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- A permutation of the variables that permutes the basis and keeps the fixed polynomials permutes
the coordinates. -/
theorem rename_coord (h : IsSymmetricBasis E V U e c) {τ : Equiv.Perm σ} {κ : Equiv.Perm ι}
    (hU : ∀ j, rename τ (U j) = U (κ j)) (hE : ∀ z ∈ E, (τ⁻¹ z.1, τ⁻¹ z.2) ∈ E) (j : ι)
    (f : MvPolynomial σ R) : rename τ (c j f) = c (κ j) (rename τ f) := by
  have h1 : rename τ f = ∑ i, U i * rename τ (c (κ.symm i) f) := by
    conv_lhs => rw [← h.sum_mul f, map_sum]
    conv_rhs => rw [← Equiv.sum_comp κ]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hU, Equiv.symm_apply_apply]
  rw [h1, h.coord_sum (fun i => rename_mem_exchangeFixed hE (h.coord_mem _ f)),
    Equiv.symm_apply_apply]

/-- A basis may be numbered anew. -/
theorem reindex (h : IsSymmetricBasis E V U e c) (φ : ι' ≃ ι) :
    IsSymmetricBasis E V (U ∘ φ) (e ∘ φ) (c ∘ φ) where
  sum_mul f := (Equiv.sum_comp φ fun j => U j * c j f).trans (h.sum_mul f)
  coord_basis i j := (h.coord_basis _ _).trans (by simp)
  coord_mem j := h.coord_mem _
  coord_mul j := h.coord_mul _
  rename_swap j := h.rename_swap _
  homogeneous j := h.homogeneous _
  coord_homogeneous j := h.coord_homogeneous _

/-- **Products of bases for disjoint sets of variables.** -/
theorem prod (h : IsSymmetricBasis E V U e c) (h' : IsSymmetricBasis E' V' U' e' c')
    (hE : E ⊆ V ×ˢ V) (hE' : E' ⊆ V' ×ˢ V') (hV : Disjoint V V') :
    IsSymmetricBasis (E ∪ E') (V ∪ V') (fun p : ι × ι' => U p.1 * U' p.2)
      (fun p => e p.1 + e' p.2) (fun p => c p.1 * c' p.2) := by
  have hU : ∀ i, U i ∈ exchangeFixed R E' := fun i z hz =>
    h.rename_swap i (hV.notMem_of_mem_right (hE' hz).1) (hV.notMem_of_mem_right (hE' hz).2)
  have hc : ∀ i, ∀ f ∈ exchangeFixed R E', c i f ∈ exchangeFixed R E' := fun i f hf z hz => by
    rw [h.rename_coord (κ := 1) (fun j => hU j z hz), hf z hz, Equiv.Perm.one_apply]
    intro y hy
    have h1 : ∀ x ∈ V, (Equiv.swap z.1 z.2)⁻¹ x = x := fun x hx => by
      rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne]
      · rintro rfl; exact hV.notMem_of_mem_right (hE' hz).1 hx
      · rintro rfl; exact hV.notMem_of_mem_right (hE' hz).2 hx
    rwa [h1 _ (hE hy).1, h1 _ (hE hy).2]
  exact {
    sum_mul f := by
      simp only [Fintype.sum_prod_type, Module.End.mul_apply]
      rw [Finset.sum_comm]
      conv_rhs => rw [← h'.sum_mul f]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← h.sum_mul (c' j f), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    coord_basis := by
      rintro ⟨i, j⟩ ⟨i', j'⟩
      simp only [Module.End.mul_apply, Prod.mk.injEq]
      rw [h'.coord_mul j (hU i'), h'.coord_basis j j', mul_ite, mul_one, mul_zero, apply_ite (c i),
        map_zero, h.coord_basis i i']
      split_ifs <;> first | rfl | (exfalso; tauto)
    coord_mem := fun ⟨i, j⟩ f z hz => hz.elim (h.coord_mem i _ z) (hc i _ (h'.coord_mem j f) z)
    coord_mul := fun ⟨i, j⟩ p hp f => by
      simp only [Module.End.mul_apply]
      rw [h'.coord_mul j (fun z hz => hp z (Or.inr hz)),
        h.coord_mul i (fun z hz => hp z (Or.inl hz))]
    rename_swap := fun ⟨i, j⟩ x y hx hy => by
      rw [Set.mem_union, not_or] at hx hy
      rw [map_mul, h.rename_swap i hx.1 hy.1, h'.rename_swap j hx.2 hy.2]
    homogeneous := fun ⟨i, j⟩ => by simpa using (h.homogeneous i).mul (h'.homogeneous j)
    coord_homogeneous := fun ⟨i, j⟩ f m hf => by
      have := h.coord_homogeneous i (h'.coord_homogeneous j hf)
      rw [Module.End.mul_apply]
      convert this using 1
      push_cast; ring }

/-- **A basis moves along a permutation of the variables.** -/
theorem map (h : IsSymmetricBasis E V U e c) (τ : Equiv.Perm σ) :
    IsSymmetricBasis (Prod.map τ τ '' E) (τ '' V) (fun j => rename τ (U j)) e
      (fun j => (rename τ).toLinearMap ∘ₗ c j ∘ₗ (rename τ.symm).toLinearMap) := by
  have h1 : ∀ f : MvPolynomial σ R, rename τ (rename τ.symm f) = f := fun f => by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  have h2 : ∀ f : MvPolynomial σ R, rename τ.symm (rename τ f) = f := fun f => by
    rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
  have hw : ∀ (τ : Equiv.Perm σ) {f : MvPolynomial σ R} {m : ℤ},
      IsWeightedHomogeneous (1 : σ → ℤ) f m → IsWeightedHomogeneous (1 : σ → ℤ) (rename τ f) m := by
    intro τ f m hf d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    rw [← hf hu, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index_inj τ.injective]
    rfl
  have h3 : ∀ (τ : Equiv.Perm σ) x y (f : MvPolynomial σ R),
      rename (Equiv.swap (τ x) (τ y)) (rename τ f) = rename τ (rename (Equiv.swap x y) f) :=
    fun τ x y f => by
      rw [rename_rename, rename_rename, ← Equiv.Perm.coe_mul, ← Equiv.Perm.coe_mul,
        ← Equiv.mul_swap_eq_swap_mul]
  exact {
    sum_mul f := by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_sum, h.sum_mul,
        h1]
    coord_basis i j := by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2, h.coord_basis]
      split_ifs <;> simp
    coord_mem j f := by
      rintro _ ⟨z, hz, rfl⟩
      change rename (Equiv.swap (τ z.1) (τ z.2)) (rename τ (c j (rename τ.symm f))) =
        rename τ (c j (rename τ.symm f))
      rw [h3, h.coord_mem j _ z hz]
    coord_mul j p hp f := by
      have hp' : rename τ.symm p ∈ exchangeFixed R E := fun z hz => by
        have h4 := h3 τ.symm (τ z.1) (τ z.2) p
        have h5 : rename (Equiv.swap (τ z.1) (τ z.2)) p = p := hp (τ z.1, τ z.2) ⟨z, hz, rfl⟩
        rwa [τ.symm_apply_apply, τ.symm_apply_apply, h5] at h4
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h.coord_mul j hp', h1]
    rename_swap j x y hx hy := by
      obtain ⟨x, rfl⟩ := τ.surjective x
      obtain ⟨y, rfl⟩ := τ.surjective y
      rw [h3, h.rename_swap j (fun h => hx ⟨x, h, rfl⟩) (fun h => hy ⟨y, h, rfl⟩)]
    homogeneous j := hw τ (h.homogeneous j)
    coord_homogeneous j f m hf := hw τ (h.coord_homogeneous j (hw τ.symm hf)) }

/-- **Products over a finite family of disjoint sets of variables.** -/
theorem exists_pi {B : Type} [Fintype B] [DecidableEq B] {E : B → Set (σ × σ)} {V : B → Set σ}
    (hE : ∀ b, E b ⊆ V b ×ˢ V b) (hV : Pairwise (Function.onFun Disjoint V)) {I : B → Type}
    [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)] {U : ∀ b, I b → MvPolynomial σ R}
    {e : ∀ b, I b → ℕ} {c : ∀ b, I b → Module.End R (MvPolynomial σ R)}
    (h : ∀ b, IsSymmetricBasis (E b) (V b) (U b) (e b) (c b)) :
    ∃ c' : (∀ b, I b) → Module.End R (MvPolynomial σ R),
      IsSymmetricBasis (⋃ b, E b) (⋃ b, V b) (fun J => ∏ b, U b (J b)) (fun J => ∑ b, e b (J b))
        c' := by
  revert ‹DecidableEq B› E V hE hV I U e c h
  refine Fintype.induction_empty_option (P := fun B _ => ∀ [DecidableEq B] {E : B → Set (σ × σ)}
    {V : B → Set σ} (hE : ∀ b, E b ⊆ V b ×ˢ V b) (hV : Pairwise (Function.onFun Disjoint V))
    {I : B → Type} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)] {U : ∀ b, I b → MvPolynomial σ R}
    {e : ∀ b, I b → ℕ} {c : ∀ b, I b → Module.End R (MvPolynomial σ R)}
    (h : ∀ b, IsSymmetricBasis (E b) (V b) (U b) (e b) (c b)),
    ∃ c' : (∀ b, I b) → Module.End R (MvPolynomial σ R),
      IsSymmetricBasis (⋃ b, E b) (⋃ b, V b) (fun J => ∏ b, U b (J b))
        (fun J => ∑ b, e b (J b)) c') ?_ ?_ ?_ B
  · intro α β _ φ ih _ E V hE hV I _ _ U e c h
    classical
    let := Fintype.ofEquiv β φ.symm
    obtain ⟨c', hc'⟩ := ih (fun a => hE (φ a)) (fun a b hab => hV (φ.injective.ne hab))
      (fun a => h (φ a))
    have h1 := hc'.reindex (Equiv.piCongrLeft I φ).symm
    rw [φ.surjective.iUnion_comp, φ.surjective.iUnion_comp] at h1
    have h2 : (fun J : ∀ b, I b => ∏ b, U b (J b)) =
        (fun J => ∏ a, U (φ a) (J a)) ∘ (Equiv.piCongrLeft I φ).symm :=
      funext fun J => (Equiv.prod_comp φ fun b => U b (J b)).symm
    have h3 : (fun J : ∀ b, I b => ∑ b, e b (J b)) =
        (fun J => ∑ a, e (φ a) (J a)) ∘ (Equiv.piCongrLeft I φ).symm :=
      funext fun J => (Equiv.sum_comp φ fun b => e b (J b)).symm
    exact ⟨_, h2 ▸ h3 ▸ h1⟩
  · intro _ E V hE hV I _ _ U e c h
    exact ⟨fun _ => 1, {
      sum_mul f := by simp
      coord_basis i j := by simp [Subsingleton.elim i j]
      coord_mem j f z hz := by simp at hz
      coord_mul j p hp f := rfl
      rename_swap j x y hx hy := by simp
      homogeneous j := by simpa using isWeightedHomogeneous_one R (1 : σ → ℤ)
      coord_homogeneous j f m hf := by simpa using hf }⟩
  · intro α _ ih _ E V hE hV I _ _ U e c h
    classical
    obtain ⟨c', hc'⟩ := ih (fun a => hE (some a))
      (fun a b hab => hV ((Option.some_injective α).ne hab)) (fun a => h (some a))
    have hs := Set.subset_iUnion fun a => V (some a)
    have h1 := ((h none).prod hc' (hE none)
      (Set.iUnion_subset fun a => (hE (some a)).trans (Set.prod_mono (hs a) (hs a)))
      (Set.disjoint_iUnion_right.2 fun a => hV (Option.some_ne_none a).symm)).reindex
        Equiv.piOptionEquivProd
    rw [← Set.iUnion_option, ← Set.iUnion_option] at h1
    refine ⟨(fun p => c none p.1 * c' p.2) ∘ Equiv.piOptionEquivProd, ?_⟩
    convert h1 using 1
    · exact funext fun J => Fintype.prod_option _
    · exact funext fun J => Fintype.sum_option _

end IsSymmetricBasis

/-- The pairs of neighbouring variables of a block. -/
def blockEdges {n : ℕ} (g : Fin n ↪ σ) : Set (σ × σ) :=
  {z | ∃ (a : ℕ) (ha : a + 1 < n), z = (g ⟨a, by omega⟩, g ⟨a + 1, ha⟩)}

/-- The polynomials symmetric in a block are those fixed by the exchanges of neighbours. -/
theorem isBlockSymmetric_iff {n : ℕ} {g : Fin n ↪ σ} {p : MvPolynomial σ R} :
    IsBlockSymmetric g p ↔ p ∈ exchangeFixed R (blockEdges g) := by
  refine ⟨?_, fun h a ha => h (g ⟨a, by omega⟩, g ⟨a + 1, ha⟩) ⟨a, ha, rfl⟩⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact h a ha

omit [DecidableEq σ] in
/-- A permutation of the variables moves the neighbours in a block. -/
theorem map_blockEdges {n : ℕ} {g g' : Fin n ↪ σ} {τ : Equiv.Perm σ} (h : ∀ a, τ (g a) = g' a) :
    Prod.map τ τ '' blockEdges g = blockEdges g' := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, Prod.ext (h _) (h _)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Prod.ext (h _) (h _)⟩

/-- The basis over the polynomials symmetric in one block. -/
theorem exists_isSymmetricBasis {n : ℕ} (g : Fin n ↪ σ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → MvPolynomial σ R) (e : ι → ℕ)
      (c : ι → Module.End R (MvPolynomial σ R)),
      IsSymmetricBasis (blockEdges g) (Set.range g) U e c ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
  obtain ⟨ι, h, h', U, e, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_block_basis (k := R) g
  exact ⟨ι, h, h', U, e, c, ⟨h1, h2, fun j f => isBlockSymmetric_iff.1 (h3 j f),
    fun j p hp f => h4 j p f (isBlockSymmetric_iff.2 hp), fun j x y hx hy =>
      (h5 j x y (fun a ha => hx ⟨a, ha⟩) fun a ha => hy ⟨a, ha⟩).1, h6, fun j => h7 j _ _⟩, h8⟩

/-- The rotation takes a position that is not the last to the next one. -/
theorem finRotate_mk {n s : ℕ} (hs : s + 1 < n) :
    finRotate n ⟨s, by omega⟩ = ⟨s + 1, hs⟩ := by
  cases n with
  | zero => omega
  | succ n => exact finRotate_of_lt (by omega)

/-- The rotation takes the last position to the first one. -/
theorem finRotate_mk_last {n s : ℕ} (hs : s + 1 = n) :
    finRotate n ⟨s, by omega⟩ = ⟨0, by omega⟩ := by
  subst hs
  exact finRotate_last'

/-- **A basis over the polynomials symmetric in rotated blocks.** The blocks `g k s` are disjoint,
and the permutation `π` takes `g k s` to `g k (s + 1)`. -/
theorem exists_rotated_basis {σ K : Type} [DecidableEq σ] [Fintype K] {m d : K → ℕ}
    (hd : ∀ k, 0 < d k) (g : ∀ k, Fin (d k) → Fin (m k) ↪ σ)
    (hg : ∀ (x y : Σ k, Fin (d k)) a b, g x.1 x.2 a = g y.1 y.2 b → x = y) {π : Equiv.Perm σ}
    (hπ : ∀ k s a, π (g k s a) = g k (finRotate _ s) a) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → MvPolynomial σ ℝ) (e : ι → ℕ)
      (c : ι → Module.End ℝ (MvPolynomial σ ℝ)) (κ : Equiv.Perm ι),
      (∀ f, ∑ j, U j * c j f = f) ∧
      (∀ i j, c i (U j) = if i = j then 1 else 0) ∧
      (∀ j f k s, IsBlockSymmetric (g k s) (c j f)) ∧
      (∀ j p f, (∀ k s, IsBlockSymmetric (g k s) p) → c j (p * f) = p * c j f) ∧
      (∀ j, IsWeightedHomogeneous (1 : σ → ℤ) (U j) (e j)) ∧
      (∀ j f m, IsWeightedHomogeneous (1 : σ → ℤ) f m →
        IsWeightedHomogeneous (1 : σ → ℤ) (c j f) (m - e j)) ∧
      (∀ j, rename π (U j) = U (κ j)) ∧
      (∀ j f, rename π (c j f) = c (κ j) (rename π f)) ∧
      (∀ (S : Type) [CommSemiring S] (q : S), ∑ j, q ^ e j =
        ∏ k, (∏ a ∈ Finset.range (m k), ∑ t ∈ Finset.range (a + 1), q ^ t) ^ d k) ∧
      ∀ (S : Type) [CommSemiring S] (q : S), ∑ j with κ j = j, q ^ e j =
        ∏ k, ∏ a ∈ Finset.range (m k), ∑ t ∈ Finset.range (a + 1), q ^ (d k * t) := by
  classical
  have hpow : ∀ k (s : ℕ) (hs : s < d k) a, (π ^ s) (g k ⟨0, hd k⟩ a) = g k ⟨s, hs⟩ a := by
    intro k s
    induction s with
    | zero => exact fun _ _ => rfl
    | succ s ih =>
      intro hs a
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hπ, finRotate_mk hs]
  have hper : ∀ k a, (π ^ d k) (g k ⟨0, hd k⟩ a) = g k ⟨0, hd k⟩ a := fun k a => by
    have h1 : π ^ d k = π * π ^ (d k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (hd k)]
    rw [h1, Equiv.Perm.mul_apply, hpow k _ (Nat.sub_lt (hd k) one_pos), hπ,
      finRotate_mk_last (Nat.sub_add_cancel (hd k))]
  choose I hI hI' U e c h hq using fun k => exists_isSymmetricBasis (R := ℝ) (g k ⟨0, hd k⟩)
  let B := Σ k, Fin (d k)
  have hb : ∀ x : B, ∃ c', IsSymmetricBasis (blockEdges (g x.1 x.2)) (Set.range (g x.1 x.2))
      (fun j => rename ⇑(π ^ x.2.val) (U x.1 j)) (e x.1) c' := fun x => by
    have h1 := (h x.1).map (π ^ x.2.val)
    rw [map_blockEdges (hpow x.1 x.2.val x.2.isLt), ← Set.range_comp,
      show ⇑(π ^ x.2.val) ∘ ⇑(g x.1 ⟨0, hd x.1⟩) = g x.1 x.2 from
        funext (hpow x.1 x.2.val x.2.isLt)] at h1
    exact ⟨_, h1⟩
  choose c' hc' using hb
  have hE : ∀ x : B, blockEdges (g x.1 x.2) ⊆ Set.range (g x.1 x.2) ×ˢ Set.range (g x.1 x.2) := by
    rintro x _ ⟨a, ha, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hV : Pairwise (Function.onFun Disjoint fun x : B => Set.range (g x.1 x.2)) := by
    intro x y hxy
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hxy (hg x y a b hb.symm)
  obtain ⟨C, hC⟩ := IsSymmetricBasis.exists_pi hE hV hc'
  let κ : Equiv.Perm (∀ x : B, I x.1) :=
    { toFun J x := J ⟨x.1, (finRotate _).symm x.2⟩
      invFun J x := J ⟨x.1, finRotate _ x.2⟩
      left_inv J := funext fun x => by dsimp only; rw [Equiv.symm_apply_apply]
      right_inv J := funext fun x => by dsimp only; rw [Equiv.apply_symm_apply] }
  have hrot : ∀ k (s : Fin (d k)) j, rename π (rename ⇑(π ^ s.val) (U k j)) =
      rename ⇑(π ^ (finRotate _ s).val) (U k j) := by
    intro k s j
    rw [rename_rename, ← Equiv.Perm.coe_mul, ← pow_succ']
    rcases Nat.lt_or_ge (s.val + 1) (d k) with hs | hs
    · rw [show finRotate _ s = ⟨s.val + 1, hs⟩ from finRotate_mk hs]
    · have hs' : s.val + 1 = d k := by omega
      rw [show finRotate _ s = ⟨0, hd k⟩ from finRotate_mk_last hs', hs', pow_zero,
        Equiv.Perm.coe_one, rename_id_apply]
      refine rename_eq_of_rename_swap (fun x hx y hy => (h k).rename_swap j hx hy) ?_
      rintro _ ⟨a, rfl⟩
      exact hper k a
  have hU : ∀ J : ∀ x : B, I x.1, rename π (∏ x, rename ⇑(π ^ x.2.val) (U x.1 (J x))) =
      ∏ x, rename ⇑(π ^ x.2.val) (U x.1 (κ J x)) := by
    intro J
    conv_rhs => rw [← Equiv.prod_comp (Equiv.sigmaCongrRight fun k => finRotate (d k))]
    rw [map_prod]
    refine Finset.prod_congr rfl fun x _ => (hrot _ _ _).trans ?_
    exact congrArg (fun s => rename ⇑(π ^ (finRotate _ x.2).val) (U x.1 (J ⟨x.1, s⟩)))
      (Equiv.symm_apply_apply (finRotate (d x.1)) x.2).symm
  refine ⟨∀ x : B, I x.1, inferInstance, inferInstance, _, _, C, κ, hC.sum_mul, hC.coord_basis,
    fun j f k s => ?_, fun j p f hp => ?_, hC.homogeneous, fun j f m => hC.coord_homogeneous j, hU,
    hC.rename_coord hU ?_, fun S _ q => ?_, fun S _ q => ?_⟩
  · exact isBlockSymmetric_iff.2 fun z hz => hC.coord_mem j f z (Set.mem_iUnion.2 ⟨⟨k, s⟩, hz⟩)
  · refine hC.coord_mul j (fun z hz => ?_) f
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hz
    exact isBlockSymmetric_iff.1 (hp x.1 x.2) z hx
  · intro z hz
    obtain ⟨⟨k, s⟩, a, ha, rfl⟩ := Set.mem_iUnion.1 hz
    have h1 : ∀ a, π⁻¹ (g k s a) = g k ((finRotate _).symm s) a := fun a => by
      rw [Equiv.Perm.inv_eq_iff_eq, hπ, Equiv.apply_symm_apply]
    exact Set.mem_iUnion.2 ⟨⟨k, (finRotate _).symm s⟩, a, ha, Prod.ext (h1 _) (h1 _)⟩
  · simp only [← Finset.prod_pow_eq_pow_sum]
    have h1 := Finset.prod_univ_sum (fun x : B => Finset.univ) fun (x : B) j => q ^ e x.1 j
    rw [Fintype.piFinset_univ] at h1
    rw [← h1, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun k _ => by simp [hq k S q]
  · have h1 := Finset.prod_univ_sum (fun k : K => Finset.univ) fun k j => (q ^ d k) ^ e k j
    rw [Fintype.piFinset_univ] at h1
    have h2 : ∀ J, κ J = J → ∀ k (s : ℕ) (hs : s < d k), J ⟨k, ⟨s, hs⟩⟩ = J ⟨k, ⟨0, hd k⟩⟩ := by
      intro J hJ k s
      induction s with
      | zero => exact fun _ => rfl
      | succ s ih =>
        intro hs
        rw [← ih (by omega), ← (finRotate (d k)).symm_apply_eq.2 (finRotate_mk hs).symm]
        exact (congrFun hJ ⟨k, ⟨s + 1, hs⟩⟩).symm
    have h3 : ∀ k, ∏ a ∈ Finset.range (m k), ∑ t ∈ Finset.range (a + 1), q ^ (d k * t) =
        ∑ j, (q ^ d k) ^ e k j := fun k => by simp only [hq k S (q ^ d k), pow_mul]
    rw [Finset.prod_congr rfl fun k _ => h3 k, h1]
    refine Finset.sum_nbij' (fun J k => J ⟨k, ⟨0, hd k⟩⟩) (fun i x => i x.1)
      (fun _ _ => Finset.mem_univ _) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (fun J hJ => ?_) (fun _ _ => rfl) fun J hJ => ?_
    · exact funext fun x => (h2 J (Finset.mem_filter.1 hJ).2 x.1 x.2.val x.2.isLt).symm
    · simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
      rw [Fintype.sum_sigma]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [Finset.sum_congr rfl fun s _ =>
        congrArg (e k) (h2 J (Finset.mem_filter.1 hJ).2 k s.val s.isLt)]
      simp

end QuantumGroup.PositivityRoute
