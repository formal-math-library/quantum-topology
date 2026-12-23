/-
Quasi-isomorphisms of A-infinity modules are homotopy equivalences.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.Invertible
import Canon.Lemmas.FurtherNotions.BorderedRows.Blocks

/-!
# Quasi-isomorphisms of A∞ modules

A strictly unital A∞ module whose differential has a contraction is contractible: the boundary of
the contraction is the identity up to terms with inputs, so it is invertible.  The mapping cone of
a morphism is a module, and a contraction of it contains an inverse of the morphism up to homotopy.
So a morphism is a homotopy equivalence as soon as the differential of its cone is contractible.
Nothing is assumed to be bounded.

## Main results

* `FurtherProofs.exists_boundary_eq_identity`: contractible modules.
* `FurtherProofs.isHomotopyEquivalent_of_cone`: quasi-isomorphisms are homotopy equivalences.
-/

namespace FurtherProofs

open BorderedFloer AInfinityModule FurtherNotions

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {M M' C : AInfinityModule D}

/-- In a module the terms of the algebra are the composites of the operations. -/
theorem algebraTerms_op (M : AInfinityModule D) :
    algebraTerms D M.op = splitSum M.op M.op := by
  funext as
  have h := M.relation as
  calc algebraTerms D M.op as
      = splitSum M.op M.op as + (splitSum M.op M.op as + algebraTerms D M.op as) := by
        rw [← add_assoc, matrix_add_self, zero_add]
    _ = _ := by rw [h, add_zero]

/-- The boundary of a family without inputs. -/
theorem boundary_nilFamily (K : M.Gen → M'.Gen →₀ ZMod 2) :
    boundary M M' (nilFamily K) =
      splitSum (nilFamily K) M'.op + splitSum M.op (nilFamily K) := by
  funext as
  rw [boundary, algebraTerms_eq_zero D (nilFamily_of_ne_nil K), add_zero, Pi.add_apply]

/-- The boundary of a family without inputs is a morphism if its matrix respects the
idempotents. -/
theorem isMorphism_boundary_nilFamily {K : M.Gen → M'.Gen →₀ ZMod 2}
    (hK : ∀ x y, K x y ≠ 0 → M.idem x = M'.idem y) :
    IsMorphism M M' (boundary M M' (nilFamily K)) where
  balanced := by
    rw [boundary_nilFamily]
    exact ((isBalanced_nilFamily hK).splitSum M'.balanced).add_family D
      (M.balanced.splitSum (isBalanced_nilFamily hK))
  vanishesOnOne as h := by
    rw [boundary_nilFamily, Pi.add_apply, splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil K),
      splitSum_eq_mul_nil _ _ (nilFamily_of_ne_nil K)]
    match as, h with
    | [a], h =>
      rw [List.mem_singleton] at h
      rw [← h, M.op_one_eq, M'.op_one_eq, rowMul_rowOne, rowOne_rowMul, matrix_add_self]
    | a :: b :: t, h =>
      rw [M.op_one_mem _ (by simp) h, M'.op_one_mem _ (by simp) h, rowMul_zero,
        zero_rowMul, add_zero]
  boundary_eq_zero as := by
    have h0 : algebraTerms D (nilFamily K) = (0 : List A → M.Gen → M'.Gen →₀ ZMod 2) :=
      funext fun l => algebraTerms_eq_zero D (nilFamily_of_ne_nil K) l
    rw [boundary_nilFamily, boundary_add]
    simp only [boundary, algebraTerms_splitSum, algebraTerms_op, h0, splitSum_assoc,
      splitSum_zero_left, splitSum_zero_right, zero_add, add_zero]
    have h₁ := matrix_add_self (splitSum (nilFamily K) (splitSum M'.op M'.op) as)
    have h₂ := matrix_add_self (splitSum M.op (splitSum M.op (nilFamily K)) as)
    have h₃ := matrix_add_self (splitSum M.op (splitSum (nilFamily K) M'.op) as)
    calc _ = (splitSum (nilFamily K) (splitSum M'.op M'.op) as +
          splitSum (nilFamily K) (splitSum M'.op M'.op) as) +
          (splitSum M.op (splitSum M.op (nilFamily K)) as +
            splitSum M.op (splitSum M.op (nilFamily K)) as) +
          (splitSum M.op (splitSum (nilFamily K) M'.op) as +
            splitSum M.op (splitSum (nilFamily K) M'.op) as) := by abel
      _ = 0 := by rw [h₁, h₂, h₃, add_zero, add_zero]

/-- **Strict inverses.** A morphism from a module to itself that is the identity without inputs has
a right inverse that is a morphism. -/
theorem exists_rightInverse {U : List A → C.Gen → C.Gen →₀ ZMod 2} (hU : IsMorphism C C U)
    (h : U [] = rowOne) : ∃ V, IsMorphism C C V ∧ splitSum U V = identity C := by
  have hid : identity C = nilFamily rowOne := by
    funext as
    cases as <;> rfl
  have h1 : ∀ x y, (rowOne x : C.Gen →₀ ZMod 2) y ≠ 0 → C.idem x = C.idem y :=
    fun x y hxy => by
      by_contra e
      exact hxy (Finsupp.single_eq_of_ne fun E => e (congrArg _ E.symm))
  obtain ⟨V, hVb, hVv, hV₀, hUV⟩ := exists_rightInverse_family hU.balanced hU.vanishesOnOne
    (m := rowOne) h1 (by rw [h, rowMul_rowOne])
  obtain ⟨W, -, -, -, hVW⟩ := exists_rightInverse_family hVb hVv (m := rowOne) h1
    (by rw [hV₀, rowMul_rowOne])
  have hUV' : splitSum U V = identity C := by rw [hid]; exact funext hUV
  have hVW' : splitSum V W = identity C := by rw [hid]; exact funext hVW
  have hWU : W = U := funext fun as => by
    calc W as = splitSum (splitSum U V) W as := by rw [hUV', identity_composite]
      _ = splitSum U (splitSum V W) as := splitSum_assoc _ _ _ as
      _ = U as := by rw [hVW', composite_identity]
  refine ⟨V, ⟨hVb, hVv, fun as => ?_⟩, hUV'⟩
  have h0 : splitSum U (boundary C C V) = 0 := funext fun l => by
    have := boundary_composite U V (M := C) (M' := C) (M'' := C) l
    rw [show composite U V = identity C from hUV', (isMorphism_identity C).boundary_eq_zero,
      show boundary C C U = 0 from funext hU.boundary_eq_zero] at this
    simpa [composite, splitSum_zero_left] using this.symm
  calc boundary C C V as = splitSum (splitSum V U) (boundary C C V) as := by
        rw [← hWU, hVW', identity_composite]
    _ = splitSum V (splitSum U (boundary C C V)) as := splitSum_assoc _ _ _ as
    _ = 0 := by rw [h0, splitSum_zero_right]

/-- **Contractible modules.** A module whose differential has a contraction is contractible. -/
theorem exists_boundary_eq_identity {K : C.Gen → C.Gen →₀ ZMod 2}
    (h : rowMul K (C.op []) + rowMul (C.op []) K = rowOne) :
    ∃ k, IsBalanced D C.idem C.idem k ∧ VanishesOnOne k ∧ boundary C C k = identity C := by
  let K' : C.Gen → C.Gen →₀ ZMod 2 := fun x => (K x).filter fun y => C.idem x = C.idem y
  have hK : ∀ x y, K' x y = if C.idem x = C.idem y then K x y else 0 := fun x y =>
    Finsupp.filter_apply ..
  have hK' : ∀ x y, K' x y ≠ 0 → C.idem x = C.idem y := fun x y hxy => by
    by_contra e
    exact hxy ((hK x y).trans (if_neg e))
  have h' : rowMul K' (C.op []) + rowMul (C.op []) K' = rowOne := by
    ext x z
    have h₁ : rowMul K' (C.op []) x z =
        if C.idem x = C.idem z then rowMul K (C.op []) x z else 0 := by
      have : ∀ y, K' x y * C.op [] y z =
          if C.idem x = C.idem z then K x y * C.op [] y z else 0 := fun y => by
        by_cases hy : C.op [] y z = 0
        · simp [hy]
        · simp [hK, C.balanced.nil y z hy, ite_mul]
      rw [rowMul_apply, rowMul_apply, Finsupp.sum_of_support_subset _
        (Finsupp.support_filter (fun y => C.idem x = C.idem y) (K x) ▸ Finset.filter_subset _ _) _
        fun _ _ => zero_mul _, Finsupp.sum]
      simp only [this]
      split_ifs <;> simp
    have h₂ : rowMul (C.op []) K' x z =
        if C.idem x = C.idem z then rowMul (C.op []) K x z else 0 := by
      have : ∀ y, C.op [] x y * K' y z =
          if C.idem x = C.idem z then C.op [] x y * K y z else 0 := fun y => by
        by_cases hy : C.op [] x y = 0
        · simp [hy]
        · simp [hK, C.balanced.nil x y hy, mul_ite]
      rw [rowMul_apply, rowMul_apply, Finsupp.sum, Finsupp.sum]
      simp only [this]
      split_ifs <;> simp
    rw [Pi.add_apply, Finsupp.add_apply, h₁, h₂]
    split_ifs with e
    · rw [← Finsupp.add_apply, ← Pi.add_apply, h]
    · rw [add_zero, rowOne, Finsupp.single_eq_of_ne fun E => e (congrArg _ E.symm)]
  have hU := isMorphism_boundary_nilFamily hK'
  obtain ⟨V, hV, hUV⟩ := exists_rightInverse hU (by
    rw [boundary_nilFamily, Pi.add_apply, splitSum_nil, splitSum_nil]
    exact h')
  refine ⟨splitSum (nilFamily K') V, (isBalanced_nilFamily hK').splitSum hV.balanced,
    VanishesOnOne.splitSum (fun as ha => nilFamily_of_ne_nil K' as (List.ne_nil_of_mem ha))
      hV.vanishesOnOne, funext fun as => ?_⟩
  have := boundary_composite (nilFamily K') V (M := C) (M' := C) (M'' := C) as
  rw [show boundary C C V = 0 from funext hV.boundary_eq_zero] at this
  simp only [composite, splitSum_zero_right, add_zero, hUV] at this
  exact this

section Blocks

variable {G₁ G₂ G₁' G₂' G₁'' G₂'' : Type*}

omit [Algebra (ZMod 2) A] [Ring A] in
/-- Products of families of maps in blocks. -/
theorem splitSum_rowBlocks (a : List A → G₁ → G₁' →₀ ZMod 2)
    (b : List A → G₁ → G₂' →₀ ZMod 2) (c : List A → G₂ → G₁' →₀ ZMod 2)
    (d : List A → G₂ → G₂' →₀ ZMod 2) (a' : List A → G₁' → G₁'' →₀ ZMod 2)
    (b' : List A → G₁' → G₂'' →₀ ZMod 2) (c' : List A → G₂' → G₁'' →₀ ZMod 2)
    (d' : List A → G₂' → G₂'' →₀ ZMod 2) (as : List A) :
    splitSum (fun l => rowBlocks (a l) (b l) (c l) (d l))
        (fun l => rowBlocks (a' l) (b' l) (c' l) (d' l)) as =
      rowBlocks (splitSum a a' as + splitSum b c' as) (splitSum a b' as + splitSum b d' as)
        (splitSum c a' as + splitSum d c' as) (splitSum c b' as + splitSum d d' as) := by
  simp only [splitSum_eq_sum, rowBlocks_rowMul]
  induction Finset.range (as.length + 1) using Finset.induction_on with
  | empty => simp [rowBlocks_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih, rowBlocks_add]
    congr 1 <;> abel

/-- The terms of the algebra for families of maps in blocks. -/
theorem algebraTerms_rowBlocks (a : List A → G₁ → G₁' →₀ ZMod 2)
    (b : List A → G₁ → G₂' →₀ ZMod 2) (c : List A → G₂ → G₁' →₀ ZMod 2)
    (d : List A → G₂ → G₂' →₀ ZMod 2) (as : List A) :
    algebraTerms D (fun l => rowBlocks (a l) (b l) (c l) (d l)) as =
      rowBlocks (algebraTerms D a as) (algebraTerms D b as) (algebraTerms D c as)
        (algebraTerms D d as) := by
  have key : ∀ {ι : Type} (s : Finset ι) (p : ι → List A),
      ∑ i ∈ s, rowBlocks (a (p i)) (b (p i)) (c (p i)) (d (p i)) =
        rowBlocks (∑ i ∈ s, a (p i)) (∑ i ∈ s, b (p i)) (∑ i ∈ s, c (p i))
          (∑ i ∈ s, d (p i)) := by
    intro ι s p
    classical
    induction s using Finset.induction_on with
    | empty => simp [rowBlocks_zero]
    | insert j s hj ih => simp only [Finset.sum_insert hj, ih, rowBlocks_add]
  simp only [algebraTerms, key, rowBlocks_add]

/-- A family of maps in blocks is balanced if its blocks are. -/
theorem isBalanced_rowBlocks {p₁ : G₁ → I} {p₂ : G₂ → I} {q₁ : G₁' → I} {q₂ : G₂' → I}
    {a : List A → G₁ → G₁' →₀ ZMod 2} {b : List A → G₁ → G₂' →₀ ZMod 2}
    {c : List A → G₂ → G₁' →₀ ZMod 2} {d : List A → G₂ → G₂' →₀ ZMod 2}
    (ha : IsBalanced D p₁ q₁ a) (hb : IsBalanced D p₁ q₂ b) (hc : IsBalanced D p₂ q₁ c)
    (hd : IsBalanced D p₂ q₂ d) :
    IsBalanced D (Sum.elim p₁ p₂) (Sum.elim q₁ q₂)
      fun as => rowBlocks (a as) (b as) (c as) (d as) where
  add pre x y post := by rw [ha.add, hb.add, hc.add, hd.add, rowBlocks_add]
  middle pre x i y post := by rw [ha.middle, hb.middle, hc.middle, hd.middle]
  head i x post r s := by
    rcases r with r | r <;> rcases s with s | s
    exacts [ha.head i x post r s, hb.head i x post r s, hc.head i x post r s, hd.head i x post r s]
  tail pre x i r s := by
    rcases r with r | r <;> rcases s with s | s
    exacts [ha.tail pre x i r s, hb.tail pre x i r s, hc.tail pre x i r s, hd.tail pre x i r s]
  nil r s h := by
    rcases r with r | r <;> rcases s with s | s
    exacts [ha.nil r s h, hb.nil r s h, hc.nil r s h, hd.nil r s h]

/-- The part of a balanced family between chosen generators is balanced. -/
theorem isBalanced_of_entries {p : G₁ → I} {q : G₁' → I} {f : List A → G₁ → G₁' →₀ ZMod 2}
    (hf : IsBalanced D p q f) (r : G₂ → G₁) (s : G₂' → G₁') {g : List A → G₂ → G₂' →₀ ZMod 2}
    (h : ∀ as x y, g as x y = f as (r x) (s y)) : IsBalanced D (p ∘ r) (q ∘ s) g where
  add pre x y post := by
    ext a b
    simp only [h, hf.add, Pi.add_apply, Finsupp.add_apply]
  middle pre x i y post := by
    ext a b
    rw [h, h, hf.middle]
  head i x post a b := by
    rw [h, h]
    exact hf.head i x post (r a) (s b)
  tail pre x i a b := by
    rw [h, h]
    exact hf.tail pre x i (r a) (s b)
  nil a b hab := hf.nil (r a) (s b) (h [] a b ▸ hab)

end Blocks

/-- The mapping cone of a morphism. -/
noncomputable def cone {f : List A → M.Gen → M'.Gen →₀ ZMod 2} (hf : IsMorphism M M' f) :
    AInfinityModule D where
  Gen := M.Gen ⊕ M'.Gen
  idem := Sum.elim M.idem M'.idem
  op as := rowBlocks (M.op as) (f as) ((0 : List A → M'.Gen → M.Gen →₀ ZMod 2) as) (M'.op as)
  balanced := isBalanced_rowBlocks M.balanced hf.balanced (isBalanced_zero D _ _) M'.balanced
  op_one := congrFun <| by
    rw [M.op_one_eq, M'.op_one_eq, hf.vanishesOnOne _ (by simp), Pi.zero_apply, rowBlocks_one]
    rfl
  op_one_mem as h h1 := by
    rw [M.op_one_mem as h h1, M'.op_one_mem as h h1, hf.vanishesOnOne as h1, Pi.zero_apply,
      rowBlocks_zero]
  relation as := by
    have h0 : algebraTerms D (0 : List A → M'.Gen → M.Gen →₀ ZMod 2) as = 0 := by
      simp [algebraTerms]
    have h := hf.boundary_eq_zero as
    rw [boundary, add_comm (splitSum f M'.op as)] at h
    rw [splitSum_rowBlocks, algebraTerms_rowBlocks, rowBlocks_add, splitSum_zero_left,
      splitSum_zero_left, splitSum_zero_right, splitSum_zero_right, h0, add_zero, add_zero,
      add_zero, zero_add, M.relation, M'.relation, h, rowBlocks_zero]

/-- The boundary of a family of maps of the mapping cone. -/
theorem boundary_cone {f : List A → M.Gen → M'.Gen →₀ ZMod 2} (hf : IsMorphism M M' f)
    (a : List A → M.Gen → M.Gen →₀ ZMod 2) (b : List A → M.Gen → M'.Gen →₀ ZMod 2)
    (g : List A → M'.Gen → M.Gen →₀ ZMod 2) (c : List A → M'.Gen → M'.Gen →₀ ZMod 2)
    (as : List A) :
    boundary (cone hf) (cone hf) (fun as => rowBlocks (a as) (b as) (g as) (c as)) as =
      rowBlocks (boundary M M a as + splitSum f g as)
        (splitSum a f as + boundary M M' b as + splitSum f c as)
        (boundary M' M g as) (boundary M' M' c as + splitSum g f as) := by
  have h : ∀ k : List A → M.Gen ⊕ M'.Gen → M.Gen ⊕ M'.Gen →₀ ZMod 2,
      boundary (cone hf) (cone hf) k as =
        splitSum k (fun as => rowBlocks (M.op as) (f as)
            ((0 : List A → M'.Gen → M.Gen →₀ ZMod 2) as) (M'.op as)) as +
          splitSum (fun as => rowBlocks (M.op as) (f as)
            ((0 : List A → M'.Gen → M.Gen →₀ ZMod 2) as) (M'.op as)) k as +
          algebraTerms D k as := fun k => rfl
  rw [h, splitSum_rowBlocks, splitSum_rowBlocks, algebraTerms_rowBlocks, rowBlocks_add,
    rowBlocks_add, splitSum_zero_left, splitSum_zero_left, splitSum_zero_right,
    splitSum_zero_right]
  simp only [boundary]
  congr 1 <;> abel

/-- **Quasi-isomorphisms are homotopy equivalences.** A morphism is a homotopy equivalence if the
differential of its mapping cone has a contraction. -/
theorem isHomotopyEquivalent_of_cone {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : IsMorphism M M' f) {K : M.Gen ⊕ M'.Gen → M.Gen ⊕ M'.Gen →₀ ZMod 2}
    (h : rowMul K (rowBlocks (M.op []) (f []) 0 (M'.op [])) +
      rowMul (rowBlocks (M.op []) (f []) 0 (M'.op [])) K = rowOne) : M.IsHomotopyEquivalent M' := by
  obtain ⟨k, hb, hv, hk⟩ := exists_boundary_eq_identity (C := cone hf) (K := K) h
  choose a b g c e using fun as => exists_eq_rowBlocks (k as)
  obtain rfl : k = fun as => rowBlocks (a as) (b as) (g as) (c as) := funext e
  have hid : ∀ as, identity (cone hf) as = rowBlocks (identity M as) 0 0 (identity M' as) :=
    fun as => by
      cases as with
      | nil => exact rowBlocks_one.symm
      | cons a t => exact rowBlocks_zero.symm
  have hk' := fun as => rowBlocks_inj.1 ((boundary_cone hf a b g c as).symm.trans
    ((congrFun hk as).trans (hid as)))
  have hv' := fun as ha => rowBlocks_inj.1 ((hv as ha).trans rowBlocks_zero.symm)
  refine ⟨f, g, hf, ⟨isBalanced_of_entries hb Sum.inr Sum.inl fun _ _ _ => rfl, fun as ha => (hv' as ha).2.2.1,
    fun as => (hk' as).2.2.1⟩, ⟨a, isBalanced_of_entries hb Sum.inl Sum.inl fun _ _ _ => rfl,
    fun as ha => (hv' as ha).1, fun as => ?_⟩, ⟨c, isBalanced_of_entries hb Sum.inr Sum.inr fun _ _ _ => rfl,
    fun as ha => (hv' as ha).2.2.2, fun as => ?_⟩⟩
  · rw [← (hk' as).1, composite, sub_add_cancel_right]
    exact neg_eq_of_add_eq_zero_left (matrix_add_self _)
  · rw [← (hk' as).2.2.2, composite, sub_add_cancel_right]
    exact neg_eq_of_add_eq_zero_left (matrix_add_self _)

end FurtherProofs
