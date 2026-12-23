import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Weight

/-!
# The place of the base in the principal graphs of index four

If the principal graph of a subfactor of index `4` is one of the extended or infinite Dynkin
diagrams once the bases are forgotten, then it is this diagram as a pointed graph. The base of a
graph with an end is an end, and the ends of the diagrams of type `D`, of the one-sided path and of
`E₆` are exchanged by symmetries; in `E₇` and `E₈` the dimension vector excludes the ends of the
shorter arms; and the cycles and the two-sided path have rotations.

## Main results

* `FurtherTheorems.IndexFour.isomorphic_of_underlyingIsomorphic`: the place of the base.
* `FurtherTheorems.IndexFour.isMarkedDiagram_of_isPrincipalGraph`: the pointed principal graphs in
  index `4`.
-/

open PointedGraph Subfactor

namespace FurtherTheorems.IndexFour

section Graph

variable {V W : Type*} {Γ : PointedGraph V} {D : PointedGraph W}

/-- An end goes to an end under an isomorphism of the underlying graphs. -/
theorem IsEnd.map {v : V} (hv : IsEnd Γ v) (e : V ≃ W)
    (he : ∀ v w, D.adj (e v) (e w) = Γ.adj v w) : IsEnd D (e v) := by
  obtain ⟨w, h1, h0⟩ := hv
  refine ⟨e w, (he v w).trans h1, fun x hx => ?_⟩
  rw [← e.apply_symm_apply x, he]
  exact h0 _ fun h => hx (by rw [← h, e.apply_symm_apply])

/-- Two different neighbours of a vertex prevent it from being an end. -/
theorem IsEnd.eq_of_adj {v x y : V} (hv : IsEnd Γ v) (hx : Γ.adj v x ≠ 0) (hy : Γ.adj v y ≠ 0) :
    x = y := by
  obtain ⟨w, -, h0⟩ := hv
  have h : ∀ z, Γ.adj v z ≠ 0 → z = w := fun z hz => by
    by_contra hne
    exact hz (h0 z hne)
  rw [h x hx, h y hy]

/-- A single closed walk of length two starts at an end. -/
theorem IsEnd.walkCount_two (h : IsEnd Γ Γ.base) : Γ.walkCount 2 Γ.base = 1 := by
  obtain ⟨w, h1, h0⟩ := h
  rw [Γ.walkCount_succ_eq_sum 1 Γ.base {w} fun x hx => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact hx (h0 x hne), Finset.sum_singleton, walkCount_one, Γ.adj_comm, h1]

/-- An isomorphism of the underlying graphs and a symmetry that moves the image of the base to the
base give an isomorphism of pointed graphs. -/
theorem isomorphic_of_symmetry (e : V ≃ W) (he : ∀ v w, D.adj (e v) (e w) = Γ.adj v w)
    (h : ∃ σ : W ≃ W, σ (e Γ.base) = D.base ∧ ∀ v w, D.adj (σ v) (σ w) = D.adj v w) :
    Γ.Isomorphic D := by
  obtain ⟨σ, hσ, hadj⟩ := h
  exact ⟨e.trans σ, hσ, fun v w => by rw [Equiv.trans_apply, Equiv.trans_apply, hadj, he]⟩

/-- The number of edges between two vertices of a diagram given by a relation. -/
theorem adj_fromRel_eq (r : W → W → Prop) [DecidableRel (SimpleGraph.fromRel r).Adj] (b v w : W)
    {v' w' : W} (h : (v ≠ w ∧ (r v w ∨ r w v)) ↔ v' ≠ w' ∧ (r v' w' ∨ r w' v')) :
    (ofSimpleGraph (SimpleGraph.fromRel r) b).adj v w =
      (ofSimpleGraph (SimpleGraph.fromRel r) b).adj v' w' := by
  change (SimpleGraph.fromRel r).adjMatrix ℕ v w = (SimpleGraph.fromRel r).adjMatrix ℕ v' w'
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  exact if_congr (by rwa [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]) rfl rfl

/-- Two vertices of a diagram given by a relation are joined when the relation holds between
them. -/
theorem adj_fromRel_ne_zero (r : W → W → Prop) [DecidableRel (SimpleGraph.fromRel r).Adj]
    (b : W) {v w : W} (h : v ≠ w ∧ (r v w ∨ r w v)) :
    (ofSimpleGraph (SimpleGraph.fromRel r) b).adj v w ≠ 0 := by
  change (SimpleGraph.fromRel r).adjMatrix ℕ v w ≠ 0
  rw [SimpleGraph.adjMatrix_apply, if_pos ((SimpleGraph.fromRel_adj r v w).2 h)]
  exact one_ne_zero

end Graph

/-! ### Symmetries of the diagrams -/

/-- A rotation takes any vertex of the cycle to the base. -/
theorem exists_symmetry_affineDynkinA (n : ℕ) (x : Fin (n + 1)) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), σ x = (affineDynkinA n).base ∧
      ∀ v w, (affineDynkinA n).adj (σ v) (σ w) = (affineDynkinA n).adj v w := by
  refine ⟨Equiv.subRight x, sub_self x, fun v w => ?_⟩
  have h : ∀ a b : Fin (n + 1), b - x = a - x + 1 ↔ b = a + 1 := fun a b => by
    rw [sub_add_eq_add_sub, sub_left_inj]
  simp only [affineDynkinA, Equiv.subRight_apply, h]

/-- A shift takes any vertex of the two-sided path to the base. -/
theorem exists_symmetry_dynkinAInftyInfty (x : ℤ) :
    ∃ σ : ℤ ≃ ℤ, σ x = dynkinAInftyInfty.base ∧
      ∀ v w, dynkinAInftyInfty.adj (σ v) (σ w) = dynkinAInftyInfty.adj v w := by
  refine ⟨Equiv.subRight x, sub_self x, fun v w => ?_⟩
  refine adj_fromRel_eq _ _ _ _ ?_
  simp only [Equiv.subRight_apply]
  omega

/-- The only end of the one-sided path is its base. -/
theorem exists_symmetry_dynkinAInfty {x : ℕ} (hx : IsEnd dynkinAInfty x) :
    ∃ σ : ℕ ≃ ℕ, σ x = dynkinAInfty.base ∧
      ∀ v w, dynkinAInfty.adj (σ v) (σ w) = dynkinAInfty.adj v w := by
  obtain rfl | ⟨y, rfl⟩ : x = 0 ∨ ∃ y, x = y + 1 := by
    rcases x with _ | y
    exacts [.inl rfl, .inr ⟨y, rfl⟩]
  · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  · have h := hx.eq_of_adj (x := y) (y := y + 2) (adj_fromRel_ne_zero _ _ (by omega))
      (adj_fromRel_ne_zero _ _ (by omega))
    omega

/-- The two ends of the infinite diagram of type `D` are exchanged by a symmetry. -/
theorem exists_symmetry_dynkinDInfty {x : ℕ} (hx : IsEnd dynkinDInfty x) :
    ∃ σ : ℕ ≃ ℕ, σ x = dynkinDInfty.base ∧
      ∀ v w, dynkinDInfty.adj (σ v) (σ w) = dynkinDInfty.adj v w := by
  obtain rfl | rfl | ⟨y, rfl⟩ : x = 0 ∨ x = 1 ∨ ∃ y, x = y + 2 := by
    rcases x with _ | _ | y
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨y, rfl⟩)]
  · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  · refine ⟨Equiv.swap 0 1, Equiv.swap_apply_right _ _, fun v w => ?_⟩
    have h : ∀ v, (v = 0 ∧ Equiv.swap 0 1 v = 1) ∨ (v = 1 ∧ Equiv.swap 0 1 v = 0) ∨
        (2 ≤ v ∧ Equiv.swap 0 1 v = v) := fun v => by
      rcases v with _ | _ | v
      · exact .inl ⟨rfl, Equiv.swap_apply_left _ _⟩
      · exact .inr (.inl ⟨rfl, Equiv.swap_apply_right _ _⟩)
      · exact .inr (.inr ⟨by omega, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩)
    refine adj_fromRel_eq _ _ _ _ ?_
    have hv := h v
    have hw := h w
    omega
  · have h := hx.eq_of_adj (x := if y = 0 then 0 else y + 1) (y := y + 3)
      (adj_fromRel_ne_zero _ _ (by split_ifs <;> omega)) (adj_fromRel_ne_zero _ _ (by omega))
    split_ifs at h
    omega

/-- The pairs of neighbours in the extended diagram of type `D` with `n + 1` vertices. -/
def DRel (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 1 < n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (i = 1 ∧ j = n)

/-- An involution of the numbers up to `n` that keeps the neighbours is a symmetry of the extended
diagram of type `D`. -/
theorem exists_symmetry_of_involution {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i ≤ n, f i ≤ n)
    (hff : ∀ i ≤ n, f (f i) = i)
    (hrel : ∀ i ≤ n, ∀ j ≤ n, DRel n i j → f i ≠ f j ∧ (DRel n (f i) (f j) ∨ DRel n (f j) (f i))) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), (∀ v, (σ v).val = f v) ∧
      ∀ v w, (affineDynkinD n).adj (σ v) (σ w) = (affineDynkinD n).adj v w := by
  let g : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨f i, Nat.lt_succ_of_le (hf i (Nat.le_of_lt_succ i.isLt))⟩
  have hg : Function.Involutive g := fun i => Fin.ext (hff i (Nat.le_of_lt_succ i.isLt))
  have key : ∀ i ≤ n, ∀ j ≤ n, (i ≠ j ∧ (DRel n i j ∨ DRel n j i)) →
      f i ≠ f j ∧ (DRel n (f i) (f j) ∨ DRel n (f j) (f i)) := by
    rintro i hi j hj ⟨-, h | h⟩
    · exact hrel i hi j hj h
    · exact ⟨(hrel j hj i hi h).1.symm, (hrel j hj i hi h).2.symm⟩
  refine ⟨hg.toPerm, fun v => rfl, fun v w => adj_fromRel_eq _ _ _ _ ?_⟩
  have hv := Nat.le_of_lt_succ v.isLt
  have hw := Nat.le_of_lt_succ w.isLt
  simp only [Function.Involutive.coe_toPerm, ne_eq, Fin.ext_iff]
  refine ⟨fun h => ?_, key v hv w hw⟩
  have h' := key (f v) (hf v hv) (f w) (hf w hw) h
  rw [hff v hv, hff w hw] at h'
  exact h'

/-- The two ends of the extended diagram of type `D` next to the vertex `1` are exchanged by a
symmetry. -/
theorem exists_symmetry_affineDynkinD_swap {n : ℕ} (hn : 4 ≤ n) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), (∀ v : Fin (n + 1), v.val = n → (σ v).val = 0) ∧
      ∀ v w, (affineDynkinD n).adj (σ v) (σ w) = (affineDynkinD n).adj v w := by
  let f : ℕ → ℕ := fun i => if i = 0 then n else if i = n then 0 else i
  have hf : ∀ i, (i = 0 ∧ f i = n) ∨ (i = n ∧ f i = 0) ∨ (i ≠ 0 ∧ i ≠ n ∧ f i = i) := fun i => by
    simp only [f]; split_ifs <;> omega
  obtain ⟨σ, hσ, h⟩ := exists_symmetry_of_involution (n := n) f
    (fun i hi => by have := hf i; omega)
    (fun i hi => by have := hf i; have := hf (f i); omega)
    (fun i hi j hj h => by
      have hi := hf i
      have hj := hf j
      generalize f i = x at *
      generalize f j = y at *
      unfold DRel at *
      omega)
  exact ⟨σ, fun v hv => by rw [hσ]; have := hf v; omega, h⟩

/-- The extended diagram of type `D` has a symmetry that exchanges its two pairs of ends. -/
theorem exists_symmetry_affineDynkinD_flip {n : ℕ} (hn : 4 ≤ n) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), (∀ v : Fin (n + 1), (v.val + 2 = n → (σ v).val = 0) ∧
        (v.val + 1 = n → (σ v).val = n)) ∧
      ∀ v w, (affineDynkinD n).adj (σ v) (σ w) = (affineDynkinD n).adj v w := by
  let f : ℕ → ℕ := fun i => if i + 2 ≤ n then n - 2 - i else if i = n then n - 1 else n
  have hf : ∀ i ≤ n, (f i + i + 2 = n) ∨ (i = n ∧ f i + 1 = n) ∨ (i + 1 = n ∧ f i = n) :=
    fun i hi => by simp only [f]; split_ifs <;> omega
  have hf' : ∀ i ≤ n, f i ≤ n := fun i hi => by have := hf i hi; omega
  obtain ⟨σ, hσ, h⟩ := exists_symmetry_of_involution (n := n) f hf'
    (fun i hi => by have := hf i hi; have := hf (f i) (hf' i hi); omega)
    (fun i hi j hj h => by
      have hi := hf i hi
      have hj := hf j hj
      generalize f i = x at *
      generalize f j = y at *
      unfold DRel at *
      omega)
  refine ⟨σ, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, h⟩ <;>
  · rw [hσ]
    have := hf v (by omega)
    omega

/-- The ends of an extended diagram of type `D` are exchanged by symmetries. -/
theorem exists_symmetry_affineDynkinD {n : ℕ} (hn : 4 ≤ n) {x : Fin (n + 1)}
    (hx : IsEnd (affineDynkinD n) x) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), σ x = (affineDynkinD n).base ∧
      ∀ v w, (affineDynkinD n).adj (σ v) (σ w) = (affineDynkinD n).adj v w := by
  have hlt := x.isLt
  obtain ⟨σ, hσ, hadj⟩ := exists_symmetry_affineDynkinD_swap hn
  obtain ⟨τ, hτ, hadj'⟩ := exists_symmetry_affineDynkinD_flip hn
  by_cases h0 : x.val = 0
  · exact ⟨Equiv.refl _, Fin.ext h0, fun _ _ => rfl⟩
  by_cases h1 : x.val = n
  · exact ⟨σ, Fin.ext (hσ x h1), hadj⟩
  by_cases h2 : x.val + 2 = n
  · exact ⟨τ, Fin.ext ((hτ x).1 h2), hadj'⟩
  by_cases h3 : x.val + 1 = n
  · exact ⟨τ.trans σ, Fin.ext (hσ _ ((hτ x).2 h3)), fun v w => (hadj _ _).trans (hadj' v w)⟩
  · obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), y.val + 1 = x.val := ⟨⟨x.val - 1, by omega⟩, by
      change x.val - 1 + 1 = x.val
      omega⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin (n + 1), z.val = x.val + 1 := ⟨⟨x.val + 1, by omega⟩, rfl⟩
    have h := congrArg Fin.val (hx.eq_of_adj (x := y) (y := z)
      (adj_fromRel_ne_zero _ _ (by rw [ne_eq, Fin.ext_iff]; omega))
      (adj_fromRel_ne_zero _ _ (by rw [ne_eq, Fin.ext_iff]; omega)))
    omega

/-! ### Trees with three arms -/

/-- A weight on a tree with three arms, with the vertices numbered. -/
theorem IsWeight.threeArm {p q r : ℕ} {f : Fin (p + q + r + 1) → ℝ}
    (hf : IsWeight (threeArmTree p q r) f) :
    ∃ F : ℕ → ℝ, F 0 = 1 ∧ (∀ i < p + q + r + 1, 1 ≤ F i) ∧ ∀ i < p + q + r + 1,
      ∑ j ∈ Finset.range (p + q + r + 1), (if ArmRel p q i j then F j else 0) = 2 * F i := by
  have hF : ∀ v : Fin (p + q + r + 1), f v = f (Fin.ofNat _ v.val) := fun v => by
    rw [Fin.ofNat_val_eq_self]
  refine ⟨fun i => f (Fin.ofNat _ i), hf.base, fun i _ => hf.one_le _, fun i hi => ?_⟩
  have h := hf.eigen ⟨i, hi⟩ Finset.univ fun w _ => Finset.mem_univ w
  rw [hF ⟨i, hi⟩, ← Fin.sum_univ_eq_sum_range
    (fun j => if ArmRel p q i j then f (Fin.ofNat _ j) else 0)] at *
  rw [← h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [threeArmTree_adj, ← hF]
  split_ifs <;> simp

/-- The extended diagram `E₇` has no weight with the base at the end of the short arm. -/
theorem not_isWeight_one_three_three {f : Fin (1 + 3 + 3 + 1) → ℝ} :
    ¬ IsWeight (threeArmTree 1 3 3) f := by
  intro hf
  obtain ⟨F, h0, h1, h⟩ := hf.threeArm
  norm_num [Finset.sum_range_succ, ArmRel] at h
  have a0 := h 0 (by norm_num)
  have a2 := h 2 (by norm_num)
  have a3 := h 3 (by norm_num)
  have a4 := h 4 (by norm_num)
  norm_num at a0 a2 a3 a4
  have := h1 4 (by norm_num)
  linarith

/-- The extended diagram `E₈` has no weight with the base at the end of the arm of two edges. -/
theorem not_isWeight_two_five_one {f : Fin (2 + 5 + 1 + 1) → ℝ} :
    ¬ IsWeight (threeArmTree 2 5 1) f := by
  intro hf
  obtain ⟨F, h0, h1, h⟩ := hf.threeArm
  norm_num [Finset.sum_range_succ, ArmRel] at h
  have a0 := h 0 (by norm_num)
  have a1 := h 1 (by norm_num)
  have a3 := h 3 (by norm_num)
  have a4 := h 4 (by norm_num)
  have a5 := h 5 (by norm_num)
  have a6 := h 6 (by norm_num)
  have a7 := h 7 (by norm_num)
  norm_num at a0 a1 a3 a4 a5 a6 a7
  have := h1 7 (by norm_num)
  linarith

/-- The extended diagram `E₈` has no weight with the base at the end of the arm of one edge. -/
theorem not_isWeight_one_five_two {f : Fin (1 + 5 + 2 + 1) → ℝ} :
    ¬ IsWeight (threeArmTree 1 5 2) f := by
  intro hf
  obtain ⟨F, h0, h1, h⟩ := hf.threeArm
  norm_num [Finset.sum_range_succ, ArmRel] at h
  have a0 := h 0 (by norm_num)
  have a2 := h 2 (by norm_num)
  have a3 := h 3 (by norm_num)
  have a4 := h 4 (by norm_num)
  have a5 := h 5 (by norm_num)
  have a6 := h 6 (by norm_num)
  norm_num at a0 a2 a3 a4 a5 a6
  have := h1 6 (by norm_num)
  linarith

/-- The end of the first arm of a tree with three arms is an end. -/
theorem isEnd_threeArm {p q r : ℕ} (hp : 1 < p) : IsEnd (threeArmTree p q r) 0 := by
  refine ⟨⟨1, by omega⟩, ?_, fun x hx => ?_⟩
  · rw [threeArmTree_adj, if_pos]
    change ArmRel p q 0 1
    unfold ArmRel
    omega
  · rw [threeArmTree_adj, if_neg]
    replace hx : ¬ x.val = 1 := fun h => hx (Fin.ext h)
    change ¬ ArmRel p q 0 x.val
    unfold ArmRel
    omega

/-! ### The place of the base -/

/-- The pointed graph is one of the extended and infinite Dynkin diagrams, with the base at an end
of least weight if the diagram has ends. -/
def IsMarkedDiagram {W : Type*} (D : PointedGraph W) : Prop :=
  (∃ n, 1 ≤ n ∧ D.Isomorphic (affineDynkinA n)) ∨ (∃ n, 4 ≤ n ∧ D.Isomorphic (affineDynkinD n)) ∨
    D.Isomorphic affineDynkinE6 ∨ D.Isomorphic affineDynkinE7 ∨ D.Isomorphic affineDynkinE8 ∨
    D.Isomorphic dynkinAInfty ∨ D.Isomorphic dynkinAInftyInfty ∨ D.Isomorphic dynkinDInfty

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- In index `4` the base of a tree with three arms is at the end of one of them. -/
theorem isomorphic_threeArm (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {p q r : ℕ} (hp : 1 < p)
    (h : Γ.UnderlyingIsomorphic (threeArmTree p q r)) :
    Γ.Isomorphic (threeArmTree p q r) ∨ Γ.Isomorphic (threeArmTree q p r) ∨
      Γ.Isomorphic (threeArmTree r p q) := by
  obtain ⟨e, he⟩ := id h
  have hend : IsEnd Γ (e.symm 0) := (isEnd_threeArm hp).map e.symm fun v w => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  exact (isomorphic_threeArm_of_leaf h (by omega)
    (isEnd_base_of_isPrincipalGraph hΓ h4 hend).walkCount_two).imp_right
      (Or.imp_right And.right)

/-- A weight on the principal graph goes to an isomorphic graph. -/
theorem exists_isWeight_of_isomorphic (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {W : Type*} {D : PointedGraph W}
    (h : Γ.Isomorphic D) : ∃ f, IsWeight D f := by
  obtain ⟨f, hf⟩ := exists_isWeight hΓ h4
  obtain ⟨e, he, hadj⟩ := h
  exact ⟨_, hf.map e he hadj⟩

/-- In index `4` a principal graph whose ends are exchanged by symmetries is this graph as a pointed
graph. -/
theorem isomorphic_of_isEnd (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {W : Type*} {D : PointedGraph W}
    (hD : IsEnd D D.base) (hsymm : ∀ x, IsEnd D x → ∃ σ : W ≃ W, σ x = D.base ∧
      ∀ v w, D.adj (σ v) (σ w) = D.adj v w) (h : Γ.UnderlyingIsomorphic D) : Γ.Isomorphic D := by
  obtain ⟨e, he⟩ := h
  have hend : IsEnd Γ (e.symm D.base) := hD.map e.symm fun v w => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  exact isomorphic_of_symmetry e he (hsymm _
    ((isEnd_base_of_isPrincipalGraph hΓ h4 hend).map e he))

/-- The base of the one-sided path is an end. -/
theorem isEnd_dynkinAInfty : IsEnd dynkinAInfty dynkinAInfty.base := by
  refine ⟨1, ?_, fun x hx => ?_⟩
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ le_rfl (iff_of_true ?_ rfl)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨zero_ne_one, .inl rfl⟩
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ zero_le_one (iff_of_false ?_ zero_ne_one)
    rw [SimpleGraph.fromRel_adj]
    change ¬ (0 ≠ x ∧ (0 + 1 = x ∨ x + 1 = 0))
    omega

/-- The base of the infinite diagram of type `D` is an end. -/
theorem isEnd_dynkinDInfty : IsEnd dynkinDInfty dynkinDInfty.base := by
  refine ⟨2, ?_, fun x hx => ?_⟩
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ le_rfl (iff_of_true ?_ rfl)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ zero_le_one (iff_of_false ?_ zero_ne_one)
    rw [SimpleGraph.fromRel_adj]
    change ¬ (0 ≠ x ∧ (((0 = 0 ∧ x = 2) ∨ (1 ≤ 0 ∧ 0 + 1 = x)) ∨
      ((x = 0 ∧ 0 = 2) ∨ (1 ≤ x ∧ x + 1 = 0))))
    omega

/-- The base of an extended diagram of type `D` is an end. -/
theorem isEnd_affineDynkinD {n : ℕ} (hn : 4 ≤ n) :
    IsEnd (affineDynkinD n) (affineDynkinD n).base := by
  refine ⟨⟨1, by omega⟩, ?_, fun x hx => ?_⟩
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ le_rfl (iff_of_true ?_ rfl)
    rw [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    refine ⟨zero_ne_one, .inl (.inl ⟨rfl, ?_⟩)⟩
    change 1 + 1 < n
    omega
  · refine SmallNormGraph.ofSimpleGraph_adj_eq _ _ zero_le_one (iff_of_false ?_ zero_ne_one)
    rw [ne_eq, Fin.ext_iff] at hx
    rw [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    change ¬ (¬ 0 = x.val ∧ (((0 + 1 = x.val ∧ x.val + 1 < n) ∨ (0 + 3 = n ∧ x.val + 1 = n) ∨
      (0 = 1 ∧ x.val = n)) ∨ ((x.val + 1 = 0 ∧ 0 + 1 < n) ∨ (x.val + 3 = n ∧ 0 + 1 = n) ∨
        (x.val = 1 ∧ 0 = n))))
    change ¬ x.val = 1 at hx
    omega

/-- **The place of the base in index `4`.**  If the principal graph is one of the extended or
infinite Dynkin diagrams once the bases are forgotten, it is this diagram as a pointed graph. -/
theorem isomorphic_of_underlyingIsomorphic (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {W : Type w} {D : PointedGraph W}
    (hD : IsMarkedDiagram D) (h : Γ.UnderlyingIsomorphic D) : Γ.Isomorphic D := by
  have step : ∀ {W' : Type} {D' : PointedGraph W'}, D.Isomorphic D' →
      (Γ.UnderlyingIsomorphic D' → Γ.Isomorphic D') → Γ.Isomorphic D := by
    intro W' D' hDD' hstep
    refine isomorphic_trans (hstep ?_) (isomorphic_symm hDD')
    obtain ⟨e, he⟩ := h
    obtain ⟨e', -, he'⟩ := hDD'
    exact ⟨e.trans e', fun v w => (he' _ _).trans (he v w)⟩
  rcases hD with ⟨n, -, hD⟩ | ⟨n, hn, hD⟩ | hD | hD | hD | hD | hD | hD <;> refine step hD fun h => ?_
  · obtain ⟨e, he⟩ := h
    exact isomorphic_of_symmetry e he (exists_symmetry_affineDynkinA n _)
  · exact isomorphic_of_isEnd hΓ h4 (isEnd_affineDynkinD hn)
      (fun _ => exists_symmetry_affineDynkinD hn) h
  · rcases isomorphic_threeArm hΓ h4 (by norm_num) h with h | h | h <;> exact h
  · rcases isomorphic_threeArm hΓ h4 (by norm_num) h with h | h | h
    · exact h
    · exact h
    · obtain ⟨f, hf⟩ := exists_isWeight_of_isomorphic hΓ h4 h
      exact absurd hf not_isWeight_one_three_three
  · rcases isomorphic_threeArm hΓ h4 (by norm_num) h with h | h | h
    · exact h
    · obtain ⟨f, hf⟩ := exists_isWeight_of_isomorphic hΓ h4 h
      exact absurd hf not_isWeight_two_five_one
    · obtain ⟨f, hf⟩ := exists_isWeight_of_isomorphic hΓ h4 h
      exact absurd hf not_isWeight_one_five_two
  · exact isomorphic_of_isEnd hΓ h4 isEnd_dynkinAInfty (fun _ => exists_symmetry_dynkinAInfty) h
  · obtain ⟨e, he⟩ := h
    exact isomorphic_of_symmetry e he (exists_symmetry_dynkinAInftyInfty _)
  · exact isomorphic_of_isEnd hΓ h4 isEnd_dynkinDInfty (fun _ => exists_symmetry_dynkinDInfty) h

/-- **The pointed principal graphs in index `4`.**  The principal graph of a subfactor of index `4`
is one of the extended or infinite Dynkin diagrams, pointed at an end of least weight. -/
theorem isMarkedDiagram_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) : IsMarkedDiagram Γ := by
  have refl : ∀ {W : Type} (D : PointedGraph W), D.Isomorphic D := fun D =>
    ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  have step : ∀ {W : Type} {D : PointedGraph W}, IsMarkedDiagram D → Γ.UnderlyingIsomorphic D →
      Γ.Isomorphic D := fun hD h => isomorphic_of_underlyingIsomorphic hΓ h4 hD h
  rcases isExtended_or_isInfinite_of_jonesIndex_eq_four hΓ h4 with h | h
  · rcases h.underlyingIsomorphic with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
    · exact .inl ⟨n, hn, step (.inl ⟨n, hn, refl _⟩) h⟩
    · exact .inr (.inl ⟨n, hn, step (.inr (.inl ⟨n, hn, refl _⟩)) h⟩)
    · exact .inr (.inr (.inl (step (.inr (.inr (.inl (refl _)))) h)))
    · exact .inr (.inr (.inr (.inl (step (.inr (.inr (.inr (.inl (refl _))))) h))))
    · exact .inr (.inr (.inr (.inr (.inl (step
        (.inr (.inr (.inr (.inr (.inl (refl _)))))) h)))))
  · rcases h.underlyingIsomorphic with h | h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inl (step
        (.inr (.inr (.inr (.inr (.inr (.inl (refl _))))))) h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (step
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl (refl _)))))))) h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (step
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (refl _)))))))) h)))))))

end FurtherTheorems.IndexFour
