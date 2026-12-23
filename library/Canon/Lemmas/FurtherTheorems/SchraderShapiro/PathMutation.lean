import Canon.Cluster.CoordinateSequence
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.Skein.QuantumTorus.FractionField

/-!
# Path sums as cluster variables

In the `D_n`-quiver the vertices of a path form a linear quiver.  Mutating at its vertices from
the last but one down to the second turns the variable of the first vertex into the sum along the
path that is the image of a Chevalley generator under the Schrader–Shapiro embedding.

## Main results

* `coordinatesAlong_linear`: the variable at the end of a linear quiver after these mutations.
* `toFractionField_pathImage`: the sum along a path of the `D_n`-quiver is a cluster variable.
-/

namespace FurtherTheorems.SchraderShapiro

open Cluster Skein

section Linear

variable {I D : Type*} [DecidableEq I] [DivisionRing D]

/-- Let `u 0 → u 1 → ⋯ → u N` be a linear quiver inside a quiver with exchange function `ε`.  After
the mutations at `u N, …, u 1`, in this order, the quantum coordinate at `u 0` is the sum of the
`q ^ j X (u 0) ⋯ X (u j)`. -/
theorem coordinatesAlong_linear {q : D} (hq : ∀ x : D, Commute q x) (u : ℕ → I) (N : ℕ)
    (ε : I → I → ℚ) (X : I → D) (hu : ∀ a b, a < b → b ≤ N → u a ≠ u b)
    (hnext : ∀ a, a < N → ε (u (a + 1)) (u a) = -1 ∧ ε (u a) (u (a + 1)) = 1)
    (hfar : ∀ a b, a + 1 < b → b ≤ N → ε (u b) (u a) = 0 ∧ ε (u a) (u b) = 0) :
    coordinatesAlong q ε X ((List.range N).reverse.map fun j => u (j + 1)) (u 0) =
      ∑ j ∈ Finset.range (N + 1), q ^ j * ((List.range (j + 1)).map fun l => X (u l)).prod := by
  induction N generalizing ε X with
  | zero => simp [coordinatesAlong]
  | succ N ih =>
    have hlist : (List.range (N + 1)).reverse.map (fun j => u (j + 1)) =
        u (N + 1) :: (List.range N).reverse.map fun j => u (j + 1) := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [hlist, coordinatesAlong]
    have hε : ∀ a b, a ≤ N → b ≤ N → a ≠ b →
        CoordinateSeed.mutateExchange ε (u (N + 1)) (u a) (u b) = ε (u a) (u b) := by
      intro a b ha hb hab
      have h : ¬ (u a = u (N + 1) ∨ u b = u (N + 1)) := by
        rintro (h | h)
        · exact hu a (N + 1) (by omega) le_rfl h
        · exact hu b (N + 1) (by omega) le_rfl h
      have hz : ε (u a) (u (N + 1)) * ε (u (N + 1)) (u b) = 0 := by
        rcases Nat.lt_or_ge (a + 1) (N + 1) with h' | h'
        · rw [(hfar a (N + 1) h' le_rfl).2, zero_mul]
        · rw [(hfar b (N + 1) (by omega) le_rfl).1, mul_zero]
      rw [CoordinateSeed.mutateExchange, if_neg h, hz, if_neg (lt_irrefl _)]
    rw [ih _ _ (fun a b hab hb => hu a b hab (by omega))
      (fun a ha => by
        rw [hε _ _ (by omega) (by omega) (by omega), hε _ _ (by omega) (by omega) (by omega)]
        exact hnext a (by omega))
      (fun a b hab hb => by
        rw [hε _ _ (by omega) (by omega) (by omega), hε _ _ (by omega) (by omega) (by omega)]
        exact hfar a b hab (by omega))]
    have hlow : ∀ a < N, (if u a = u (N + 1) then (X (u (N + 1)))⁻¹ else
        X (u a) * IsQuantumXVariety.mutationFactor q (X (u (N + 1))) ⌊ε (u (N + 1)) (u a)⌋) =
          X (u a) := by
      intro a ha
      rw [if_neg (hu a (N + 1) (by omega) le_rfl), (hfar a (N + 1) (by omega) le_rfl).1]
      simp [IsQuantumXVariety.mutationFactor]
    have hlast : (if u N = u (N + 1) then (X (u (N + 1)))⁻¹ else
        X (u N) * IsQuantumXVariety.mutationFactor q (X (u (N + 1))) ⌊ε (u (N + 1)) (u N)⌋) =
          X (u N) * (1 + q * X (u (N + 1))) := by
      have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
      rw [if_neg (hu N (N + 1) (by omega) le_rfl), (hnext N (by omega)).1, hf]
      simp [IsQuantumXVariety.mutationFactor]
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ, Finset.sum_range_succ _ N,
      add_assoc]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) ?_
    · refine congrArg (q ^ j * List.prod ·) (List.map_congr_left fun l hl => hlow l ?_)
      have h₁ := Finset.mem_range.1 hj
      have h₂ := List.mem_range.1 hl
      omega
    · have hprod : ((List.range N).map fun l => if u l = u (N + 1) then (X (u (N + 1)))⁻¹ else
          X (u l) * IsQuantumXVariety.mutationFactor q (X (u (N + 1))) ⌊ε (u (N + 1)) (u l)⌋) =
            (List.range N).map fun l => X (u l) :=
        List.map_congr_left fun l hl => hlow l (List.mem_range.1 hl)
      rw [List.range_succ, List.map_append, List.prod_append, hprod, List.map_singleton,
        List.prod_singleton, hlast, List.range_succ (n := N + 1), List.range_succ (n := N)]
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      rw [mul_add, mul_one, mul_add, mul_add, ← mul_assoc (X (u N)) q, ← (hq (X (u N))).eq,
        pow_succ]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc _ q, ← (hq _).eq]
      simp only [mul_assoc]

end Linear

section Disc

open QuantumGroup.ClusterRealisation

variable {n : ℕ} (s : Bool) (i : Fin n)

/-- The vertices of a path are distinct. -/
theorem pathVertex_injective : Function.Injective (pathVertex s i) := by
  intro a b h
  have := i.isLt
  unfold pathVertex at h
  split at h <;> split at h <;>
    simp only [DiscVertex.ext_iff, TriangleVertex.ext_iff, Bool.eq_not_self, Bool.not_eq_self,
      false_and] at h <;>
    exact Fin.ext (by omega)

/-- The exponents between the vertices of one path of the `D_n`-quiver, the first before the second:
`-2` for neighbours and `0` for others. -/
theorem discMatrix_pathVertex {a b : Fin (2 * (i : ℕ) + 3)} (h : a < b) :
    discMatrix n (pathVertex s i a) (pathVertex s i b) = if (b : ℕ) = a + 1 then -2 else 0 := by
  have hform : ∀ x y : ℕ, x ≤ 2 * (i : ℕ) + 3 → y ≤ 2 * (i : ℕ) + 3 → x ≤ y →
      quiverForm (discMatrix n) (pathExponent s i x) (pathExponent s i y) =
        if 0 < x ∧ x < y then -2 else 0 := by
    intro x y hx hy hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [pathExponent_zero]
    rcases hxy.eq_or_lt with rfl | hlt
    · have h := form_discMatrix_swap (pathExponent s i x) (pathExponent s i x)
      rw [if_neg (by omega)]
      omega
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_lt hx0
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_lt (hx0.trans hlt)
      rw [if_pos ⟨hx0, hlt⟩, zero_add, zero_add]
      exact form_pathExponent_self s i (by omega) (by omega)
  have hsingle : ∀ c : Fin (2 * (i : ℕ) + 3), (Pi.single (pathVertex s i c) 1 : DiscVertex n → ℤ) =
      pathExponent s i (c + 1) - pathExponent s i c := fun c =>
    (sub_eq_of_eq_add' (pathExponent_succ s i c.isLt)).symm
  have hab : (a : ℕ) < b := h
  have := b.isLt
  rw [← TorusModel.form_single (discMatrix n), hsingle, hsingle]
  change quiverForm (discMatrix n) _ _ = _
  rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    hform _ _ (by omega) (by omega) (by omega), hform _ _ (by omega) (by omega) (by omega),
    hform _ _ (by omega) (by omega) (by omega), hform _ _ (by omega) (by omega) (by omega)]
  (repeat' split) <;> omega

variable {k : Type*} [Field k] (v : kˣ)

/-- Below the end of a path, `q ^ j` times the ordered product of its first `j + 1` variables is the
Weyl ordered monomial of these vertices. -/
theorem smul_prod_monomial (u : ℕ → DiscVertex n)
    (hu : ∀ l : Fin (2 * (i : ℕ) + 3), u l = pathVertex s i l) (j : ℕ) (hj : j < 2 * (i : ℕ) + 3) :
    ((v ^ 2 : kˣ) : k) ^ j •
        ((List.range (j + 1)).map fun l => DiscTorus.monomial v (Pi.single (u l) 1)).prod =
      DiscTorus.monomial v (pathExponent s i (j + 1)) := by
  induction j with
  | zero =>
    simp [pathExponent_succ s i hj, pathExponent_zero, hu ⟨0, hj⟩]
  | succ j ih =>
    have h2 : quiverForm (discMatrix n) (pathExponent s i (j + 1))
        (Pi.single (pathVertex s i ⟨j + 1, hj⟩) 1) = -2 := by
      have h := form_pathExponent_self s i (Nat.lt_succ_self j) (by omega)
      have h0 := form_discMatrix_swap (pathExponent s i (j + 1)) (pathExponent s i (j + 1))
      rw [pathExponent_succ s i hj, map_add] at h
      omega
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, pow_succ', mul_smul, ← smul_mul_assoc (((v ^ 2 : kˣ) : k) ^ j),
      ih (by omega), hu ⟨j + 1, hj⟩, pathExponent_succ s i hj, DiscTorus.monomial,
      DiscTorus.monomial, DiscTorus.monomial, QuantumTorus.e_mul_e, h2, smul_smul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add]
    simp

/-- The sum along a path of the `D_n`-quiver is the cluster variable at its first vertex after the
mutations at its other vertices, from the last but one to the second. -/
theorem toFractionField_pathImage :
    QuantumTorus.toFractionField v _ (pathImage v s i) =
      coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k))
        (fun a b => (discMatrix n b a : ℚ) / 2)
        (fun a => QuantumTorus.toFractionField v _ (DiscTorus.monomial v (Pi.single a 1)))
        ((List.finRange (2 * (i : ℕ) + 1)).reverse.map fun l : Fin (2 * (i : ℕ) + 1) =>
          pathVertex s i ⟨l + 1, by omega⟩)
        (pathVertex s i ⟨0, by omega⟩) := by
  let u : ℕ → DiscVertex n := fun l =>
    if h : l < 2 * (i : ℕ) + 3 then pathVertex s i ⟨l, h⟩ else pathVertex s i ⟨0, by omega⟩
  have hu : ∀ l : Fin (2 * (i : ℕ) + 3), u l = pathVertex s i l := fun l => dif_pos l.isLt
  have hM : ∀ a b, a < b → b < 2 * (i : ℕ) + 3 →
      discMatrix n (u a) (u b) = if b = a + 1 then -2 else 0 := fun a b hab hb => by
    have h := discMatrix_pathVertex s i (a := ⟨a, by omega⟩) (b := ⟨b, hb⟩) hab
    rwa [← hu, ← hu] at h
  have hswap : ∀ a b, discMatrix n b a = -discMatrix n a b := fun a b => by
    rw [← TorusModel.form_single (discMatrix n) b, ← TorusModel.form_single (discMatrix n) a]
    exact form_discMatrix_swap _ _
  have hlist : ((List.finRange (2 * (i : ℕ) + 1)).reverse.map fun l : Fin (2 * (i : ℕ) + 1) =>
      pathVertex s i ⟨l + 1, by have := l.isLt; omega⟩) =
        (List.range (2 * (i : ℕ) + 1)).reverse.map fun j => u (j + 1) := by
    rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    exact (hu ⟨l + 1, by have := l.isLt; omega⟩).symm
  have hq : ∀ x : QuantumTorus.FractionField k v (quiverForm (discMatrix n)),
      Commute (algebraMap k _ ((v ^ 2 : kˣ) : k)) x := Algebra.commutes _
  rw [hlist, ← hu ⟨0, by omega⟩]
  refine Eq.trans ?_ (coordinatesAlong_linear hq u (2 * (i : ℕ) + 1) _ _ ?_ ?_ ?_).symm
  · rw [pathImage, map_sum]
    refine (Finset.sum_bij' (fun j _ => j + 1) (fun m _ => m - 1) ?_ ?_ ?_ ?_ ?_).symm
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp
    · intro j hj; simp at hj ⊢; omega
    · intro j hj
      have h := smul_prod_monomial s i v u hu j (by simp at hj; omega)
      rw [DiscTorus.monomial] at h
      rw [← h, map_smul, map_list_prod, List.map_map, Algebra.smul_def, map_pow]
      rfl
  · intro a b hab hb h
    have h' : pathVertex s i ⟨a, by omega⟩ = pathVertex s i ⟨b, by omega⟩ :=
      (hu ⟨a, by omega⟩).symm.trans (h.trans (hu ⟨b, by omega⟩))
    have := congrArg Fin.val (pathVertex_injective s i h')
    exact hab.ne this
  · intro a ha
    have h := hM a (a + 1) (by omega) (by omega)
    rw [if_pos rfl] at h
    constructor
    · rw [h]; norm_num
    · rw [hswap, h]; norm_num
  · intro a b hab hb
    have h := hM a b (by omega) (by omega)
    rw [if_neg (by omega)] at h
    constructor
    · rw [h]; norm_num
    · rw [hswap, h]; norm_num

end Disc

end FurtherTheorems.SchraderShapiro
