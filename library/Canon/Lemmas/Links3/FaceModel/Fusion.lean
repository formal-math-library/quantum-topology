import Canon.Lemmas.Braid.BlockCrossing
import Canon.Published3.FaceModel.Fusion

/-!
# The crossing of two cables in a fused face model

On the walks of `m + m` steps the generators away from the vertex in the middle act on one half of
the walk.  So the functions which all of them multiply by the eigenvalue of the fusion are the
combinations of the functions `FusedEdges.join`, and the crossing of two cables, which carries these
functions to functions of this kind, has the weights of the fused model as its matrix entries.

* `Published3.FaceModel.append`: two walks in succession.
* `Published3.FaceModel.braidRep_blockCrossing_mulVec_join`: the crossing of two cables acts with
  the weights of the fused model.
* `Published3.FaceModel.sum_star_fusedWeight_mul`: the weights of the fused model are the entries of
  unitary matrices.
-/

namespace Published3.FaceModel

open Matrix

variable {V : Type*} {adj : V → V → Prop} {m : ℕ} {l d r : V}

/-- Two walks of `m` steps, the second of which starts where the first one ends, as one walk. -/
def append (p : Walk adj m l d) (q : Walk adj m d r) : Walk adj (m + m) l r :=
  ⟨fun k => if h : (k : ℕ) ≤ m then p.1 ⟨k, by omega⟩ else q.1 ⟨k - m, by omega⟩, by
    refine ⟨?_, ?_, fun k => ?_⟩
    · exact (dif_pos (Nat.zero_le m)).trans p.2.1
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact (dif_pos le_rfl).trans (p.2.2.1.trans (q.2.1.symm.trans q.2.2.1))
      · refine (dif_neg (by simp; omega)).trans (Eq.trans ?_ q.2.2.1)
        exact congrArg q.1 (Fin.ext (by simp))
    · have hk := k.2
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy (k : ℕ) m with h | h | h
      · rw [dif_pos h.le, dif_pos (by omega : (k : ℕ) + 1 ≤ m)]
        exact p.2.2.2 ⟨k, h⟩
      · rw [dif_pos h.le, dif_neg (by omega)]
        have h1 : p.1 ⟨k, by omega⟩ = d := (congrArg p.1 (Fin.ext h)).trans p.2.2.1
        rw [h1]
        have h2 := q.2.2.2 ⟨0, by omega⟩
        rw [show (⟨0, by omega⟩ : Fin m).castSucc = 0 from rfl, q.2.1] at h2
        convert h2 using 2
        exact Fin.ext (by simp; omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have h2 := q.2.2.2 ⟨k - m, by omega⟩
        convert h2 using 2
        exacts [rfl, Fin.ext (by simp only [Fin.val_succ]; omega)]⟩

/-- The first half of two walks in succession. -/
theorem append_left (p : Walk adj m l d) (q : Walk adj m d r) {k : ℕ} (hk : k ≤ m) :
    (append p q).1 ⟨k, by omega⟩ = p.1 ⟨k, by omega⟩ :=
  dif_pos hk

/-- The second half of two walks in succession. -/
theorem append_right (p : Walk adj m l d) (q : Walk adj m d r) {k : ℕ} (hk : k ≤ m) :
    (append p q).1 ⟨m + k, by omega⟩ = q.1 ⟨k, by omega⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact (append_left p q le_rfl).trans (p.2.2.1.trans q.2.1.symm)
  · refine (dif_neg (by simp; omega)).trans (congrArg q.1 (Fin.ext ?_))
    simp

/-- A walk of `m + m` steps is made of its two halves. -/
theorem exists_append (p : Walk adj (m + m) l r) (hd : p.1 ⟨m, by omega⟩ = d) :
    ∃ (p₁ : Walk adj m l d) (p₂ : Walk adj m d r), append p₁ p₂ = p := by
  refine ⟨⟨fun k => p.1 ⟨k, by omega⟩, p.2.1, hd, fun k => p.2.2.2 ⟨k, by omega⟩⟩,
    ⟨fun k => p.1 ⟨m + k, by omega⟩, hd, p.2.2.1, fun k => p.2.2.2 ⟨m + k, by omega⟩⟩,
    Subtype.ext (funext fun k => ?_)⟩
  rcases le_total (k : ℕ) m with h | h
  · exact append_left _ _ h
  · have hk := k.2
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [show k = ⟨m + j, by omega⟩ from Fin.ext hj]
    exact append_right _ _ (by omega)

/-- Two walks in succession determine both. -/
theorem append_inj {p p' : Walk adj m l d} {q q' : Walk adj m d r}
    (h : append p q = append p' q') : p = p' ∧ q = q' := by
  refine ⟨Subtype.ext (funext fun k => ?_), Subtype.ext (funext fun k => ?_)⟩
  · have hk : (k : ℕ) ≤ m := by omega
    rw [← append_left p q hk, ← append_left p' q' hk, h]
  · have hk : (k : ℕ) ≤ m := by omega
    rw [← append_right p q hk, ← append_right p' q' hk, h]

section Generator

variable {R : Type*} [DecidableEq V] [Fintype V] [DecidableRel adj] [CommSemiring R]

/-- A generator of the first half acts on the first half of a walk. -/
theorem generator_mulVec_append_left (W : V → V → V → V → R) {i : ℕ} (hi : i + 1 < m)
    (f : Walk adj (m + m) l r → R) (p : Walk adj m l d) (q : Walk adj m d r) :
    (generator adj W (m + m) l r ⟨i, by omega⟩ *ᵥ f) (append p q) =
      (generator adj W m l d ⟨i, by omega⟩ *ᵥ fun p' => f (append p' q)) p := by
  refine (Fintype.sum_of_injective (fun p' => append p' q) (fun p₁ p₂ h => (append_inj h).1) _ _
    (fun w hw => ?_) fun p' => ?_).symm
  · by_contra hne
    have h : ∀ j : Fin (m + m + 1), (j : ℕ) ≠ i + 1 → (append p q).1 j = w.1 j := fun j hj => by
      by_contra hj'
      exact hne ((congrArg (· * f w) (generator_of_ne W _ hj hj')).trans (zero_mul _))
    obtain ⟨p', q', rfl⟩ := exists_append w (d := d) (by
      rw [← h _ (by simp; omega), append_left _ _ le_rfl]
      exact p.2.2.1)
    refine hw ⟨p', congrArg _ (Subtype.ext (funext fun k => ?_))⟩
    have hk : (k : ℕ) ≤ m := by omega
    rw [← append_right p q hk, h _ (by simp; omega), append_right _ _ hk]
  · refine congrArg (· * f (append p' q)) (if_congr ⟨fun h j hj => ?_, fun h j hj => ?_⟩ ?_ rfl)
    · rcases le_total (j : ℕ) m with hjm | hjm
      · exact (append_left p q hjm).trans ((h ⟨j, by omega⟩ hj).trans (append_left p' q hjm).symm)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
        have hk' : k ≤ m := by omega
        rw [show j = ⟨m + k, by omega⟩ from Fin.ext hk, append_right _ _ hk', append_right _ _ hk']
    · have hjm : (j : ℕ) ≤ m := by omega
      exact (append_left p q hjm).symm.trans ((h ⟨j, by omega⟩ hj).trans (append_left p' q hjm))
    · exact congr (congr (congr (congrArg W (append_left p' q (by omega)).symm)
        (append_left p' q (by omega)).symm) (append_left p' q (by omega)).symm)
        (append_left p q (by omega)).symm

/-- A generator of the second half acts on the second half of a walk. -/
theorem generator_mulVec_append_right (W : V → V → V → V → R) {i : ℕ} (hi : i + 1 < m)
    (f : Walk adj (m + m) l r → R) (p : Walk adj m l d) (q : Walk adj m d r) :
    (generator adj W (m + m) l r ⟨m + i, by omega⟩ *ᵥ f) (append p q) =
      (generator adj W m d r ⟨i, by omega⟩ *ᵥ fun q' => f (append p q')) q := by
  refine (Fintype.sum_of_injective (fun q' => append p q') (fun q₁ q₂ h => (append_inj h).2) _ _
    (fun w hw => ?_) fun q' => ?_).symm
  · by_contra hne
    have h : ∀ j : Fin (m + m + 1), (j : ℕ) ≠ m + i + 1 → (append p q).1 j = w.1 j := fun j hj => by
      by_contra hj'
      exact hne ((congrArg (· * f w) (generator_of_ne W _ hj hj')).trans (zero_mul _))
    obtain ⟨p', q', rfl⟩ := exists_append w (d := d) (by
      rw [← h _ (by simp; omega), append_left _ _ le_rfl]
      exact p.2.2.1)
    refine hw ⟨q', congrArg (append · q') (Subtype.ext (funext fun k => ?_))⟩
    have hk : (k : ℕ) ≤ m := by omega
    rw [← append_left p q hk, h _ (by simp; omega), append_left _ _ hk]
  · refine congrArg (· * f (append p q')) (if_congr ⟨fun h j hj => ?_, fun h j hj => ?_⟩ ?_ rfl)
    · rcases le_total (j : ℕ) m with hjm | hjm
      · exact (append_left p q hjm).trans (append_left p q' hjm).symm
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
        have hk' : k ≤ m := by omega
        rw [show j = ⟨m + k, by omega⟩ from Fin.ext hk, append_right _ _ hk', append_right _ _ hk']
        exact h _ (by simp only at hj ⊢; omega)
    · have hjm : (j : ℕ) ≤ m := by omega
      have hj' : m + (j : ℕ) ≠ m + i + 1 := fun e => hj (by simp only; omega)
      exact (append_right p q hjm).symm.trans
        ((h ⟨m + j, by omega⟩ hj').trans (append_right p q' hjm))
    · exact congr (congr (congr (congrArg W (append_right p q' (by omega)).symm)
        (append_right p q' (k := i + 1) (by omega)).symm)
        (append_right p q' (k := i + 2) (by omega)).symm)
        (append_right p q (k := i + 1) (by omega)).symm

end Generator

variable [DecidableEq V] [Fintype V] [DecidableRel adj] {W : V → V → V → V → ℂ} {c : ℂ}

namespace FusedEdges

/-- The value of a joined function at two walks in succession that meet at its middle vertex. -/
theorem join_append (E : FusedEdges adj W m c) (p : Walk adj m l d) (q : Walk adj m d r) :
    E.join l d r (append p q) = E.vec l d p * E.vec d r q := by
  have hd : (append p q).1 ⟨m, by omega⟩ = d := (append_left p q le_rfl).trans p.2.2.1
  refine (dif_pos hd).trans (congrArg₂ (· * ·) (congrArg _ (Subtype.ext (funext fun k => ?_)))
    (congrArg _ (Subtype.ext (funext fun k => ?_))))
  · exact append_left p q (by omega)
  · exact append_right p q (by omega)

/-- A joined function vanishes at two walks in succession that meet at another vertex. -/
theorem join_append_of_ne (E : FusedEdges adj W m c) {u : V} (hu : d ≠ u) (p : Walk adj m l d)
    (q : Walk adj m d r) : E.join l u r (append p q) = 0 :=
  dif_neg fun h => hu (((append_left p q le_rfl).trans p.2.2.1).symm.trans h)

/-- A joined function is zero if one of its two edges does not belong to the fused model. -/
theorem join_eq_zero (E : FusedEdges adj W m c) (h : ¬(E.vec l d ≠ 0 ∧ E.vec d r ≠ 0)) :
    E.join l d r = 0 := by
  funext w
  obtain ⟨u, p, q, rfl⟩ : ∃ (u : V) (p : Walk adj m l u) (q : Walk adj m u r), append p q = w :=
    ⟨_, exists_append w rfl⟩
  by_cases hu : u = d
  · subst hu
    rw [join_append, Pi.zero_apply]
    by_cases h' : E.vec l u = 0
    · rw [h', Pi.zero_apply, zero_mul]
    · rw [not_not.1 fun h'' => h ⟨h', h''⟩, Pi.zero_apply, mul_zero]
  · exact E.join_append_of_ne hu p q

/-- The generators of the first half multiply a joined function by the eigenvalue. -/
theorem generator_mulVec_join_left (E : FusedEdges adj W m c) (l d r : V) {i : ℕ} (hi : i + 1 < m) :
    generator adj W (m + m) l r ⟨i, by omega⟩ *ᵥ E.join l d r = c • E.join l d r := by
  funext w
  obtain ⟨u, p, q, rfl⟩ : ∃ (u : V) (p : Walk adj m l u) (q : Walk adj m u r), append p q = w :=
    ⟨_, exists_append w rfl⟩
  rw [generator_mulVec_append_left W hi, Pi.smul_apply]
  by_cases h : u = d
  · subst h
    have e : (fun p' => E.join l u r (append p' q)) = E.vec u r q • E.vec l u := funext fun p' => by
      rw [join_append, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e, mulVec_smul, E.generator_mulVec, join_append]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have e : (fun p' => E.join l d r (append p' q)) = 0 :=
      funext fun p' => E.join_append_of_ne h p' q
    rw [e, mulVec_zero, E.join_append_of_ne h, smul_zero, Pi.zero_apply]

/-- The generators of the second half multiply a joined function by the eigenvalue. -/
theorem generator_mulVec_join_right (E : FusedEdges adj W m c) (l d r : V) {i : ℕ}
    (hi : i + 1 < m) :
    generator adj W (m + m) l r ⟨m + i, by omega⟩ *ᵥ E.join l d r = c • E.join l d r := by
  funext w
  obtain ⟨u, p, q, rfl⟩ : ∃ (u : V) (p : Walk adj m l u) (q : Walk adj m u r), append p q = w :=
    ⟨_, exists_append w rfl⟩
  rw [generator_mulVec_append_right W hi, Pi.smul_apply]
  by_cases h : u = d
  · subst h
    have e : (fun q' => E.join l u r (append p q')) = E.vec l u p • E.vec u r := funext fun q' => by
      rw [join_append, Pi.smul_apply, smul_eq_mul]
    rw [e, mulVec_smul, E.generator_mulVec, join_append]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have e : (fun q' => E.join l d r (append p q')) = 0 :=
      funext fun q' => E.join_append_of_ne h p q'
    rw [e, mulVec_zero, E.join_append_of_ne h, smul_zero, Pi.zero_apply]

/-- A function which the generators of both halves multiply by the eigenvalue is a combination of
joined functions. -/
theorem exists_eq_sum_smul_join (E : FusedEdges adj W m c) {l r : V}
    {f : Walk adj (m + m) l r → ℂ}
    (h₁ : ∀ i (hi : i + 1 < m), generator adj W (m + m) l r ⟨i, by omega⟩ *ᵥ f = c • f)
    (h₂ : ∀ i (hi : i + 1 < m), generator adj W (m + m) l r ⟨m + i, by omega⟩ *ᵥ f = c • f) :
    ∃ t : V → ℂ, f = ∑ u, t u • E.join l u r := by
  have key : ∀ u, ∃ t : ℂ, ∀ (p : Walk adj m l u) (q : Walk adj m u r),
      f (append p q) = t * (E.vec l u p * E.vec u r q) := fun u => by
    have hl : ∀ q : Walk adj m u r, ∃ t : ℂ, ∀ p, f (append p q) = t * E.vec l u p := fun q => by
      obtain ⟨t, ht⟩ := E.exists_eq_smul l u (fun p => f (append p q)) fun i => funext fun p => by
        have := congrFun (h₁ i (by omega)) (append p q)
        rwa [generator_mulVec_append_left W (by omega)] at this
      exact ⟨t, congrFun ht⟩
    have hr : ∀ p : Walk adj m l u, ∃ t : ℂ, ∀ q, f (append p q) = t * E.vec u r q := fun p => by
      obtain ⟨t, ht⟩ := E.exists_eq_smul u r (fun q => f (append p q)) fun i => funext fun q => by
        have := congrFun (h₂ i (by omega)) (append p q)
        rwa [generator_mulVec_append_right W (by omega)] at this
      exact ⟨t, congrFun ht⟩
    by_cases h0 : ∀ p, E.vec l u p = 0
    · refine ⟨0, fun p q => ?_⟩
      obtain ⟨t, ht⟩ := hl q
      rw [ht, h0, mul_zero, zero_mul]
    · push Not at h0
      obtain ⟨p₀, hp₀⟩ := h0
      obtain ⟨s, hs⟩ := hr p₀
      refine ⟨s / E.vec l u p₀, fun p q => ?_⟩
      obtain ⟨t, ht⟩ := hl q
      have e : t = s * E.vec u r q / E.vec l u p₀ := by
        rw [eq_div_iff hp₀, ← ht, hs]
      rw [ht, e]
      ring
  choose t ht using key
  refine ⟨t, funext fun w => ?_⟩
  obtain ⟨u, p, q, rfl⟩ : ∃ (u : V) (p : Walk adj m l u) (q : Walk adj m u r), append p q = w :=
    ⟨_, exists_append w rfl⟩
  rw [Finset.sum_apply, Finset.sum_eq_single u (fun u' _ hu' => ?_)
    fun h => absurd (Finset.mem_univ u) h, Pi.smul_apply, join_append, ht, smul_eq_mul]
  rw [Pi.smul_apply, E.join_append_of_ne hu'.symm, smul_zero]

/-- The joined functions are orthogonal, and each of them is a unit vector or zero. -/
theorem star_join_dotProduct_join (E : FusedEdges adj W m c) (l d u r : V)
    [Decidable (d = u ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0)] :
    star (E.join l d r) ⬝ᵥ E.join l u r =
      if d = u ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0 then 1 else 0 := by
  by_cases h : d = u
  · subst h
    have hsum : star (E.join l d r) ⬝ᵥ E.join l d r =
        (star (E.vec l d) ⬝ᵥ E.vec l d) * (star (E.vec d r) ⬝ᵥ E.vec d r) := by
      rw [dotProduct, dotProduct, dotProduct, Finset.sum_mul_sum, ← Finset.sum_product',
        Finset.univ_product_univ]
      refine (Fintype.sum_of_injective
        (fun z : Walk adj m l d × Walk adj m d r => append z.1 z.2) (fun z z' e => ?_) _ _
        (fun w hw => ?_) fun z => ?_).symm
      · exact Prod.ext (append_inj e).1 (append_inj e).2
      · obtain ⟨u, p, q, rfl⟩ : ∃ (u : V) (p : Walk adj m l u) (q : Walk adj m u r),
            append p q = w := ⟨_, exists_append w rfl⟩
        have hu : u ≠ d := by
          rintro rfl
          exact hw ⟨(p, q), rfl⟩
        rw [E.join_append_of_ne hu, mul_zero]
      · simp only [Pi.star_apply, join_append, star_mul']
        ring
    have hn : ∀ a b, star (E.vec a b) ⬝ᵥ E.vec a b = if E.vec a b ≠ 0 then 1 else 0 := fun a b => by
      rcases E.norm a b with h | h
      · rw [h, dotProduct_zero, if_neg (not_not.2 rfl)]
      · rw [h, if_pos]
        intro h'
        rw [h', dotProduct_zero] at h
        exact zero_ne_one h
    rw [hsum, hn, hn]
    by_cases h₁ : E.vec l d = 0 <;> by_cases h₂ : E.vec d r = 0 <;> simp [h₁, h₂]
  · rw [if_neg fun h' => h h'.1]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨v, p, q, rfl⟩ : ∃ (v : V) (p : Walk adj m l v) (q : Walk adj m v r), append p q = w :=
      ⟨_, exists_append w rfl⟩
    by_cases hv : v = d
    · subst hv
      rw [E.join_append_of_ne h, mul_zero]
    · rw [Pi.star_apply, E.join_append_of_ne hv, star_zero, zero_mul]

end FusedEdges

/-- A relation between braids is one between the matrices of a braided face model. -/
theorem generator_mulVec_blockCrossing (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E : FusedEdges adj W m c) (l d r : V) (i j : Fin (m + m - 1))
    (hij : Braid.BraidGroup.σ i * Braid.blockCrossing m m =
      Braid.blockCrossing m m * Braid.BraidGroup.σ j)
    (hj : generator adj W (m + m) l r j *ᵥ E.join l d r = c • E.join l d r) :
    generator adj W (m + m) l r i *ᵥ
        ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) =
      c • ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) := by
  have hσ : ∀ i, (braidRep (h l r) (Braid.BraidGroup.σ i) : Matrix _ _ ℂ) =
      generator adj W (m + m) l r i := fun i =>
    congrArg Subtype.val (Braid.BraidGroup.lift_σ _ _ _ i)
  have e := congrArg
    (fun β => (braidRep (h l r) β : Matrix (Walk adj (m + m) l r) (Walk adj (m + m) l r) ℂ)) hij
  simp only [map_mul, Submonoid.coe_mul, hσ] at e
  rw [mulVec_mulVec, e, ← mulVec_mulVec, hj, mulVec_smul]

/-- **The crossing of two cables** acts on the joined functions with the weights of the fused model:
they are the matrix entries of the generator of the fused model on the walks of two steps. -/
theorem braidRep_blockCrossing_mulVec_join (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E : FusedEdges adj W m c) (l d r : V) :
    (braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r =
      ∑ u, fusedWeight h E l d r u • E.join l u r := by
  classical
  have h₁ : ∀ i (hi : i + 1 < m), generator adj W (m + m) l r ⟨i, by omega⟩ *ᵥ
      ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) =
        c • ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) :=
    fun i hi => generator_mulVec_blockCrossing h E l d r ⟨i, by omega⟩ ⟨m + i, by omega⟩
      (Braid.σ_mul_blockCrossing' hi) (E.generator_mulVec_join_right l d r hi)
  have h₂ : ∀ i (hi : i + 1 < m), generator adj W (m + m) l r ⟨m + i, by omega⟩ *ᵥ
      ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) =
        c • ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r) :=
    fun i hi => generator_mulVec_blockCrossing h E l d r ⟨m + i, by omega⟩ ⟨i, by omega⟩
      (Braid.σ_mul_blockCrossing hi) (E.generator_mulVec_join_left l d r hi)
  obtain ⟨t, ht⟩ := E.exists_eq_sum_smul_join h₁ h₂
  rw [ht]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fusedWeight, ht, dotProduct_sum, Finset.sum_eq_single u (fun u' _ hu' => ?_)
    fun h => absurd (Finset.mem_univ u) h, dotProduct_smul, E.star_join_dotProduct_join]
  · by_cases h' : E.vec l u ≠ 0 ∧ E.vec u r ≠ 0
    · rw [if_pos ⟨rfl, h'⟩, smul_eq_mul, mul_one]
    · rw [E.join_eq_zero h', smul_zero, smul_zero]
  · rw [dotProduct_smul, E.star_join_dotProduct_join, if_neg fun h => hu' h.1.symm, smul_zero]

/-- **The weights of the fused model are the entries of unitary matrices**, on the vertices `d`
which are joined to `l` and `r` by edges of the fused model. -/
theorem sum_star_fusedWeight_mul (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E : FusedEdges adj W m c) (l d d' r : V)
    [Decidable (d = d' ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0)] :
    ∑ u, star (fusedWeight h E l d r u) * fusedWeight h E l d' r u =
      if d = d' ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0 then 1 else 0 := by
  set B := (braidRep (h l r) (Braid.blockCrossing m m)).1 with hB
  have hu : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.1 (braidRep (h l r) _).2
  calc ∑ u, star (fusedWeight h E l d r u) * fusedWeight h E l d' r u
      = star (∑ u, fusedWeight h E l d r u • E.join l u r) ⬝ᵥ (B *ᵥ E.join l d' r) := by
        have e : star (∑ u, fusedWeight h E l d r u • E.join l u r) =
            ∑ u, star (fusedWeight h E l d r u) • star (E.join l u r) := funext fun w => by
          simp only [Pi.star_apply, Finset.sum_apply, star_sum, Pi.smul_apply, star_smul]
        rw [e, sum_dotProduct]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        rfl
    _ = star (E.join l d r) ⬝ᵥ E.join l d' r := by
        rw [← braidRep_blockCrossing_mulVec_join, star_mulVec, ← hB, ← dotProduct_mulVec,
          mulVec_mulVec, hu, one_mulVec]
    _ = _ := E.star_join_dotProduct_join l d d' r

end Published3.FaceModel
