import Canon.Lemmas.Links3.FaceModel.JonesModel

/-!
# Face models with the Temperley–Lieb relations

A positive eigenvector of the adjacency matrix of a graph gives the Boltzmann weights of a face
model whose generators satisfy the Temperley–Lieb relations.

* `Published3.FaceModel.loopWeight w`: the Boltzmann weights.
* `Published3.FaceModel.loopGenerator_sq`, `Published3.FaceModel.loopGenerator_triple`: the
  relations.
* `Published3.FaceModel.loopGenerator_lineAdj`: on the line graph the generators are the matrices of
  the path model of Aharonov, Jones and Landau.
-/

namespace Published3.FaceModel

/-- The Boltzmann weights `√(w u * w d) / w l` of a face with equal corners `l` and `r`, and `0` of
any other face, for a graph with the weights `w v` of its vertices. -/
noncomputable def loopWeight {V : Type*} [DecidableEq V] (w : V → ℝ) (l d r u : V) : ℝ :=
  if l = r then √(w u * w d) / w l else 0

variable {V : Type*} {adj : V → V → Prop} {n : ℕ} {a b : V}

/-- The walk `q` with its vertex number `i + 1` replaced by `v`. -/
def updateWalk (q : Walk adj n a b) (i : Fin (n - 1)) (v : V) (h : adj (q.1 ⟨i, by omega⟩) v)
    (h' : adj v (q.1 ⟨i + 2, by omega⟩)) : Walk adj n a b :=
  ⟨fun k => if (k : ℕ) = i + 1 then v else q.1 k, by
    refine ⟨?_, ?_, fun k => ?_⟩
    · exact (if_neg (Nat.succ_ne_zero _).symm).trans q.2.1
    · have hi := i.2
      exact (if_neg (by simp; omega)).trans q.2.2.1
    · have hk := k.2
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · omega
      · rwa [show k.succ = ⟨i + 2, by omega⟩ from Fin.ext (by simp [h1])]
      · rwa [show k.castSucc = ⟨i, by omega⟩ from Fin.ext (by simpa using h2)]
      · exact q.2.2.2 k⟩

theorem updateWalk_apply_self (q : Walk adj n a b) (i : Fin (n - 1)) (v : V)
    (h : adj (q.1 ⟨i, by omega⟩) v) (h' : adj v (q.1 ⟨i + 2, by omega⟩)) :
    (updateWalk q i v h h').1 ⟨i + 1, by omega⟩ = v :=
  if_pos rfl

theorem updateWalk_apply_of_ne (q : Walk adj n a b) (i : Fin (n - 1)) (v : V)
    (h : adj (q.1 ⟨i, by omega⟩) v) (h' : adj v (q.1 ⟨i + 2, by omega⟩)) {k : Fin (n + 1)}
    (hk : (k : ℕ) ≠ i + 1) : (updateWalk q i v h h').1 k = q.1 k :=
  if_neg hk

section Relations

variable [DecidableEq V] {w : V → ℝ} {i : Fin (n - 1)}

/-- The entry of a generator at two walks that agree at all vertices but the one it changes, and
turn back there. -/
theorem loopGenerator_of_forall {p q : Walk adj n a b}
    (h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j)
    (hq : q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩) :
    generator adj (loopWeight w) n a b i p q =
      √(w (p.1 ⟨i + 1, by omega⟩) * w (q.1 ⟨i + 1, by omega⟩)) / w (q.1 ⟨i, by omega⟩) :=
  (generator_of_forall _ i h).trans (if_pos hq)

/-- If an entry of a generator is not zero, then the two walks agree at all vertices but the one it
changes, and turn back there. -/
theorem forall_of_loopGenerator_ne_zero {p q : Walk adj n a b}
    (h : generator adj (loopWeight w) n a b i p q ≠ 0) :
    (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧
      q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩ := by
  have h1 : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j := fun j hj => by
    by_contra hne
    exact h (generator_of_ne _ i hj hne)
  refine ⟨h1, ?_⟩
  by_contra hne
  exact h ((generator_of_forall _ i h1).trans (if_neg hne))

/-- Three entries of neighbouring generators in a row: when none of them is zero, the outer walks
turn back at the same place and the two inner walks agree, and are at the vertex number `i + 1`
where the outer ones are one step further along. -/
theorem eq_of_three_ne_zero {j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    {p r s q : Walk adj n a b} (h1 : generator adj (loopWeight w) n a b i p r ≠ 0)
    (h2 : generator adj (loopWeight w) n a b j r s ≠ 0)
    (h3 : generator adj (loopWeight w) n a b i s q ≠ 0) :
    r = s ∧ (∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → p.1 k = q.1 k) ∧
      q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩ := by
  obtain ⟨a1, t1⟩ := forall_of_loopGenerator_ne_zero h1
  obtain ⟨a2, t2⟩ := forall_of_loopGenerator_ne_zero h2
  obtain ⟨a3, t3⟩ := forall_of_loopGenerator_ne_zero h3
  have hrs : r = s := Subtype.ext (funext fun k => by
    by_cases hk : (k : ℕ) = j + 1
    · rcases hij with hij | hij
      · rw [show k = ⟨i + 2, by omega⟩ from Fin.ext (by simp; omega), ← t1, a2 _ (by simp; omega),
          a3 _ (by simp), a3 _ (by simp), t3]
      · rw [show k = ⟨i, by omega⟩ from Fin.ext (by simp; omega), t1, a2 _ (by simp; omega),
          a3 _ (by simp), a3 _ (by simp), t3]
    · exact a2 k hk)
  exact ⟨hrs, fun k hk => (a1 k hk).trans ((congrArg (fun x => x.1 k) hrs).trans (a3 k hk)), t3⟩

variable [Fintype V] [DecidableRel adj]

/-- The square of a generator is the eigenvalue times the generator. -/
theorem loopGenerator_sq (hs : ∀ u v, adj u v → adj v u) (hw : ∀ u v, adj u v → 0 < w u) {δ : ℝ}
    (he : ∀ u, ∑ v with adj u v, w v = δ * w u) :
    generator adj (loopWeight w) n a b i * generator adj (loopWeight w) n a b i =
      δ • generator adj (loopWeight w) n a b i := by
  ext1 p q
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧
      q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩
  · obtain ⟨h, hq⟩ := h
    set l := q.1 ⟨i, by omega⟩ with hl
    have hadj : ∀ v : {v // adj l v}, adj v (q.1 ⟨i + 2, by omega⟩) := fun v => by
      rw [← hq]
      exact hs _ _ v.2
    have key := Fintype.sum_of_injective
      (fun v : {v // adj l v} => updateWalk q i v v.2 (hadj v))
      (fun u v huv => Subtype.ext (by
        have h1 := updateWalk_apply_self q i u u.2 (hadj u)
        have h2 := updateWalk_apply_self q i v v.2 (hadj v)
        rw [← h1, ← h2]
        exact congrArg (fun r : Walk adj n a b => r.1 _) huv))
      (fun v => generator adj (loopWeight w) n a b i p (updateWalk q i v v.2 (hadj v)) *
        generator adj (loopWeight w) n a b i (updateWalk q i v v.2 (hadj v)) q)
      (fun r => generator adj (loopWeight w) n a b i p r * generator adj (loopWeight w) n a b i r q)
      (fun r hr => by
        by_contra hne
        obtain ⟨h1, -⟩ := forall_of_loopGenerator_ne_zero (right_ne_zero_of_mul hne)
        have h2 : adj l (r.1 ⟨i + 1, by omega⟩) := by
          rw [hl, ← h1 ⟨i, by omega⟩ (by simp)]
          exact r.2.2.2 ⟨i, by omega⟩
        refine hr ⟨⟨_, h2⟩, Subtype.ext (funext fun j => ?_)⟩
        by_cases hj : (j : ℕ) = i + 1
        · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
          exact updateWalk_apply_self _ _ _ _ _
        · exact (updateWalk_apply_of_ne _ _ _ _ _ hj).trans (h1 j hj).symm)
      fun v => rfl
    have hp0 : 0 < w (p.1 ⟨i + 1, by omega⟩) := hw _ _ (p.2.2.2 ⟨i + 1, by omega⟩)
    have hl0 : 0 < w l := hw _ _ (q.2.2.2 ⟨i, by omega⟩)
    have hterm : ∀ v : {v // adj l v},
        generator adj (loopWeight w) n a b i p (updateWalk q i v v.2 (hadj v)) *
        generator adj (loopWeight w) n a b i (updateWalk q i v v.2 (hadj v)) q =
        generator adj (loopWeight w) n a b i p q / w l * w v := fun v => by
      have hv : 0 < w v := hw _ _ (hs _ _ v.2)
      have hr : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → (updateWalk q i v v.2 (hadj v)).1 j = q.1 j :=
        fun j hj => updateWalk_apply_of_ne _ _ _ _ _ hj
      rw [loopGenerator_of_forall hr hq, loopGenerator_of_forall h hq, loopGenerator_of_forall
        (fun j hj => (h j hj).trans (hr j hj).symm) (by
          rw [hr _ (by simp), hr _ (by simp)]
          exact hq), updateWalk_apply_self, hr _ (by simp), ← hl, Real.sqrt_mul hp0.le,
        Real.sqrt_mul hv.le, Real.sqrt_mul hp0.le]
      linear_combination (√(w (p.1 ⟨i + 1, by omega⟩)) * √(w (q.1 ⟨i + 1, by omega⟩)) / w l / w l) *
        Real.mul_self_sqrt hv.le
    have hsum : ∑ v : {v // adj l v}, w v = δ * w l :=
      (Finset.sum_subtype (Finset.univ.filter (adj l)) (by simp) w).symm.trans (he l)
    rw [← key, Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum, hsum]
    field_simp
  · rw [show generator adj (loopWeight w) n a b i p q = 0 from by_contra fun hne =>
      h (forall_of_loopGenerator_ne_zero hne), mul_zero]
    refine Finset.sum_eq_zero fun r _ => by_contra fun hne => h ?_
    obtain ⟨h1, -⟩ := forall_of_loopGenerator_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨h2, h3⟩ := forall_of_loopGenerator_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨fun j hj => (h1 j hj).trans (h2 j hj), h3⟩

/-- A generator absorbs a neighbour that stands between two copies of it. -/
theorem loopGenerator_triple (hs : ∀ u v, adj u v → adj v u) (hw : ∀ u v, adj u v → 0 < w u)
    {j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    generator adj (loopWeight w) n a b i * generator adj (loopWeight w) n a b j *
        generator adj (loopWeight w) n a b i =
      generator adj (loopWeight w) n a b i := by
  ext1 p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  by_cases h : (∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → p.1 k = q.1 k) ∧
      q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩
  · obtain ⟨h, hq⟩ := h
    have hp0 : 0 < w (p.1 ⟨i + 1, by omega⟩) := hw _ _ (p.2.2.2 ⟨i + 1, by omega⟩)
    have hl0 : 0 < w (q.1 ⟨i, by omega⟩) := hw _ _ (q.2.2.2 ⟨i, by omega⟩)
    obtain ⟨v, h1, h2, hv, hvj⟩ : ∃ (v : V) (h1 : adj (q.1 ⟨i, by omega⟩) v)
        (h2 : adj v (q.1 ⟨i + 2, by omega⟩)),
        (∀ s : Walk adj n a b, (∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → s.1 k = q.1 k) →
          s.1 ⟨j, by omega⟩ = s.1 ⟨j + 2, by omega⟩ → s.1 ⟨i + 1, by omega⟩ = v) ∧
        generator adj (loopWeight w) n a b j (updateWalk q i v h1 h2) (updateWalk q i v h1 h2) =
          w (q.1 ⟨i, by omega⟩) / w v := by
      rcases hij with hij | hij
      · have h2 := q.2.2.2 ⟨i + 2, by omega⟩
        have h1 : adj (q.1 ⟨i, by omega⟩) (q.1 ⟨i + 3, by omega⟩) := hq ▸ h2
        refine ⟨q.1 ⟨i + 3, by omega⟩, h1, hs _ _ h2, fun s h3 h4 => ?_, ?_⟩
        · rw [← h3 _ (by simp), show (⟨i + 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ from
            Fin.ext hij, h4]
          exact congrArg s.1 (Fin.ext (by simp; omega))
        · have e0 : (updateWalk q i _ h1 (hs _ _ h2)).1 ⟨j, by omega⟩ = q.1 ⟨i + 3, by omega⟩ := by
            rw [show (⟨j, by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ from Fin.ext hij.symm]
            exact updateWalk_apply_self _ _ _ _ _
          have e1 : (updateWalk q i _ h1 (hs _ _ h2)).1 ⟨j + 1, by omega⟩ = q.1 ⟨i, by omega⟩ := by
            rw [updateWalk_apply_of_ne _ _ _ _ _ (by simp; omega), hq]
            exact congrArg q.1 (Fin.ext (by simp; omega))
          have e2 : (updateWalk q i _ h1 (hs _ _ h2)).1 ⟨j + 2, by omega⟩ =
              q.1 ⟨i + 3, by omega⟩ := by
            rw [updateWalk_apply_of_ne _ _ _ _ _ (by simp; omega)]
            exact congrArg q.1 (Fin.ext (by simp; omega))
          rw [loopGenerator_of_forall (fun _ _ => rfl) (e0.trans e2.symm), e0, e1,
            Real.sqrt_mul_self hl0.le]
      · have h2 := q.2.2.2 ⟨j, by omega⟩
        have h2' : adj (q.1 ⟨j, by omega⟩) (q.1 ⟨i, by omega⟩) := by
          rw [show (⟨i, by omega⟩ : Fin (n + 1)) = ⟨j + 1, by omega⟩ from Fin.ext hij.symm]
          exact h2
        have h1 : adj (q.1 ⟨j, by omega⟩) (q.1 ⟨i + 2, by omega⟩) := hq ▸ h2'
        refine ⟨q.1 ⟨j, by omega⟩, hs _ _ h2', h1, fun s h3 h4 => ?_, ?_⟩
        · rw [← h3 _ (by simp; omega), h4]
          exact congrArg s.1 (Fin.ext (by simp; omega))
        · have e0 : (updateWalk q i _ (hs _ _ h2') h1).1 ⟨j, by omega⟩ = q.1 ⟨j, by omega⟩ :=
            updateWalk_apply_of_ne _ _ _ _ _ (by simp; omega)
          have e1 : (updateWalk q i _ (hs _ _ h2') h1).1 ⟨j + 1, by omega⟩ = q.1 ⟨i, by omega⟩ := by
            rw [updateWalk_apply_of_ne _ _ _ _ _ (by simp; omega)]
            exact congrArg q.1 (Fin.ext hij)
          have e2 : (updateWalk q i _ (hs _ _ h2') h1).1 ⟨j + 2, by omega⟩ =
              q.1 ⟨j, by omega⟩ := by
            rw [show (⟨j + 2, by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ from
              Fin.ext (by simp; omega)]
            exact updateWalk_apply_self _ _ _ _ _
          rw [loopGenerator_of_forall (fun _ _ => rfl) (e0.trans e2.symm), e0, e1,
            Real.sqrt_mul_self hl0.le]
    have hr : ∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → (updateWalk q i v h1 h2).1 k = q.1 k :=
      fun k hk => updateWalk_apply_of_ne _ _ _ _ _ hk
    have hv0 : 0 < w v := hw _ _ h2
    have huniq : ∀ s r, generator adj (loopWeight w) n a b i p r *
        generator adj (loopWeight w) n a b j r s *
        generator adj (loopWeight w) n a b i s q ≠ 0 →
        s = updateWalk q i v h1 h2 ∧ r = updateWalk q i v h1 h2 := fun s r hne => by
      have e1 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have e2 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have e3 := right_ne_zero_of_mul hne
      have hsu : s = updateWalk q i v h1 h2 := Subtype.ext (funext fun k => by
        obtain ⟨a3, -⟩ := forall_of_loopGenerator_ne_zero e3
        by_cases hk : (k : ℕ) = i + 1
        · rw [show k = ⟨i + 1, by omega⟩ from Fin.ext hk, updateWalk_apply_self]
          exact hv s a3 (forall_of_loopGenerator_ne_zero e2).2
        · exact (a3 k hk).trans (hr k hk).symm)
      exact ⟨hsu, (eq_of_three_ne_zero hij e1 e2 e3).1.trans hsu⟩
    rw [Finset.sum_eq_single (updateWalk q i v h1 h2),
      Finset.sum_eq_single (updateWalk q i v h1 h2), hvj, loopGenerator_of_forall hr hq,
      loopGenerator_of_forall h hq,
      loopGenerator_of_forall (fun j hj => (h j hj).trans (hr j hj).symm) (by
          rw [hr _ (by simp), hr _ (by simp)]
          exact hq), updateWalk_apply_self, hr _ (by simp), Real.sqrt_mul hp0.le,
        Real.sqrt_mul hv0.le, Real.sqrt_mul hp0.le]
    · field_simp
      rw [Real.sq_sqrt hv0.le]
    · exact fun r _ hr' => by_contra fun hne => hr' (huniq _ _ hne).2
    · exact fun h' => absurd (Finset.mem_univ _) h'
    · exact fun s _ hs' => Finset.sum_eq_zero fun r _ => by_contra fun hne => hs' (huniq _ _ hne).1
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [show generator adj (loopWeight w) n a b i p q = 0 from by_contra fun hne =>
      h (forall_of_loopGenerator_ne_zero hne)]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => by_contra fun hne => h ?_
    exact (eq_of_three_ne_zero hij (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne)).2

end Relations

/-- On the line graph with the vertices `1, …, r - 1` and the weights `sin (π v / r)` the matrices
on the walks from `1` are those of the path model of Aharonov, Jones and Landau. -/
theorem loopGenerator_lineAdj {r n ℓ : ℕ} (h1 : 1 < r) (hℓ : ℓ < r) (i : Fin (n - 1)) :
    generator (lineAdj r) (loopWeight fun v => JonesRep.weight r v) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ i =
      (JonesRep.tl r n ℓ i).submatrix (walkOfPath h1 hℓ).symm (walkOfPath h1 hℓ).symm := by
  ext1 p q
  obtain ⟨p, rfl⟩ := (walkOfPath h1 hℓ).surjective p
  obtain ⟨q, rfl⟩ := (walkOfPath h1 hℓ).surjective q
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, generator,
    Matrix.of_apply, loopWeight, ← ite_and, JonesRep.tl, q.vertex_eq (by omega),
    q.vertex_eq (by omega), q.vertex_eq (by omega), p.vertex_eq (by omega)]
  exact if_congr (and_congr Iff.rfl Fin.ext_iff) rfl rfl

end Published3.FaceModel
