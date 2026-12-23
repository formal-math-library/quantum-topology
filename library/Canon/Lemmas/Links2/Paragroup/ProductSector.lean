import Canon.Lemmas.Links2.Paragroup.SectorAmplitude

/-!
# The sector of a product of connections

The sector of a product of two connections is the sector of the first one, followed by the sector of
the second one in every entry.

## Main results

* `Published2.Paragroup.BiunitaryConnection.sector_product`
-/

open Matrix
open scoped Kronecker

namespace Published2.Paragroup.BiunitaryConnection

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] [Nonempty U] [Nonempty V] [Nonempty W]
  {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}

/-- The amplitudes vanish between paths that do not start at the ends of the vertical edge. -/
theorem rowAmp_eq_zero (α : BiunitaryConnection K L) (s : α.SectorIndex) :
    ∀ {n : ℕ} {d : V} (q : (L.strings L.even).Path n d) {b : U} (p : (K.strings K.even).Path n b)
      (m : α.Edge b d), q.entry ≠ s.1 ∨ p.entry ≠ s.2.1 → α.rowAmp s n d q ⟨b, p, m⟩ = 0
  | _, _, .start _, _, .start _, m, h => by
    rw [rowAmp_zero, if_neg]
    rintro rfl
    exact h.elim (fun h => h rfl) fun h => h rfl
  | _, _, .snoc l q, _, .snoc k p, m, h => by
    rw [rowAmp_succ]
    exact Finset.sum_eq_zero fun m' _ => by rw [rowAmp_eq_zero α s q p m' h, zero_mul]

variable (α : BiunitaryConnection K L) (β : BiunitaryConnection L M)

/-- The vertical edge of `α` in a vertical edge of the product. -/
def upperIndex (r : (α.product β).SectorIndex) : α.SectorIndex :=
  ⟨r.2.2.2.1, r.2.1, r.2.2.1, r.2.2.2.2.1⟩

/-- The vertical edge of `β` in a vertical edge of the product. -/
def lowerIndex (r : (α.product β).SectorIndex) : β.SectorIndex :=
  ⟨r.1, r.2.2.2.1, ⟨(α.side_eq _ _ r.2.2.2.2.1).symm.trans r.2.2.1.down⟩, r.2.2.2.2.2⟩

private theorem rowAmp_product_zero (r : (α.product β).SectorIndex) {d : W}
    (h : (M.strings M.even).Start d) {b : U} (h' : (K.strings K.even).Start b) {c : V}
    (m : α.Edge b c) (m' : β.Edge c d) :
    (α.product β).rowAmp r 0 d (.start h) ⟨b, .start h', c, m, m'⟩ =
      ∑ η : (L.strings L.even).Path 0 c, β.rowAmp (lowerIndex α β r) 0 d (.start h) ⟨c, η, m'⟩ *
        α.rowAmp (upperIndex α β r) 0 c η ⟨b, .start h', m⟩ := by
  classical
  have h1 : (L.strings L.even).Start c := ⟨(α.side_eq _ _ m).symm.trans h'.down⟩
  refine (rowAmp_zero (α.product β) r h b h' ⟨c, m, m'⟩).trans (Eq.symm ?_)
  rw [Finset.sum_eq_single (.start h1), rowAmp_zero, rowAmp_zero, ite_zero_mul_ite_zero, one_mul]
  · refine if_congr ⟨fun ⟨h2, h3⟩ => ?_, fun h2 => ?_⟩ rfl rfl
    · obtain ⟨e, a, ha, c', m₁, m₁'⟩ := r
      cases h3
      cases h2
      rfl
    · subst h2
      exact ⟨rfl, rfl⟩
  · rintro (_ | _) - h2
    exact (h2 (congrArg _ (Subsingleton.elim _ _))).elim
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The paths in `L` with one edge more, sorted by their last edge. -/
private def snocEquiv (L : WeightedGraph V) (n : ℕ) (c : V) :
    (L.strings L.even).Path (n + 1) c ≃
      Σ c₀, Fin (L.graph.adj c₀ c) × (L.strings L.even).Path n c₀ where
  toFun | .snoc e η => ⟨e.source, e.index, η⟩
  invFun x := .snoc ⟨x.1, x.2.1⟩ x.2.2
  left_inv | .snoc _ _ => rfl
  right_inv _ := rfl

private theorem sum_four {A B I P : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype P]
    (f : P → B → ℂ) (g : P → A → ℂ) (u : A → I → ℂ) (v : I → B → ℂ) :
    ∑ x : A × B, (∑ η, f η x.2 * g η x.1) * ∑ i, u x.1 i * v i x.2 =
      ∑ y : I × P, (∑ b, f y.2 b * v y.1 b) * ∑ a, g y.2 a * u a y.1 := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun η _ => ?_)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The amplitudes of a product** are the products of the amplitudes of the factors, summed over
the paths in the middle. -/
theorem rowAmp_product (r : (α.product β).SectorIndex) {n : ℕ} {d : W}
    (q : (M.strings M.even).Path n d) {b : U} (p : (K.strings K.even).Path n b) {c : V}
    (m : α.Edge b c) (m' : β.Edge c d) :
    (α.product β).rowAmp r n d q ⟨b, p, c, m, m'⟩ =
      ∑ η : (L.strings L.even).Path n c, β.rowAmp (lowerIndex α β r) n d q ⟨c, η, m'⟩ *
        α.rowAmp (upperIndex α β r) n c η ⟨b, p, m⟩ := by
  induction n generalizing d b c with
  | zero =>
    cases q with | start h
    cases p with | start h'
    exact rowAmp_product_zero α β r h h' m m'
  | succ n ih =>
    cases q with | snoc l q
    cases p with | snoc k p
    refine (rowAmp_succ (α.product β) r l q k p ⟨c, m, m'⟩).trans ?_
    have h1 (x : Σ c₀, α.Edge k.source c₀ × β.Edge c₀ l.source) :
        (α.product β).rowAmp r n l.source q ⟨k.source, p, x⟩ *
          (α.product β).value k.index x ⟨c, m, m'⟩ l.index =
        (∑ η : (L.strings L.even).Path n x.1,
          β.rowAmp (lowerIndex α β r) n l.source q ⟨x.1, η, x.2.2⟩ *
            α.rowAmp (upperIndex α β r) n x.1 η ⟨k.source, p, x.2.1⟩) *
              ∑ i, α.value k.index x.2.1 m i * β.value i x.2.2 m' l.index :=
      congrArg (· * _) (ih q p x.2.1 x.2.2)
    have h2 (x : Σ c₀, Fin (L.graph.adj c₀ c) × (L.strings L.even).Path n c₀) :
        β.rowAmp (lowerIndex α β r) (n + 1) d (.snoc l q) ⟨c, (snocEquiv L n c).symm x, m'⟩ *
          α.rowAmp (upperIndex α β r) (n + 1) c ((snocEquiv L n c).symm x) ⟨b, .snoc k p, m⟩ =
        (∑ n' : β.Edge x.1 l.source, β.rowAmp (lowerIndex α β r) n l.source q ⟨x.1, x.2.2, n'⟩ *
          β.value x.2.1 n' m' l.index) *
        ∑ n₁ : α.Edge k.source x.1, α.rowAmp (upperIndex α β r) n x.1 x.2.2 ⟨k.source, p, n₁⟩ *
          α.value k.index n₁ m x.2.1 :=
      congrArg₂ (· * ·) (rowAmp_succ β _ l q ⟨x.1, x.2.1⟩ x.2.2 m')
        (rowAmp_succ α _ ⟨x.1, x.2.1⟩ x.2.2 k p m)
    refine (Fintype.sum_congr _ _ h1).trans ?_
    rw [← Equiv.sum_comp (snocEquiv L n c).symm, Fintype.sum_congr _ _ h2, Fintype.sum_sigma,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun c₀ _ => sum_four
      (fun η n' => β.rowAmp (lowerIndex α β r) n l.source q ⟨c₀, η, n'⟩)
      (fun η n₁ => α.rowAmp (upperIndex α β r) n c₀ η ⟨k.source, p, n₁⟩)
      (fun n₁ i => α.value k.index n₁ m i) fun i n' => β.value i n' m' l.index

/-- The paths in `K` that go down an edge of `α` and an edge of `β`, sorted by the vertex between
these edges. -/
private def downEquiv (n : ℕ) (d : W) :
    (Σ b, (K.strings K.even).Path n b × Σ c, α.Edge b c × β.Edge c d) ≃
      Σ c, (Σ b, (K.strings K.even).Path n b × α.Edge b c) × β.Edge c d where
  toFun x := ⟨x.2.2.1, ⟨x.1, x.2.1, x.2.2.2.1⟩, x.2.2.2.2⟩
  invFun y := ⟨y.2.1.1, y.2.1.2.1, y.1, y.2.1.2.2, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rowAmp_product_eq (r : (α.product β).SectorIndex) (n : ℕ) (d : W) :
    (α.product β).rowAmp r n d = β.rowAmp (lowerIndex α β r) n d *
      (blockDiagonal' fun c => α.rowAmp (upperIndex α β r) n c ⊗ₖ
        (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)).submatrix id (downEquiv α β n d) := by
  refine Matrix.ext fun q x => ?_
  obtain ⟨b, p, c, m, m'⟩ := x
  have h1 := mul_blockDiagonal'_apply (fun c => α.rowAmp (upperIndex α β r) n c ⊗ₖ
      (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)) (β.rowAmp (lowerIndex α β r) n d) c
        (⟨b, p, m⟩, m') q
  have h2 := rowAmp_product α β r q p m m'
  rw [Fintype.sum_prod_type] at h1
  simp only [kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  exact h2.trans h1.symm

omit [Nonempty V] [Nonempty W] in
private theorem extend_product (n : ℕ) (x : (K.strings K.even).Level n) (d : W) :
    extend (K := K.strings K.even) (α.product β) x d =
      (blockDiagonal' fun c => extend (K := K.strings K.even) α x c ⊗ₖ
        (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)).submatrix (downEquiv α β n d)
          (downEquiv α β n d) := by
  refine Matrix.ext fun y z => ?_
  obtain ⟨b, p, c, m, m'⟩ := y
  obtain ⟨b', p', c', m₁, m₁'⟩ := z
  change (blockDiagonal' fun b => x b ⊗ₖ (1 : Matrix (Σ c, α.Edge b c × β.Edge c d)
      (Σ c, α.Edge b c × β.Edge c d) ℂ)) ⟨b, p, c, m, m'⟩ ⟨b', p', c', m₁, m₁'⟩ =
    (blockDiagonal' fun c => extend (K := K.strings K.even) α x c ⊗ₖ
      (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)) ⟨c, ⟨b, p, m⟩, m'⟩ ⟨c', ⟨b', p', m₁⟩, m₁'⟩
  obtain rfl | hc := eq_or_ne c c'
  · rw [blockDiagonal'_apply_eq (fun c => extend (K := K.strings K.even) α x c ⊗ₖ
      (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)), kroneckerMap_apply, extend]
    obtain rfl | hb := eq_or_ne b b'
    · rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, kroneckerMap_apply, kroneckerMap_apply,
        mul_assoc, one_apply, one_apply, one_apply, ite_zero_mul_ite_zero, one_mul]
      refine congrArg _ (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
      · cases h
        exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ : m = m₁ ∧ m' = m₁' := h
        rfl
    · rw [blockDiagonal'_apply_ne _ _ _ hb, blockDiagonal'_apply_ne _ _ _ hb, zero_mul]
  · rw [blockDiagonal'_apply_ne (fun c => extend (K := K.strings K.even) α x c ⊗ₖ
      (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)) _ _ hc]
    obtain rfl | hb := eq_or_ne b b'
    · rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_ne, mul_zero]
      exact fun h => hc (congrArg Sigma.fst h)
    · rw [blockDiagonal'_apply_ne _ _ _ hb]

omit [Nonempty V] in
private theorem block_mul {P Q : V → Type} {E : V → Type} [∀ c, Fintype (Q c)] [∀ c, Fintype (P c)]
    [∀ c, Fintype (E c)] [∀ c, DecidableEq (E c)] {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Σ c, Q c × E c) (A A' : ∀ c, Matrix (P c) (Q c) ℂ) (x : ∀ c, Matrix (Q c) (Q c) ℂ)
    (B B' : Matrix Y (Σ c, P c × E c) ℂ) :
    B * (blockDiagonal' fun c => A c ⊗ₖ (1 : Matrix (E c) (E c) ℂ)).submatrix id e *
        (blockDiagonal' fun c => x c ⊗ₖ (1 : Matrix (E c) (E c) ℂ)).submatrix e e *
        (B' * (blockDiagonal' fun c => A' c ⊗ₖ (1 : Matrix (E c) (E c) ℂ)).submatrix id e)ᴴ =
      B * (blockDiagonal' fun c => (A c * x c * (A' c)ᴴ) ⊗ₖ (1 : Matrix (E c) (E c) ℂ)) * B'ᴴ := by
  have h (c : V) : (A c * x c * (A' c)ᴴ) ⊗ₖ (1 : Matrix (E c) (E c) ℂ) =
      A c ⊗ₖ (1 : Matrix (E c) (E c) ℂ) * x c ⊗ₖ (1 : Matrix (E c) (E c) ℂ) *
        (A' c ⊗ₖ (1 : Matrix (E c) (E c) ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  simp only [h]
  rw [blockDiagonal'_mul, blockDiagonal'_mul, ← blockDiagonal'_conjTranspose, conjTranspose_mul,
    conjTranspose_submatrix]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (submatrix _ e e), submatrix_mul_equiv,
    ← Matrix.mul_assoc (submatrix _ id e), submatrix_mul_equiv]
  simp only [Matrix.mul_assoc, submatrix_id_id]

/-- **The sector of a product** is the sector of the first connection, followed by that of the
second one in every entry. -/
theorem sector_product (x : (K.strings K.even).Alg) (r r' : (α.product β).SectorIndex) :
    (α.product β).sector x r r' =
      β.sector (α.sector x (upperIndex α β r) (upperIndex α β r')) (lowerIndex α β r)
        (lowerIndex α β r') := by
  obtain ⟨n, x, rfl⟩ := (K.strings K.even).exists_ofLevel x
  rw [sector_ofLevel_eq, sector_ofLevel_eq α, sector_ofLevel_eq β]
  refine congrArg _ (funext fun d => ?_)
  rw [rowAmp_product_eq, rowAmp_product_eq, extend_product]
  exact block_mul _ _ _ _ _ _

private theorem sector_sector_of_ne (x : (K.strings K.even).Alg) (s t : α.SectorIndex)
    (u v : β.SectorIndex) (h : s.1 ≠ u.2.1) : β.sector (α.sector x s t) u v = 0 := by
  obtain ⟨n, x, rfl⟩ := (K.strings K.even).exists_ofLevel x
  rw [sector_ofLevel_eq α, sector_ofLevel_eq β]
  refine (congrArg _ (funext fun d => ?_)).trans (map_zero ((M.strings M.even).ofLevel n))
  have h1 (c : V) (η η' : (L.strings L.even).Path n c) (hη : η.entry ≠ s.1) :
      (α.rowAmp s n c * extend (K := K.strings K.even) α x c * (α.rowAmp t n c)ᴴ) η η' = 0 := by
    rw [Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun y _ => by
      rw [rowAmp_eq_zero α s η y.2.1 y.2.2 (Or.inl hη), zero_mul]
  have h2 : β.rowAmp u n d * (blockDiagonal' fun c =>
      (α.rowAmp s n c * extend (K := K.strings K.even) α x c * (α.rowAmp t n c)ᴴ) ⊗ₖ
        (1 : Matrix (β.Edge c d) (β.Edge c d) ℂ)) = 0 := by
    refine Matrix.ext fun q z => ?_
    rw [mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y.2.1.entry = s.1
    · rw [rowAmp_eq_zero β u q y.2.1 y.2.2 (Or.inr fun h3 => h (hy.symm.trans h3)), zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      obtain ⟨c, η, m⟩ := y
      obtain ⟨c', η', m'⟩ := z
      obtain rfl | hc := eq_or_ne c c'
      · rw [blockDiagonal'_apply_eq, kroneckerMap_apply, h1 c η η' hy, zero_mul]
      · rw [blockDiagonal'_apply_ne _ _ _ hc]
  exact (congrArg (· * _) h2).trans (Matrix.zero_mul _)

/-- The composite of two sectors vanishes at pairs of edges that cannot be composed. -/
theorem sector_sector_eq_zero (x : (K.strings K.even).Alg) (s t : α.SectorIndex)
    (u v : β.SectorIndex) (h : s.1 ≠ u.2.1 ∨ t.1 ≠ v.2.1) :
    β.sector (α.sector x s t) u v = 0 := by
  rcases h with h | h
  · exact sector_sector_of_ne α β x s t u v h
  · have h1 : α.sector x s t = star (α.sector (star x) t s) := by
      rw [star_sector, star_apply, star_star]
    rw [h1, star_sector, star_apply, sector_sector_of_ne α β (star x) t s v u h, star_zero]

omit [Nonempty W] in
theorem upperIndex_lowerIndex_injective : Function.Injective
    fun r : (α.product β).SectorIndex => (upperIndex α β r, lowerIndex α β r) := by
  rintro ⟨e, a, h, c, m, m'⟩ ⟨e', a', h', c', m₁, m₁'⟩ hr
  obtain ⟨h1, h2⟩ := Prod.mk.inj hr
  cases h1
  cases h2
  rfl

omit [Nonempty W] in
theorem exists_upperIndex_lowerIndex {s : α.SectorIndex} {u : β.SectorIndex} (h : s.1 = u.2.1) :
    ∃ r, (upperIndex α β r, lowerIndex α β r) = (s, u) := by
  obtain ⟨c, a, ha, m⟩ := s
  obtain ⟨e, c', hc, m'⟩ := u
  obtain rfl : c = c' := h
  exact ⟨⟨e, a, ha, c, m, m'⟩, congrArg (fun h : PLift (L.graph.side c = false) =>
    ((⟨c, a, ha, m⟩, ⟨e, c, h, m'⟩) : α.SectorIndex × β.SectorIndex)) (Subsingleton.elim _ _)⟩

end Published2.Paragroup.BiunitaryConnection
