import Canon.Lemmas.JonesRep.LastBraid

/-!
# The induction step of the density theorem for the path model

This file passes from `n` strands to `n + 1` strands in the density theorem for the braid group
representations of the path model. With the notation of `Canon.Lemmas.JonesRep.Joint`:

* `JonesRep.jointSu r n`: the families in the joint Lie algebra whose components are traceless
  and skew-Hermitian; `JonesRep.sectorImage r n s`: their components in the sector `s`;
* `JonesRep.SectorDense r n ℓ`: the traceless skew-Hermitian matrices on the sector `ℓ`,
  extended by zero, lie in the joint Lie algebra;
* `JonesRep.JointDense.succ`: for `r ≥ 5` and `n ≥ 3`, if all sectors on `n` strands are dense
  then all sectors on `n + 1` strands are dense.

In the decomposition of the walks to `s` by their last step, the families that come from `n`
strands give the traceless skew-Hermitian matrices of the two blocks, the conjugation by the
last braid matrix gives a matrix that mixes the two blocks, and the bridge lemma
`JonesRep.linked_of_bridge` gives all traceless skew-Hermitian matrices on the sector. The
sectors are then separated from each other by `JonesRep.single_mem_of_separated`.
-/

namespace JonesRep

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r n m s : ℕ}

/-! ### The Lie algebra of traceless skew-Hermitian families -/

/-- The families in the joint Lie algebra all of whose components are traceless and
skew-Hermitian, as a real subspace. -/
def jointSu (r n : ℕ) : Submodule ℝ (JointAlg r n) where
  carrier := {M | M ∈ jointLie r n ∧ ∀ ℓ, (M ℓ)ᴴ = -M ℓ ∧ (M ℓ).trace = 0}
  add_mem' := by
    rintro M N ⟨hM, hM'⟩ ⟨hN, hN'⟩
    refine ⟨jointLie_add hM hN, fun ℓ => ⟨?_, ?_⟩⟩
    · rw [Pi.add_apply, conjTranspose_add, (hM' ℓ).1, (hN' ℓ).1, neg_add]
    · rw [Pi.add_apply, trace_add, (hM' ℓ).2, (hN' ℓ).2, add_zero]
  zero_mem' := ⟨jointLie_zero, fun ℓ => by simp⟩
  smul_mem' := by
    rintro c M ⟨hM, hM'⟩
    refine ⟨jointLie_smul c hM, fun ℓ => ⟨?_, ?_⟩⟩
    · rw [Pi.smul_apply, conjTranspose_smul, (hM' ℓ).1, smul_neg]
      simp
    · rw [Pi.smul_apply, trace_smul, (hM' ℓ).2, smul_zero]

/-- The traceless skew-Hermitian families of the joint Lie algebra are stable under the
bracket. -/
theorem jointSu_bracket {X Y : JointAlg r n} (hX : X ∈ jointSu r n) (hY : Y ∈ jointSu r n) :
    X * Y - Y * X ∈ jointSu r n :=
  ⟨jointLie_bracket hX.1 hY.1, fun ℓ =>
    ⟨conjTranspose_bracket (hX.2 ℓ).1 (hY.2 ℓ).1, trace_bracket (X ℓ) (Y ℓ)⟩⟩

/-- The traceless skew-Hermitian families of the joint Lie algebra are stable under
conjugation by a joint braid matrix. -/
theorem jointSu_conj (i : Fin (n - 1)) {X : JointAlg r n} (hX : X ∈ jointSu r n) :
    jointBraid r n i * X * star (jointBraid r n i) ∈ jointSu r n := by
  refine ⟨jointLie_conj i hX.1, fun ℓ => ⟨?_, ?_⟩⟩
  · show (braidMatrix r n ℓ i * X ℓ * star (braidMatrix r n ℓ i))ᴴ =
      -(braidMatrix r n ℓ i * X ℓ * star (braidMatrix r n ℓ i))
    rw [conjTranspose_mul, conjTranspose_mul, (hX.2 ℓ).1, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc]
  · show (braidMatrix r n ℓ i * X ℓ * star (braidMatrix r n ℓ i)).trace = 0
    rw [trace_mul_cycle, mul_eq_one_comm.1 (braidMatrix_mul_star i), Matrix.one_mul, (hX.2 ℓ).2]

/-- Acting on the first `n` steps maps traceless skew-Hermitian families of the joint Lie
algebra to such families. -/
theorem jointSucc_mem_jointSu {X : JointAlg r n} (hX : X ∈ jointSu r n) :
    jointSucc X ∈ jointSu r (n + 1) := by
  have hstar : star X = -X := by
    funext ℓ
    exact (hX.2 ℓ).1
  have hcomp : ∀ ℓ : ℕ, (X.comp ℓ).trace = 0 := by
    intro ℓ
    unfold JointAlg.comp
    split
    · exact (hX.2 _).2
    · exact Matrix.trace_zero _ _
  refine ⟨jointSucc_mem_jointLie hX.1, fun s => ⟨conjTranspose_jointSucc hstar s, ?_⟩⟩
  by_cases h : 0 < (s : ℕ)
  · rw [trace_jointSucc _ s h, hcomp, hcomp, add_zero]
  · unfold jointSucc
    rw [dif_neg h, trace_zero]

/-- A sector of the path model on `n` strands is *dense* when the traceless skew-Hermitian
matrices on it, extended by zero to the other sectors, lie in the joint Lie algebra. -/
def SectorDense (r n ℓ : ℕ) : Prop :=
  ∀ (h : ℓ < r) (X : Matrix (Path r n ℓ) (Path r n ℓ) ℂ), Xᴴ = -X → X.trace = 0 →
    Pi.single (⟨ℓ, h⟩ : Fin r) X ∈ jointSu r n

/-- A family concentrated in one sector lies in `jointSu` when it lies in the joint Lie algebra
and its matrix is traceless and skew-Hermitian. -/
theorem single_mem_jointSu {ℓ : Fin r} {X : Matrix (Path r n ℓ) (Path r n ℓ) ℂ}
    (h : Pi.single ℓ X ∈ jointLie r n) (hX : Xᴴ = -X) (hXt : X.trace = 0) :
    Pi.single ℓ X ∈ jointSu r n := by
  refine ⟨h, fun ℓ' => ?_⟩
  by_cases e : ℓ' = ℓ
  · subst e
    rw [Pi.single_eq_same]
    exact ⟨hX, hXt⟩
  · rw [Pi.single_eq_of_ne e]
    simp

/-- The claim of the induction says that all sectors are dense. -/
theorem jointDense_iff_sectorDense : JointDense r n ↔ ∀ ℓ, SectorDense r n ℓ := by
  constructor
  · intro h ℓ hℓ X hX hXt
    exact single_mem_jointSu (h ⟨ℓ, hℓ⟩ X hX hXt) hX hXt
  · intro h ℓ X hX hXt
    exact (h ℓ ℓ.2 X hX hXt).1

/-- A sector with at most one walk is dense. -/
theorem sectorDense_of_card_le_one {ℓ : ℕ} (h : Fintype.card (Path r n ℓ) ≤ 1) :
    SectorDense r n ℓ := by
  intro hℓ X hX hXt
  have hsub : Subsingleton (Path r n ℓ) := Fintype.card_le_one_iff_subsingleton.1 h
  rw [eq_zero_of_trace_eq_zero_of_subsingleton hXt, Pi.single_zero]
  exact (jointSu r n).zero_mem

/-- On a sector with at most one walk, the families of `jointSu` vanish. -/
theorem apply_eq_zero_of_card_le_one {ℓ : Fin r} (h : Fintype.card (Path r n ℓ) ≤ 1)
    {M : JointAlg r n} (hM : M ∈ jointSu r n) : M ℓ = 0 := by
  have hsub : Subsingleton (Path r n ℓ) := Fintype.card_le_one_iff_subsingleton.1 h
  exact eq_zero_of_trace_eq_zero_of_subsingleton (hM.2 ℓ).2

/-- The components in the sector `s` of the traceless skew-Hermitian families of the joint Lie
algebra. -/
noncomputable def sectorImage (r n : ℕ) (s : Fin r) : Submodule ℝ (Matrix (Path r n s) (Path r n s) ℂ) :=
  (jointSu r n).map (LinearMap.proj (R := ℝ) (φ := fun ℓ : Fin r =>
    Matrix (Path r n ℓ) (Path r n ℓ) ℂ) s)

/-- The components in a sector are stable under the bracket. -/
theorem lieClosed_sectorImage (s : Fin r) : LieClosed (sectorImage r n s) := by
  rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
  exact ⟨M * N - N * M, jointSu_bracket hM hN, rfl⟩

/-- The components in a sector are stable under conjugation by the braid matrices. -/
theorem conj_mem_sectorImage (s : Fin r) (i : Fin (n - 1))
    {Z : Matrix (Path r n s) (Path r n s) ℂ} (hZ : Z ∈ sectorImage r n s) :
    braidMatrix r n s i * Z * star (braidMatrix r n s i) ∈ sectorImage r n s := by
  obtain ⟨M, hM, rfl⟩ := hZ
  exact ⟨_, jointSu_conj i hM, rfl⟩

/-- The components in a sector are skew-Hermitian. -/
theorem conjTranspose_of_mem_sectorImage {s : Fin r} {Z : Matrix (Path r n s) (Path r n s) ℂ}
    (hZ : Z ∈ sectorImage r n s) : Zᴴ = -Z := by
  obtain ⟨M, hM, rfl⟩ := hZ
  exact (hM.2 s).1


/-! ### Conjugating diagonal root vectors by the last braid matrix -/

/-- The conjugate by the last braid matrix of a diagonal root vector at a walk `P` has a nonzero
entry at `P` and a walk `Q` that agrees with `P` before the last step. -/
theorem conj_suD_last_apply_ne_zero_left (hr : 2 ≤ r) {P P₂ Q : Path r (m + 2) s} (hPP₂ : P ≠ P₂)
    (hQP : Q ≠ P) (hQP₂ : Q ≠ P₂) (ha : P.Agree Q) (hv : Q.vertex m = s) :
    (braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD P P₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩)) P Q ≠ 0 := by
  rw [suD_eq_diagonal, conj_diagonal_last_apply (Ne.symm hQP)]
  simp only [if_pos, if_neg hPP₂, if_neg hQP, if_neg hQP₂, sub_zero, sub_self, mul_zero,
    zero_mul, add_zero]
  exact mul_ne_zero (mul_ne_zero (braidMatrix_apply_self_ne_zero hr _ P) Complex.I_ne_zero)
    ((star_braidMatrix_last_ne_zero_iff (Ne.symm hQP)).2 ⟨ha, hv⟩)

/-- The conjugate by the last braid matrix of a diagonal root vector at a walk `Q` has a nonzero
entry at `Q` and a walk `P` that agrees with `Q` before the last step. -/
theorem conj_suD_last_apply_ne_zero_right (hr : 2 ≤ r) {P Q Q₂ : Path r (m + 2) s}
    (hQQ₂ : Q ≠ Q₂) (hPQ : P ≠ Q) (hPQ₂ : P ≠ Q₂) (ha : P.Agree Q) (hv : Q.vertex m = s) :
    (braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD Q Q₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩)) P Q ≠ 0 := by
  rw [suD_eq_diagonal, conj_diagonal_last_apply hPQ]
  simp only [if_pos, if_neg hQQ₂, if_neg hPQ, if_neg hPQ₂, sub_zero, sub_self, mul_zero,
    zero_mul, zero_add]
  exact mul_ne_zero (mul_ne_zero ((braidMatrix_last_ne_zero_iff hPQ).2 ⟨ha, hv⟩)
    Complex.I_ne_zero) (star_braidMatrix_apply_self_ne_zero hr _ Q)

/-- The conjugate by the last braid matrix of a diagonal root vector at a walk `Q` vanishes at
`Q` and a walk that does not agree with `Q` before the last step. -/
theorem conj_suD_last_apply_eq_zero {P Q Q₂ : Path r (m + 2) s} (hPQ : P ≠ Q) (hPQ₂ : P ≠ Q₂)
    (ha : ¬P.Agree Q) :
    (braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD Q Q₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩)) P Q = 0 := by
  have h0 : braidMatrix r (m + 2) s ⟨m, by omega⟩ P Q = 0 := by
    by_contra h
    exact ha ((braidMatrix_last_ne_zero_iff hPQ).1 h).1
  rw [suD_eq_diagonal, conj_diagonal_last_apply hPQ, h0]
  simp only [if_neg hPQ, if_neg hPQ₂, sub_zero, mul_zero, zero_mul, add_zero]

/-! ### The two blocks of a sector -/

/-- The walks to `s` whose last step comes from above. -/
def highWalks (r m s : ℕ) : Finset (Path r (m + 2) s) :=
  Finset.univ.filter fun P => P.vertex (m + 1) = s + 1

/-- A walk lies in `highWalks` exactly when its last but one vertex is `s + 1`. -/
theorem mem_highWalks {P : Path r (m + 2) s} : P ∈ highWalks r m s ↔ P.vertex (m + 1) = s + 1 := by
  simp [highWalks]

/-- A walk lies outside `highWalks` exactly when its last but one vertex is one less than `s`. -/
theorem notMem_highWalks {P : Path r (m + 2) s} :
    P ∉ highWalks r m s ↔ P.vertex (m + 1) + 1 = s := by
  rw [mem_highWalks]
  have := P.vertex_pred_last
  omega

/-- A walk whose last step comes from above is in the second block. -/
theorem exists_eq_symm_inr (hs0 : 0 < s) (hsr : s < r) {P : Path r (m + 2) s}
    (hP : P ∈ highWalks r m s) :
    ∃ q : Path r (m + 1) (s + 1), P = (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inr q) := by
  obtain ⟨x, rfl⟩ := (pathSuccEquiv r (m + 1) s hs0 hsr).symm.surjective P
  rcases x with q | q
  · have h1 := vertex_pathSuccEquiv_symm_inl hs0 hsr q
    have h2 := mem_highWalks.1 hP
    omega
  · exact ⟨q, rfl⟩

/-- A walk whose last step comes from below is in the first block. -/
theorem exists_eq_symm_inl (hs0 : 0 < s) (hsr : s < r) {P : Path r (m + 2) s}
    (hP : P ∉ highWalks r m s) :
    ∃ q : Path r (m + 1) (s - 1), P = (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl q) := by
  obtain ⟨x, rfl⟩ := (pathSuccEquiv r (m + 1) s hs0 hsr).symm.surjective P
  rcases x with q | q
  · exact ⟨q, rfl⟩
  · have h1 := vertex_pathSuccEquiv_symm_inr hs0 hsr q
    have h2 := notMem_highWalks.1 hP
    omega

/-- The walks of the second block have their last step coming from above. -/
theorem symm_inr_mem_highWalks (hs0 : 0 < s) (hsr : s < r) (q : Path r (m + 1) (s + 1)) :
    (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inr q) ∈ highWalks r m s :=
  mem_highWalks.2 (vertex_pathSuccEquiv_symm_inr hs0 hsr q)

/-- The walks of the first block have their last step coming from below. -/
theorem symm_inl_notMem_highWalks (hs0 : 0 < s) (hsr : s < r) (q : Path r (m + 1) (s - 1)) :
    (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl q) ∉ highWalks r m s := by
  rw [notMem_highWalks, vertex_pathSuccEquiv_symm_inl hs0 hsr q]
  omega

/-- The number of walks whose last step comes from above. -/
theorem card_highWalks (hs0 : 0 < s) (hsr : s < r) :
    (highWalks r m s).card = Fintype.card (Path r (m + 1) (s + 1)) := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun q _ => (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inr q))
    (fun q _ => symm_inr_mem_highWalks hs0 hsr q) (fun q _ q' _ h => ?_) (fun P hP => ?_)
  · exact Sum.inr.inj ((pathSuccEquiv r (m + 1) s hs0 hsr).symm.injective h)
  · obtain ⟨q, rfl⟩ := exists_eq_symm_inr hs0 hsr hP
    exact ⟨q, Finset.mem_univ _, rfl⟩

/-- The number of walks whose last step comes from below. -/
theorem card_compl_highWalks (hs0 : 0 < s) (hsr : s < r) :
    (highWalks r m s)ᶜ.card = Fintype.card (Path r (m + 1) (s - 1)) := by
  rw [Finset.card_compl, card_highWalks hs0 hsr]
  have h : Fintype.card (Path r (m + 2) s) =
      Fintype.card (Path r (m + 1) (s - 1)) + Fintype.card (Path r (m + 1) (s + 1)) :=
    card_path_succ r (m + 1) s hs0 hsr
  omega

/-- If the sector `s + 1` on `m + 1` strands is dense, any two walks to `s` whose last step
comes from above are linked in the sector `s` on `m + 2` strands. -/
theorem linked_high (hs0 : 0 < s) (hsr : s < r) (hd : SectorDense r (m + 1) (s + 1))
    {j k : Path r (m + 2) s} (hj : j ∈ highWalks r m s) (hk : k ∈ highWalks r m s)
    (hjk : j ≠ k) : Linked (sectorImage r (m + 2) ⟨s, hsr⟩) j k := by
  obtain ⟨q, rfl⟩ := exists_eq_symm_inr hs0 hsr hj
  obtain ⟨q', rfl⟩ := exists_eq_symm_inr hs0 hsr hk
  have hqq' : q ≠ q' := fun h => hjk (by rw [h])
  have hs1 : s + 1 < r := by
    have := q.vertex_lt (Nat.lt_succ_self (m + 1))
    rwa [q.vertex_last] at this
  constructor
  · refine ⟨jointSucc (Pi.single ⟨s + 1, hs1⟩ (suA q q')),
      jointSucc_mem_jointSu (hd hs1 _ (suA_conjTranspose q q') (suA_trace hqq')), ?_⟩
    exact (jointSucc_single_succ hs0 hs1 _).trans (submatrix_fromBlocks_suA_inr _ q q')
  · refine ⟨jointSucc (Pi.single ⟨s + 1, hs1⟩ (suS q q')),
      jointSucc_mem_jointSu (hd hs1 _ (suS_conjTranspose q q') (suS_trace hqq')), ?_⟩
    exact (jointSucc_single_succ hs0 hs1 _).trans (submatrix_fromBlocks_suS_inr _ q q')

/-- If the sector `s - 1` on `m + 1` strands is dense, any two walks to `s` whose last step
comes from below are linked in the sector `s` on `m + 2` strands. -/
theorem linked_low (hs0 : 0 < s) (hsr : s < r) (hd : SectorDense r (m + 1) (s - 1))
    {j k : Path r (m + 2) s} (hj : j ∉ highWalks r m s) (hk : k ∉ highWalks r m s)
    (hjk : j ≠ k) : Linked (sectorImage r (m + 2) ⟨s, hsr⟩) j k := by
  obtain ⟨q, rfl⟩ := exists_eq_symm_inl hs0 hsr hj
  obtain ⟨q', rfl⟩ := exists_eq_symm_inl hs0 hsr hk
  have hqq' : q ≠ q' := fun h => hjk (by rw [h])
  have hs1 : s - 1 < r := by omega
  constructor
  · refine ⟨jointSucc (Pi.single ⟨s - 1, hs1⟩ (suA q q')),
      jointSucc_mem_jointSu (hd hs1 _ (suA_conjTranspose q q') (suA_trace hqq')), ?_⟩
    exact (jointSucc_single_pred hs0 hsr _).trans (submatrix_fromBlocks_suA_inl _ q q')
  · refine ⟨jointSucc (Pi.single ⟨s - 1, hs1⟩ (suS q q')),
      jointSucc_mem_jointSu (hd hs1 _ (suS_conjTranspose q q') (suS_trace hqq')), ?_⟩
    exact (jointSucc_single_pred hs0 hsr _).trans (submatrix_fromBlocks_suS_inl _ q q')

/-- The conjugate by the last braid matrix of a component in a sector. -/
theorem conj_last_mem_sectorImage (hsr : s < r)
    {Z : Matrix (Path r (m + 2) s) (Path r (m + 2) s) ℂ}
    (hZ : Z ∈ sectorImage r (m + 2) ⟨s, hsr⟩) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ * Z *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩) ∈ sectorImage r (m + 2) ⟨s, hsr⟩ :=
  conj_mem_sectorImage ⟨s, hsr⟩ ⟨m, by omega⟩ hZ

/-- **A sector from its two blocks.** If the sectors `s - 1` and `s + 1` on `m + 1` strands are
dense, and the numbers of walks in the two blocks of the sector `s` on `m + 2` strands are not
`1, 1` or `2, 2`, then every traceless skew-Hermitian matrix on the sector `s` is the component
of a family of the joint Lie algebra. -/
theorem mem_sectorImage_of_bridge (hr : 2 ≤ r) (hs0 : 0 < s) (hsr : s < r)
    (hlow : SectorDense r (m + 1) (s - 1)) (hhigh : SectorDense r (m + 1) (s + 1))
    (hsize : Fintype.card (Path r (m + 1) (s - 1)) ≠ 0 →
      Fintype.card (Path r (m + 1) (s + 1)) ≠ 0 →
      2 ≤ Fintype.card (Path r (m + 1) (s - 1)) ∧ Nonempty (Path r m s) ∧
        (3 ≤ Fintype.card (Path r (m + 1) (s + 1)) ∨
          3 ≤ Fintype.card (Path r (m + 1) (s - 1)) ∨
          Fintype.card (Path r (m + 1) (s + 1)) = 1))
    {Z : Matrix (Path r (m + 2) s) (Path r (m + 2) s) ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Z ∈ sectorImage r (m + 2) ⟨s, hsr⟩ := by
  have hL : LieClosed (sectorImage r (m + 2) ⟨s, hsr⟩) := lieClosed_sectorImage _
  have hT : ∀ j ∈ highWalks r m s, ∀ k ∈ highWalks r m s, j ≠ k →
      Linked (sectorImage r (m + 2) ⟨s, hsr⟩) j k :=
    fun j hj k hk hjk => linked_high hs0 hsr hhigh hj hk hjk
  have hT' : ∀ j, j ∉ highWalks r m s → ∀ k, k ∉ highWalks r m s → j ≠ k →
      Linked (sectorImage r (m + 2) ⟨s, hsr⟩) j k :=
    fun j hj k hk hjk => linked_low hs0 hsr hlow hj hk hjk
  have all : ∀ j k, j ≠ k → Linked (sectorImage r (m + 2) ⟨s, hsr⟩) j k := by
    by_cases ha : Fintype.card (Path r (m + 1) (s - 1)) = 0
    · intro j k hjk
      have key : ∀ P : Path r (m + 2) s, P ∈ highWalks r m s := by
        intro P
        by_contra hP
        obtain ⟨q, -⟩ := exists_eq_symm_inl hs0 hsr hP
        exact (Fintype.card_eq_zero_iff.1 ha).false q
      exact hT j (key j) k (key k) hjk
    by_cases hb : Fintype.card (Path r (m + 1) (s + 1)) = 0
    · intro j k hjk
      have key : ∀ P : Path r (m + 2) s, P ∉ highWalks r m s := by
        intro P hP
        obtain ⟨q, -⟩ := exists_eq_symm_inr hs0 hsr hP
        exact (Fintype.card_eq_zero_iff.1 hb).false q
      exact hT' j (key j) k (key k) hjk
    obtain ⟨h2, ⟨w⟩, hsz⟩ := hsize ha hb
    have hs1 : 1 < s := by
      obtain ⟨q⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero ha)
      have := q.vertex_ne_zero (Nat.lt_succ_self (m + 1))
      rw [q.vertex_last] at this
      omega
    have hs1r : s + 1 < r := by
      obtain ⟨q⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hb)
      have := q.vertex_lt (Nat.lt_succ_self (m + 1))
      rwa [q.vertex_last] at this
    obtain ⟨P, hPm, hPlow⟩ := exists_path_vertex_eq w hs1
    obtain ⟨Q, hPQ, hQv⟩ := exists_agree_vertex_eq P hPm (x := s + 1) (by omega) hs1r (Or.inr rfl)
    have hPT : P ∉ highWalks r m s := notMem_highWalks.2 hPlow
    have hQT : Q ∈ highWalks r m s := mem_highWalks.2 hQv
    obtain ⟨p, hp⟩ := exists_eq_symm_inl hs0 hsr hPT
    obtain ⟨p₂, hp₂⟩ := Fintype.exists_ne_of_one_lt_card h2 p
    have hP₂T := symm_inl_notMem_highWalks (m := m) hs0 hsr p₂
    have hPP₂ : P ≠ (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl p₂) := by
      rw [hp]
      intro h
      exact hp₂ (Sum.inl.inj ((pathSuccEquiv r (m + 1) s hs0 hsr).symm.injective h)).symm
    have hQP : Q ≠ P := fun h => hPT (h ▸ hQT)
    have hQP₂ : Q ≠ (pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl p₂) :=
      fun h => hP₂T (h ▸ hQT)
    have hD := (hT' P hPT _ hP₂T hPP₂).suD_mem hL hPP₂
    have hW := conj_last_mem_sectorImage hsr hD
    have hWs := conjTranspose_of_mem_sectorImage hW
    have hQm : Q.vertex m = s := by
      rw [← hPQ.vertex_eq (by omega : m ≠ m + 1)]
      exact hPm
    have hne := conj_suD_last_apply_ne_zero_left (by omega : 2 ≤ r) hPP₂ hQP hQP₂ hPQ hQm
    refine linked_of_bridge hL hT hT' hW hWs hPT hQT hne ?_
    rw [card_highWalks hs0 hsr, card_compl_highWalks hs0 hsr]
    omega
  exact mem_of_linked hL (T := Finset.univ) (fun j _ k _ hjk => all j k hjk) hZ hZt
    (fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-! ### Separating the sectors -/

/-- A diagonal root vector is not zero. -/
theorem suD_ne_zero {N : Type*} [DecidableEq N] {j k : N} (hjk : j ≠ k) : suD j k ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h j) j
  simp [suD, Ne.symm hjk] at h1

/-- The entries of a diagonal root vector off the diagonal vanish. -/
theorem suD_apply_of_ne {N : Type*} [DecidableEq N] (j k : N) {a b : N} (hab : a ≠ b) :
    suD j k a b = 0 := by
  rw [suD_eq_diagonal, Matrix.diagonal_apply_ne _ hab]

/-- A diagonal root vector of the first block, acting on the walks with one more step. -/
theorem jointSucc_single_suD_pred (hs0 : 0 < s) (hsr : s < r) (p p₂ : Path r (m + 1) (s - 1)) :
    jointSucc (Pi.single (⟨s - 1, by omega⟩ : Fin r) (suD p p₂) : JointAlg r (m + 1)) ⟨s, hsr⟩ =
      suD ((pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl p))
        ((pathSuccEquiv r (m + 1) s hs0 hsr).symm (Sum.inl p₂)) :=
  (jointSucc_single_pred hs0 hsr _).trans (submatrix_fromBlocks_suD_inl _ p p₂)

/-- A diagonal root vector of the second block, acting on the walks with one more step. -/
theorem jointSucc_single_suD_succ (hs0 : 0 < s) (hsr : s + 1 < r)
    (q q₂ : Path r (m + 1) (s + 1)) :
    jointSucc (Pi.single (⟨s + 1, hsr⟩ : Fin r) (suD q q₂) : JointAlg r (m + 1))
        ⟨s, by omega⟩ =
      suD ((pathSuccEquiv r (m + 1) s hs0 (by omega)).symm (Sum.inr q))
        ((pathSuccEquiv r (m + 1) s hs0 (by omega)).symm (Sum.inr q₂)) :=
  (jointSucc_single_succ hs0 hsr _).trans (submatrix_fromBlocks_suD_inr _ q q₂)

/-- If the sector `s - 1` on `m + 1` strands is dense and has at least two walks, some family of
the joint Lie algebra on `m + 2` strands is nonzero in the sector `s` and vanishes in all
sectors other than `s - 2` and `s`. -/
theorem exists_apply_ne_zero_low (hs0 : 0 < s) (hsr : s < r)
    (hd : SectorDense r (m + 1) (s - 1)) (h2 : 2 ≤ Fintype.card (Path r (m + 1) (s - 1))) :
    ∃ X ∈ jointSu r (m + 2), X ⟨s, hsr⟩ ≠ 0 ∧
      ∀ s' : Fin r, (s' : ℕ) - 1 ≠ s - 1 → (s' : ℕ) + 1 ≠ s - 1 → X s' = 0 := by
  obtain ⟨p⟩ : Nonempty (Path r (m + 1) (s - 1)) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p₂, hp₂⟩ := Fintype.exists_ne_of_one_lt_card h2 p
  have hs1 : s - 1 < r := by omega
  refine ⟨jointSucc (Pi.single ⟨s - 1, hs1⟩ (suD p p₂)),
    jointSucc_mem_jointSu (hd hs1 _ (suD_conjTranspose p p₂) (suD_trace p p₂)), ?_, ?_⟩
  · rw [jointSucc_single_suD_pred hs0 hsr]
    exact suD_ne_zero fun h =>
      hp₂ (Sum.inl.inj ((pathSuccEquiv r (m + 1) s hs0 hsr).symm.injective h)).symm
  · intro s' h1 h2
    exact jointSucc_single_eq_zero hs1 _ s' h1 h2

/-- If the sector `s + 1` on `m + 1` strands is dense and has at least two walks, some family of
the joint Lie algebra on `m + 2` strands is nonzero in the sector `s` and vanishes in all
sectors other than `s` and `s + 2`. -/
theorem exists_apply_ne_zero_high (hs0 : 0 < s) (hsr : s < r)
    (hd : SectorDense r (m + 1) (s + 1)) (h2 : 2 ≤ Fintype.card (Path r (m + 1) (s + 1))) :
    ∃ X ∈ jointSu r (m + 2), X ⟨s, hsr⟩ ≠ 0 ∧
      ∀ s' : Fin r, (s' : ℕ) - 1 ≠ s + 1 → (s' : ℕ) + 1 ≠ s + 1 → X s' = 0 := by
  obtain ⟨q⟩ : Nonempty (Path r (m + 1) (s + 1)) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨q₂, hq₂⟩ := Fintype.exists_ne_of_one_lt_card h2 q
  have hs1 : s + 1 < r := by
    have := q.vertex_lt (Nat.lt_succ_self (m + 1))
    rwa [q.vertex_last] at this
  refine ⟨jointSucc (Pi.single ⟨s + 1, hs1⟩ (suD q q₂)),
    jointSucc_mem_jointSu (hd hs1 _ (suD_conjTranspose q q₂) (suD_trace q q₂)), ?_, ?_⟩
  · rw [jointSucc_single_suD_succ hs0 hs1]
    exact suD_ne_zero fun h =>
      hq₂ (Sum.inr.inj ((pathSuccEquiv r (m + 1) s hs0 hsr).symm.injective h)).symm
  · intro s' h1 h2
    exact jointSucc_single_eq_zero hs1 _ s' h1 h2

/-- The conjugate by the last braid matrix of a diagonal root vector at two walks from below,
one of which is at the last vertex two steps before the end, is a different matrix. -/
theorem conj_suD_sub_ne_zero_low (hr : 2 ≤ r) (hs1r : s + 1 < r) {P P₂ : Path r (m + 2) s}
    (hPP₂ : P ≠ P₂) (hP : P ∉ highWalks r m s) (hP₂ : P₂ ∉ highWalks r m s)
    (hPm : P.vertex m = s) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD P P₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩) - suD P P₂ ≠ 0 := by
  obtain ⟨Q, hPQ, hQv⟩ := exists_agree_vertex_eq P hPm (x := s + 1) (by omega) hs1r (Or.inr rfl)
  have hQT : Q ∈ highWalks r m s := mem_highWalks.2 hQv
  have hQP : Q ≠ P := fun h => hP (h ▸ hQT)
  have hQP₂ : Q ≠ P₂ := fun h => hP₂ (h ▸ hQT)
  have hQm : Q.vertex m = s := by
    rw [← hPQ.vertex_eq (by omega : m ≠ m + 1)]
    exact hPm
  intro h
  have h1 := congrFun (congrFun h P) Q
  rw [Matrix.sub_apply, Matrix.zero_apply, suD_apply_of_ne P P₂ (Ne.symm hQP), sub_zero] at h1
  exact conj_suD_last_apply_ne_zero_left hr hPP₂ hQP hQP₂ hPQ hQm h1

/-- The conjugate by the last braid matrix of a diagonal root vector at two walks from above,
one of which is at the last vertex two steps before the end, is a different matrix. -/
theorem conj_suD_sub_ne_zero_high (hr : 2 ≤ r) (hs1 : 1 < s) (hsr : s < r)
    {Q Q₂ : Path r (m + 2) s} (hQQ₂ : Q ≠ Q₂) (hQ : Q ∈ highWalks r m s)
    (hQ₂ : Q₂ ∈ highWalks r m s) (hQm : Q.vertex m = s) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD Q Q₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩) - suD Q Q₂ ≠ 0 := by
  obtain ⟨P, hQP, hPv⟩ := exists_agree_vertex_eq Q hQm (x := s - 1) (by omega) (by omega)
    (Or.inl (by omega))
  have hPT : P ∉ highWalks r m s := notMem_highWalks.2 (by omega)
  have hPQ : P ≠ Q := fun h => hPT (h ▸ hQ)
  have hPQ₂ : P ≠ Q₂ := fun h => hPT (h ▸ hQ₂)
  intro h
  have h1 := congrFun (congrFun h P) Q
  rw [Matrix.sub_apply, Matrix.zero_apply, suD_apply_of_ne Q Q₂ hPQ, sub_zero] at h1
  exact conj_suD_last_apply_ne_zero_right hr hQQ₂ hPQ hPQ₂ hQP.symm hQm h1

/-- The conjugation by the last braid matrix fixes a diagonal root vector at two walks that are
not at the last vertex two steps before the end. -/
theorem conj_suD_last_eq_self {Z Z₂ : Path r (m + 2) s} (hZ : Z.vertex m ≠ s)
    (hZ₂ : Z₂.vertex m ≠ s) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ * suD Z Z₂ *
      star (braidMatrix r (m + 2) s ⟨m, by omega⟩) = suD Z Z₂ := by
  rw [suD_eq_diagonal]
  apply conj_diagonal_last_eq
  intro P Q ha hv
  have hP : P.vertex m = s := by
    rw [ha.vertex_eq (by omega : m ≠ m + 1)]
    exact hv
  have h1 : P ≠ Z := fun h => hZ (h ▸ hP)
  have h2 : P ≠ Z₂ := fun h => hZ₂ (h ▸ hP)
  have h3 : Q ≠ Z := fun h => hZ (h ▸ hv)
  have h4 : Q ≠ Z₂ := fun h => hZ₂ (h ▸ hv)
  simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- In the sector `1` the last braid matrix is diagonal: conjugation by it fixes the diagonal
matrices. -/
theorem conj_diagonal_last_eq_of_one (b : Path r (m + 2) 1 → ℂ) :
    braidMatrix r (m + 2) 1 ⟨m, by omega⟩ * diagonal b *
      star (braidMatrix r (m + 2) 1 ⟨m, by omega⟩) = diagonal b := by
  apply conj_diagonal_last_eq
  intro P Q ha _
  have h1 := P.vertex_pred_last
  have h2 := Q.vertex_pred_last
  have h3 := P.vertex_ne_zero (by omega : m + 1 < m + 2 + 1)
  have h4 := Q.vertex_ne_zero (by omega : m + 1 < m + 2 + 1)
  rw [ha.eq (by omega)]

/-- On four strands, if the sector `2` on three strands is dense, some family of the joint Lie
algebra vanishes in the sector `1` and not in the sector `3`. -/
theorem exists_apply_one_eq_zero_of_four (hr : 5 ≤ r) (hd : SectorDense r 3 2) :
    ∃ X ∈ jointSu r 4, X ⟨1, by omega⟩ = 0 ∧ X ⟨3, by omega⟩ ≠ 0 := by
  have h3r : 3 < r := by omega
  obtain ⟨w⟩ : Nonempty (Path r 2 3) := Fintype.card_pos_iff.1
    (Nat.pos_of_ne_zero ((card_path_ne_zero_iff (by omega) 2 3).2 (by omega)))
  obtain ⟨P, hPm, hPlow⟩ : ∃ P : Path r 4 3, P.vertex 2 = 3 ∧ P.vertex 3 + 1 = 3 :=
    exists_path_vertex_eq w (by omega)
  have hPT : P ∉ highWalks r 2 3 := notMem_highWalks.2 hPlow
  obtain ⟨p, hp⟩ : ∃ p : Path r 3 2,
      P = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl p) :=
    exists_eq_symm_inl (by omega) h3r hPT
  have h2 : 1 < Fintype.card (Path r 3 2) :=
    two_le_card_path hr le_rfl (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p₂, hp₂⟩ := Fintype.exists_ne_of_one_lt_card h2 p
  have hP₂T : (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl p₂) ∉ highWalks r 2 3 :=
    symm_inl_notMem_highWalks (m := 2) (by omega) h3r p₂
  have hPP₂ : P ≠ (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl p₂) := by
    rw [hp]
    intro h
    exact hp₂ (Sum.inl.inj ((pathSuccEquiv r 3 3 (by omega) h3r).symm.injective h)).symm
  have hTmem : jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) ∈
      jointSu r 4 :=
    jointSucc_mem_jointSu (hd (by omega) _ (suD_conjTranspose p p₂) (suD_trace p p₂))
  have hT1 : jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3)
      ⟨1, by omega⟩ = suD ((pathSuccEquiv r 3 1 (by omega) (by omega)).symm (Sum.inr p))
        ((pathSuccEquiv r 3 1 (by omega) (by omega)).symm (Sum.inr p₂)) :=
    jointSucc_single_suD_succ (m := 2) (s := 1) (by omega) (by omega) p p₂
  have hT3 : jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3)
      ⟨3, h3r⟩ = suD ((pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl p))
        ((pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl p₂)) :=
    jointSucc_single_suD_pred (m := 2) (s := 3) (by omega) h3r p p₂
  refine ⟨jointBraid r 4 ⟨2, by omega⟩ *
      jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) *
      star (jointBraid r 4 ⟨2, by omega⟩) -
      jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3),
    (jointSu r 4).sub_mem (jointSu_conj _ hTmem) hTmem, ?_, ?_⟩
  · show braidMatrix r 4 1 ⟨2, by omega⟩ *
        jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) ⟨1, by omega⟩ *
        star (braidMatrix r 4 1 ⟨2, by omega⟩) -
      jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) ⟨1, by omega⟩ = 0
    rw [hT1, suD_eq_diagonal]
    exact sub_eq_zero.2 (conj_diagonal_last_eq_of_one (m := 2) _)
  · show braidMatrix r 4 3 ⟨2, by omega⟩ *
        jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) ⟨3, h3r⟩ *
        star (braidMatrix r 4 3 ⟨2, by omega⟩) -
      jointSucc (Pi.single (⟨2, by omega⟩ : Fin r) (suD p p₂) : JointAlg r 3) ⟨3, h3r⟩ ≠ 0
    rw [hT3, ← hp]
    exact conj_suD_sub_ne_zero_low (m := 2) (by omega) (by omega) hPP₂ hPT hP₂T hPm

/-! ### The induction step -/

/-- A sector with at least two walks has a number of steps larger than its vertex. -/
theorem lt_of_two_le_card_path (hr : 3 ≤ r) {n ℓ : ℕ} (h : 2 ≤ Fintype.card (Path r n ℓ)) :
    1 ≤ ℓ ∧ ℓ < r ∧ ℓ + 1 ≤ n ∧ (n + ℓ) % 2 = 1 := by
  have h1 := (card_path_ne_zero_iff hr n ℓ).1 (by omega)
  have h2 : ¬n ≤ ℓ := fun hle => by
    have := card_path_le_one hr hle
    omega
  omega

/-- All sectors are images of the joint Lie algebra as soon as they are on one strand less. -/
theorem exists_mem_jointSu_apply_eq (hr : 5 ≤ r) (hm : 2 ≤ m)
    (hd : ∀ ℓ, SectorDense r (m + 1) ℓ) (s : Fin r)
    {Z : Matrix (Path r (m + 2) s) (Path r (m + 2) s) ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    ∃ X ∈ jointSu r (m + 2), X s = Z := by
  obtain ⟨s, hsr⟩ := s
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    refine ⟨0, (jointSu r (m + 2)).zero_mem, ?_⟩
    have : IsEmpty (Path r (m + 2) 0) :=
      ⟨fun p => p.vertex_ne_zero (Nat.lt_succ_self _) p.vertex_last⟩
    exact Subsingleton.elim _ _
  · refine mem_sectorImage_of_bridge (by omega) h0 hsr (hd _) (hd _) (fun ha hb => ?_) hZ hZt
    have ha' := (card_path_ne_zero_iff (by omega) (m + 1) (s - 1)).1 ha
    have hb' := (card_path_ne_zero_iff (by omega) (m + 1) (s + 1)).1 hb
    refine ⟨two_le_card_path hr (by omega) (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
    · exact Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero
        ((card_path_ne_zero_iff (by omega) m s).2 (by omega)))
    · rcases Nat.lt_or_ge (s + 1) (m + 1) with hlt | hge
      · exact Or.inl (three_le_card_path hr (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
      · have := card_path_le_one (r := r) (by omega) hge
        exact Or.inr (Or.inr (by omega))

/-- Two sectors on `m + 2` strands are separated by the joint Lie algebra, if all sectors on
`m + 1` strands are dense. -/
theorem separated_of_lt (hr : 5 ≤ r) (hm : 2 ≤ m) (hd : ∀ ℓ, SectorDense r (m + 1) ℓ)
    {s s' : Fin r} (hss' : (s : ℕ) < s') :
    (∃ X ∈ jointSu r (m + 2), X s ≠ 0 ∧ X s' = 0) ∨
      (∃ X ∈ jointSu r (m + 2), X s = 0 ∧ X s' ≠ 0) ∨
      (∀ X ∈ jointSu r (m + 2), X s = 0) ∨ ∀ X ∈ jointSu r (m + 2), X s' = 0 := by
  by_cases c1 : Fintype.card (Path r (m + 2) s) ≤ 1
  · exact Or.inr (Or.inr (Or.inl fun X hX => apply_eq_zero_of_card_le_one c1 hX))
  by_cases c2 : Fintype.card (Path r (m + 2) s') ≤ 1
  · exact Or.inr (Or.inr (Or.inr fun X hX => apply_eq_zero_of_card_le_one c2 hX))
  obtain ⟨s, hsr⟩ := s
  obtain ⟨s', hsr'⟩ := s'
  have b1 := lt_of_two_le_card_path (by omega : 3 ≤ r) (not_le.1 c1)
  have b2 := lt_of_two_le_card_path (by omega : 3 ≤ r) (not_le.1 c2)
  simp only at hss' b1 b2
  rcases Nat.lt_or_ge s 2 with hs | hs
  · -- the sector `1`
    have hs1 : s = 1 := by omega
    subst hs1
    have a2 : 2 ≤ Fintype.card (Path r (m + 1) (s' - 1)) :=
      two_le_card_path hr (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h3 : s' = 3
    · subst h3
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · have hm2 : m = 2 := by omega
        subst hm2
        exact Or.inr (Or.inl (exists_apply_one_eq_zero_of_four hr (hd 2)))
      · have a4 : 2 ≤ Fintype.card (Path r (m + 1) (3 + 1)) :=
          two_le_card_path hr (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨X, hX, hX3, hX0⟩ := exists_apply_ne_zero_high (by omega) hsr' (hd _) a4
        exact Or.inr (Or.inl ⟨X, hX, hX0 _ (by simp) (by simp), hX3⟩)
    · obtain ⟨X, hX, hXs', hX0⟩ := exists_apply_ne_zero_low (by omega) hsr' (hd _) a2
      exact Or.inr (Or.inl ⟨X, hX, hX0 _ (by simp; omega) (by simp; omega), hXs'⟩)
  · have a2 : 2 ≤ Fintype.card (Path r (m + 1) (s - 1)) :=
      two_le_card_path hr (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨X, hX, hXs, hX0⟩ := exists_apply_ne_zero_low (by omega) hsr (hd _) a2
    exact Or.inl ⟨X, hX, hXs, hX0 _ (by simp; omega) (by simp; omega)⟩

/-- **The induction step of the density theorem.** For `r ≥ 5`, if all sectors of the path
model on `m + 1 ≥ 3` strands are dense, then so are all sectors on `m + 2` strands. -/
theorem JointDense.succ (hr : 5 ≤ r) (hm : 2 ≤ m) (h : JointDense r (m + 1)) :
    JointDense r (m + 2) := by
  have hd : ∀ ℓ, SectorDense r (m + 1) ℓ := jointDense_iff_sectorDense.1 h
  intro s Z hZ hZt
  refine (single_mem_of_separated (𝔥 := jointSu r (m + 2))
    (fun X hX Y hY => jointSu_bracket hX hY) (fun X hX i => hX.2 i)
    (fun i Z hZ hZt => exists_mem_jointSu_apply_eq hr hm hd i hZ hZt) Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi) (fun i _ j _ hij => ?_) s Z hZ hZt).1
  rcases Nat.lt_or_ge (i : ℕ) j with hlt | hge
  · exact separated_of_lt hr hm hd hlt
  · have hlt : (j : ℕ) < i := lt_of_le_of_ne hge fun e => hij (Fin.ext e.symm)
    rcases separated_of_lt hr hm hd hlt with h1 | h1 | h1 | h1
    · obtain ⟨X, hX, h2, h3⟩ := h1
      exact Or.inr (Or.inl ⟨X, hX, h3, h2⟩)
    · obtain ⟨X, hX, h2, h3⟩ := h1
      exact Or.inl ⟨X, hX, h3, h2⟩
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h1))

end JonesRep
