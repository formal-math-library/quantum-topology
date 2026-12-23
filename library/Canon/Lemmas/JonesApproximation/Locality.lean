import Canon.Lemmas.JonesRep.WordMatrix

/-!
# Locality of the path model

A braid word on `m` strands can be placed on the strands `s, …, s + m - 1` of a braid on `N`
strands. In the path model its matrix on the walks of `N` steps only touches the part of a walk
between the positions `s` and `s + m`: on the walks that visit the vertex `1` at the position `s`
it acts on that part by the matrix of the word on `m` strands, and it leaves the rest of the walk
alone.

* `JonesRep.shiftWord`: the word moved to the strands `s, …, s + m - 1`.
* `JonesRep.Path.mid`: the part of a walk between the positions `s` and `s + m`.
* `JonesRep.Path.replaceMid`: a walk with that part replaced by another walk.
* `JonesRep.blockMatrix`: a matrix on the walks of `m` steps, acting on that part of the walks of
  `N` steps; this is additive and multiplicative.
* `JonesRep.wordMatrix_shiftWord_apply`: the entries of the matrix of a shifted word.
* `JonesRep.sum_normSq_blockMatrix_mulVec_le`: a block matrix does not increase the norm of a
  vector by more than the Frobenius norm of the matrix.
-/

namespace JonesRep

open Matrix

variable {r N m s ℓ ℓ' : ℕ}

/-! ### Shifted words, parts of walks and splicing -/

/-- A braid word on `m` strands moved to the strands `s, …, s + m - 1` of a braid on `N`
strands: the letter of the generator `i` becomes the letter of the generator `s + i`. -/
def shiftWord (hsm : s + m ≤ N) (w : List (Fin (m - 1) × Bool)) : List (Fin (N - 1) × Bool) :=
  w.map fun x => (⟨s + x.1, by have := x.1.isLt; omega⟩, x.2)

/-- The shift of the empty word is empty. -/
@[simp]
theorem shiftWord_nil (hsm : s + m ≤ N) : shiftWord hsm ([] : List (Fin (m - 1) × Bool)) = [] :=
  rfl

/-- The shift of a word, letter by letter. -/
theorem shiftWord_cons (hsm : s + m ≤ N) (i : Fin (m - 1)) (b : Bool)
    (w : List (Fin (m - 1) × Bool)) :
    shiftWord hsm ((i, b) :: w) =
      (⟨s + i, by have := i.isLt; omega⟩, b) :: shiftWord hsm w :=
  rfl

/-- The part of a walk of `N` steps between the positions `s` and `s + m`, as a sequence of
`m + 1` vertices. -/
def Path.mid (hsm : s + m ≤ N) (P : Path r N ℓ) : Fin (m + 1) → Fin r :=
  fun j => P.1 ⟨s + j, by have := j.isLt; omega⟩

/-- The part of a walk between the positions `s` and `s + m` is a walk from `1` to `ℓ'` exactly
when the walk visits `1` at the position `s` and `ℓ'` at the position `s + m`. -/
theorem Path.isPath_mid_iff (hsm : s + m ≤ N) (P : Path r N ℓ) :
    IsPath r m ℓ' (P.mid hsm) ↔
      (P.1 ⟨s, by omega⟩ : ℕ) = 1 ∧ (P.1 ⟨s + m, by omega⟩ : ℕ) = ℓ' := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨h0, hm⟩
    refine ⟨h0, hm, fun j => P.val_ne_zero _, fun j => ?_⟩
    have := P.step (k := s + j) (by have := j.isLt; omega)
    exact this

/-- The part of a walk between the positions `s` and `s + m`, as a walk of `m` steps, when it
starts at `1` and ends at `ℓ'`. -/
def Path.midPath (hsm : s + m ≤ N) (P : Path r N ℓ) (h : IsPath r m ℓ' (P.mid hsm)) :
    Path r m ℓ' :=
  ⟨P.mid hsm, h⟩

/-- The vertices of the part of a walk between the positions `s` and `s + m`. -/
theorem Path.vertex_midPath (hsm : s + m ≤ N) (P : Path r N ℓ) (h : IsPath r m ℓ' (P.mid hsm))
    {k : ℕ} (hk : k ≤ m) : (P.midPath hsm h).vertex k = P.vertex (s + k) := by
  rw [Path.vertex_eq _ (by omega : k < m + 1), Path.vertex_eq _ (by omega : s + k < N + 1)]
  rfl

/-- A sequence of `N + 1` vertices with the entries at the positions `s, …, s + m` replaced by
those of a sequence of `m + 1` vertices. -/
def spliceFun (s : ℕ) (f : Fin (N + 1) → Fin r) (g : Fin (m + 1) → Fin r) : Fin (N + 1) → Fin r :=
  fun j => if h : s ≤ (j : ℕ) ∧ (j : ℕ) ≤ s + m then g ⟨(j : ℕ) - s, by omega⟩ else f j

/-- Inside the block a spliced sequence takes the values of the inserted sequence. -/
theorem spliceFun_add (hsm : s + m ≤ N) (f : Fin (N + 1) → Fin r) (g : Fin (m + 1) → Fin r)
    (j : Fin (m + 1)) :
    spliceFun s f g ⟨s + j, by have := j.isLt; omega⟩ = g j := by
  have hj := j.isLt
  unfold spliceFun
  rw [dif_pos ⟨by simp, by simp; omega⟩]
  congr 1
  exact Fin.ext (by simp)

/-- Outside the block a spliced sequence keeps its values. -/
theorem spliceFun_of_outside (f : Fin (N + 1) → Fin r) (g : Fin (m + 1) → Fin r)
    {j : Fin (N + 1)} (hj : (j : ℕ) < s ∨ s + m < (j : ℕ)) : spliceFun s f g j = f j := by
  unfold spliceFun
  rw [dif_neg (by omega)]

/-- At the two ends of the block a spliced sequence keeps its values as well, when the inserted
sequence has the same end values. -/
theorem spliceFun_of_le (hsm : s + m ≤ N) (f : Fin (N + 1) → Fin r) (g : Fin (m + 1) → Fin r)
    (h0 : g 0 = f ⟨s, by omega⟩) (hm : g (Fin.last m) = f ⟨s + m, by omega⟩)
    {j : Fin (N + 1)} (hj : (j : ℕ) ≤ s ∨ s + m ≤ (j : ℕ)) : spliceFun s f g j = f j := by
  by_cases h1 : (j : ℕ) = s
  · have : j = ⟨s + (0 : Fin (m + 1)), by simp; omega⟩ := Fin.ext (by simp [h1])
    rw [this, spliceFun_add hsm, h0]
    congr 1
  · by_cases h2 : (j : ℕ) = s + m
    · have : j = ⟨s + (Fin.last m : Fin (m + 1)), by simp; omega⟩ := Fin.ext (by simp [h2])
      rw [this, spliceFun_add hsm, hm]
      congr 1
    · exact spliceFun_of_outside f g (by omega)

/-- Splicing a walk of `m` steps from `1` to `ℓ'` into a walk that visits `1` at the position `s`
and `ℓ'` at the position `s + m` gives a walk. -/
theorem isPath_spliceFun (hsm : s + m ≤ N) {f : Fin (N + 1) → Fin r} {g : Fin (m + 1) → Fin r}
    (hf : IsPath r N ℓ f) (hg : IsPath r m ℓ' g) (h0 : (f ⟨s, by omega⟩ : ℕ) = 1)
    (hm : (f ⟨s + m, by omega⟩ : ℕ) = ℓ') : IsPath r N ℓ (spliceFun s f g) := by
  have e0 : g 0 = f ⟨s, by omega⟩ := Fin.ext (by rw [hg.1, h0])
  have em : g (Fin.last m) = f ⟨s + m, by omega⟩ := Fin.ext (by rw [hg.2.1, hm])
  refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
  · rw [spliceFun_of_le hsm f g e0 em (Or.inl (by simp))]
    exact hf.1
  · rw [spliceFun_of_le hsm f g e0 em (Or.inr (by simp; omega))]
    exact hf.2.1
  · unfold spliceFun
    split_ifs
    · exact hg.2.2.1 _
    · exact hf.2.2.1 _
  · by_cases h1 : s ≤ (j : ℕ) ∧ (j : ℕ) + 1 ≤ s + m
    · have hj := j.isLt
      have a1 : j.castSucc = ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin m).castSucc : Fin (m + 1)),
          by simp; omega⟩ := Fin.ext (by simp; omega)
      have a2 : j.succ = ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin m).succ : Fin (m + 1)),
          by simp; omega⟩ := Fin.ext (by simp; omega)
      rw [a1, a2, spliceFun_add hsm, spliceFun_add hsm]
      exact hg.2.2.2 _
    · rw [spliceFun_of_le hsm f g e0 em (j := j.castSucc) (by simp; omega),
        spliceFun_of_le hsm f g e0 em (j := j.succ) (by simp; omega)]
      exact hf.2.2.2 j

/-- A walk of `N` steps with its part between the positions `s` and `s + m`, a walk from `1` to
`ℓ'`, replaced by another walk of `m` steps from `1` to `ℓ'`. -/
def Path.replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    (q : Path r m ℓ') : Path r N ℓ :=
  ⟨spliceFun s P.1 q.1,
    isPath_spliceFun hsm P.2 q.2 ((P.isPath_mid_iff hsm).mp hP).1 ((P.isPath_mid_iff hsm).mp hP).2⟩

/-- The part of a spliced walk between the positions `s` and `s + m` is the inserted walk. -/
theorem Path.mid_replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    (q : Path r m ℓ') : (P.replaceMid hsm hP q).mid hsm = q.1 :=
  funext fun j => spliceFun_add hsm P.1 q.1 j

/-- The part of a spliced walk between the positions `s` and `s + m`, as a walk, is the inserted
walk. -/
theorem Path.midPath_replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    (q : Path r m ℓ') (h : IsPath r m ℓ' ((P.replaceMid hsm hP q).mid hsm)) :
    (P.replaceMid hsm hP q).midPath hsm h = q :=
  Subtype.ext (Path.mid_replaceMid hsm P hP q)

/-- The part of a spliced walk between the positions `s` and `s + m` is a walk. -/
theorem Path.isPath_mid_replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ)
    (hP : IsPath r m ℓ' (P.mid hsm)) (q : Path r m ℓ') :
    IsPath r m ℓ' ((P.replaceMid hsm hP q).mid hsm) := by
  rw [Path.mid_replaceMid]
  exact q.2

/-- Outside the block a spliced walk is the walk that was spliced into. -/
theorem Path.replaceMid_apply_of_outside (hsm : s + m ≤ N) (P : Path r N ℓ)
    (hP : IsPath r m ℓ' (P.mid hsm)) (q : Path r m ℓ') {j : Fin (N + 1)}
    (hj : (j : ℕ) < s ∨ s + m < (j : ℕ)) : (P.replaceMid hsm hP q).1 j = P.1 j :=
  spliceFun_of_outside P.1 q.1 hj

/-- A walk that agrees with `P` outside the block is `P` with the part of that walk spliced
in. -/
theorem Path.replaceMid_mid (hsm : s + m ≤ N) (P P' : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    (hP' : IsPath r m ℓ' (P'.mid hsm))
    (h : ∀ j : Fin (N + 1), (j : ℕ) < s ∨ s + m < (j : ℕ) → P.1 j = P'.1 j) :
    P.replaceMid hsm hP (P'.midPath hsm hP') = P' := by
  apply Subtype.ext
  funext j
  by_cases hj : (j : ℕ) < s ∨ s + m < (j : ℕ)
  · rw [Path.replaceMid_apply_of_outside hsm P hP _ hj, h j hj]
  · have e : j = ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ :=
      Fin.ext (by simp; omega)
    have := spliceFun_add hsm P.1 (P'.mid hsm) ⟨(j : ℕ) - s, by omega⟩
    rw [← e] at this
    change spliceFun s P.1 (P'.mid hsm) j = P'.1 j
    rw [this]
    exact congrArg P'.1 e.symm

/-- Splicing into a fixed walk is injective. -/
theorem Path.replaceMid_injective (hsm : s + m ≤ N) (P : Path r N ℓ)
    (hP : IsPath r m ℓ' (P.mid hsm)) : Function.Injective (P.replaceMid hsm hP) := by
  intro q q' h
  apply Subtype.ext
  rw [← Path.mid_replaceMid hsm P hP q, ← Path.mid_replaceMid hsm P hP q', h]

/-! ### Block matrices -/

/-- Two walks of `N` steps are in the same block class: their parts between the positions `s` and
`s + m` are walks from `1` to `ℓ'`, and they agree before the position `s` and after the
position `s + m`. -/
def Path.BlockRel (hsm : s + m ≤ N) (ℓ' : ℕ) (P P' : Path r N ℓ) : Prop :=
  (IsPath r m ℓ' (P.mid hsm) ∧ IsPath r m ℓ' (P'.mid hsm)) ∧
    ∀ j : Fin (N + 1), (j : ℕ) < s ∨ s + m < (j : ℕ) → P.1 j = P'.1 j

/-- Being in the same block class is decidable. -/
instance Path.BlockRel.instDecidable (hsm : s + m ≤ N) (ℓ' : ℕ) (P P' : Path r N ℓ) :
    Decidable (Path.BlockRel hsm ℓ' P P') := by
  unfold Path.BlockRel
  infer_instance

/-- The block relation is symmetric. -/
theorem Path.BlockRel.symm {hsm : s + m ≤ N} {P P' : Path r N ℓ}
    (h : Path.BlockRel hsm ℓ' P P') : Path.BlockRel hsm ℓ' P' P :=
  ⟨⟨h.1.2, h.1.1⟩, fun j hj => (h.2 j hj).symm⟩

/-- The block relation is transitive. -/
theorem Path.BlockRel.trans {hsm : s + m ≤ N} {P P' P'' : Path r N ℓ}
    (h : Path.BlockRel hsm ℓ' P P') (h' : Path.BlockRel hsm ℓ' P' P'') :
    Path.BlockRel hsm ℓ' P P'' :=
  ⟨⟨h.1.1, h'.1.2⟩, fun j hj => (h.2 j hj).trans (h'.2 j hj)⟩

/-- A walk whose part between the positions `s` and `s + m` is a walk from `1` to `ℓ'` is in the
block class of itself. -/
theorem Path.BlockRel.refl {hsm : s + m ≤ N} {P : Path r N ℓ} (h : IsPath r m ℓ' (P.mid hsm)) :
    Path.BlockRel hsm ℓ' P P :=
  ⟨⟨h, h⟩, fun _ _ => rfl⟩

/-- A walk is in the block class of each walk spliced into it. -/
theorem Path.blockRel_replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    (q : Path r m ℓ') : Path.BlockRel hsm ℓ' P (P.replaceMid hsm hP q) :=
  ⟨⟨hP, Path.isPath_mid_replaceMid hsm P hP q⟩,
    fun _ hj => (Path.replaceMid_apply_of_outside hsm P hP q hj).symm⟩

/-- A walk in the block class of `P` is `P` with the part of that walk spliced in. -/
theorem Path.BlockRel.replaceMid_midPath {hsm : s + m ≤ N} {P P' : Path r N ℓ}
    (h : Path.BlockRel hsm ℓ' P P') : P.replaceMid hsm h.1.1 (P'.midPath hsm h.1.2) = P' :=
  Path.replaceMid_mid hsm P P' h.1.1 h.1.2 h.2

/-- Two walks of one block class with the same part between the positions `s` and `s + m` are
equal. -/
theorem Path.BlockRel.eq_of_midPath_eq {hsm : s + m ≤ N} {P P' : Path r N ℓ}
    (h : Path.BlockRel hsm ℓ' P P') (he : P.midPath hsm h.1.1 = P'.midPath hsm h.1.2) :
    P = P' := by
  have h1 := h.replaceMid_midPath
  have h2 := (Path.BlockRel.refl (hsm := hsm) h.1.1).replaceMid_midPath
  rw [← he] at h1
  exact h2.symm.trans h1

/-- A matrix on the walks of `m` steps from `1` to `ℓ'`, acting on the part between the positions
`s` and `s + m` of the walks of `N` steps: its entry at two walks of one block class is the entry
of the matrix at their parts, and all other entries vanish. -/
def blockMatrix (hsm : s + m ≤ N) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    Matrix (Path r N ℓ) (Path r N ℓ) ℂ :=
  fun P P' =>
    if h : Path.BlockRel hsm ℓ' P P' then M (P.midPath hsm h.1.1) (P'.midPath hsm h.1.2) else 0

/-- The entries of a block matrix at two walks of one block class. -/
theorem blockMatrix_apply_of_blockRel (hsm : s + m ≤ N) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ)
    {P P' : Path r N ℓ} (h : Path.BlockRel hsm ℓ' P P') :
    blockMatrix hsm M P P' = M (P.midPath hsm h.1.1) (P'.midPath hsm h.1.2) :=
  dif_pos h

/-- The entries of a block matrix at two walks of different block classes vanish. -/
theorem blockMatrix_apply_of_not_blockRel (hsm : s + m ≤ N)
    (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) {P P' : Path r N ℓ}
    (h : ¬Path.BlockRel hsm ℓ' P P') : blockMatrix hsm M P P' = 0 :=
  dif_neg h

/-- The entries of a block matrix at a walk and a walk spliced into it. -/
theorem blockMatrix_apply_replaceMid (hsm : s + m ≤ N) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ)
    (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm)) (q : Path r m ℓ') :
    blockMatrix hsm M P (P.replaceMid hsm hP q) = M (P.midPath hsm hP) q := by
  rw [blockMatrix_apply_of_blockRel hsm M (Path.blockRel_replaceMid hsm P hP q),
    Path.midPath_replaceMid]

/-- The entries of a block matrix at a walk spliced into `P` and a walk of the block class of
`P`. -/
theorem blockMatrix_replaceMid_apply (hsm : s + m ≤ N) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ)
    {P P' : Path r N ℓ} (h : Path.BlockRel hsm ℓ' P P') (q : Path r m ℓ') :
    blockMatrix hsm M (P.replaceMid hsm h.1.1 q) P' = M q (P'.midPath hsm h.1.2) := by
  have h' : Path.BlockRel hsm ℓ' (P.replaceMid hsm h.1.1 q) P' :=
    (Path.blockRel_replaceMid hsm P h.1.1 q).symm.trans h
  rw [blockMatrix_apply_of_blockRel hsm M h', Path.midPath_replaceMid]

/-- A sum over the walks of `N` steps of a function that vanishes off the block class of `P` is
the sum over the walks of `m` steps spliced into `P`. -/
theorem sum_eq_sum_replaceMid (hsm : s + m ≤ N) (P : Path r N ℓ) (hP : IsPath r m ℓ' (P.mid hsm))
    {A : Type*} [AddCommMonoid A] (f : Path r N ℓ → A)
    (hf : ∀ P', ¬Path.BlockRel hsm ℓ' P P' → f P' = 0) :
    ∑ P', f P' = ∑ q : Path r m ℓ', f (P.replaceMid hsm hP q) := by
  symm
  refine Fintype.sum_of_injective (P.replaceMid hsm hP) (Path.replaceMid_injective hsm P hP) _ _ ?_
    (fun _ => rfl)
  intro P' hP'
  apply hf
  intro h
  exact hP' ⟨P'.midPath hsm h.1.2, h.replaceMid_midPath⟩

/-- Block matrices are additive. -/
theorem blockMatrix_add (hsm : s + m ≤ N) (M M' : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    (blockMatrix hsm (M + M') : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      blockMatrix hsm M + blockMatrix hsm M' := by
  ext P P'
  rw [Matrix.add_apply]
  unfold blockMatrix
  split_ifs
  · rfl
  · rw [add_zero]

/-- The block matrix of a multiple of a matrix. -/
theorem blockMatrix_smul (hsm : s + m ≤ N) (c : ℂ) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    (blockMatrix hsm (c • M) : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) = c • blockMatrix hsm M := by
  ext P P'
  rw [Matrix.smul_apply]
  unfold blockMatrix
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The block matrix of a difference of matrices. -/
theorem blockMatrix_sub (hsm : s + m ≤ N) (M M' : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    (blockMatrix hsm (M - M') : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      blockMatrix hsm M - blockMatrix hsm M' := by
  rw [sub_eq_add_neg, blockMatrix_add, ← neg_one_smul ℂ M', blockMatrix_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- The conjugate transpose of a block matrix. -/
theorem blockMatrix_conjTranspose (hsm : s + m ≤ N) (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    (blockMatrix hsm M : Matrix (Path r N ℓ) (Path r N ℓ) ℂ)ᴴ = blockMatrix hsm Mᴴ := by
  ext P P'
  rw [Matrix.conjTranspose_apply]
  by_cases h : Path.BlockRel hsm ℓ' P P'
  · rw [blockMatrix_apply_of_blockRel hsm M h.symm, blockMatrix_apply_of_blockRel hsm Mᴴ h,
      Matrix.conjTranspose_apply]
  · rw [blockMatrix_apply_of_not_blockRel hsm M (fun h' => h h'.symm),
      blockMatrix_apply_of_not_blockRel hsm Mᴴ h, star_zero]

/-- Block matrices are multiplicative. -/
theorem blockMatrix_mul (hsm : s + m ≤ N) (M M' : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
    (blockMatrix hsm (M * M') : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      blockMatrix hsm M * blockMatrix hsm M' := by
  ext P P'
  rw [Matrix.mul_apply]
  by_cases h : Path.BlockRel hsm ℓ' P P'
  · rw [blockMatrix_apply_of_blockRel hsm _ h, Matrix.mul_apply,
      sum_eq_sum_replaceMid hsm P h.1.1
        (fun P'' => blockMatrix hsm M P P'' * blockMatrix hsm M' P'' P')
        (fun P'' hP'' => by rw [blockMatrix_apply_of_not_blockRel hsm M hP'', zero_mul])]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [blockMatrix_apply_replaceMid, blockMatrix_replaceMid_apply hsm M' h]
  · rw [blockMatrix_apply_of_not_blockRel hsm _ h]
    symm
    refine Finset.sum_eq_zero fun P'' _ => ?_
    by_cases h1 : Path.BlockRel hsm ℓ' P P''
    · have h2 : ¬Path.BlockRel hsm ℓ' P'' P' := fun h2 => h (h1.trans h2)
      rw [blockMatrix_apply_of_not_blockRel hsm M' h2, mul_zero]
    · rw [blockMatrix_apply_of_not_blockRel hsm M h1, zero_mul]

/-- The block matrix of the identity is the diagonal matrix of the walks whose part between the
positions `s` and `s + m` is a walk from `1` to `ℓ'`. -/
theorem blockMatrix_one (hsm : s + m ≤ N) :
    (blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) :
      Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      Matrix.diagonal fun P => if IsPath r m ℓ' (P.mid hsm) then 1 else 0 := by
  ext P P'
  by_cases h : Path.BlockRel hsm ℓ' P P'
  · rw [blockMatrix_apply_of_blockRel hsm _ h]
    by_cases he : P = P'
    · subst he
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, if_pos h.1.1]
    · rw [Matrix.one_apply_ne (fun h' => he (h.eq_of_midPath_eq h')),
        Matrix.diagonal_apply_ne _ he]
  · rw [blockMatrix_apply_of_not_blockRel hsm _ h]
    by_cases he : P = P'
    · subst he
      rw [Matrix.diagonal_apply_eq, if_neg (fun h' => h (Path.BlockRel.refl h'))]
    · rw [Matrix.diagonal_apply_ne _ he]

/-! ### The generators -/

/-- The Temperley–Lieb matrix of the generator `s + i` on the walks of `N` steps, at a pair of
walks the second of which has a walk from `1` to `ℓ'` as its part between the positions `s` and
`s + m`: it is the entry of the block matrix of the Temperley–Lieb matrix of the generator `i` on
the walks of `m` steps. -/
theorem tl_shift_apply (hsm : s + m ≤ N) (i : Fin (m - 1)) (P P' : Path r N ℓ)
    (hP' : IsPath r m ℓ' (P'.mid hsm)) :
    ((tl r N ℓ ⟨s + i, by have := i.isLt; omega⟩ P P' : ℝ) : ℂ) =
      blockMatrix hsm ((tl r m ℓ' i).map Complex.ofReal) P P' := by
  have hi := i.isLt
  by_cases h : Path.BlockRel hsm ℓ' P P'
  · rw [blockMatrix_apply_of_blockRel hsm _ h, Matrix.map_apply]
    congr 1
    have hc : (∀ j : Fin (N + 1), (j : ℕ) ≠ s + (i + 1) → P.1 j = P'.1 j) ↔
        (∀ j : Fin (m + 1), (j : ℕ) ≠ i + 1 →
          (P.midPath hsm h.1.1).1 j = (P'.midPath hsm h.1.2).1 j) := by
      refine ⟨fun h1 j hj => ?_, fun h1 j hj => ?_⟩
      · exact h1 ⟨s + j, by have := j.isLt; omega⟩ (by dsimp only; omega)
      · by_cases hjo : (j : ℕ) < s ∨ s + m < (j : ℕ)
        · exact h.2 j hjo
        · have e : j = ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 := h1 ⟨(j : ℕ) - s, by omega⟩ (by dsimp only; omega)
          have h3 : P.1 ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ =
              P'.1 ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ := h2
          rw [← e] at h3
          exact h3
    have v1 := Path.vertex_midPath hsm P h.1.1 (k := i + 1) (by omega)
    have v2 := Path.vertex_midPath hsm P' h.1.2 (k := i + 1) (by omega)
    have v3 := Path.vertex_midPath hsm P' h.1.2 (k := i) (by omega)
    have v4 := Path.vertex_midPath hsm P' h.1.2 (k := i + 2) (by omega)
    unfold tl
    rw [v1, v2, v3, v4]
    simp only [add_assoc, hc]
  · rw [blockMatrix_apply_of_not_blockRel hsm _ h]
    unfold tl
    rw [if_neg, Complex.ofReal_zero]
    rintro ⟨h1, -⟩
    apply h
    have e0 : P.1 ⟨s, by omega⟩ = P'.1 ⟨s, by omega⟩ := h1 _ (by dsimp only; omega)
    have em : P.1 ⟨s + m, by omega⟩ = P'.1 ⟨s + m, by omega⟩ :=
      h1 _ (by dsimp only; omega)
    have hP'' := (P'.isPath_mid_iff hsm).mp hP'
    refine ⟨⟨(P.isPath_mid_iff hsm).mpr ?_, hP'⟩,
      fun j hj => h1 j (by dsimp only; omega)⟩
    rw [e0, em]
    exact hP''

/-- The complexified Temperley–Lieb matrix of the generator `s + i`, multiplied on the right by
the block matrix of the identity, is the block matrix of the complexified Temperley–Lieb matrix
of the generator `i`. -/
theorem tl_shift_mul_blockMatrix_one (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    (tl r N ℓ ⟨s + i, by have := i.isLt; omega⟩).map Complex.ofReal *
        blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) =
      blockMatrix hsm ((tl r m ℓ' i).map Complex.ofReal) := by
  ext P P'
  rw [blockMatrix_one, Matrix.mul_diagonal, Matrix.map_apply]
  by_cases hP' : IsPath r m ℓ' (P'.mid hsm)
  · rw [if_pos hP', mul_one, tl_shift_apply hsm i P P' hP']
  · rw [if_neg hP', mul_zero, blockMatrix_apply_of_not_blockRel hsm _ (fun h => hP' h.1.2)]

/-- The block matrix of the identity, multiplied on the right by the complexified
Temperley–Lieb matrix of the generator `s + i`, is the block matrix of the complexified
Temperley–Lieb matrix of the generator `i`. -/
theorem blockMatrix_one_mul_tl_shift (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) *
        (tl r N ℓ ⟨s + i, by have := i.isLt; omega⟩).map Complex.ofReal =
      blockMatrix hsm ((tl r m ℓ' i).map Complex.ofReal) := by
  have h := congrArg Matrix.conjTranspose (tl_shift_mul_blockMatrix_one (r := r) (ℓ := ℓ)
    (ℓ' := ℓ') hsm i)
  rw [Matrix.conjTranspose_mul, blockMatrix_conjTranspose, blockMatrix_conjTranspose,
    Matrix.conjTranspose_one] at h
  have e1 : ((tl r N ℓ ⟨s + i, by have := i.isLt; omega⟩).map Complex.ofReal)ᴴ =
      (tl r N ℓ ⟨s + i, by have := i.isLt; omega⟩).map Complex.ofReal := star_tl_map _
  have e2 : ((tl r m ℓ' i).map Complex.ofReal)ᴴ = (tl r m ℓ' i).map Complex.ofReal :=
    star_tl_map _
  rw [e1, e2] at h
  exact h

/-- The braid matrix of the generator `s + i`, multiplied on the right by the block matrix of the
identity, is the block matrix of the braid matrix of the generator `i`. -/
theorem braidMatrix_shift_mul_blockMatrix_one (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    braidMatrix r N ℓ ⟨s + i, by have := i.isLt; omega⟩ *
        blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) =
      blockMatrix hsm (braidMatrix r m ℓ' i) := by
  unfold braidMatrix
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, tl_shift_mul_blockMatrix_one,
    blockMatrix_add, blockMatrix_smul, blockMatrix_smul]

/-- The block matrix of the identity, multiplied on the right by the braid matrix of the
generator `s + i`, is the block matrix of the braid matrix of the generator `i`. -/
theorem blockMatrix_one_mul_braidMatrix_shift (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) *
        braidMatrix r N ℓ ⟨s + i, by have := i.isLt; omega⟩ =
      blockMatrix hsm (braidMatrix r m ℓ' i) := by
  unfold braidMatrix
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, blockMatrix_one_mul_tl_shift,
    blockMatrix_add, blockMatrix_smul, blockMatrix_smul]

/-- The conjugate transpose of the braid matrix of the generator `s + i`, multiplied on the right
by the block matrix of the identity, is the block matrix of the conjugate transpose of the braid
matrix of the generator `i`. -/
theorem star_braidMatrix_shift_mul_blockMatrix_one (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    star (braidMatrix r N ℓ ⟨s + i, by have := i.isLt; omega⟩) *
        blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) =
      blockMatrix hsm (star (braidMatrix r m ℓ' i)) := by
  rw [star_braidMatrix, star_braidMatrix, add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, tl_shift_mul_blockMatrix_one, blockMatrix_add, blockMatrix_smul,
    blockMatrix_smul]

/-- The block matrix of the identity, multiplied on the right by the conjugate transpose of the
braid matrix of the generator `s + i`, is the block matrix of the conjugate transpose of the
braid matrix of the generator `i`. -/
theorem blockMatrix_one_mul_star_braidMatrix_shift (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) *
        star (braidMatrix r N ℓ ⟨s + i, by have := i.isLt; omega⟩) =
      blockMatrix hsm (star (braidMatrix r m ℓ' i)) := by
  rw [star_braidMatrix, star_braidMatrix, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, blockMatrix_one_mul_tl_shift, blockMatrix_add, blockMatrix_smul,
    blockMatrix_smul]

/-! ### Words -/

/-- The matrix of a shifted word and the block matrix of the identity, multiplied in either
order, give the block matrix of the matrix of the word. -/
theorem wordMatrix_shiftWord_blockMatrix_one (hsm : s + m ≤ N) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix r N ℓ (shiftWord hsm w) *
          blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) =
        blockMatrix hsm (wordMatrix r m ℓ' w) ∧
      blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) *
          wordMatrix r N ℓ (shiftWord hsm w) =
        blockMatrix hsm (wordMatrix r m ℓ' w) := by
  induction w with
  | nil =>
    rw [shiftWord_nil, wordMatrix_nil, wordMatrix_nil, Matrix.one_mul, Matrix.mul_one]
    exact ⟨rfl, rfl⟩
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [shiftWord_cons]
    cases b with
    | true =>
      rw [wordMatrix_cons_true, wordMatrix_cons_true]
      constructor
      · rw [Matrix.mul_assoc, ih.1, ← Matrix.one_mul (wordMatrix r m ℓ' w), blockMatrix_mul,
          ← Matrix.mul_assoc, braidMatrix_shift_mul_blockMatrix_one, ← blockMatrix_mul,
          Matrix.one_mul]
      · rw [← Matrix.mul_assoc, blockMatrix_one_mul_braidMatrix_shift,
          ← Matrix.mul_one (braidMatrix r m ℓ' i), blockMatrix_mul, Matrix.mul_assoc, ih.2,
          ← blockMatrix_mul, Matrix.mul_one]
    | false =>
      rw [wordMatrix_cons_false, wordMatrix_cons_false]
      constructor
      · rw [Matrix.mul_assoc, ih.1, ← Matrix.one_mul (wordMatrix r m ℓ' w), blockMatrix_mul,
          ← Matrix.mul_assoc, star_braidMatrix_shift_mul_blockMatrix_one, ← blockMatrix_mul,
          Matrix.one_mul]
      · rw [← Matrix.mul_assoc, blockMatrix_one_mul_star_braidMatrix_shift,
          ← Matrix.mul_one (star (braidMatrix r m ℓ' i)), blockMatrix_mul, Matrix.mul_assoc, ih.2,
          ← blockMatrix_mul, Matrix.mul_one]

/-- The matrix of a shifted word times the block matrix of the identity is the block matrix of
the matrix of the word. -/
theorem wordMatrix_shiftWord_mul_blockMatrix_one (hsm : s + m ≤ N)
    (w : List (Fin (m - 1) × Bool)) :
    wordMatrix r N ℓ (shiftWord hsm w) *
        blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) =
      blockMatrix hsm (wordMatrix r m ℓ' w) :=
  (wordMatrix_shiftWord_blockMatrix_one hsm w).1

/-- Locality of the path model. Let a word on `m` strands be moved to the strands
`s, …, s + m - 1` of `N` strands. At a walk `P'` in the second place that visits the vertex `1`
at the position `s` and the vertex `ℓ'` at the position `s + m`, the entries of the matrix of
the shifted word are those of the block matrix of the matrix of the word: the entry at
`(P, P')` is the entry of the matrix of the word at the parts of `P` and `P'` between these
positions when `P` agrees with `P'` before `s` and after `s + m`, and it vanishes otherwise. -/
theorem wordMatrix_shiftWord_apply (hsm : s + m ≤ N) (w : List (Fin (m - 1) × Bool))
    (P P' : Path r N ℓ) (hP' : IsPath r m ℓ' (P'.mid hsm)) :
    wordMatrix r N ℓ (shiftWord hsm w) P P' = blockMatrix hsm (wordMatrix r m ℓ' w) P P' := by
  rw [← wordMatrix_shiftWord_mul_blockMatrix_one hsm w, blockMatrix_one, Matrix.mul_diagonal,
    if_pos hP', mul_one]

/-- On a vector supported on the walks that visit the vertex `1` at the position `s` and the
vertex `ℓ'` at the position `s + m`, the matrix of a shifted word acts as the block matrix of the
matrix of the word. -/
theorem wordMatrix_shiftWord_mulVec (hsm : s + m ≤ N) (w : List (Fin (m - 1) × Bool))
    (ψ : Path r N ℓ → ℂ) (hψ : ∀ P, ψ P ≠ 0 → IsPath r m ℓ' (P.mid hsm)) :
    wordMatrix r N ℓ (shiftWord hsm w) *ᵥ ψ = blockMatrix hsm (wordMatrix r m ℓ' w) *ᵥ ψ := by
  funext P
  change ∑ P', wordMatrix r N ℓ (shiftWord hsm w) P P' * ψ P' =
    ∑ P', blockMatrix hsm (wordMatrix r m ℓ' w) P P' * ψ P'
  refine Finset.sum_congr rfl fun P' _ => ?_
  by_cases h : ψ P' = 0
  · rw [h, mul_zero, mul_zero]
  · rw [wordMatrix_shiftWord_apply hsm w P P' (hψ P' h)]

/-! ### The norm of a block matrix applied to a vector -/

/-- The inequality of Cauchy and Schwarz for finite sums of complex numbers. -/
theorem normSq_sum_mul_le {ι : Type*} (t : Finset ι) (a b : ι → ℂ) :
    Complex.normSq (∑ i ∈ t, a i * b i) ≤
      (∑ i ∈ t, Complex.normSq (a i)) * ∑ i ∈ t, Complex.normSq (b i) := by
  have h1 : ‖∑ i ∈ t, a i * b i‖ ≤ ∑ i ∈ t, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => ‖a i‖) (fun i => ‖b i‖)
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ i ∈ t, a i * b i‖ ^ 2 ≤ (∑ i ∈ t, ‖a i‖ * ‖b i‖) ^ 2 := by gcongr
    _ ≤ _ := h2

/-- The sum of the squared absolute values of a row of a block matrix, at a walk whose part
between the positions `s` and `s + m` is a walk from `1` to `ℓ'`, is that of the row of the
matrix at this part. -/
theorem sum_normSq_blockMatrix_apply (hsm : s + m ≤ N)
    (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) (P : Path r N ℓ)
    (hP : IsPath r m ℓ' (P.mid hsm)) :
    ∑ P', Complex.normSq (blockMatrix hsm M P P') =
      ∑ q, Complex.normSq (M (P.midPath hsm hP) q) := by
  rw [sum_eq_sum_replaceMid hsm P hP (fun P' => Complex.normSq (blockMatrix hsm M P P'))
    (fun P' h => by rw [blockMatrix_apply_of_not_blockRel hsm M h, map_zero])]
  exact Finset.sum_congr rfl fun q _ => by rw [blockMatrix_apply_replaceMid]

/-- A block matrix increases the squared norm of a vector at most by the factor of the squared
Frobenius norm of the matrix: the sum of the squared absolute values of the entries of the image
of a vector is at most the sum of those of the entries of the matrix times the sum of those of
the entries of the vector. -/
theorem sum_normSq_blockMatrix_mulVec_le (hsm : s + m ≤ N)
    (M : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) (ψ : Path r N ℓ → ℂ) :
    ∑ P, Complex.normSq ((blockMatrix hsm M *ᵥ ψ) P) ≤
      (∑ q, ∑ q', Complex.normSq (M q q')) * ∑ P, Complex.normSq (ψ P) := by
  have hF0 : 0 ≤ ∑ q, ∑ q', Complex.normSq (M q q') :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1 : ∀ P : Path r N ℓ, Complex.normSq ((blockMatrix hsm M *ᵥ ψ) P) ≤
      (∑ P', Complex.normSq (blockMatrix hsm M P P')) *
        ∑ P', (if Path.BlockRel hsm ℓ' P P' then Complex.normSq (ψ P') else 0) := by
    intro P
    have e : (blockMatrix hsm M *ᵥ ψ) P =
        ∑ P', blockMatrix hsm M P P' * (if Path.BlockRel hsm ℓ' P P' then ψ P' else 0) := by
      change ∑ P', blockMatrix hsm M P P' * ψ P' = _
      refine Finset.sum_congr rfl fun P' _ => ?_
      by_cases h : Path.BlockRel hsm ℓ' P P'
      · rw [if_pos h]
      · rw [if_neg h, blockMatrix_apply_of_not_blockRel hsm M h, zero_mul, zero_mul]
    rw [e]
    refine (normSq_sum_mul_le _ _ _).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun P' _ => ?_
    split_ifs
    · rfl
    · exact map_zero _
  have h2 : ∀ P' : Path r N ℓ,
      ∑ P, (if Path.BlockRel hsm ℓ' P P' then
          ∑ P'', Complex.normSq (blockMatrix hsm M P P'') else 0) ≤
        ∑ q, ∑ q', Complex.normSq (M q q') := by
    intro P'
    by_cases hP' : IsPath r m ℓ' (P'.mid hsm)
    · rw [sum_eq_sum_replaceMid hsm P' hP' _ (fun P h => if_neg fun h' => h h'.symm)]
      refine le_of_eq (Finset.sum_congr rfl fun q _ => ?_)
      rw [if_pos (Path.blockRel_replaceMid hsm P' hP' q).symm,
        sum_normSq_blockMatrix_apply hsm M _ (Path.isPath_mid_replaceMid hsm P' hP' q),
        Path.midPath_replaceMid]
    · exact (le_of_eq (Finset.sum_eq_zero fun P _ => if_neg fun h => hP' h.1.2)).trans hF0
  calc ∑ P, Complex.normSq ((blockMatrix hsm M *ᵥ ψ) P)
      ≤ ∑ P, (∑ P'', Complex.normSq (blockMatrix hsm M P P'')) *
          ∑ P', (if Path.BlockRel hsm ℓ' P P' then Complex.normSq (ψ P') else 0) :=
        Finset.sum_le_sum fun P _ => h1 P
    _ = ∑ P', Complex.normSq (ψ P') *
          ∑ P, (if Path.BlockRel hsm ℓ' P P' then
            ∑ P'', Complex.normSq (blockMatrix hsm M P P'') else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P' _ => Finset.sum_congr rfl fun P _ => ?_
        split_ifs
        · exact mul_comm _ _
        · rw [mul_zero, mul_zero]
    _ ≤ ∑ P', Complex.normSq (ψ P') * ∑ q, ∑ q', Complex.normSq (M q q') :=
        Finset.sum_le_sum fun P' _ =>
          mul_le_mul_of_nonneg_left (h2 P') (Complex.normSq_nonneg _)
    _ = (∑ q, ∑ q', Complex.normSq (M q q')) * ∑ P, Complex.normSq (ψ P) := by
        rw [← Finset.sum_mul, mul_comm]

end JonesRep
