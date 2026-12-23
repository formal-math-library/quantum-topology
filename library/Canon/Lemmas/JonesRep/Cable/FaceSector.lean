import Canon.Lemmas.JonesRep.Cable.FaceTower
import Canon.Lemmas.JonesRep.SuProduct
import Canon.Lemmas.JonesRep.SuSubspace

/-!
# Sectors of a face model: the traceless skew-Hermitian part of the Lie algebra

For a face model (`Canon.Lemmas.JonesRep.Cable.Face`) this file sets up the objects of the
induction on the number of steps, as `Canon.Lemmas.JonesRep.JointStep` does for the path model.

* `JonesRep.Face.su r adm B n`: the families in the Lie algebra of the closure all of whose
  components are traceless and skew-Hermitian, a real subspace closed under the bracket
  (`JonesRep.Face.su_bracket`), under conjugation by the unitary elements of the closure
  (`JonesRep.Face.su_conj`, `JonesRep.Face.su_conj_braid`) and carried by the tower into the
  next level (`JonesRep.Face.succ_mem_su`).
* `JonesRep.Face.sectorImage r adm B n ℓ`: the components of these families in the sector `ℓ`;
  it is closed under the bracket (`JonesRep.Face.lieClosed_sectorImage`) and is normalised by
  the generators when these are unitary (`JonesRep.Face.gen_conj_mem_sectorImage`).
* `JonesRep.Face.block r adm n ℓ a`: the walks of `n + 1` steps to `ℓ` through the vertex `a`
  before the last step. If the claim of the induction holds for `n` steps, the sector image of
  `ℓ` for `n + 1` steps contains the traceless skew-Hermitian matrices supported on each block
  (`JonesRep.Face.Dense.mem_sectorImage_of_block`, `JonesRep.Face.Dense.suOn_block_mem`,
  `JonesRep.Face.Dense.linked_of_vertex_eq`).
* `JonesRep.Face.dense_of_sectorImage`: the claim of the induction follows when every sector
  image consists of all traceless skew-Hermitian matrices and the sectors are separated from
  each other, for instance by their numbers of walks
  (`JonesRep.Face.dense_of_sectorImage_of_card`); `JonesRep.Face.Dense.succ_of_sectorImage`:
  the same for the step, where two sectors are also separated as soon as some vertex with at
  least two walks has an edge to exactly one of them
  (`JonesRep.Face.Dense.exists_mem_su_forall`).
-/

namespace JonesRep.Face

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r : ℕ} {adm : ℕ → ℕ → Prop} [DecidableRel adm] {B : ℕ → ℕ → ℕ → ℕ → ℂ} {n : ℕ}

/-! ### The Lie algebra of traceless skew-Hermitian families -/

variable (r adm B n) in
/-- The families in the Lie algebra of a face model all of whose components are traceless and
skew-Hermitian, as a real subspace. -/
def su : Submodule ℝ (Alg r adm n) where
  carrier := {M | M ∈ lie r adm B n ∧ ∀ ℓ, (M ℓ)ᴴ = -M ℓ ∧ (M ℓ).trace = 0}
  add_mem' := by
    rintro M N ⟨hM, hM'⟩ ⟨hN, hN'⟩
    refine ⟨lie_add hM hN, fun ℓ => ⟨?_, ?_⟩⟩
    · rw [Pi.add_apply, conjTranspose_add, (hM' ℓ).1, (hN' ℓ).1, neg_add]
    · rw [Pi.add_apply, Matrix.trace_add, (hM' ℓ).2, (hN' ℓ).2, add_zero]
  zero_mem' := ⟨lie_zero, fun ℓ => by simp⟩
  smul_mem' := by
    rintro c M ⟨hM, hM'⟩
    refine ⟨lie_smul c hM, fun ℓ => ⟨?_, ?_⟩⟩
    · rw [Pi.smul_apply, conjTranspose_smul, (hM' ℓ).1, smul_neg]
      simp
    · rw [Pi.smul_apply, Matrix.trace_smul, (hM' ℓ).2, smul_zero]

/-- The traceless skew-Hermitian families of the Lie algebra are stable under the bracket. -/
theorem su_bracket {X Y : Alg r adm n} (hX : X ∈ su r adm B n) (hY : Y ∈ su r adm B n) :
    X * Y - Y * X ∈ su r adm B n :=
  ⟨lie_bracket hX.1 hY.1, fun ℓ =>
    ⟨conjTranspose_bracket (hX.2 ℓ).1 (hY.2 ℓ).1, trace_bracket (X ℓ) (Y ℓ)⟩⟩

/-- The traceless skew-Hermitian families of the Lie algebra are stable under conjugation by an
element of the closure whose adjoint is its inverse and lies in the closure too. -/
theorem su_conj {u : Alg r adm n} (hu : u ∈ closure r adm B n)
    (hu' : star u ∈ closure r adm B n) (h1 : u * star u = 1) (h2 : star u * u = 1)
    {X : Alg r adm n} (hX : X ∈ su r adm B n) : u * X * star u ∈ su r adm B n := by
  refine ⟨lie_conj hu hu' h1 h2 hX.1, fun ℓ => ⟨?_, ?_⟩⟩
  · show (u ℓ * X ℓ * star (u ℓ))ᴴ = -(u ℓ * X ℓ * star (u ℓ))
    rw [conjTranspose_mul, conjTranspose_mul, (hX.2 ℓ).1, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc]
  · show (u ℓ * X ℓ * star (u ℓ)).trace = 0
    rw [Matrix.trace_mul_cycle, show star (u ℓ) * u ℓ = 1 from congrFun h2 ℓ, Matrix.one_mul,
      (hX.2 ℓ).2]

/-- A generator that is unitary in every sector is inverse to its adjoint. -/
theorem braid_mul_star {k : ℕ}
    (hB : ∀ ℓ : Fin r, gen r adm B n ℓ k ∈ Matrix.unitaryGroup (Walk r adm n ℓ) ℂ) :
    braid r adm B n k * star (braid r adm B n k) = 1 :=
  funext fun ℓ => Matrix.mem_unitaryGroup_iff.1 (hB ℓ)

/-- The adjoint of a generator that is unitary in every sector is inverse to it. -/
theorem star_mul_braid {k : ℕ}
    (hB : ∀ ℓ : Fin r, gen r adm B n ℓ k ∈ Matrix.unitaryGroup (Walk r adm n ℓ) ℂ) :
    star (braid r adm B n k) * braid r adm B n k = 1 :=
  funext fun ℓ => Matrix.mem_unitaryGroup_iff'.1 (hB ℓ)

/-- The traceless skew-Hermitian families of the Lie algebra are stable under conjugation by a
generator that is unitary in every sector. -/
theorem su_conj_braid {k : ℕ} (hk : k + 2 ≤ n)
    (hB : ∀ ℓ : Fin r, gen r adm B n ℓ k ∈ Matrix.unitaryGroup (Walk r adm n ℓ) ℂ)
    {X : Alg r adm n} (hX : X ∈ su r adm B n) :
    braid r adm B n k * X * star (braid r adm B n k) ∈ su r adm B n :=
  su_conj (braid_mem hk) (star_braid_mem hk) (braid_mul_star hB) (star_mul_braid hB) hX

/-- Acting on the first `n` steps maps traceless skew-Hermitian families of the Lie algebra to
such families. -/
theorem succ_mem_su {X : Alg r adm n} (hX : X ∈ su r adm B n) :
    succ X ∈ su r adm B (n + 1) := by
  have hstar : star X = -X := funext fun ℓ => (hX.2 ℓ).1
  refine ⟨succ_mem_lie hX.1, fun ℓ => ⟨conjTranspose_succ hstar ℓ, ?_⟩⟩
  rw [trace_succ]
  exact Finset.sum_eq_zero fun a _ => (hX.2 a.1).2

/-- A family concentrated in one sector lies in `su` when it lies in the Lie algebra and its
matrix is traceless and skew-Hermitian. -/
theorem single_mem_su {ℓ : Fin r} {X : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ}
    (h : Pi.single ℓ X ∈ lie r adm B n) (hX : Xᴴ = -X) (hXt : X.trace = 0) :
    Pi.single ℓ X ∈ su r adm B n := by
  refine ⟨h, fun ℓ' => ?_⟩
  by_cases e : ℓ' = ℓ
  · subst e
    rw [Pi.single_eq_same]
    exact ⟨hX, hXt⟩
  · rw [Pi.single_eq_of_ne e]
    simp

/-- On a sector with at most one walk, the families of `su` vanish. -/
theorem apply_eq_zero_of_card_le_one {ℓ : Fin r} (h : Fintype.card (Walk r adm n ℓ) ≤ 1)
    {M : Alg r adm n} (hM : M ∈ su r adm B n) : M ℓ = 0 := by
  have hsub : Subsingleton (Walk r adm n ℓ) := Fintype.card_le_one_iff_subsingleton.1 h
  exact eq_zero_of_trace_eq_zero_of_subsingleton (hM.2 ℓ).2

/-! ### The image in one sector -/

variable (r adm B n) in
/-- The components in the sector `ℓ` of the traceless skew-Hermitian families of the Lie
algebra of a face model. -/
noncomputable def sectorImage (ℓ : Fin r) :
    Submodule ℝ (Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) :=
  (su r adm B n).map (LinearMap.proj (R := ℝ) (φ := fun ℓ : Fin r =>
    Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) ℓ)

/-- Membership in the image of a sector. -/
theorem mem_sectorImage {ℓ : Fin r} {Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ} :
    Z ∈ sectorImage r adm B n ℓ ↔ ∃ M ∈ su r adm B n, M ℓ = Z :=
  Iff.rfl

/-- The components in a sector are stable under the bracket. -/
theorem lieClosed_sectorImage (ℓ : Fin r) : LieClosed (sectorImage r adm B n ℓ) := by
  rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
  exact ⟨M * N - N * M, su_bracket hM hN, rfl⟩

/-- The components in a sector are stable under conjugation by a generator that is unitary in
every sector. -/
theorem gen_conj_mem_sectorImage {k : ℕ} (hk : k + 2 ≤ n)
    (hB : ∀ ℓ : Fin r, gen r adm B n ℓ k ∈ Matrix.unitaryGroup (Walk r adm n ℓ) ℂ) (ℓ : Fin r)
    {Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ} (hZ : Z ∈ sectorImage r adm B n ℓ) :
    gen r adm B n ℓ k * Z * star (gen r adm B n ℓ k) ∈ sectorImage r adm B n ℓ := by
  obtain ⟨M, hM, rfl⟩ := hZ
  exact ⟨_, su_conj_braid hk hB hM, rfl⟩

/-- On a sector with at most one walk every traceless matrix is in the image of the sector. -/
theorem mem_sectorImage_of_card_le_one {ℓ : Fin r} (h : Fintype.card (Walk r adm n ℓ) ≤ 1)
    {Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ} (hZ : Z.trace = 0) :
    Z ∈ sectorImage r adm B n ℓ := by
  have hsub : Subsingleton (Walk r adm n ℓ) := Fintype.card_le_one_iff_subsingleton.1 h
  rw [eq_zero_of_trace_eq_zero_of_subsingleton hZ]
  exact (sectorImage r adm B n ℓ).zero_mem

/-! ### The blocks of a sector -/

variable (r adm n) in
/-- The walks of `n + 1` steps to `ℓ` that pass through the vertex `a` before their last
step. -/
def block (ℓ a : ℕ) : Finset (Walk r adm (n + 1) ℓ) :=
  Finset.univ.filter fun P => P.vertex n = a

/-- A walk lies in the block of `a` exactly when its vertex before the last step is `a`. -/
theorem mem_block {ℓ a : ℕ} {P : Walk r adm (n + 1) ℓ} :
    P ∈ block r adm n ℓ a ↔ P.vertex n = a := by
  simp [block]

/-- The number of walks in the block of a vertex `a` with an edge to `ℓ` is the number of walks
of `n` steps to `a`. -/
theorem card_block (a ℓ : Fin r) (h : adm a ℓ) :
    (block r adm n ℓ a).card = Fintype.card (Walk r adm n a) := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun c _ => c.snoc ℓ.2 h)
    (fun c _ => mem_block.2 (c.vertex_snoc_self ℓ.2 h)) (fun c _ c' _ e => ?_) (fun P hP => ?_)
  · rw [← c.init_snoc ℓ.2 h, ← c'.init_snoc ℓ.2 h]
    exact Walk.ext_vertex fun j hj => by
      rw [Walk.vertex_init _ _ _ (by omega), Walk.vertex_init _ _ _ (by omega), e]
  · exact ⟨P.init a (mem_block.1 hP), Finset.mem_univ _, P.snoc_init a _ ℓ.2 h⟩

/-- The image in the next level of a family of `su` concentrated in one sector. -/
theorem Dense.succ_single_mem_su (hd : Dense r adm B n) (a : Fin r)
    {X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ} (hX : Xᴴ = -X) (hX0 : X.trace = 0) :
    succ (Pi.single a X : Alg r adm n) ∈ su r adm B (n + 1) :=
  succ_mem_su (single_mem_su (hd a X hX hX0) hX hX0)

/-- If the claim of the induction holds for `n` steps, the image of the sector `ℓ` for `n + 1`
steps contains every traceless skew-Hermitian matrix whose entries vanish off the block of a
vertex `a` with an edge to `ℓ`. -/
theorem Dense.mem_sectorImage_of_block (hd : Dense r adm B n) (a ℓ : Fin r) (h : adm a ℓ)
    {Z : Matrix (Walk r adm (n + 1) ℓ) (Walk r adm (n + 1) ℓ) ℂ} (hZs : Zᴴ = -Z)
    (hZ0 : Z.trace = 0) (hZ : ∀ P Q, Z P Q ≠ 0 → P.vertex n = a ∧ Q.vertex n = a) :
    Z ∈ sectorImage r adm B (n + 1) ℓ := by
  obtain ⟨X, hX, hXt, hXs⟩ := exists_succ_single_eq a ℓ h Z hZ
  exact ⟨_, hd.succ_single_mem_su a (hXs hZs) (hXt.trans hZ0), hX⟩

/-- If the claim of the induction holds for `n` steps, the image of the sector `ℓ` for `n + 1`
steps contains the traceless skew-Hermitian matrices with range in the coordinate subspace of
the block of a vertex `a` with an edge to `ℓ`. -/
theorem Dense.suOn_block_mem (hd : Dense r adm B n) (a ℓ : Fin r) (h : adm a ℓ)
    {X : Matrix (Walk r adm (n + 1) ℓ) (Walk r adm (n + 1) ℓ) ℂ}
    (hX : SuOn (Submodule.span ℂ ((fun P : Walk r adm (n + 1) ℓ => Pi.single P (1 : ℂ)) ''
      (block r adm n ℓ a : Set (Walk r adm (n + 1) ℓ)))) X) :
    X ∈ sectorImage r adm B (n + 1) ℓ := by
  obtain ⟨h1, h2, h3⟩ := suOn_span_single_iff.1 hX
  exact hd.mem_sectorImage_of_block a ℓ h h1 h2 fun P Q hPQ =>
    ⟨mem_block.1 (Finset.mem_coe.1 (h3 P Q hPQ).1), mem_block.1 (Finset.mem_coe.1 (h3 P Q hPQ).2)⟩

/-- If the claim of the induction holds for `n` steps, two different walks of `n + 1` steps to
`ℓ` through the same vertex before their last step are linked in the image of the sector. -/
theorem Dense.linked_of_vertex_eq (hd : Dense r adm B n) (ℓ : Fin r)
    {P Q : Walk r adm (n + 1) ℓ} (hPQ : P ≠ Q) (h : P.vertex n = Q.vertex n) :
    Linked (sectorImage r adm B (n + 1) ℓ) P Q :=
  (forall_suOn_span_single_mem_iff (lieClosed_sectorImage ℓ)).1
    (fun _ hX => hd.suOn_block_mem ⟨P.vertex n, P.vertex_lt (Nat.le_succ n)⟩ ℓ P.adm_last hX)
    P (mem_block.2 rfl) Q (mem_block.2 h.symm) hPQ

/-! ### Separating the sectors -/

/-- If the claim of the induction holds for `n` steps and the sector `a` has at least two
walks, some family of `su` for `n + 1` steps is nonzero in exactly the sectors with an edge
from `a`. -/
theorem Dense.exists_mem_su_forall (hd : Dense r adm B n) (a : Fin r)
    (h2 : 2 ≤ Fintype.card (Walk r adm n a)) :
    ∃ X ∈ su r adm B (n + 1), (∀ ℓ : Fin r, adm a ℓ → X ℓ ≠ 0) ∧
      ∀ ℓ : Fin r, ¬ adm a ℓ → X ℓ = 0 := by
  obtain ⟨p⟩ : Nonempty (Walk r adm n a) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p₂, hp₂⟩ := Fintype.exists_ne_of_one_lt_card h2 p
  refine ⟨succ (Pi.single a (suD p p₂)),
    hd.succ_single_mem_su a (suD_conjTranspose p p₂) (suD_trace p p₂), fun ℓ hℓ h0 => ?_,
    fun ℓ hℓ => succ_single_eq_zero a _ ℓ hℓ⟩
  have h1 := congrFun (congrFun h0 (p.snoc ℓ.2 hℓ)) (p.snoc ℓ.2 hℓ)
  rw [succ_apply_snoc, Pi.single_eq_same, Matrix.zero_apply] at h1
  simp [suD, hp₂] at h1

/-- **Decoupling the sectors.** If every traceless skew-Hermitian matrix on every sector is the
component of a family of `su`, and any two sectors are separated (some family of `su` vanishes
in one of them and not in the other, unless all families vanish in one of them), the claim of
the induction holds. -/
theorem dense_of_sectorImage
    (hproj : ∀ (ℓ : Fin r) (Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ), Zᴴ = -Z →
      Z.trace = 0 → Z ∈ sectorImage r adm B n ℓ)
    (hsep : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' → (∃ X ∈ su r adm B n, X ℓ ≠ 0 ∧ X ℓ' = 0) ∨
      (∃ X ∈ su r adm B n, X ℓ = 0 ∧ X ℓ' ≠ 0) ∨ (∀ X ∈ su r adm B n, X ℓ = 0) ∨
        ∀ X ∈ su r adm B n, X ℓ' = 0) :
    Dense r adm B n := by
  intro ℓ X hX hX0
  exact (single_mem_of_separated (𝔥 := su r adm B n) (fun X hX Y hY => su_bracket hX hY)
    (fun X hX i => hX.2 i) (fun i Z hZ hZt => hproj i Z hZ hZt) Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi) (fun i _ j _ hij => hsep i j hij) ℓ X hX hX0).1

/-- Two sectors with different numbers of walks are separated, when every traceless
skew-Hermitian matrix on every sector is the component of a family of `su`. -/
theorem separated_of_card_ne
    (hproj : ∀ (ℓ : Fin r) (Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ), Zᴴ = -Z →
      Z.trace = 0 → Z ∈ sectorImage r adm B n ℓ)
    {ℓ ℓ' : Fin r} (h : Fintype.card (Walk r adm n ℓ) ≠ Fintype.card (Walk r adm n ℓ')) :
    (∃ X ∈ su r adm B n, X ℓ ≠ 0 ∧ X ℓ' = 0) ∨ (∃ X ∈ su r adm B n, X ℓ = 0 ∧ X ℓ' ≠ 0) ∨
      (∀ X ∈ su r adm B n, X ℓ = 0) ∨ ∀ X ∈ su r adm B n, X ℓ' = 0 :=
  _root_.JonesRep.separated_of_card_ne (𝔥 := su r adm B n) (fun _ hX i => hX.2 i)
    (fun i Z hZ hZt => hproj i Z hZ hZt) h

/-- **Decoupling the sectors by their sizes.** If every traceless skew-Hermitian matrix on
every sector is the component of a family of `su`, and any two sectors have different numbers
of walks, or one of them has at most one walk, or they are separated by a family of `su`, the
claim of the induction holds. -/
theorem dense_of_sectorImage_of_card
    (hproj : ∀ (ℓ : Fin r) (Z : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ), Zᴴ = -Z →
      Z.trace = 0 → Z ∈ sectorImage r adm B n ℓ)
    (hsep : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' →
      Fintype.card (Walk r adm n ℓ) ≠ Fintype.card (Walk r adm n ℓ') ∨
      Fintype.card (Walk r adm n ℓ) ≤ 1 ∨ Fintype.card (Walk r adm n ℓ') ≤ 1 ∨
      (∃ X ∈ su r adm B n, X ℓ ≠ 0 ∧ X ℓ' = 0) ∨ ∃ X ∈ su r adm B n, X ℓ = 0 ∧ X ℓ' ≠ 0) :
    Dense r adm B n := by
  refine dense_of_sectorImage hproj fun ℓ ℓ' hne => ?_
  rcases hsep ℓ ℓ' hne with h | h | h | h | h
  · exact separated_of_card_ne hproj h
  · exact Or.inr (Or.inr (Or.inl fun X hX => apply_eq_zero_of_card_le_one h hX))
  · exact Or.inr (Or.inr (Or.inr fun X hX => apply_eq_zero_of_card_le_one h hX))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **The step, up to the images of the sectors.** Suppose the claim of the induction holds for
`n` steps, every traceless skew-Hermitian matrix on every sector for `n + 1` steps is the
component of a family of `su`, and any two sectors are separated: they have different numbers
of walks, or one of them has at most one walk, or some vertex with at least two walks of `n`
steps has an edge to exactly one of them, or they are separated by a family of `su`. Then the
claim holds for `n + 1` steps. -/
theorem Dense.succ_of_sectorImage (hd : Dense r adm B n)
    (hproj : ∀ (ℓ : Fin r) (Z : Matrix (Walk r adm (n + 1) ℓ) (Walk r adm (n + 1) ℓ) ℂ),
      Zᴴ = -Z → Z.trace = 0 → Z ∈ sectorImage r adm B (n + 1) ℓ)
    (hsep : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' →
      Fintype.card (Walk r adm (n + 1) ℓ) ≠ Fintype.card (Walk r adm (n + 1) ℓ') ∨
      Fintype.card (Walk r adm (n + 1) ℓ) ≤ 1 ∨ Fintype.card (Walk r adm (n + 1) ℓ') ≤ 1 ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (Walk r adm n a) ∧ adm a ℓ ∧ ¬ adm a ℓ') ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (Walk r adm n a) ∧ ¬ adm a ℓ ∧ adm a ℓ') ∨
      (∃ X ∈ su r adm B (n + 1), X ℓ ≠ 0 ∧ X ℓ' = 0) ∨
        ∃ X ∈ su r adm B (n + 1), X ℓ = 0 ∧ X ℓ' ≠ 0) :
    Dense r adm B (n + 1) := by
  refine dense_of_sectorImage_of_card hproj fun ℓ ℓ' hne => ?_
  rcases hsep ℓ ℓ' hne with h | h | h | ⟨a, h2, h1, h1'⟩ | ⟨a, h2, h1, h1'⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨X, hX, hX1, hX0⟩ := hd.exists_mem_su_forall a h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨X, hX, hX1 ℓ h1, hX0 ℓ' h1'⟩)))
  · obtain ⟨X, hX, hX1, hX0⟩ := hd.exists_mem_su_forall a h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨X, hX, hX0 ℓ h1, hX1 ℓ' h1'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end JonesRep.Face
