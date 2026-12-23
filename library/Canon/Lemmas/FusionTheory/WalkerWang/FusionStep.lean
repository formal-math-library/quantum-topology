/-
The steps of a string at a fusion vertex as mirrored steps at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVertexSwing
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The steps at a fusion vertex

At a fusion vertex the root `r` leaves and the legs come in. Mirror it to a splitting vertex with
the flow reversed, the left and the sheets kept, and bend the junctions to the dual string. Then
every step is, up to a twist, the transpose of a step of the dual string that runs backwards.

## Main definitions

* `FusionTheory.FusionVertex.Tree`, `FusionTheory.FusionVertex.place`: states and junctions at a
  mirrored position.
* `FusionTheory.FusionVertex.bendTree`: their translation to the trees of the dual string.
* `FusionTheory.FusionVertex.mirrorStep`, `FusionTheory.FusionVertex.stepScalar`: the step at the
  fusion vertex of a step at a splitting vertex, and its twist.

## Main results

* `FusionTheory.FusionVertex.localStep_mul_bendTree`: the steps correspond.
-/

namespace FusionTheory

open CombinatorialMapB Matrix SplittingVertex
open scoped Kronecker

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]

namespace FusionVertex

variable (T : FusionTheory M)

/-- A state of a fusion vertex and a junction of an end with label `s` at the mirror of a
position, with the labels `u`, `a`, `b` of the three legs outside the end. -/
def Tree (s : M) : Pos → M → M → M → Type u
  | (.root, true), u, a, b => Σ d : M, T.V s u d × T.V a b d
  | (.root, false), u, a, b => Σ d : M, T.V u s d × T.V a b d
  | (.fst, true), u, a, b => Σ d : M, T.V s d a × T.V d b u
  | (.fst, false), u, a, b => Σ d : M, T.V d s a × T.V d b u
  | (.snd, true), u, a, b => Σ d : M, T.V s d b × T.V a d u
  | (.snd, false), u, a, b => Σ d : M, T.V d s b × T.V a d u

/-- The trees at a position with given labels outside form a finite type. -/
noncomputable instance (s : M) (P : Pos) (u a b : M) : Fintype (Tree T s P u a b) := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> (unfold Tree; infer_instance)

/-- The trees at a position with given labels outside have decidable equality. -/
noncomputable instance (s : M) (P : Pos) (u a b : M) : DecidableEq (Tree T s P u a b) := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> (unfold Tree; infer_instance)

/-- The state and the junction of a tree. -/
def place (s : M) : {P : Pos} → {u a b : M} → Tree T s P u a b →
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)
  | (.root, true), u, a, b, t => (⟨a, b, t.1, t.2.2⟩, ⟨s, u, t.1, t.2.1⟩)
  | (.root, false), u, a, b, t => (⟨a, b, t.1, t.2.2⟩, ⟨u, s, t.1, t.2.1⟩)
  | (.fst, true), u, a, b, t => (⟨t.1, b, u, t.2.2⟩, ⟨s, t.1, a, t.2.1⟩)
  | (.fst, false), u, a, b, t => (⟨t.1, b, u, t.2.2⟩, ⟨t.1, s, a, t.2.1⟩)
  | (.snd, true), u, a, b, t => (⟨a, t.1, u, t.2.2⟩, ⟨s, t.1, b, t.2.1⟩)
  | (.snd, false), u, a, b, t => (⟨a, t.1, u, t.2.2⟩, ⟨t.1, s, b, t.2.1⟩)

variable {T} {s s' : M}

/-- A matrix on junctions for each inner label, acting beside the state. -/
noncomputable def onJunction {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    (j : ∀ d, Matrix (A d) (A' d) ℂ) : Matrix (Σ d, A d × S d) (Σ d, A' d × S d) ℂ :=
  blockDiagonal' fun d => j d ⊗ₖ (1 : Matrix (S d) (S d) ℂ)

/-- Matrices on junctions compose label by label. -/
theorem onJunction_mul_onJunction {A A' A'' S : M → Type} [∀ d, DecidableEq (S d)]
    [∀ d, Fintype (S d)] [∀ d, Fintype (A' d)] (j : ∀ d, Matrix (A d) (A' d) ℂ)
    (k : ∀ d, Matrix (A' d) (A'' d) ℂ) :
    onJunction (S := S) j * onJunction k = onJunction fun d => j d * k d := by
  simp only [onJunction, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype M] in
/-- Scaling a matrix on junctions scales it at each label. -/
theorem smul_onJunction {A A' S : M → Type} [∀ d, DecidableEq (S d)] (r : ℂ)
    (j : ∀ d, Matrix (A d) (A' d) ℂ) :
    r • onJunction (S := S) j = onJunction fun d => r • j d := by
  simp only [onJunction, smul_kronecker]
  exact (blockDiagonal'_smul r _).symm

omit [Fintype M] in
/-- Identity matrices on junctions give the identity. -/
theorem onJunction_one {A S : M → Type} [∀ d, DecidableEq (S d)] [∀ d, DecidableEq (A d)] :
    onJunction (A := A) (S := S) (fun d => (1 : Matrix (A d) (A d) ℂ)) = 1 := by
  simp only [onJunction, one_kronecker_one]
  exact blockDiagonal'_one

omit [Fintype M] in
/-- The adjoint of a matrix on junctions is taken label by label. -/
theorem conjTranspose_onJunction {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    (j : ∀ d, Matrix (A d) (A' d) ℂ) :
    (onJunction (S := S) j)ᴴ = onJunction fun d => (j d)ᴴ := by
  simp only [onJunction, blockDiagonal'_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- A unitary on junctions acts as one. -/
theorem onJunction_mul_conjTranspose {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    [∀ d, Fintype (S d)] [∀ d, Fintype (A' d)] [∀ d, DecidableEq (A d)]
    (j : ∀ d, Matrix (A d) (A' d) ℂ) (h : ∀ d, j d * (j d)ᴴ = 1) :
    onJunction (S := S) j * (onJunction (S := S) j)ᴴ = 1 := by
  rw [conjTranspose_onJunction, onJunction_mul_onJunction]
  simp only [h]
  exact onJunction_one

/-- An entry of a product with `onJunction` on the right. -/
theorem mul_onJunction_apply {ι : Type*} {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    [∀ d, Fintype (S d)] [∀ d, Fintype (A d)] (N : Matrix ι (Σ d, A d × S d) ℂ)
    (j : ∀ d, Matrix (A d) (A' d) ℂ) (t : ι) (d : M) (ω : A' d) (x : S d) :
    (N * onJunction j : Matrix ι (Σ d, A' d × S d) ℂ) t ⟨d, ω, x⟩ =
      ∑ ψ, N t ⟨d, ψ, x⟩ * j d ψ ω := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single d, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Fintype.sum_eq_single x fun y hy => ?_]
    · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply]
    · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, hy]
  · intro d' hd
    exact Finset.sum_eq_zero fun y _ => by
      rw [onJunction, blockDiagonal'_apply_ne _ _ _ hd, mul_zero]

/-- An entry of a product with `onJunction` on the left. -/
theorem onJunction_mul_apply {ι : Type*} {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    [∀ d, Fintype (S d)] [∀ d, Fintype (A' d)] (j : ∀ d, Matrix (A d) (A' d) ℂ)
    (N : Matrix (Σ d, A' d × S d) ι ℂ) (d : M) (ω : A d) (x : S d) (t : ι) :
    (onJunction j * N : Matrix (Σ d, A d × S d) ι ℂ) ⟨d, ω, x⟩ t =
      ∑ η, j d ω η * N ⟨d, η, x⟩ t := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single d, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [Fintype.sum_eq_single x fun y hy => ?_]
    · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply]
    · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, Ne.symm hy]
  · intro d' hd
    exact Finset.sum_eq_zero fun y _ => by
      rw [onJunction, blockDiagonal'_apply_ne _ _ _ hd.symm, zero_mul]

/-- Two matrices on junctions intertwine two matrices on trees when their entries do. -/
theorem onJunction_intertwine {A₁ A₁' S₁ A₂ A₂' S₂ : M → Type} [∀ d, DecidableEq (S₁ d)]
    [∀ d, DecidableEq (S₂ d)] [∀ d, Fintype (S₁ d)] [∀ d, Fintype (S₂ d)]
    [∀ d, Fintype (A₁' d)] [∀ d, Fintype (A₂ d)]
    (N : Matrix (Σ d, A₁ d × S₁ d) (Σ d, A₂ d × S₂ d) ℂ)
    (C : Matrix (Σ d, A₁' d × S₁ d) (Σ d, A₂' d × S₂ d) ℂ)
    (j : ∀ d, Matrix (A₁ d) (A₁' d) ℂ) (k : ∀ d, Matrix (A₂ d) (A₂' d) ℂ)
    (h : ∀ d₁ ψ x₁ d₂ ω x₂, ∑ ψ₂, N ⟨d₁, ψ, x₁⟩ ⟨d₂, ψ₂, x₂⟩ * k d₂ ψ₂ ω =
      ∑ η, j d₁ ψ η * C ⟨d₁, η, x₁⟩ ⟨d₂, ω, x₂⟩) :
    N * onJunction (S := S₂) k = onJunction (S := S₁) j * C := by
  ext ⟨d₁, ψ, x₁⟩ ⟨d₂, ω, x₂⟩
  rw [mul_onJunction_apply, onJunction_mul_apply]
  exact h d₁ ψ x₁ d₂ ω x₂

/-- The translation of the trees of a fusion vertex to those of the mirrored splitting vertex
and the dual string. -/
noncomputable def bendTree (q : T.V s' s T.one) : ∀ (P : Pos) (u a b : M),
    Matrix (Tree T s P u a b) (SplittingVertex.Tree T s' P u a b) ℂ
  | (.root, true), u, a, b =>
    onJunction (M := M) (A := fun d => T.V s u d) (A' := fun d => T.V s' d u)
      (S := fun d => T.V a b d)
      fun d => T.junctionLeft q u d
  | (.root, false), u, a, b =>
    onJunction (M := M) (A := fun d => T.V u s d) (A' := fun d => T.V d s' u)
      (S := fun d => T.V a b d)
      fun d => T.junctionRight q u d
  | (.fst, true), u, a, b =>
    onJunction (M := M) (A := fun d => T.V s d a) (A' := fun d => T.V s' a d)
      (S := fun d => T.V d b u)
      fun d => T.junctionLeft q d a
  | (.fst, false), u, a, b =>
    onJunction (M := M) (A := fun d => T.V d s a) (A' := fun d => T.V a s' d)
      (S := fun d => T.V d b u)
      fun d => T.junctionRight q d a
  | (.snd, true), u, a, b =>
    onJunction (M := M) (A := fun d => T.V s d b) (A' := fun d => T.V s' b d)
      (S := fun d => T.V a d u)
      fun d => T.junctionLeft q d b
  | (.snd, false), u, a, b =>
    onJunction (M := M) (A := fun d => T.V d s b) (A' := fun d => T.V b s' d)
      (S := fun d => T.V a d u)
      fun d => T.junctionRight q d b

/-- The translation is unitary, on the rows. -/
theorem bendTree_mul_conjTranspose (q : T.V s' s T.one) :
    ∀ (P : Pos) (u a b : M), bendTree q P u a b * (bendTree q P u a b)ᴴ = 1
  | (.root, true), u, _, _ => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionLeft_mul_conjTranspose q u d).trans (by congr!)
  | (.root, false), u, _, _ => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionRight_mul_conjTranspose q u d).trans (by congr!)
  | (.fst, true), _, a, _ => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionLeft_mul_conjTranspose q d a).trans (by congr!)
  | (.fst, false), _, a, _ => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionRight_mul_conjTranspose q d a).trans (by congr!)
  | (.snd, true), _, _, b => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionLeft_mul_conjTranspose q d b).trans (by congr!)
  | (.snd, false), _, _, b => (onJunction_mul_conjTranspose _ fun d =>
      T.junctionRight_mul_conjTranspose q d b).trans (by congr!)

variable (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})

/-- The dart of a leg of a fusion vertex with the root `r`. -/
def dart (r : D) : Leg → D
  | .root => r
  | .fst => Γ.rot r
  | .snd => Γ.rot (Γ.rot r)

/-- The position, seen from the vertex, whose mirror is a position. -/
def seenPos (r : D) : Pos → D × Bool
  | (.root, side) => (r, side)
  | (l, side) => (dart Γ r l, !side)

/-- The step at a fusion vertex whose mirror, run backwards, is a step. -/
def mirrorStep (r : D) : Step → D ⊕ (D × Bool × Bool)
  | .slide .fst => Sum.inl r
  | .slide .snd => Sum.inl (Γ.rot r)
  | .slide .root => Sum.inl (Γ.rot (Γ.rot r))
  | .swing l o back => Sum.inr (dart Γ r l, o, back)

variable {Γ b} (B : T.Braiding)

/-- The twist between a step and its mirror: one for each swing that does not turn back. -/
noncomputable def stepScalar (s : M) : Step → ℂ
  | .slide _ => 1
  | .swing _ _ true => 1
  | .swing .root o false => turnPhase B o s
  | .swing _ o false => star (turnPhase B o s)

section Entries

variable (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hΓ hr ho

omit [DecidableEq M] [Fintype M] [DecidableEq D] ho in
/-- The legs of a fusion vertex are no roots. -/
theorem not_isRoot_legs : ¬ Γ.IsRoot b.1 (Γ.rot r) ∧ ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot r)) :=
  ⟨fun h => hΓ.rot_ne r (by
      obtain ⟨r₀, -, hu⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert r)
      rw [hu _ ⟨Γ.vert_rot_apply r, h⟩, hu r ⟨rfl, hr⟩]),
    fun h => hΓ.rot_rot_ne r (by
      obtain ⟨r₀, -, hu⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert r)
      rw [hu _ ⟨(Γ.vert_rot_apply _).trans (Γ.vert_rot_apply r), h⟩, hu r ⟨rfl, hr⟩])⟩

omit hΓ in
/-- An entry of the slide from the root to the first leg. -/
theorem slideMatrix_root {u a c : M} (t' : Tree T s (.fst, true) u a c)
    (t : Tree T s (.root, true) u a c) :
    T.slideMatrix Γ b s r (place T s t') (place T s t) =
      ((Real.sqrt (T.qdim t'.1 * T.qdim t.1 / (T.qdim a * T.qdim u)) : ℝ) : ℂ) *
        star (T.F s t'.1 c t.1 ⟨a, t'.2.1, t.2.2⟩ ⟨u, t.2.1, t'.2.2⟩) := by
  obtain ⟨a₁, ψ', x'⟩ := t'
  obtain ⟨c₁, ψ, x⟩ := t
  unfold slideMatrix place
  rw [if_pos hr, if_pos ho]
  simp only [Matrix.sum_apply]
  refine (Finset.sum_eq_single a₁ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.1) h.1)
  refine (Finset.sum_eq_single c (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.2.1) h.1)
  refine (Finset.sum_eq_single c₁ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.2.2.2.1) h.2)
  refine (Finset.sum_eq_single ⟨a, ψ', x⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Finset.sum_eq_zero fun _ _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = a := congrArg (fun p => p.1.1) h2
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
    rw [h1.2, h2.1]
  refine (Finset.sum_eq_single ⟨u, ψ, x'⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = u := congrArg (fun p => p.1.2.2.1) h1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true] at h1 h2
    rw [h1, h2]
  · exact (Matrix.single_apply_same ..)

/-- An entry of the slide from the first leg to the second. -/
theorem slideMatrix_fst {u a c : M} (t' : Tree T s (.snd, true) u a c)
    (t : Tree T s (.fst, false) u a c) :
    T.slideMatrix Γ b s (Γ.rot r) (place T s t') (place T s t) =
      ((Real.sqrt (T.qdim t.1 * T.qdim t'.1 / (T.qdim a * T.qdim c)) : ℝ) : ℂ) *
        T.F t.1 s t'.1 u ⟨a, t.2.1, t'.2.2⟩ ⟨c, t.2.2, t'.2.1⟩ := by
  have hΓ1 : ¬ Γ.IsRoot b.1 (Γ.rot r) := (not_isRoot_legs hΓ hr).1
  have hΓ2 : ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot r)) := (not_isRoot_legs hΓ hr).2
  have hout : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  obtain ⟨b₀, ψ, x'⟩ := t'
  obtain ⟨a₁, χ, x⟩ := t
  unfold slideMatrix place
  rw [if_neg hΓ1, if_neg hΓ2, if_neg hout]
  simp only [Matrix.sum_apply]
  refine (Finset.sum_eq_single a₁ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.1) h.2)
  refine (Finset.sum_eq_single b₀ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.2.1) h.1)
  refine (Finset.sum_eq_single u (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.2.2.1) h.1)
  refine (Finset.sum_eq_single ⟨a, χ, x'⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Finset.sum_eq_zero fun _ _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = a := congrArg (fun p => p.1.1) h1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
    rw [h1.1, h2.2]
  refine (Finset.sum_eq_single ⟨c, x, ψ⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = c := congrArg (fun p => p.1.2.1) h2
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true] at h1 h2
    rw [h1, h2]
  · exact (Matrix.single_apply_same ..)

/-- An entry of the slide from the second leg to the root. -/
theorem slideMatrix_snd {u a c : M} (t' : Tree T s (.root, false) u a c)
    (t : Tree T s (.snd, false) u a c) :
    T.slideMatrix Γ b s (Γ.rot (Γ.rot r)) (place T s t') (place T s t) =
      ((Real.sqrt (T.qdim t.1 * T.qdim t'.1 / (T.qdim c * T.qdim u)) : ℝ) : ℂ) *
        star (T.F a t.1 s t'.1 ⟨u, t.2.2, t'.2.1⟩ ⟨c, t'.2.2, t.2.1⟩) := by
  have hΓ2 : ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot r)) := (not_isRoot_legs hΓ hr).2
  have h3 : Γ.rot (Γ.rot (Γ.rot r)) = r := hΓ.rot_rot_rot r
  have hout : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  obtain ⟨c₁, χ, x'⟩ := t'
  obtain ⟨b₀, ψ, x⟩ := t
  unfold slideMatrix place
  rw [if_neg hΓ2, if_pos (h3.symm ▸ hr), if_neg hout]
  simp only [Matrix.sum_apply]
  refine (Finset.sum_eq_single a (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.1) h.1)
  refine (Finset.sum_eq_single b₀ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.2.1) h.2)
  refine (Finset.sum_eq_single c₁ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.1.2.2.1) h.1)
  refine (Finset.sum_eq_single ⟨u, x, χ⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Finset.sum_eq_zero fun _ _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = u := congrArg (fun p => p.2.1) h1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
    rw [h1.2, h2.1]
  refine (Finset.sum_eq_single ⟨c, x', ψ⟩ (fun i _ hi => ?_) (by simp)).trans ?_
  · obtain ⟨i, j, k⟩ := i
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi ?_
    obtain ⟨h1, h2⟩ := h
    obtain rfl : i = c := congrArg (fun p => p.1.2.1) h1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true] at h1 h2
    rw [h1, h2]
  · exact (Matrix.single_apply_same ..)

end Entries

/-- The slide from the root to the first leg. -/
theorem slide_root_mul_bendTree {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
    (q : T.V s' s T.one) (u a c : M) :
    ((T.slideMatrix Γ b s r).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.slide .fst).src u a c) (Tree T s (Step.slide .fst).tgt u a c) ℂ) *
      bendTree q (Step.slide .fst).tgt u a c =
    bendTree q (Step.slide .fst).src u a c * (Step.slide .fst).coeff B s' u a c := by
  refine onJunction_intertwine (A₁ := fun d => T.V s d a) (A₁' := fun d => T.V s' a d)
    (S₁ := fun d => T.V d c u) (A₂ := fun d => T.V s u d) (A₂' := fun d => T.V s' d u)
    (S₂ := fun d => T.V a c d) _ _ _ _ fun a₁ ψa x' d ω x => ?_
  refine (Finset.sum_congr rfl fun ψ _ => congrArg (· * _)
    (slideMatrix_root hr ho ⟨a₁, ψa, x'⟩ ⟨d, ψ, x⟩)).trans ?_
  exact T.fusionSlide_rootFirst q x' ψa x ω

/-- The slide from the first leg to the second. -/
theorem slide_fst_mul_bendTree {r : D} (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) (q : T.V s' s T.one) (u a c : M) :
    ((T.slideMatrix Γ b s (Γ.rot r)).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.slide .snd).src u a c) (Tree T s (Step.slide .snd).tgt u a c) ℂ) *
      bendTree q (Step.slide .snd).tgt u a c =
    bendTree q (Step.slide .snd).src u a c * (Step.slide .snd).coeff B s' u a c := by
  refine onJunction_intertwine (A₁ := fun d => T.V s d c) (A₁' := fun d => T.V s' c d)
    (S₁ := fun d => T.V a d u) (A₂ := fun d => T.V d s a) (A₂' := fun d => T.V a s' d)
    (S₂ := fun d => T.V d c u) _ _ _ _ fun b₀ ψ x' d χ' x => ?_
  refine (Finset.sum_congr rfl fun χ _ => congrArg (· * _)
    (slideMatrix_fst hΓ hr ho ⟨b₀, ψ, x'⟩ ⟨d, χ, x⟩)).trans ?_
  exact T.fusionSlide_middle q x' ψ x χ'

/-- The slide from the second leg to the root. -/
theorem slide_snd_mul_bendTree {r : D} (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) (q : T.V s' s T.one) (u a c : M) :
    ((T.slideMatrix Γ b s (Γ.rot (Γ.rot r))).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.slide .root).src u a c) (Tree T s (Step.slide .root).tgt u a c) ℂ) *
      bendTree q (Step.slide .root).tgt u a c =
    bendTree q (Step.slide .root).src u a c * (Step.slide .root).coeff B s' u a c := by
  refine onJunction_intertwine (A₁ := fun d => T.V u s d) (A₁' := fun d => T.V d s' u)
    (S₁ := fun d => T.V a c d) (A₂ := fun d => T.V d s c) (A₂' := fun d => T.V c s' d)
    (S₂ := fun d => T.V a d u) _ _ _ _ fun c₁ χ x' d η x => ?_
  refine (Finset.sum_congr rfl fun ψ _ => congrArg (· * _)
    (slideMatrix_snd hΓ hr ho ⟨c₁, χ, x'⟩ ⟨d, ψ, x⟩)).trans ?_
  exact T.fusionSlide_secondRoot q x' χ x η

section Swings

omit [DecidableEq D] [Fintype M] [DecidableEq M] in
/-- Trees that differ in the junction alone. -/
theorem eq_of_tree_eq {A S : M → Type} {d : M} {i j : A d} {x : S d}
    (h : (⟨d, i, x⟩ : Σ d, A d × S d) = ⟨d, j, x⟩) : i = j :=
  congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)

omit [DecidableEq D] [Fintype M] in
/-- A matrix on junctions beside the state, from its entries. -/
theorem eq_onJunction {A A' S : M → Type} [∀ d, DecidableEq (S d)]
    (N : Matrix (Σ d, A d × S d) (Σ d, A' d × S d) ℂ) (j : ∀ d, Matrix (A d) (A' d) ℂ)
    (h : ∀ d ψ ψ' x, N ⟨d, ψ, x⟩ ⟨d, ψ', x⟩ = j d ψ ψ')
    (h0 : ∀ t t', (⟨t.1, t.2.2⟩ : Σ d, S d) ≠ ⟨t'.1, t'.2.2⟩ → N t t' = 0) :
    N = onJunction (S := S) j := by
  ext ⟨d, ψ, x⟩ ⟨d', ψ', x'⟩
  by_cases hd : d = d'
  · subst hd
    by_cases hx : x = x'
    · subst hx
      simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, h]
    · rw [h0 _ _ (by simpa using hx)]
      simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, hx]
  · rw [h0 _ _ (fun h' => hd (congrArg Sigma.fst h')), onJunction,
      blockDiagonal'_apply_ne _ _ _ hd]

variable {r : D} (o back : Bool) {u a c : M}

omit [DecidableEq D] in
/-- The exchanges of a swing of the model that runs past the root. -/
theorem coeff_swing_root (u a c : M) :
    (Step.swing .root o back).coeff B s u a c =
      (Step.swing .root o back).phase B s •
        onJunction (S := fun d => T.V a c d) fun d => B.exchangeMatrix o s d u := by
  rw [smul_onJunction]
  refine eq_onJunction (A := fun d => T.V s d u) (A' := fun d => T.V d s u) _ _
    (fun d ψ ψ' x => ?_) fun t t' hne => ?_
  · refine congrArg (_ * ·) ((Finset.sum_eq_single ψ' (fun i _ hi => ?_) (by simp)).trans
      (if_pos rfl))
    exact if_neg fun h => hi (eq_of_tree_eq
      (A := fun d => T.V d s u) (S := fun d => T.V a c d) h.symm)
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => if_neg fun h => hne ?_)
    rw [h]

omit [DecidableEq D] in
/-- The exchanges of a swing of the model that runs past the first leg. -/
theorem coeff_swing_fst (u a c : M) :
    (Step.swing .fst o back).coeff B s u a c =
      onJunction (S := fun d => T.V d c u) fun d => B.exchangeMatrix (!o) a s d := by
  refine eq_onJunction (A := fun d => T.V a s d) (A' := fun d => T.V s a d) _ _
    (fun d ψ ψ' x => ?_) fun t t' hne => ?_
  · refine (Finset.sum_eq_single ψ' (fun i _ hi => ?_) (by simp)).trans (if_pos rfl)
    exact if_neg fun h => hi (eq_of_tree_eq
      (A := fun d => T.V s a d) (S := fun d => T.V d c u) h.symm)
  · refine Finset.sum_eq_zero fun i _ => if_neg fun h => hne ?_
    rw [h]

omit [DecidableEq D] in
/-- The exchanges of a swing of the model that runs past the second leg. -/
theorem coeff_swing_snd (u a c : M) :
    (Step.swing .snd o back).coeff B s u a c =
      onJunction (S := fun d => T.V a d u) fun d => B.exchangeMatrix (!o) c s d := by
  refine eq_onJunction (A := fun d => T.V c s d) (A' := fun d => T.V s c d) _ _
    (fun d ψ ψ' x => ?_) fun t t' hne => ?_
  · refine (Finset.sum_eq_single ψ' (fun i _ hi => ?_) (by simp)).trans (if_pos rfl)
    exact if_neg fun h => hi (eq_of_tree_eq
      (A := fun d => T.V s c d) (S := fun d => T.V a d u) h.symm)
  · refine Finset.sum_eq_zero fun i _ => if_neg fun h => hne ?_
    rw [h]

/-- An entry of a swing across a dart that comes in. -/
theorem crossMatrix_in {d₀ : D} (ho : ¬ b.1 (Γ.edge d₀) = d₀) (s x v : M) (ψ : T.V s x v)
    (ψ' : T.V x s v) :
    T.crossMatrix B Γ b s d₀ o back ⟨x, s, v, ψ'⟩ ⟨s, x, v, ψ⟩ =
      (if o then B.R s x v ψ ψ' else star (B.R x s v ψ' ψ)) *
        bif back then turnPhase B o s else 1 := by
  unfold crossMatrix
  rw [if_neg ho]
  simp only [Matrix.sum_apply]
  refine (Finset.sum_eq_single x (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg Sigma.fst h.1)
  refine (Finset.sum_eq_single v (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.2.2.1) h.1)
  refine (Finset.sum_eq_single ψ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (by simpa using h.2)
  refine (Finset.sum_eq_single ψ' (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (by simpa using h.1)
  refine (Matrix.single_apply_same ..).trans ?_
  cases o <;> cases back <;> simp [turnPhase]

/-- An entry of a swing across a dart that goes out. -/
theorem crossMatrix_out {d₀ : D} (ho : b.1 (Γ.edge d₀) = d₀) (s x v : M) (ψ : T.V x s v)
    (ψ' : T.V s x v) :
    T.crossMatrix B Γ b s d₀ o back ⟨s, x, v, ψ'⟩ ⟨x, s, v, ψ⟩ =
      if o then star (B.R s x v ψ' ψ) else B.R x s v ψ ψ' := by
  unfold crossMatrix
  rw [if_pos ho]
  simp only [Matrix.sum_apply]
  refine (Finset.sum_eq_single x (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg Sigma.fst h.2)
  refine (Finset.sum_eq_single v (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (congrArg (fun p => p.2.2.1) h.1)
  refine (Finset.sum_eq_single ψ (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Finset.sum_eq_zero fun _ _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (by simpa using h.2)
  refine (Finset.sum_eq_single ψ' (fun i _ hi => ?_) (by simp)).trans ?_
  · exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi (by simpa using h.1)
  exact Matrix.single_apply_same ..

/-- The swing past the root. -/
theorem swing_root_mul_bendTree (ho : b.1 (Γ.edge r) = r) (q : T.V s' s T.one) (u a c : M) :
    ((T.localStep B Γ b s (Sum.inr (r, o, back))).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.swing .root o back).src u a c)
          (Tree T s (Step.swing .root o back).tgt u a c) ℂ) *
      bendTree q (Step.swing .root o back).tgt u a c =
    stepScalar B s (.swing .root o back) •
      (bendTree q (Step.swing .root o back).src u a c *
        (Step.swing .root o back).coeff B s' u a c) := by
  have hN : ((T.localStep B Γ b s (Sum.inr (r, o, back))).submatrix (place T s) (place T s) :
      Matrix (Tree T s (Step.swing .root o back).src u a c)
        (Tree T s (Step.swing .root o back).tgt u a c) ℂ) =
      onJunction (A := fun d => T.V s u d) (A' := fun d => T.V u s d) (S := fun d => T.V a c d)
        fun d => bif o then (B.R s u d).map star else (B.R u s d)ᵀ := by
    refine eq_onJunction (A := fun d => T.V s u d) (A' := fun d => T.V u s d) _ _
      (fun d ψ' ψ x => ?_) fun t t' hne => ?_
    · refine (if_pos rfl).trans ((crossMatrix_out B o back ho s u d ψ ψ').trans ?_)
      cases o <;> rfl
    · refine if_neg fun h => hne ?_
      have h1 : t.1 = t'.1 := congrArg (fun p => p.2.2.1) h
      obtain ⟨d, j, x⟩ := t
      obtain ⟨d', j', x'⟩ := t'
      obtain rfl : d = d' := h1
      obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq
        (Sigma.mk.inj h).2)).2)).2
      rfl
  rw [hN, coeff_swing_root]
  refine (onJunction_mul_onJunction _ _).trans (Eq.trans ?_
    (congrArg (stepScalar B s (.swing .root o back) • ·)
      ((Matrix.mul_smul _ _ _).trans (congrArg ((Step.swing .root o back).phase B s' • ·)
        (onJunction_mul_onJunction _ _)))).symm)
  rw [smul_onJunction, smul_onJunction]
  refine congrArg _ (funext fun d => ?_)
  have hθ : T.topologicalSpin B s' = T.topologicalSpin B s := topologicalSpin_eq_of_V_one B q
  have h1 : star (T.topologicalSpin B s) * T.topologicalSpin B s = 1 := B.star_topologicalSpin_mul s
  have h2 : T.topologicalSpin B s * star (T.topologicalSpin B s) = 1 := by rw [mul_comm, h1]
  cases o
  · simp only [cond_false]
    rw [transpose_R_mul_junctionRight B q u d]
    cases back <;> simp [stepScalar, Step.phase, turnPhase, Braiding.exchangeMatrix,
      Braiding.clockwise, hθ, smul_smul]
  · simp only [cond_true]
    rw [map_star_R_mul_junctionRight B q u d]
    cases back <;> simp [stepScalar, Step.phase, turnPhase, Braiding.exchangeMatrix, hθ, smul_smul]

/-- The swing past a leg, on its junctions. -/
theorem swing_leg_junction (q : T.V s' s T.one) (x v : M) :
    ((bif o then (B.R s x v)ᵀ else (B.R x s v).map star) : Matrix (T.V x s v) (T.V s x v) ℂ) *
        T.junctionLeft q x v =
      star (turnPhase B o s) • (T.junctionRight q x v * B.exchangeMatrix (!o) v s' x) := by
  have h1 : star (T.topologicalSpin B s) * T.topologicalSpin B s = 1 := B.star_topologicalSpin_mul s
  have h2 : T.topologicalSpin B s * star (T.topologicalSpin B s) = 1 := by rw [mul_comm, h1]
  cases o
  · simp only [cond_false, Bool.not_false, Braiding.exchangeMatrix, cond_true]
    rw [← map_star_R_mul_junctionLeft B q x v]
    simp only [turnPhase, cond_false, star_star, smul_smul, h2, one_smul]
  · simp only [cond_true, Bool.not_true, Braiding.exchangeMatrix, cond_false, Braiding.clockwise]
    rw [← transpose_R_mul_junctionLeft B q x v]
    simp only [turnPhase, cond_true, smul_smul, h1, one_smul]

/-- A swing past a leg, on the junctions, with its twist. -/
theorem swing_leg_junction_back (q : T.V s' s T.one) (x v : M) (l : Leg) (hl : l ≠ .root) :
    ((bif back then turnPhase B o s else 1) •
        (bif o then (B.R s x v)ᵀ else (B.R x s v).map star : Matrix (T.V x s v) (T.V s x v) ℂ)) *
        T.junctionLeft q x v =
      stepScalar B s (.swing l o back) •
        (T.junctionRight q x v * B.exchangeMatrix (!o) v s' x) := by
  rw [Matrix.smul_mul, swing_leg_junction B o q x v, smul_smul]
  cases back <;> cases l <;> first
    | exact absurd rfl hl
    | simp only [stepScalar, cond_true, cond_false, one_mul, turnPhase_mul_star, one_smul]

/-- The swing past the first leg. -/
theorem swing_fst_mul_bendTree (ho : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r) (q : T.V s' s T.one)
    (u a c : M) :
    ((T.localStep B Γ b s (Sum.inr (Γ.rot r, o, back))).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.swing .fst o back).src u a c)
          (Tree T s (Step.swing .fst o back).tgt u a c) ℂ) *
      bendTree q (Step.swing .fst o back).tgt u a c =
    stepScalar B s (.swing .fst o back) •
      (bendTree q (Step.swing .fst o back).src u a c *
        (Step.swing .fst o back).coeff B s' u a c) := by
  have hN : ((T.localStep B Γ b s (Sum.inr (Γ.rot r, o, back))).submatrix (place T s) (place T s) :
      Matrix (Tree T s (Step.swing .fst o back).src u a c)
        (Tree T s (Step.swing .fst o back).tgt u a c) ℂ) =
      onJunction (A := fun d => T.V d s a) (A' := fun d => T.V s d a) (S := fun d => T.V d c u)
        fun d => (bif back then turnPhase B o s else 1) •
          (bif o then (B.R s d a)ᵀ else (B.R d s a).map star) := by
    refine eq_onJunction (A := fun d => T.V d s a) (A' := fun d => T.V s d a) _ _
      (fun d ψ' ψ x => ?_) fun t t' hne => ?_
    · refine (if_pos rfl).trans ((crossMatrix_in B o back ho s d a ψ ψ').trans ?_)
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
      cases o <;> rfl
    · refine if_neg fun h => hne ?_
      have h1 : t.1 = t'.1 := congrArg (fun p => p.1) h
      obtain ⟨d, j, x⟩ := t
      obtain ⟨d', j', x'⟩ := t'
      obtain rfl : d = d' := h1
      obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq
        (Sigma.mk.inj h).2)).2)).2
      rfl
  rw [hN, coeff_swing_fst]
  refine (onJunction_mul_onJunction _ _).trans (Eq.trans ?_
    (congrArg (stepScalar B s (.swing .fst o back) • ·) (onJunction_mul_onJunction _ _)).symm)
  rw [smul_onJunction]
  exact congrArg _ (funext fun d => swing_leg_junction_back B o back q d a .fst (by decide))

/-- The swing past the second leg. -/
theorem swing_snd_mul_bendTree (ho : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r))
    (q : T.V s' s T.one) (u a c : M) :
    ((T.localStep B Γ b s (Sum.inr (Γ.rot (Γ.rot r), o, back))).submatrix (place T s) (place T s) :
        Matrix (Tree T s (Step.swing .snd o back).src u a c)
          (Tree T s (Step.swing .snd o back).tgt u a c) ℂ) *
      bendTree q (Step.swing .snd o back).tgt u a c =
    stepScalar B s (.swing .snd o back) •
      (bendTree q (Step.swing .snd o back).src u a c *
        (Step.swing .snd o back).coeff B s' u a c) := by
  have hN : ((T.localStep B Γ b s (Sum.inr (Γ.rot (Γ.rot r), o, back))).submatrix (place T s)
        (place T s) :
      Matrix (Tree T s (Step.swing .snd o back).src u a c)
        (Tree T s (Step.swing .snd o back).tgt u a c) ℂ) =
      onJunction (A := fun d => T.V d s c) (A' := fun d => T.V s d c) (S := fun d => T.V a d u)
        fun d => (bif back then turnPhase B o s else 1) •
          (bif o then (B.R s d c)ᵀ else (B.R d s c).map star) := by
    refine eq_onJunction (A := fun d => T.V d s c) (A' := fun d => T.V s d c) _ _
      (fun d ψ' ψ x => ?_) fun t t' hne => ?_
    · refine (if_pos rfl).trans ((crossMatrix_in B o back ho s d c ψ ψ').trans ?_)
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
      cases o <;> rfl
    · refine if_neg fun h => hne ?_
      have h1 : t.1 = t'.1 := congrArg (fun p => p.2.1) h
      obtain ⟨d, j, x⟩ := t
      obtain ⟨d', j', x'⟩ := t'
      obtain rfl : d = d' := h1
      obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq
        (Sigma.mk.inj h).2)).2)).2
      rfl
  rw [hN, coeff_swing_snd]
  refine (onJunction_mul_onJunction _ _).trans (Eq.trans ?_
    (congrArg (stepScalar B s (.swing .snd o back) • ·) (onJunction_mul_onJunction _ _)).symm)
  rw [smul_onJunction]
  exact congrArg _ (funext fun d => swing_leg_junction_back B o back q d c .snd (by decide))

end Swings

/-- **The steps correspond.** A step at a fusion vertex, translated, is its twist times the
transposed step of the dual string at the mirrored splitting vertex. -/
theorem localStep_mul_bendTree (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) (q : T.V s' s T.one) (u a c : M) : ∀ st : Step,
    ((T.localStep B Γ b s (mirrorStep Γ r st)).submatrix (place T s) (place T s) :
        Matrix (Tree T s st.src u a c) (Tree T s st.tgt u a c) ℂ) * bendTree q st.tgt u a c =
      stepScalar B s st • (bendTree q st.src u a c * st.coeff B s' u a c)
  | .slide .fst => (slide_root_mul_bendTree B hr ho q u a c).trans (one_smul ℂ _).symm
  | .slide .snd => (slide_fst_mul_bendTree B hΓ hr ho q u a c).trans (one_smul ℂ _).symm
  | .slide .root => (slide_snd_mul_bendTree B hΓ hr ho q u a c).trans (one_smul ℂ _).symm
  | .swing .root o back => swing_root_mul_bendTree B o back ho q u a c
  | .swing .fst o back => swing_fst_mul_bendTree B o back (hr.1.1 ho) q u a c
  | .swing .snd o back => swing_snd_mul_bendTree B o back (hr.2.1 ho) q u a c

end FusionVertex

end FusionTheory
