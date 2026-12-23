import Canon.KnotContact.Augmentation
import Canon.Lemmas.KnotContact.HomologyAction

/-!
# Augmentations of the DGA of a link

An augmentation of the DGA of a link is given by the values of its cords, and the conditions on them
are one equation for each cord and two equations of matrices.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A strand lies in one component with its first strand. -/
theorem sameComponent_firstStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    SameComponent w i (firstStrand w i) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

/-- The first strand of a component comes before the others. -/
theorem firstStrand_le {w : List (Fin (n - 1) × Bool)} {i j : Fin n} (h : SameComponent w i j) :
    firstStrand w i ≤ j :=
  Finset.min'_le _ _ (by simpa using h)

/-- The strands of one component have the same first strand. -/
theorem firstStrand_eq {w : List (Fin (n - 1) × Bool)} {i j : Fin n} (h : SameComponent w i j) :
    firstStrand w i = firstStrand w j :=
  le_antisymm (firstStrand_le (h.trans (sameComponent_firstStrand w j)))
    (firstStrand_le (h.symm.trans (sameComponent_firstStrand w i)))

/-- Values that the permutation of the braid preserves are those of the first strands. -/
theorem comp_firstStrand {α : Type*} {f : Fin n → α} {w : List (Fin (n - 1) × Bool)}
    (h : ∀ i, f (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) = f i) :
    f ∘ firstStrand w = f := by
  funext i
  obtain ⟨k, hk⟩ := (sameComponent_firstStrand w i).exists_nat_pow_eq
  rw [Function.comp_apply, ← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

/-- The map from `Ã⁰_n` that gives the cords the values `a` and the meridians the values `μ`. -/
abbrev values (μ : Fin n → Rˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → R) :
    HomologyCordAlgebra R n →ₐ[R] R :=
  homologyLift a μ fun _ _ => mul_comm _ _

/-- The equations for the values `a` of the cords, with the longitudes `c` and the meridians `μ` of
the strands. -/
def AugmentsWith (w : List (Fin (n - 1) × Bool)) (c μ : Fin n → Rˣ) (Q : Rˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → R) : Prop :=
  let A : Matrix (Fin n) (Fin n) R := linkMatrix (1 : R) μ (fun i => 1 - μ i) a
  let A' : Matrix (Fin n) (Fin n) R := linkMatrix (Q : R) μ (fun i => Q - μ i) a
  (∀ q, a q = c q.1.1 * ↑(c q.1.2)⁻¹ *
      values μ a (homologyBraidAction R n w (homologyCord R q.1.1 q.1.2))) ∧
    A' = Matrix.diagonal (fun i => (c i : R)) * (homologyLeftMatrix R n w).map (values μ a) * A ∧
    A = A' * (homologyRightMatrix R n w).map (values μ a) *
      Matrix.diagonal fun i => (↑(c i)⁻¹ : R)

/-- The values `a` of the cords extend to an augmentation of the DGA of the link. -/
abbrev Augments (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → R) : Prop :=
  AugmentsWith w (linkLongitude w lam μ Q) (μ ∘ firstStrand w) Q a

/-- A map of algebras acts on a matrix with weights through its entries. -/
theorem linkMatrix_map {S T : Type*} [Ring S] [Algebra R S] [Ring T] [Algebra R T] (f : S →ₐ[R] T)
    (x : R) (μ : Fin n → Rˣ) (d : Fin n → R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → S) :
    (linkMatrix x μ d v).map f = linkMatrix x μ d fun p => f (v p) := by
  ext i j
  by_cases hij : i = j
  · simp [linkMatrix, hij]
  · simp only [linkMatrix, hij, ↓reduceDIte, Matrix.map_apply, map_smul]

/-- The matrix with weights of the entries zero. -/
theorem linkMatrix_zero {S : Type*} [Ring S] [Algebra R S] (x : R) (μ : Fin n → Rˣ) :
    linkMatrix x μ 0 (fun _ => (0 : S)) = 0 := by
  ext i j
  simp [linkMatrix]

/-- The inclusion of the cords, followed by an augmentation. -/
theorem comp_ofLinkCord (μ : Fin n → Rˣ) (ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] R) :
    ε.comp (ofLinkCord μ) = values μ fun q => ε (FreeAlgebra.ι R (.a q)) :=
  homologyHom_ext (fun i j hij => by simp [ofLinkCord, homologyLift_cord _ _ _ hij])
    fun i => by simp [ofLinkCord]

section Matrices

variable (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ)

/-- The diagonal matrix `Λ`. -/
def matΛ : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  Matrix.diagonal fun i => algebraMap R _ (linkLongitude w lam μ Q i : R)

/-- The diagonal matrix `Λ⁻¹`. -/
def matΛ' : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  Matrix.diagonal fun i => algebraMap R _ ((linkLongitude w lam μ Q i)⁻¹ : Rˣ)

/-- The matrix `A`. -/
def matA : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  linkMatrix (1 : R) μ (fun i => 1 - μ i) fun p => FreeAlgebra.ι R (.a p)

/-- The matrix `Â`. -/
def matA' : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  linkMatrix (Q : R) μ (fun i => Q - μ i) fun p => FreeAlgebra.ι R (.a p)

/-- The matrix `B`. -/
def matB : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  linkMatrix (1 : R) μ 0 fun p => FreeAlgebra.ι R (.b p)

/-- The matrix `B̂`. -/
def matB' : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  linkMatrix (Q : R) μ 0 fun p => FreeAlgebra.ι R (.b p)

/-- The matrix `C`. -/
def matC (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  fun i j => FreeAlgebra.ι R (.c i j)

/-- The matrix `D`. -/
def matD (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  fun i j => FreeAlgebra.ι R (.d i j)

/-- The differential in matrices. -/
theorem linkDifferentialGen_matrix {m : Fin n → Rˣ} (hm : μ ∘ firstStrand w = m) (i j : Fin n) :
    linkDifferentialGen n w lam μ Q (.c i j) =
        (matA' m Q - matΛ w lam μ Q * (homologyLeftMatrix R n w).map (ofLinkCord m) * matA m) i j ∧
      linkDifferentialGen n w lam μ Q (.d i j) =
        (matA m - matA' m Q *
          ((homologyRightMatrix R n w).map (ofLinkCord m) * matΛ' w lam μ Q)) i j ∧
      linkDifferentialGen n w lam μ Q (.e i j) =
        (matB' m Q - matC R n -
          matΛ w lam μ Q * (homologyLeftMatrix R n w).map (ofLinkCord m) * matD R n) i j ∧
      linkDifferentialGen n w lam μ Q (.f i j) =
        (matB m - matD R n -
          matC R n * ((homologyRightMatrix R n w).map (ofLinkCord m) * matΛ' w lam μ Q)) i j := by
  subst hm
  exact ⟨rfl, rfl, rfl, rfl⟩

end Matrices

private theorem forall_linkDifferentialGen_iff (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ)
    (Q : Rˣ) {ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] R}
    (hdeg : ∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι R g) = 0) :
    (∀ g, ε (linkDifferentialGen n w lam μ Q g) = 0) ↔
      Augments w lam μ Q fun q => ε (FreeAlgebra.ι R (.a q)) := by
  obtain ⟨m, hm⟩ : ∃ m, μ ∘ firstStrand w = m := ⟨_, rfl⟩
  rw [Augments, hm]
  have hχ := comp_ofLinkCord m ε
  set a : {q : Fin n × Fin n // q.1 ≠ q.2} → R := fun q => ε (FreeAlgebra.ι R (.a q)) with ha
  have hM : ∀ M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n),
      (M.map (ofLinkCord m)).map ε = M.map (values m a) := fun M => by
    rw [Matrix.map_map, ← AlgHom.coe_comp, hχ]
  have hΛ : (matΛ w lam μ Q).map ε = Matrix.diagonal fun i => (linkLongitude w lam μ Q i : R) := by
    rw [matΛ, Matrix.diagonal_map (map_zero _)]
    simp
  have hΛ' : (matΛ' w lam μ Q).map ε =
      Matrix.diagonal fun i => (↑(linkLongitude w lam μ Q i)⁻¹ : R) := by
    rw [matΛ', Matrix.diagonal_map (map_zero _)]
    simp
  have hA : (matA m).map ε = linkMatrix (1 : R) m (fun i => 1 - m i) a := linkMatrix_map _ _ _ _ _
  have hA' : (matA' m Q).map ε = linkMatrix (Q : R) m (fun i => Q - m i) a :=
    linkMatrix_map _ _ _ _ _
  have hB : (matB m).map ε = 0 := by
    simp only [matB, linkMatrix_map, hdeg (.b _) one_ne_zero, linkMatrix_zero]
  have hB' : (matB' m Q).map ε = 0 := by
    simp only [matB', linkMatrix_map, hdeg (.b _) one_ne_zero, linkMatrix_zero]
  have hC : (matC R n).map ε = 0 := by
    ext i j
    exact hdeg (.c i j) one_ne_zero
  have hD : (matD R n).map ε = 0 := by
    ext i j
    exact hdeg (.d i j) one_ne_zero
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))),
      (M - N).map ε = M.map ε - N.map ε := fun M N => Matrix.map_sub _ (map_sub _) M N
  have hentry : ∀ M : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))),
      (∀ i j, ε (M i j) = 0) ↔ M.map ε = 0 := fun M => by
    rw [← Matrix.ext_iff]
    rfl
  have key := linkDifferentialGen_matrix w lam μ Q hm
  have hb : ∀ q, ε (linkDifferentialGen n w lam μ Q (.b q)) = 0 ↔
      a q = linkLongitude w lam μ Q q.1.1 * ↑(linkLongitude w lam μ Q q.1.2)⁻¹ *
        values m a (homologyBraidAction R n w (homologyCord R q.1.1 q.1.2)) := fun q => by
    rw [← hχ]
    simp [linkDifferentialGen, hm, sub_eq_zero, a]
  have hc : (∀ i j, ε (linkDifferentialGen n w lam μ Q (.c i j)) = 0) ↔
      linkMatrix (Q : R) m (fun i => Q - m i) a =
        Matrix.diagonal (fun i => (linkLongitude w lam μ Q i : R)) *
          (homologyLeftMatrix R n w).map (values m a) *
          linkMatrix (1 : R) m (fun i => 1 - m i) a := by
    simp only [(key _ _).1]
    rw [hentry, hsub, sub_eq_zero, Matrix.map_mul, Matrix.map_mul, hΛ, hM, hA, hA']
  have hd : (∀ i j, ε (linkDifferentialGen n w lam μ Q (.d i j)) = 0) ↔
      linkMatrix (1 : R) m (fun i => 1 - m i) a =
        linkMatrix (Q : R) m (fun i => Q - m i) a * (homologyRightMatrix R n w).map (values m a) *
          Matrix.diagonal (fun i => (↑(linkLongitude w lam μ Q i)⁻¹ : R)) := by
    simp only [(key _ _).2.1]
    rw [hentry, hsub, sub_eq_zero, Matrix.map_mul, Matrix.map_mul, hΛ', hM, hA, hA',
      Matrix.mul_assoc]
  have he : ∀ i j, ε (linkDifferentialGen n w lam μ Q (.e i j)) = 0 := by
    simp only [(key _ _).2.2.1]
    rw [hentry, hsub, hsub, Matrix.map_mul, hB', hC, hD]
    simp
  have hf : ∀ i j, ε (linkDifferentialGen n w lam μ Q (.f i j)) = 0 := by
    simp only [(key _ _).2.2.2]
    rw [hentry, hsub, hsub, Matrix.map_mul, hB, hC, hD]
    simp
  refine ⟨fun h => ⟨fun q => (hb q).1 (h _), hc.1 fun i j => h _, hd.1 fun i j => h _⟩,
    fun ⟨h₁, h₂, h₃⟩ g => ?_⟩
  cases g with
  | a p => exact map_zero ε
  | b p => exact (hb p).2 (h₁ p)
  | c i j => exact hc.2 h₂ i j
  | d i j => exact hd.2 h₃ i j
  | e i j => exact he i j
  | f i j => exact hf i j

/-- The DGA of a link has an augmentation exactly when there are values of the cords that solve the
equations. -/
theorem hasAugmentation_iff (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → ℂˣ) (Q : ℂˣ) :
    HasAugmentation (linkDifferential n w lam μ Q) ↔ ∃ a, Augments w lam μ Q a := by
  constructor
  · rintro ⟨ε, hdeg, hd⟩
    refine ⟨_, (forall_linkDifferentialGen_iff w lam μ Q hdeg).1 fun g => ?_⟩
    simpa [linkDifferential] using hd (FreeAlgebra.ι ℂ g)
  · rintro ⟨a, h⟩
    let val : Generator (Fin n) → ℂ := fun
      | .a p => a p
      | _ => 0
    let ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ val
    have hdeg : ∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι ℂ g) = 0 := fun g h => by
      cases g <;> simp [ε, val, Generator.degree] at h ⊢
    have ha : (fun q => ε (FreeAlgebra.ι ℂ (.a q))) = a := by
      ext q
      simp [ε, val]
    have h' := (forall_linkDifferentialGen_iff w lam μ Q hdeg).2 (ha ▸ h)
    refine ⟨ε, hdeg, fun x => ?_⟩
    rw [linkDifferential]
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 g => simpa using h' g
    | mul x y hx hy => simp [NgDGA.signedDer_mul, hx, hy]
    | add x y hx hy => simp [hx, hy]

end FurtherTheory.LinkAugmentation
