import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration
import Canon.Lemmas.Links3.Proofs.ExtendedBloch.VectorCosets
import Canon.Published3.Bloch.Decoration

/-!
# Decorations

The proofs on the extended Bloch group decorate the vertices of a triangulation with vectors of the
plane up to sign. These are the official decorations by cosets of the upper unitriangular matrices
in `PSL(2, ℂ)`.

## Main definitions and results

* `Published3.Links.Decoration.exists_decoration_iff`: the decorations of a model of a space with
  ideal points are the official decorations of its vertices in general position that have the given
  vectors at the ideal points.
* `Published3.Links.Decoration.respects_iff`: vectors that respect a gluing by matrices are the
  official decorations of the vertices of the developed tetrahedra.
-/

noncomputable section

open DecoratedSimplex
open scoped MatrixGroups

namespace Published3.Links.Decoration

open VectorCosets

/-! ### Models -/

section Model

open CuspChains CuspChains.BallSystem

variable {G H P : Type*} [Group G]

/-- A map that is multiplicative up to sign as a homomorphism to `PSL(2, ℂ)`. -/
def hom (ρ : ProjectiveLift G) : G →* PSL(2, ℂ) :=
  MonoidHom.mk' (fun g => (ρ.toFun g : PSL(2, ℂ))) fun g h => by
    rw [← QuotientGroup.mk_mul]
    rcases ρ.map_mul g h with e | e
    · rw [e]
    · exact (QuotientGroup.eq.2 (mem_center_iff.2 (.inr (by rw [e]; simp))))

variable [TopologicalSpace H] [MulAction G H] [MulAction G P] [ContinuousConstSMul G H]
  {S : BallSystem G H P} {K : ℕ → Type*} [∀ k, MulAction G (K k)] (Mo : S.Model K)

/-- The vertices of a simplex of a model. -/
def vertex : ∀ k, K k → Fin (k + 1) → K 0
  | 0, s => fun _ => s
  | k + 1, s => Fin.cons (vertex k (Mo.face k s (Fin.last _)) 0) (vertex k (Mo.face k s 0))

/-- Omitting two vertices in either order. -/
theorem face_face_eq {k : ℕ} (s : K (k + 2)) {i i' : Fin (k + 3)} {j j' : Fin (k + 2)}
    (h : ∀ l, i.succAbove (j.succAbove l) = i'.succAbove (j'.succAbove l)) :
    Mo.face k (Mo.face (k + 1) s i) j = Mo.face k (Mo.face (k + 1) s i') j' := by
  obtain ⟨f, hf⟩ := Mo.face_face k s
  rw [hf, hf]
  exact congrArg f (funext h)

/-- The vertices of a face. -/
theorem vertex_face {k : ℕ} (s : K (k + 1)) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    vertex Mo k (Mo.face k s i) j = vertex Mo (k + 1) s (i.succAbove j) := by
  induction k with
  | zero =>
    obtain rfl := Fin.fin_one_eq_zero j
    fin_cases i <;> rfl
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rw [Fin.zero_succAbove]; rfl
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.succ_succAbove_zero]
        change vertex Mo k (Mo.face k (Mo.face (k + 1) s i.succ) (Fin.last _)) 0 =
          vertex Mo (k + 1) (Mo.face (k + 1) s (Fin.last _)) 0
        cases i using Fin.lastCases with
        | last => rfl
        | cast i =>
          rw [← Fin.succ_succAbove_zero i, ← ih]
          refine congrArg (vertex Mo k · 0) (face_face_eq Mo s fun l => ?_)
          rw [Fin.succAbove_last, Fin.succAbove_last, ← Fin.castSucc_succAbove_castSucc]
          rfl
      | succ j =>
        rw [Fin.succ_succAbove_succ]
        change vertex Mo k (Mo.face k (Mo.face (k + 1) s i.succ) 0) j =
          vertex Mo (k + 1) (Mo.face (k + 1) s 0) (i.succAbove j)
        rw [← ih]
        refine congrArg (vertex Mo k · j) (face_face_eq Mo s fun l => ?_)
        simp

/-- The vertices of a translate. -/
theorem vertex_smul {k : ℕ} (g : G) (s : K k) (i : Fin (k + 1)) :
    vertex Mo k (g • s) i = g • vertex Mo k s i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact (congrArg (vertex Mo k · 0) (Mo.face_smul k g s _)).trans (ih _ _)
    | succ i => exact (congrArg (vertex Mo k · i) (Mo.face_smul k g s _)).trans (ih _ _)

/-- **Decorations of a model.** A family of vectors at the vertices of a model belongs to a
decoration of the model if and only if it is an official decoration, the vectors at the ends of an
edge are independent and the vectors at the ideal points are the given ones. -/
theorem exists_decoration_iff (ρ : ProjectiveLift G) (v : P → SignedVec) (u : K 0 → SignedVec) :
    (∃ D : Mo.Decoration ρ v, ∀ s, (D.deco 0 s).vertex 0 = u s) ↔
      (∃ d : Published3.Decoration (hom ρ) unipotent (K 0), ∀ s, d s = coset (u s)) ∧
        (∀ s : K 1, areaSq (u (Mo.face 0 s 0)) (u (Mo.face 0 s 1)) ≠ 0) ∧
          ∀ s : K 0, (∀ g : G, g • s = s → g = 1) ∨
            ∃ p, (∀ t, Mo.realise 0 s t = S.ideal p) ∧ u s = v p := by
  constructor
  · rintro ⟨D, hD⟩
    have hu : ∀ g s, u (g • s) = ρ.toFun g • u s := fun g s => by
      rw [← hD, ← hD, D.deco_smul]
      rfl
    refine ⟨⟨⟨fun s => coset (u s), fun g s => ?_⟩, fun s => rfl⟩, fun s => ?_, fun s => ?_⟩
    · rw [hu, coset_smul]
      rfl
    · rw [← hD, ← hD, D.deco_face, D.deco_face]
      exact ((D.deco 1 s).exp_len 1 0 (by decide)).symm.trans_ne (Complex.exp_ne_zero _)
    · rw [← hD]
      exact D.deco_ideal s
  · rintro ⟨⟨d, hd⟩, hedge, hideal⟩
    have hu : ∀ g s, u (g • s) = ρ.toFun g • u s := fun g s => coset_bijective.1 (by
      rw [← hd, map_smulₛₗ, hd, coset_smul]
      rfl)
    have hne : ∀ k (s : K k) i j, i ≠ j →
        areaSq (u (vertex Mo k s i)) (u (vertex Mo k s j)) ≠ 0 := by
      intro k
      induction k with
      | zero => exact fun s i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h
      | succ k ih =>
        intro s i j hij
        cases k with
        | zero =>
          have h := hedge s
          fin_cases i <;> fin_cases j
          exacts [absurd rfl hij, by rw [areaSq_comm]; exact h, h, absurd rfl hij]
        | succ k =>
          obtain ⟨l, hli, hlj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hli.symm
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlj.symm
          rw [← vertex_face, ← vertex_face]
          exact ih _ i j fun h => hij (congrArg _ h)
    refine ⟨⟨fun k s => .ofVertices (fun i => u (vertex Mo k s i)) (hne k s), fun k g s => ?_,
      fun k s i => ?_, hideal⟩, fun s => rfl⟩
    · have h : ∀ i, u (vertex Mo k (g • s) i) = ρ.toFun g • u (vertex Mo k s i) := fun i => by
        rw [vertex_smul, hu]
      exact Simplex.ext (funext h) fun i j _ => by
        simp only [Simplex.ofVertices, Simplex.smul_len, h, areaSq_smul]
    · have h : ∀ j, u (vertex Mo k (Mo.face k s i) j) = u (vertex Mo (k + 1) s (i.succAbove j)) :=
        fun j => by rw [vertex_face]
      exact Simplex.ext (funext h) fun j j' _ => by
        simp only [Simplex.ofVertices, Simplex.face_len, h, Fin.succAbove_right_inj]

end Model

/-! ### Gluings by matrices -/

section Gluing

variable {ι : Type*} (G : ι → Fin 4 → ι → Fin 4 → SL(2, ℂ) → Prop)

/-- The vertices of the developed tetrahedra. The translates of the tetrahedra by the elements of
`SL(2, ℂ)` are glued along their sides by the given matrices. -/
def Vertices : Type _ :=
  Quot fun x y : SL(2, ℂ) × ι × Fin 4 => ∃ i i' A k, G x.2.1 i y.2.1 i' A ∧ x.1 = y.1 * A ∧
    x.2.2 = i.succAbove k ∧ y.2.2 = i'.succAbove k

/-- The group acts on the translates of the tetrahedra. -/
instance : MulAction SL(2, ℂ) (Vertices G) where
  smul B := Quot.map (fun x => (B * x.1, x.2)) fun _ _ ⟨i, i', A, k, h, e, h'⟩ =>
    ⟨i, i', A, k, h, (congrArg (B * ·) e).trans (mul_assoc _ _ _).symm, h'⟩
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul B C := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

/-- **Vectors that respect a gluing.** Vectors at the corners of the tetrahedra respect the gluing
by matrices if and only if they are the values of an official decoration of the vertices of the
developed tetrahedra. -/
theorem respects_iff {v : ι → Fin 4 → SignedVec} :
    StrongFlattening.Respects v G ↔
      ∃ d : Published3.Decoration (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) unipotent
        (Vertices G), ∀ j a, d (Quot.mk _ (1, j, a)) = coset (v j a) := by
  constructor
  · intro h
    refine ⟨⟨Quot.lift (fun x => coset (x.1 • v x.2.1 x.2.2)) ?_, ?_⟩, fun j a => ?_⟩
    · rintro ⟨_, j, _⟩ ⟨B, j', _⟩ ⟨i, i', A, k, hG, rfl, rfl, rfl⟩
      exact congrArg coset ((mul_smul _ _ _).trans (congrArg (B • ·) (h j i j' i' A hG k)))
    · rintro B ⟨x⟩
      exact (congrArg coset (mul_smul _ _ _)).trans (coset_smul _ _)
    · exact congrArg coset (one_smul _ _)
  · rintro ⟨d, hd⟩ j i j' i' A hG k
    refine coset_bijective.1 ?_
    rw [coset_smul, ← hd, ← hd]
    refine (map_smulₛₗ d A (Quot.mk _ (1, j, i.succAbove k))).symm.trans (congrArg d ?_)
    exact Quot.sound ⟨i, i', A, k, hG, (mul_one _).trans (one_mul _).symm, rfl, rfl⟩

end Gluing

end Published3.Links.Decoration
