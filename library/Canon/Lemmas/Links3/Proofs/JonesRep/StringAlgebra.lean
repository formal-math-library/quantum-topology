import Canon.Lemmas.JonesRep.Cable.FaceTower
import Canon.Published3.StringAlgebra.Basic

/-!
# The walks of a face model as strings

The face models of `JonesRep.Face` live on the walks from `1` on a graph with the vertices
`0, …, r - 1`. For `r > 1` the matrices on the walks of `n` steps, for all ends at once, form the
string algebra of `n` steps from `1`, and adding a last step is the embedding of string algebras.
For `r ≤ 1` there are no such walks.

## Main results

* `Published3.Links.FaceString.algEquiv`: the two algebras are isomorphic.
* `Published3.Links.FaceString.embed_algEquiv`, `embed_algEquiv_succ`: the two embeddings agree.
-/

namespace Published3.Links.FaceString

open JonesRep StringAlgebra

variable {r : ℕ} {adm : ℕ → ℕ → Prop}

/-- The vertices `0, …, r - 1`. -/
def Vertex (r : ℕ) (_ : ℕ → ℕ → Prop) : Type :=
  Fin r

instance : Finite (Vertex r adm) :=
  inferInstanceAs (Finite (Fin r))

/-- There is one edge from `v` to `w` if `adm v w` holds, and no edge otherwise. -/
instance : Quiver (Vertex r adm) where
  Hom v w := PLift (adm (Fin.val v) (Fin.val w))

instance (v w : Vertex r adm) : Finite (v ⟶ w) :=
  inferInstanceAs (Finite (PLift _))

/-- The vertex `1`. -/
def base (h : 1 < r) : Vertex r adm :=
  (⟨1, h⟩ : Fin r)

/-- The edges to `ℓ`. -/
def edgeEquiv (ℓ : Vertex r adm) :
    {a : Fin r // adm a (Fin.val ℓ)} ≃ Σ a : Vertex r adm, a ⟶ ℓ where
  toFun a := ⟨a.1, ⟨a.2⟩⟩
  invFun e := ⟨e.1, e.2.down⟩

/-- The walks from `1` to `ℓ` are the paths. -/
def walkEquiv (h : 1 < r) : ∀ (n : ℕ) (ℓ : Vertex r adm),
    Face.Walk r adm n (Fin.val ℓ) ≃ StepPath (base h : Vertex r adm) n ℓ
  | 0, ℓ =>
    { toFun c := (show base h = ℓ from Fin.ext (c.2.1.symm.trans c.2.2.1)) ▸ ⟨.nil, rfl⟩
      invFun p := ⟨fun _ => ℓ, congrArg Fin.val (p.1.eq_of_length_zero p.2).symm, rfl,
        fun j => j.elim0⟩
      left_inv c := by
        refine Subtype.ext (funext fun j => ?_)
        obtain rfl : j = Fin.last 0 := Fin.ext (by omega)
        exact Fin.ext c.2.2.1.symm
      right_inv p := by
        obtain ⟨p, hp⟩ := p
        obtain rfl := p.eq_of_length_zero hp
        exact Subtype.ext (Quiver.Path.eq_nil_of_length_zero p hp).symm }
  | n + 1, ℓ => (Face.walkSuccEquiv r adm n ℓ.2).trans <|
      (Equiv.sigmaCongr (edgeEquiv ℓ) fun a => walkEquiv h n a.1).trans
        (lastStep (base h) n ℓ).symm

variable [DecidableRel adm]

/-- **The matrices on the walks** of `n` steps form the string algebra of `n` steps. -/
noncomputable def algEquiv (h : 1 < r) (n : ℕ) :
    Face.Alg r adm n ≃ₐ[ℂ] StringAlgebra (base h : Vertex r adm) n :=
  AlgEquiv.piCongrRight (ι := Vertex r adm)
    (A₁ := fun ℓ => Matrix (Face.Walk r adm n (Fin.val ℓ)) (Face.Walk r adm n (Fin.val ℓ)) ℂ)
    (A₂ := fun ℓ => Matrix (StepPath (base h) n ℓ) (StepPath (base h) n ℓ) ℂ)
    fun ℓ => Matrix.reindexAlgEquiv ℂ ℂ (walkEquiv h n ℓ)

/-- **One more step.** The block diagonal action on the walks with one more step is the embedding of
string algebras. -/
theorem embed_algEquiv (h : 1 < r) (n : ℕ) (M : Face.Alg r adm n) :
    embed (base h) n (algEquiv h n M) = algEquiv h (n + 1) (Face.succHom r adm n M) := by
  classical
  funext ℓ
  ext P Q
  let e : (Σ a : {a : Fin r // adm a (Fin.val ℓ)}, Face.Walk r adm n (a : Fin r)) ≃
      Σ e : Σ b : Vertex r adm, b ⟶ ℓ, StepPath (base h) n e.1 :=
    Equiv.sigmaCongr (edgeEquiv ℓ) fun a => walkEquiv h n a.1
  obtain ⟨x, hx⟩ := e.surjective (lastStep (base h) n ℓ P)
  obtain ⟨y, hy⟩ := e.surjective (lastStep (base h) n ℓ Q)
  have hP : Face.walkSuccEquiv r adm n ℓ.2 ((walkEquiv h (n + 1) ℓ).symm P) = x :=
    (Equiv.apply_symm_apply _ _).trans ((Equiv.symm_apply_eq e).2 hx.symm)
  have hQ : Face.walkSuccEquiv r adm n ℓ.2 ((walkEquiv h (n + 1) ℓ).symm Q) = y :=
    (Equiv.apply_symm_apply _ _).trans ((Equiv.symm_apply_eq e).2 hy.symm)
  change Matrix.blockDiagonal' (fun e : Σ b : Vertex r adm, b ⟶ ℓ => algEquiv h n M e.1)
    (lastStep _ n ℓ P) (lastStep _ n ℓ Q) = Matrix.blockDiagonal'
      (fun a : {a : Fin r // adm a (Fin.val ℓ)} => M a.1)
      (Face.walkSuccEquiv r adm n ℓ.2 ((walkEquiv h (n + 1) ℓ).symm P))
      (Face.walkSuccEquiv r adm n ℓ.2 ((walkEquiv h (n + 1) ℓ).symm Q))
  rw [hP, hQ, ← hx, ← hy]
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  by_cases hab : a = b
  · subst hab
    rw [Matrix.blockDiagonal'_apply_eq]
    refine (Matrix.blockDiagonal'_apply_eq
      (fun e : Σ b : Vertex r adm, b ⟶ ℓ => algEquiv h n M e.1) (edgeEquiv ℓ a)
        (walkEquiv h n a.1 c) (walkEquiv h n a.1 d)).trans ?_
    exact congrArg₂ (M a.1) ((walkEquiv h n a.1).symm_apply_apply c)
      ((walkEquiv h n a.1).symm_apply_apply d)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ ((edgeEquiv ℓ).injective.ne hab)

/-- The same for the family of matrices `Face.succ M` itself. -/
theorem embed_algEquiv_succ (h : 1 < r) (n : ℕ) (M : Face.Alg r adm n) :
    embed (base h) n (algEquiv h n M) = algEquiv h (n + 1) (Face.succ M) :=
  embed_algEquiv h n M

end Published3.Links.FaceString
