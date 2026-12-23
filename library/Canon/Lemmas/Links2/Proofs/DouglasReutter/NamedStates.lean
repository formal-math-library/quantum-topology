import Canon.Bridge.Proofs.DouglasReutter.Locality.Faces
import Canon.Lemmas.Links2.Proofs.DouglasReutter.SimplexLabel
import Canon.Lemmas.Links2.Proofs.DouglasReutter.SimplexWeight

/-!
# The labels of triangles that fit together

In the proof that the state sum of Douglas and Reutter is invariant, the edges and triangles of a
complex carry labels from a finite palette, which need not fit together.  The label of a triangle
fits if its three objects are those of the edges, and the labels of the four triangles of a
tetrahedron may name a state on it.

## Main results

* `Published2.Links.DouglasReutter.triLabelEquiv`: the labels of a triangle.
* `Published2.Links.DouglasReutter.hasEdges_iff`: the label of a triangle fits the objects on its
  edges when these are its faces in the semisimplicial set `DouglasReutter.truncatedSimplexSet`.
* `Published2.Links.DouglasReutter.hasFaces_iff`,
  `Published2.Links.DouglasReutter.hasFaces_iff_simplexLabel`: the state named by the labels of the
  triangles of a tetrahedron is the official label `DouglasReutter.State.simplexLabel`.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex)
open Published2.Links.LocalStateSum (UsesPalette tetLabel)

universe w' w v u u₁

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] {ω : Palette M}

/-- The object of a labelled triangle on an edge. -/
def triObj (l : TriLabel ω) : ∀ a b : Fin 3, a < b → B
  | 0, 1, _ => l.1
  | 1, 2, _ => l.2.1
  | _, _, _ => l.2.2.1

/-- The 1-morphism of a labelled triangle. -/
def triHom (l : TriLabel ω) : ∀ (a b c : Fin 3) (hab : a < b) (hbc : b < c),
    ω.hom (triObj l a b hab) (triObj l b c hbc) (triObj l a c (hab.trans hbc))
  | 0, 1, 2, _, _ => l.2.2.2
  | 0, 2, c, _, h | 1, 2, c, _, h => absurd h (Fin.le_last c).not_gt
  | 2, b, _, h, _ => absurd h (Fin.le_last b).not_gt

/-- The labels of a triangle are the labellings of the 2-simplex in the palette. -/
def triLabelEquiv (ω : Palette M) : TriLabel ω ≃ {σ : SimplexLabel M 2 // IsIn ω σ} where
  toFun l := ofPalette (triObj l) (triHom l)
  invFun σ := ⟨_, _, _, _, σ.2 0 1 2 (by decide) (by decide)⟩
  left_inv _ := rfl
  right_inv σ := Subtype.ext (simplexLabel_ext
    (fun a b h => by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
    fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | fin_cases c <;> first | exact HEq.rfl | exact absurd hbc (by decide))

variable {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The ordinal `[n]` in the index category of the semisimplicial set `truncatedSimplexSet`. -/
abbrev ordinal (n : ℕ) (hn : n ≤ 2) :
    ObjectProperty.FullSubcategory fun m : SemiSimplexCategory => m.len ≤ 2 :=
  ⟨⟨n⟩, hn⟩

/-- **Labels of triangles between given objects.**  The label `l` of the triangle `t` is a
1-morphism between the objects `o` of its edges exactly when it is a 2-simplex of the official
semisimplicial set whose three faces are these objects. -/
theorem hasEdges_iff {o : Finset V → B} {t : Finset V} {l : Label ω k} :
    HasEdges o t l ↔ ∃ (v : Fin 3 ↪o V) (x : TriLabel ω),
      t = Finset.univ.map v.toEmbedding ∧ l = .inr (.inl x) ∧
        ∀ j : ordinal 1 one_le_two ⟶ ordinal 2 le_rfl,
          (((truncatedSimplexSet M).map j.op (triLabelEquiv ω x).1 : SimplexLabel M 1).obj 0 1
            Fin.zero_lt_one).1 =
          o (Finset.univ.map ((SemiSimplexCategory.homEquiv j.hom).trans v).toEmbedding) := by
  have hpair (v : Fin 3 ↪o V) (j : Fin 2 ↪o Fin 3) :
      Finset.univ.map (j.trans v).toEmbedding = {v (j 0), v (j 1)} := by
    ext
    simp [Fin.exists_fin_two, eq_comm]
  constructor
  · rintro ⟨x, y, z, hxy, hyz, rfl, g, rfl⟩
    let v : Fin 3 ↪o V := .ofStrictMono ![x, y, z] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [hxy, hyz])
    have key (a b : Fin 3) (hab : a < b) : triObj ⟨_, _, _, g⟩ a b hab = o {v a, v b} := by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    refine ⟨v, ⟨_, _, _, g⟩, ?_, rfl, fun j => (key _ _
      ((OrderEmbedding.lt_iff_lt _).2 Fin.zero_lt_one)).trans (congrArg o (hpair v _).symm)⟩
    ext
    simp [v, Fin.exists_fin_succ, eq_comm]
  · rintro ⟨v, ⟨A, X, Y, f⟩, rfl, rfl, h⟩
    have key (a b : Fin 3) (hab : a < b) : triObj ⟨A, X, Y, f⟩ a b hab = o {v a, v b} := by
      let j : Fin 2 ↪o Fin 3 := .ofStrictMono ![a, b] (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exact hab)
      exact (h (ObjectProperty.homMk (SemiSimplexCategory.homEquiv.symm j))).trans
        (congrArg o (hpair v j))
    obtain rfl : A = _ := key 0 1 (by decide)
    obtain rfl : X = _ := key 1 2 (by decide)
    obtain rfl : Y = _ := key 0 2 (by decide)
    refine ⟨v 0, v 1, v 2, v.strictMono (by decide), v.strictMono (by decide), ?_, f, rfl⟩
    ext
    simp [Fin.exists_fin_succ, eq_comm]

/-- The labels `f` of the triangles of a complex are the 1-morphisms of the state `Γ`. -/
def IsTriangleLabelling {Γ : State M K} (hΓ : UsesPalette Γ ω) (f : Finset V → Label ω k) : Prop :=
  ∀ t : K.OrdTriangle, f (OrdSimplex.triangle t).support = .ofTri ⟨Γ.hom t, hΓ.hom t⟩

/-- **The state named by labels of triangles.**  If the labels of the triangles of a complex are the
1-morphisms of a state `Γ`, then the state that they name on a tetrahedron is the official label
that `Γ` gives to it. -/
theorem hasFaces_iff_simplexLabel {Γ : State M K} {hΓ : UsesPalette Γ ω} {f : Finset V → Label ω k}
    (hf : IsTriangleLabelling hΓ f) (v : Fin 4 ↪o V)
    (hv : Finset.univ.map v.toEmbedding ∈ K.faces) {τ : TetLabel ω} :
    HasFaces f (Finset.univ.map v.toEmbedding) τ ↔ (tetLabelEquiv ω τ).1 = Γ.simplexLabel v hv := by
  have hs : Finset.univ.map v.toEmbedding = {v 0, v 1, v 2, v 3} := by
    ext
    simp [Fin.exists_fin_succ, eq_comm]
  let κ : K.OrdTetrahedron := ⟨(v 0, v 1, v 2, v 3), v.strictMono (by decide),
    v.strictMono (by decide), v.strictMono (by decide), hs ▸ hv⟩
  have hκ : HasFaces f (Finset.univ.map v.toEmbedding) (tetLabel hΓ κ) :=
    ⟨_, _, _, _, κ.2.1, κ.2.2.1, κ.2.2.2.1, hs, hf κ.face0, hf κ.face1, hf κ.face2, hf κ.face3⟩
  have he : (tetLabelEquiv ω (tetLabel hΓ κ)).1 = Γ.simplexLabel v hv := by
    refine simplexLabel_ext (fun a b h => ?_) fun a b c hab hbc => ?_
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | fin_cases c <;> first | exact HEq.rfl | exact absurd hbc (by decide)
  refine ⟨fun h => h.unique hκ ▸ he, fun h => ?_⟩
  rwa [(tetLabelEquiv ω).injective (Subtype.ext (h.trans he.symm))]

/-- Labels that name a state on a tetrahedron are those of a state of the complex of its faces. -/
theorem exists_isTriangleLabelling {f : Finset V → Label ω k} {s : Finset V} {τ : TetLabel ω}
    (h : HasFaces f s τ) (hK : ∀ t ∈ K.faces, t ⊆ s) :
    ∃ (Γ : State M K) (hΓ : UsesPalette Γ ω), IsTriangleLabelling hΓ f := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, h₀, h₁, h₂, h₃⟩ := h
  let v : Fin 4 ↪o V := .ofStrictMono ![a, b, c, d] (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [hab, hbc, hcd])
  have hv (x : V) (hx : x ∈ ({a, b, c, d} : Finset V)) : ∃ i, v i = x := by
    simpa [v, Fin.exists_fin_succ, eq_comm] using hx
  choose i hi using hv
  have hlt {x y : V} (hx) (hy) (hxy : x < y) : i x hx < i y hy := by
    rwa [← v.lt_iff_lt, hi, hi]
  have hobj (a b : Fin 4) (hab : a < b) : tetObj τ a b hab ∈ ω.obj := by
    have k₁ := ω.mem_obj_of_mem_hom τ.t₀₁₂.2
    have k₂ := ω.mem_obj_of_mem_hom τ.t₀₁₃.2
    have k₃ := ω.mem_obj_of_mem_hom τ.t₁₂₃.2
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | first
        | exact k₁.1 | exact k₁.2.1 | exact k₁.2.2 | exact k₂.2.1 | exact k₂.2.2 | exact k₃.2.1
  let Γ : State M K :=
    { obj := fun e => tetObj τ (i e.1.1 (hK _ e.2.2 (by simp))) (i e.1.2 (hK _ e.2.2 (by simp)))
        (hlt _ _ e.2.1)
      hom := fun t => (tetHom τ (i t.1.1 (hK _ t.2.2.2 (by simp)))
        (i t.1.2.1 (hK _ t.2.2.2 (by simp))) (i t.1.2.2 (hK _ t.2.2.2 (by simp)))
        (hlt _ _ t.2.1) (hlt _ _ t.2.2.1)).1
      isSimple_obj := fun e => ω.isSimple_of_mem (hobj _ _ _)
      simple_hom := fun t => ω.simple_of_mem (Subtype.prop _) }
  have key (a b c : Fin 4) (hab : a < b) (hbc : b < c) :
      f {v a, v b, v c} = .ofTri (tetHom τ a b c hab hbc) := by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | fin_cases c <;> first
        | exact absurd hbc (by decide)
        | first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  refine ⟨Γ, ⟨fun e => hobj _ _ _, fun t => Subtype.prop _⟩, fun ⟨⟨x, y, z⟩, hxy, hyz, ht⟩ => ?_⟩
  have h := key _ _ _ (hlt (hK _ ht (by simp)) (hK _ ht (by simp)) hxy)
    (hlt _ (hK _ ht (by simp)) hyz)
  rwa [hi, hi, hi] at h

/-- **Labels that name a state on a tetrahedron.**  Let `K` be the complex of the faces of the
tetrahedron `s`.  The labels `f` of its triangles name the state `τ` exactly when they are the
1-morphisms of a state of `K` whose official label at `s` is `τ`. -/
theorem hasFaces_iff {f : Finset V → Label ω k} {s : Finset V} {τ : TetLabel ω} (hs : s ∈ K.faces)
    (hK : ∀ t ∈ K.faces, t ⊆ s) :
    HasFaces f s τ ↔ ∃ (Γ : State M K) (hΓ : UsesPalette Γ ω) (v : Fin 4 ↪o V)
      (hv : Finset.univ.map v.toEmbedding = s),
      IsTriangleLabelling hΓ f ∧ (tetLabelEquiv ω τ).1 = Γ.simplexLabel v (hv ▸ hs) := by
  constructor
  · intro h
    obtain ⟨Γ, hΓ, hf⟩ := exists_isTriangleLabelling h hK
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := id h
    let v : Fin 4 ↪o V := .ofStrictMono ![a, b, c, d] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [hab, hbc, hcd])
    have hv : Finset.univ.map v.toEmbedding = {a, b, c, d} := by
      ext
      simp [v, Fin.exists_fin_succ, eq_comm]
    exact ⟨Γ, hΓ, v, hv, hf, (hasFaces_iff_simplexLabel hf v (hv ▸ hs)).1 (hv ▸ h)⟩
  · rintro ⟨Γ, hΓ, v, rfl, hf, h⟩
    exact (hasFaces_iff_simplexLabel hf v hs).2 h

end Published2.Links.DouglasReutter
