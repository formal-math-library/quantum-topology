import Canon.DouglasReutter.SimplexLabel
import Canon.Lemmas.DouglasReutter.Locality.Weights

/-!
# The labels of a tetrahedron and of a 4-simplex

In the proof that the state sum of Douglas and Reutter is local, the labels of a state on a
tetrahedron and on a 4-simplex are written out one by one, and the 1-morphisms are taken from a
finite palette.  They are the labellings `DouglasReutter.SimplexLabel` of a simplex of dimension
three or four whose 1-morphisms belong to the palette.

## Main results

* `Published2.Links.DouglasReutter.tetLabelEquiv`: the labels of a tetrahedron.
* `Published2.Links.DouglasReutter.pentLabelEquiv`: the labels of a 4-simplex.
* `Published2.Links.DouglasReutter.pentLabelEquiv_face`: the bijections respect the faces.
* `Published2.Links.DouglasReutter.exists_palette`: every labelling belongs to a palette.
-/

universe w v u

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Locality

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}

/-- Two labellings of a simplex are equal if their objects and their 1-morphisms are. -/
theorem simplexLabel_ext {n : ℕ} {σ τ : SimplexLabel M n}
    (ho : ∀ a b h, (σ.obj a b h).1 = (τ.obj a b h).1)
    (hh : ∀ a b c hab hbc, HEq (σ.hom a b c hab hbc).1 (τ.hom a b c hab hbc).1) : σ = τ := by
  obtain ⟨o, f⟩ := σ
  obtain ⟨o', f'⟩ := τ
  obtain rfl : o = o' := funext fun a => funext fun b => funext fun h => Subtype.ext (ho a b h)
  obtain rfl : f = f' := funext fun a => funext fun b => funext fun c => funext fun hab =>
    funext fun hbc => Subtype.ext (eq_of_heq (hh a b c hab hbc))
  rfl

/-- All 1-morphisms of a labelling of a simplex belong to a palette. -/
def IsIn {n : ℕ} (ω : Palette M) (σ : SimplexLabel M n) : Prop :=
  ∀ a b c hab hbc, (σ.hom a b c hab hbc).1 ∈
    ω.hom (σ.obj a b hab).1 (σ.obj b c hbc).1 (σ.obj a c (hab.trans hbc)).1

/-- Every labelling of a simplex belongs to a palette. -/
theorem exists_palette {n : ℕ} (σ : SimplexLabel M n) : ∃ ω : Palette M, IsIn ω σ := by
  let S : Set (Σ A X Y : B, M.tensorObj A X ⟶ Y) :=
    {t | ∃ a b c hab hbc, ⟨_, _, _, (σ.hom a b c hab hbc).1⟩ = t}
  have hS : S.Finite := by
    have : S = ⋃ (a) (b) (c) (hab) (hbc), {⟨_, _, _, (σ.hom a b c hab hbc).1⟩} := by
      ext t
      simp [S, eq_comm]
    rw [this]
    exact Set.finite_iUnion fun a => Set.finite_iUnion fun b => Set.finite_iUnion fun c =>
      Set.finite_iUnion fun hab => Set.finite_iUnion fun hbc => Set.finite_singleton _
  refine ⟨{ obj := ⋃ (a) (b) (h), {(σ.obj a b h).1}
            hom := fun A X Y => (fun f => ⟨A, X, Y, f⟩) ⁻¹' S
            finite_obj := Set.finite_iUnion fun a => Set.finite_iUnion fun b =>
              Set.finite_iUnion fun h => Set.finite_singleton _
            finite_hom := fun A X Y => hS.preimage
              (Function.Injective.injOn fun f g h => by simpa using h)
            isSimple_of_mem := fun hA => ?_
            simple_of_mem := fun hf => ?_
            mem_obj_of_mem_hom := fun hf => ?_ }, fun a b c hab hbc => ⟨a, b, c, hab, hbc, rfl⟩⟩
  · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hA
    obtain ⟨a, b, h, rfl⟩ := hA
    exact (σ.obj a b h).2
  · obtain ⟨a, b, c, hab, hbc, h⟩ := hf
    cases h
    exact (σ.hom a b c hab hbc).2
  · obtain ⟨a, b, c, hab, hbc, h⟩ := hf
    cases h
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨⟨a, b, hab, rfl⟩, ⟨b, c, hbc, rfl⟩, ⟨a, c, hab.trans hbc, rfl⟩⟩

variable {ω : Palette M}

/-- The object of a labelled tetrahedron on an edge. -/
def tetObj (T : TetLabel ω) : ∀ a b : Fin 4, a < b → B
  | 0, 1, _ => T.o₀₁
  | 0, 2, _ => T.o₀₂
  | 0, 3, _ => T.o₀₃
  | 1, 2, _ => T.o₁₂
  | 1, 3, _ => T.o₁₃
  | _, _, _ => T.o₂₃

/-- The 1-morphism of a labelled tetrahedron on a triangle. -/
def tetHom (T : TetLabel ω) : ∀ (a b c : Fin 4) (hab : a < b) (hbc : b < c),
    ω.hom (tetObj T a b hab) (tetObj T b c hbc) (tetObj T a c (hab.trans hbc))
  | 0, 1, 2, _, _ => T.t₀₁₂
  | 0, 1, 3, _, _ => T.t₀₁₃
  | 0, 2, 3, _, _ => T.t₀₂₃
  | 1, 2, 3, _, _ => T.t₁₂₃
  | 0, 3, c, _, h | 1, 3, c, _, h | 2, 3, c, _, h => absurd h (Fin.le_last c).not_gt
  | 3, b, _, h, _ => absurd h (Fin.le_last b).not_gt

/-- The object of a labelled 4-simplex on an edge. -/
def pentObj (P : PentLabel ω) : ∀ a b : Fin 5, a < b → B
  | 0, 1, _ => P.o₀₁
  | 0, 2, _ => P.o₀₂
  | 0, 3, _ => P.o₀₃
  | 0, 4, _ => P.o₀₄
  | 1, 2, _ => P.o₁₂
  | 1, 3, _ => P.o₁₃
  | 1, 4, _ => P.o₁₄
  | 2, 3, _ => P.o₂₃
  | 2, 4, _ => P.o₂₄
  | _, _, _ => P.o₃₄

/-- The 1-morphism of a labelled 4-simplex on a triangle. -/
def pentHom (P : PentLabel ω) : ∀ (a b c : Fin 5) (hab : a < b) (hbc : b < c),
    ω.hom (pentObj P a b hab) (pentObj P b c hbc) (pentObj P a c (hab.trans hbc))
  | 0, 1, 2, _, _ => P.t₀₁₂
  | 0, 1, 3, _, _ => P.t₀₁₃
  | 0, 1, 4, _, _ => P.t₀₁₄
  | 0, 2, 3, _, _ => P.t₀₂₃
  | 0, 2, 4, _, _ => P.t₀₂₄
  | 0, 3, 4, _, _ => P.t₀₃₄
  | 1, 2, 3, _, _ => P.t₁₂₃
  | 1, 2, 4, _, _ => P.t₁₂₄
  | 1, 3, 4, _, _ => P.t₁₃₄
  | 2, 3, 4, _, _ => P.t₂₃₄
  | 0, 4, c, _, h | 1, 4, c, _, h | 2, 4, c, _, h | 3, 4, c, _, h =>
    absurd h (Fin.le_last c).not_gt
  | 4, b, _, h, _ => absurd h (Fin.le_last b).not_gt

/-- A labelling of a simplex of dimension at least two from its objects and its 1-morphisms in a
palette.  As every edge lies in a triangle, the objects belong to the palette too. -/
def ofPalette {n : ℕ} (o : ∀ a b : Fin (n + 3), a < b → B)
    (f : ∀ (a b c : Fin (n + 3)) (hab : a < b) (hbc : b < c),
      ω.hom (o a b hab) (o b c hbc) (o a c (hab.trans hbc))) :
    {σ : SimplexLabel M (n + 2) // IsIn ω σ} :=
  ⟨⟨fun a b h => ⟨o a b h, by
      by_cases hb : b < Fin.last _
      · exact ω.isSimple_of_mem (ω.mem_obj_of_mem_hom (f a b _ h hb).2).1
      by_cases ha : 0 < a
      · exact ω.isSimple_of_mem (ω.mem_obj_of_mem_hom (f 0 a b ha h).2).2.1
      obtain rfl : a = 0 := not_not.1 (mt Fin.pos_iff_ne_zero.2 ha)
      obtain rfl : b = Fin.last _ := not_not.1 (mt Fin.lt_last_iff_ne_last.2 hb)
      exact ω.isSimple_of_mem
        (ω.mem_obj_of_mem_hom (f 0 1 _ Fin.zero_lt_one (by simp [Fin.lt_def])).2).2.2⟩,
    fun a b c hab hbc => ⟨(f a b c hab hbc).1, ω.simple_of_mem (f a b c hab hbc).2⟩⟩,
    fun a b c hab hbc => (f a b c hab hbc).2⟩

/-- The labels of a tetrahedron are the labellings of the 3-simplex in the palette. -/
def tetLabelEquiv (ω : Palette M) : TetLabel ω ≃ {σ : SimplexLabel M 3 // IsIn ω σ} where
  toFun T := ofPalette (tetObj T) (tetHom T)
  invFun σ :=
    { o₀₁ := σ.1.obj 0 1 (by decide)
      o₁₂ := σ.1.obj 1 2 (by decide)
      o₂₃ := σ.1.obj 2 3 (by decide)
      o₀₂ := σ.1.obj 0 2 (by decide)
      o₁₃ := σ.1.obj 1 3 (by decide)
      o₀₃ := σ.1.obj 0 3 (by decide)
      t₀₁₂ := ⟨_, σ.2 0 1 2 (by decide) (by decide)⟩
      t₀₂₃ := ⟨_, σ.2 0 2 3 (by decide) (by decide)⟩
      t₁₂₃ := ⟨_, σ.2 1 2 3 (by decide) (by decide)⟩
      t₀₁₃ := ⟨_, σ.2 0 1 3 (by decide) (by decide)⟩ }
  left_inv _ := rfl
  right_inv σ := Subtype.ext (simplexLabel_ext
    (fun a b h => by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
    fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | fin_cases c <;> first | exact HEq.rfl | exact absurd hbc (by decide))

/-- The labels of a 4-simplex are the labellings of the 4-simplex in the palette. -/
def pentLabelEquiv (ω : Palette M) : PentLabel ω ≃ {σ : SimplexLabel M 4 // IsIn ω σ} where
  toFun P := ofPalette (pentObj P) (pentHom P)
  invFun σ :=
    { o₀₁ := σ.1.obj 0 1 (by decide)
      o₀₂ := σ.1.obj 0 2 (by decide)
      o₀₃ := σ.1.obj 0 3 (by decide)
      o₀₄ := σ.1.obj 0 4 (by decide)
      o₁₂ := σ.1.obj 1 2 (by decide)
      o₁₃ := σ.1.obj 1 3 (by decide)
      o₁₄ := σ.1.obj 1 4 (by decide)
      o₂₃ := σ.1.obj 2 3 (by decide)
      o₂₄ := σ.1.obj 2 4 (by decide)
      o₃₄ := σ.1.obj 3 4 (by decide)
      t₀₁₂ := ⟨_, σ.2 0 1 2 (by decide) (by decide)⟩
      t₀₁₃ := ⟨_, σ.2 0 1 3 (by decide) (by decide)⟩
      t₀₁₄ := ⟨_, σ.2 0 1 4 (by decide) (by decide)⟩
      t₀₂₃ := ⟨_, σ.2 0 2 3 (by decide) (by decide)⟩
      t₀₂₄ := ⟨_, σ.2 0 2 4 (by decide) (by decide)⟩
      t₀₃₄ := ⟨_, σ.2 0 3 4 (by decide) (by decide)⟩
      t₁₂₃ := ⟨_, σ.2 1 2 3 (by decide) (by decide)⟩
      t₁₂₄ := ⟨_, σ.2 1 2 4 (by decide) (by decide)⟩
      t₁₃₄ := ⟨_, σ.2 1 3 4 (by decide) (by decide)⟩
      t₂₃₄ := ⟨_, σ.2 2 3 4 (by decide) (by decide)⟩ }
  left_inv _ := rfl
  right_inv σ := Subtype.ext (simplexLabel_ext
    (fun a b h => by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
    fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | fin_cases c <;> first | exact HEq.rfl | exact absurd hbc (by decide))

/-- The tetrahedron of a labelled 4-simplex that omits a vertex. -/
def pentFace (P : PentLabel ω) : Fin 5 → TetLabel ω :=
  ![P.face₀, P.face₁, P.face₂, P.face₃, P.face₄]

/-- The bijections respect the faces of a 4-simplex. -/
theorem pentLabelEquiv_face (P : PentLabel ω) (i : Fin 5) :
    (tetLabelEquiv ω (pentFace P i)).1 =
      (pentLabelEquiv ω P).1.face (Fin.succAboveOrderEmb i) := by
  refine simplexLabel_ext (fun a b h => ?_) fun a b c hab hbc => ?_
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | fin_cases c <;> first | exact HEq.rfl | exact absurd hbc (by decide)

end Published2.Links.DouglasReutter
