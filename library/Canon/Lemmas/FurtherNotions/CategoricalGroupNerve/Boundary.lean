/-
Edges and triangles with a given boundary in the nerve of a categorical group.
-/
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Cone
import Canon.Lemmas.TensorCat.Picard.Nerve.UnitEdge

/-!
# Edges and triangles with a given boundary in the nerve of a categorical group

The edge from a vertex to itself is a copy of the unit object, and every triangle with such an edge
is the unitor of its other edge. So only what is on distinct vertices is free:

* `FurtherNotions.CategoricalGroupNerve.exists_edge`, `FurtherNotions.CategoricalGroupNerve.edge_ext`: the
  edges between two vertices are the objects.
* `FurtherNotions.CategoricalGroupNerve.exists_triangle`: three edges that bound a triangle bound one
  for each morphism from the product of the first two to the third.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial FurtherTheory.FourthInvariant

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

section Simplex

variable {ι : Type} [Preorder ι] (x : Simplex K ι)

/-- The edge from a vertex to itself multiplies as the unit object does. -/
theorem exists_unitEdge (i : ι) : ∃ ε : x.edge i i le_rfl ≅ 𝟙_ K,
    x.triangle (le_refl i) (le_refl i) = unitEdgeLeft ε _ := by
  obtain ⟨ε, h⟩ := x.exists_unit i
  refine ⟨ε, (cancel_mono ε.hom).1 (h.trans ?_)⟩
  rw [unitEdgeLeft, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
    leftUnitor_naturality]

variable {x}

/-- A triangle whose first edge is degenerate is the left unitor. -/
theorem triangle_eq_unitEdgeLeft {i : ι} {ε : x.edge i i le_rfl ≅ 𝟙_ K}
    (h : x.triangle (le_refl i) (le_refl i) = unitEdgeLeft ε _) {j : ι} (p : i ≤ j) :
    x.triangle (le_refl i) p = unitEdgeLeft ε _ :=
  eq_unitEdgeLeft ε _ (h ▸ x.triangle_assoc (le_refl i) (le_refl i) p)

/-- A triangle whose second edge is degenerate is the right unitor. -/
theorem triangle_eq_unitEdgeRight {i : ι} {ε : x.edge i i le_rfl ≅ 𝟙_ K}
    (h : x.triangle (le_refl i) (le_refl i) = unitEdgeLeft ε _) {j : ι} (p : j ≤ i) :
    x.triangle p (le_refl i) = unitEdgeRight ε _ :=
  eq_unitEdgeRight ε _ (h ▸ x.triangle_assoc p (le_refl i) (le_refl i))

end Simplex

/-- A vertex of the nerve is fixed by its object and the multiplication of that object. -/
theorem vertex_ext {v w : (classifyingSSet K) _⦋0⦌}
    (h : Simplex.edge v 0 0 le_rfl = Simplex.edge w 0 0 le_rfl)
    (h' : HEq (Simplex.triangle v (le_refl 0) (le_refl 0))
      (Simplex.triangle w (le_refl 0) (le_refl 0))) : v = w := by
  refine Simplex.ext_triangle (funext fun i => funext fun j => funext fun p => ?_)
    fun {i j l} p q => ?_
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 1, i = 0 ∧ j = 0) i j
    exact h
  · obtain ⟨rfl, rfl, rfl⟩ := (by decide : ∀ i j l : Fin 1, i = 0 ∧ j = 0 ∧ l = 0) i j l
    exact h'

/-- **An edge of the nerve is fixed by its ends and its object.** -/
theorem edge_ext {x y : (classifyingSSet K) _⦋1⦌}
    (h₀ : (classifyingSSet K).δ 0 x = (classifyingSSet K).δ 0 y)
    (h₁ : (classifyingSSet K).δ 1 x = (classifyingSSet K).δ 1 y)
    (h : Simplex.edge x 0 1 (by decide) = Simplex.edge y 0 1 (by decide)) : x = y := by
  have he : Simplex.edge x = Simplex.edge y := by
    funext i j p
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i ≤ j →
      i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 1) i j p
    exacts [congrArg (fun z : (classifyingSSet K) _⦋0⦌ => Simplex.edge z 0 0 le_rfl) h₁, h,
      congrArg (fun z : (classifyingSSet K) _⦋0⦌ => Simplex.edge z 0 0 le_rfl) h₀]
  have t₀ : HEq (Simplex.triangle x (le_refl 0) (le_refl 0))
      (Simplex.triangle y (le_refl 0) (le_refl 0)) := congr_arg_heq
    (fun z : (classifyingSSet K) _⦋0⦌ => Simplex.triangle z (le_refl 0) (le_refl 0)) h₁
  have t₁ : HEq (Simplex.triangle x (le_refl 1) (le_refl 1))
      (Simplex.triangle y (le_refl 1) (le_refl 1)) := congr_arg_heq
    (fun z : (classifyingSSet K) _⦋0⦌ => Simplex.triangle z (le_refl 0) (le_refl 0)) h₀
  clear h₀ h₁ h
  obtain ⟨ε₀, h₀⟩ := exists_unitEdge x 0
  obtain ⟨ε₁, h₁⟩ := exists_unitEdge x 1
  have l₀ := triangle_eq_unitEdgeLeft h₀ (j := 1) (by decide)
  have r₁ := triangle_eq_unitEdgeRight h₁ (j := 0) (by decide)
  obtain ⟨e, t, a, u⟩ := x
  obtain ⟨e', t', a', u'⟩ := y
  obtain rfl : e = e' := he
  have l₀' := triangle_eq_unitEdgeLeft (x := ⟨e, t', a', u'⟩)
    ((eq_of_heq t₀).symm.trans h₀) (j := 1) (by decide)
  have r₁' := triangle_eq_unitEdgeRight (x := ⟨e, t', a', u'⟩)
    ((eq_of_heq t₁).symm.trans h₁) (j := 0) (by decide)
  refine Simplex.ext_triangle rfl fun {i j l} p q => ?_
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :=
    (by decide : ∀ i j l : Fin 2, i ≤ j → j ≤ l → i = 0 ∧ j = 0 ∧ l = 0 ∨ i = 0 ∧ j = 0 ∧ l = 1 ∨
      i = 0 ∧ j = 1 ∧ l = 1 ∨ i = 1 ∧ j = 1 ∧ l = 1) i j l p q
  exacts [t₀, heq_of_eq (l₀.trans l₀'.symm), heq_of_eq (r₁.trans r₁'.symm), t₁]

/-- A vertex of the base of a cone whose edge spans the right unitor with the apex. -/
theorem SimplexCone.base_vertex {ι : Type} [Preorder ι] (c : SimplexCone K ι) (f : Fin 1 →o ι)
    {v : (classifyingSSet K) _⦋0⦌} {ε : Simplex.edge v 0 0 le_rfl ≅ 𝟙_ K}
    (hv : Simplex.triangle v (le_refl 0) (le_refl 0) = unitEdgeLeft ε _)
    (h : c.edge (f 0) (f 0) le_rfl = ⟨Simplex.edge v 0 0 le_rfl, unitEdgeRight ε _⟩) :
    c.base.pullback f = v := by
  refine vertex_ext (congrArg Sigma.fst h) ?_
  have key {P : K} (s : Σ E : K, (P ⊗ E ⟶ P)) (t : s.1 ⊗ s.1 ⟶ s.1)
      (hs : s = ⟨Simplex.edge v 0 0 le_rfl, unitEdgeRight ε _⟩)
      (ht : s.2 ▷ _ ≫ s.2 = (α_ _ _ _).hom ≫ P ◁ t ≫ s.2) :
      HEq t (Simplex.triangle v (le_refl 0) (le_refl 0)) := by
    subst hs
    rw [assoc_unitEdge_middle, cancel_epi, cancel_mono] at ht
    exact heq_of_eq (((tensorLeft P).map_injective ht).symm.trans hv.symm)
  exact key _ _ h (c.exists_triangle _ _).choose_spec

/-- **Every object is an edge between any two vertices** of the nerve. -/
theorem exists_edge (v w : (classifyingSSet K) _⦋0⦌) (E : K) :
    ∃ x : (classifyingSSet K) _⦋1⦌, (classifyingSSet K).δ 1 x = v ∧ (classifyingSSet K).δ 0 x = w ∧
      Simplex.edge x 0 1 (by decide) = E := by
  obtain ⟨ε, hε⟩ := exists_unitEdge v 0
  obtain ⟨η, hη⟩ := exists_unitEdge w 0
  let c : SimplexCone K (Fin 2) :=
    { vertex := ![𝟙_ K, E]
      edge := fun i j h => match i, j, h with
        | 0, 0, _ => ⟨Simplex.edge v 0 0 le_rfl, unitEdgeRight ε _⟩
        | 0, 1, _ => ⟨E, (λ_ E).hom⟩
        | 1, 1, _ => ⟨Simplex.edge w 0 0 le_rfl, unitEdgeRight η _⟩
        | 1, 0, h => absurd h (by decide) }
  exact ⟨c.base, c.base_vertex _ hε rfl, c.base_vertex _ hη rfl, rfl⟩

/-- **Three edges that bound a triangle bound one for each morphism** from the product of the first
two to the third. -/
theorem exists_triangle {a b c : (classifyingSSet K) _⦋1⦌}
    (h₀ : (classifyingSSet K).δ 1 a = (classifyingSSet K).δ 1 c)
    (h₁ : (classifyingSSet K).δ 0 a = (classifyingSSet K).δ 1 b)
    (h₂ : (classifyingSSet K).δ 0 b = (classifyingSSet K).δ 0 c)
    (t : Simplex.edge a 0 1 (by decide) ⊗ Simplex.edge b 0 1 (by decide) ⟶
      Simplex.edge c 0 1 (by decide)) :
    ∃ y : (classifyingSSet K) _⦋2⦌, (classifyingSSet K).δ 2 y = a ∧ (classifyingSSet K).δ 0 y = b ∧
      (classifyingSSet K).δ 1 y = c ∧
        HEq (Simplex.triangle y (i := 0) (j := 1) (l := 2) (by decide) (by decide)) t := by
  obtain ⟨ε₀, hε₀⟩ := exists_unitEdge ((classifyingSSet K).δ 1 a) 0
  obtain ⟨ε₁, hε₁⟩ := exists_unitEdge ((classifyingSSet K).δ 0 a) 0
  obtain ⟨ε₂, hε₂⟩ := exists_unitEdge ((classifyingSSet K).δ 0 b) 0
  let d : SimplexCone K (Fin 3) :=
    { vertex := ![𝟙_ K, Simplex.edge a 0 1 (by decide), Simplex.edge c 0 1 (by decide)]
      edge := fun i j h => match i, j, h with
        | 0, 0, _ => ⟨Simplex.edge ((classifyingSSet K).δ 1 a) 0 0 le_rfl, unitEdgeRight ε₀ _⟩
        | 0, 1, _ => ⟨_, (λ_ (Simplex.edge a 0 1 (by decide))).hom⟩
        | 0, 2, _ => ⟨_, (λ_ (Simplex.edge c 0 1 (by decide))).hom⟩
        | 1, 1, _ => ⟨Simplex.edge ((classifyingSSet K).δ 0 a) 0 0 le_rfl, unitEdgeRight ε₁ _⟩
        | 1, 2, _ => ⟨_, t⟩
        | 2, 2, _ => ⟨Simplex.edge ((classifyingSSet K).δ 0 b) 0 0 le_rfl, unitEdgeRight ε₂ _⟩
        | 1, 0, h => absurd h (by decide)
        | 2, 0, h => absurd h (by decide)
        | 2, 1, h => absurd h (by decide) }
  let f (i : Fin 3) (j : Fin 2) : Fin 1 →o Fin 3 :=
    (SimplexCategory.δ i).toOrderHom.comp (SimplexCategory.δ j).toOrderHom
  refine ⟨d.base, edge_ext (d.base_vertex (f 2 0) hε₁ rfl) (d.base_vertex (f 2 1) hε₀ rfl) rfl,
    edge_ext (d.base_vertex (f 0 0) hε₂ rfl) ((d.base_vertex (f 0 1) hε₁ rfl).trans h₁) rfl,
    edge_ext ((d.base_vertex (f 1 0) hε₂ rfl).trans h₂) ((d.base_vertex (f 1 1) hε₀ rfl).trans h₀)
      rfl, heq_of_eq (d.base_triangle_eq _ _ ?_)⟩
  change (λ_ (Simplex.edge a 0 1 (by decide))).hom ▷ _ ≫ t = (α_ _ _ _).hom ≫ 𝟙_ K ◁ t ≫ (λ_ _).hom
  simp

end FurtherNotions.CategoricalGroupNerve

end
