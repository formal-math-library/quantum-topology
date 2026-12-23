/-
The strands at the punctures of a decorated surface.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Equator

/-!
# Strands at punctures

The strand at a puncture is the line or the wall that runs through the point, and the walls at the
puncture are those that act on its object.

## Main results

* `FurtherTheory.RTDefect.eq_of_isPuncture_line`, `FurtherTheory.RTDefect.eq_of_isPuncture_wall`:
  the strands at points of lines and walls.
* `FurtherTheory.RTDefect.forall₂_actions`: the walls that act.
-/

open CategoryTheory TensorCat DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

/-- Lists that are related entry by entry are so in two parts. -/
theorem forall₂_append_zip {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} :
    ∀ {m : List β}, List.Forall₂ R (l₁ ++ l₂) m →
      (∀ e ∈ l₁.zip m, R e.1 e.2) ∧ ∀ e ∈ l₂.zip (m.drop l₁.length), R e.1 e.2 := by
  induction l₁ with
  | nil => exact fun h => ⟨fun _ h => absurd h List.not_mem_nil, fun _ => List.forall₂_zip h⟩
  | cons a l₁ ih =>
    rintro _ (_ | ⟨h, h'⟩)
    exact ⟨List.forall_mem_cons.2 ⟨h, (ih h').1⟩, (ih h').2⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {R : Finset ι}

/-- The walls that act on the object of a strand are the walls at the strand. -/
theorem map_actions (X : StrandLabel P E R) :
    X.actions.map (fun e => (e.1.1, e.2.1)) = X.walls := by
  match X with
  | .inl x => exact List.map_ofFn
  | .inr w => rfl

variable {S : StratifiedComplex (HigherLabel P E) 1} {τ : Set (ℕ × ℤˣ)} {p v : ℕ}
  {X : StrandLabel P E R} {ε : ℤˣ} {ends : List ℕ}

/-- The strand at a point of a line is this line. -/
theorem eq_of_isPuncture_line (h : IsPuncture S τ p X v ε ends) {x : LineLabel P E}
    (hx : S.label {p} = some ⟨1, x⟩) : ∃ hR, X = .inl ⟨x, hR⟩ := by
  match X, h.label_point with
  | .inl y, h =>
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hx.symm.trans h.1))).2
    exact ⟨y.2, rfl⟩
  | .inr w, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hx.symm.trans h.1))) (by norm_num)

/-- The strand at a point of a wall is this wall. -/
theorem eq_of_isPuncture_wall (h : IsPuncture S τ p X v ε ends) {w : WallLabel P}
    (hw : S.label {p} = some ⟨2, w⟩) : ∃ hR s, X = .inr (⟨w, hR⟩, s) := by
  match X, h.label_point with
  | .inl y, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hw.symm.trans h.1))) (by norm_num)
  | .inr (w', s), h =>
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hw.symm.trans h.1))).2
    exact ⟨w'.2, s, rfl⟩

/-- The points inside a region are no punctures. -/
theorem not_isPuncture_of_region {r : ι} (hp : S.label {p} = some ⟨3, r⟩) :
    ¬ IsPuncture S τ p X v ε ends := fun h => by
  match X, h.label_point with
  | .inl x, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hp.symm.trans h.1))) (by norm_num)
  | .inr w, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hp.symm.trans h.1))) (by norm_num)

/-- The walls at a puncture act on its object. -/
theorem forall₂_actions (h : IsPuncture S τ p X v ε ends) :
    List.Forall₂ (fun u e => S.label {p, u} = some ⟨2, e.1.1⟩ ∧ (IsInward S p u ↔ e.2.1 = ε)) ends
      X.actions :=
  List.forall₂_map_right_iff.1 (map_actions X ▸ h.label_ends)

/-- There is a line at a puncture if this is a point of the line. -/
theorem exists_strand_line (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length)
    {x : LineLabel P E} (hx : d.sphere.label {(d.marks b)[i]} = some ⟨1, x⟩) :
    ∃ hR, d.strand b i = .inl ⟨x, hR⟩ :=
  eq_of_isPuncture_line (d.isPuncture b i) hx

/-- There is a wall at a puncture if this is a point of the wall. -/
theorem exists_strand_wall (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length)
    {w : WallLabel P} (hw : d.sphere.label {(d.marks b)[i]} = some ⟨2, w⟩) :
    ∃ hR s, d.strand b i = .inr (⟨w, hR⟩, s) :=
  eq_of_isPuncture_wall (d.isPuncture b i) hw

/-- The walls at a puncture behind the equator and then those in front of it act on its object. -/
theorem forall₂_strand_actions (d : EquatorialSphere P E) (b : Bool) (i : Fin (d.marks b).length) :
    List.Forall₂ (fun u (e : WallAction P E (d.obj b i)) =>
      d.sphere.label {(d.marks b)[i], u} = some ⟨2, e.1.1⟩ ∧
        (IsInward d.sphere (d.marks b)[i] u ↔ e.2.1 = if b then 1 else -1))
      (d.next b i true ++ d.next b i false) (d.strand b i).actions :=
  d.next_append b i ▸ forall₂_actions (d.isPuncture b i)

/-- The edge to the next vertex in a wall at a puncture is in this wall, and it points to the
puncture if the signs of the wall and of the puncture agree. -/
theorem label_end (d : EquatorialSphere P E) (b : Bool) (i : Fin (d.marks b).length) :
    ∀ (behind : Bool) {e : ℕ × WallAction P E (d.obj b i)}, e ∈ d.ends b i behind →
      d.sphere.label {(d.marks b)[i], e.1} = some ⟨2, e.2.1.1⟩ ∧
        (IsInward d.sphere (d.marks b)[i] e.1 ↔ e.2.2.1 = if b then 1 else -1) :=
  fun | true => (forall₂_append_zip (forall₂_strand_actions d b i)).1 _
      | false => (forall₂_append_zip (forall₂_strand_actions d b i)).2 _

end FurtherTheory.RTDefect

end
