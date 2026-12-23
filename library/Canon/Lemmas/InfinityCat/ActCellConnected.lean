import Canon.InfinityCat.CompositeAlgebra

/-!
# The cells of the factorisations of a morphism from the corolla

A morphism of factorisations of a morphism `ξ` from the corolla into an active and a cellular
morphism sends each cell of the middle object of its source onto an interval of cells of the
middle object of its target.  This relates the cells of the middle objects of the
factorisations of `ξ`.  For a cellular `ξ` every cell is related to the one cell of the
corolla.  For `n = 1` and `I = [2]` there is a cell, and any two cells are joined by a chain of
such relations: the cells of the factorisations form a connected family.

## Main definitions and results

* `InfinityCat.DeltaN.ActCell.CellRel`: the relation between the cells of the middle objects
  of two factorisations.
* `InfinityCat.DeltaN.ActCell.cellRel_ofCellular`: for a cellular morphism every cell is
  related to the cell of the corolla.
* `InfinityCat.DeltaN.ActCell.nonempty_cell_two`,
  `InfinityCat.DeltaN.ActCell.eqvGen_cellRel_two`: for `n = 1` and `I = [2]` the cells of the
  factorisations are not empty and connected.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

namespace DeltaN

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- A cellular map to `[2]` that sends the least element to `0` and the greatest element to
`2` takes the value `1`. -/
lemma exists_toOrderHom_eq_one {a : SimplexCategory} (f : a ⟶ ⦋2⦌) (hf : IsCellularMap f)
    (h₀ : f.toOrderHom 0 = 0) (h₁ : f.toOrderHom (Fin.last _) = 2) :
    ∃ j, f.toOrderHom j = 1 := by
  by_contra hne
  have key : ∀ (i : ℕ) (hi : i < a.len + 1), ((f.toOrderHom ⟨i, hi⟩ : Fin 3) : ℕ) = 0 := by
    intro i
    induction i with
    | zero => exact fun hi => congrArg Fin.val h₀
    | succ i ih =>
      intro hi
      have h1 : ((f.toOrderHom ⟨i + 1, hi⟩ : Fin 3) : ℕ) ≤
          ((f.toOrderHom ⟨i, by omega⟩ : Fin 3) : ℕ) + 1 := hf ⟨i, by omega⟩
      have h2 := ih (by omega)
      have h3 : ((f.toOrderHom ⟨i + 1, hi⟩ : Fin 3) : ℕ) ≠ 1 := fun h =>
        hne ⟨⟨i + 1, hi⟩, Fin.ext h⟩
      omega
  have h4 := key a.len (Nat.lt_succ_self _)
  have h5 : ((f.toOrderHom ⟨a.len, Nat.lt_succ_self _⟩ : Fin 3) : ℕ) = 2 :=
    congrArg Fin.val h₁
  omega

/-- The identity of `[2]` is cellular. -/
lemma isCellularMap_id_two : IsCellularMap (𝟙 ⦋2⦌) := by
  intro i
  fin_cases i <;> decide

/-- The degeneracy map from `[3]` to `[2]` with the values `(0, 1, 1, 2)` is cellular. -/
lemma isCellularMap_σ_one : IsCellularMap (SimplexCategory.σ (1 : Fin 3)) := by
  intro i
  fin_cases i <;> decide

namespace ActCell

variable {ξ : corolla.{u} n ⟶ of I}

/-- The relation between the cells of the middle objects of the factorisations of `ξ`: the
cell `p.2` of the middle object of `p.1` is related to the cell `q.2` of the middle object of
`q.1` if there is a morphism of factorisations from `q.1` to `p.1` that sends the cell `q.2`
onto an interval that contains the cell `p.2`. -/
def CellRel (p q : (a : ActCell ξ) × Cell a.mid.shape) : Prop :=
  ∃ g : q.1 ⟶ p.1, ∀ k, (g.1 k).toOrderHom (q.2 k).castSucc ≤ (p.2 k).castSucc ∧
    (p.2 k).succ ≤ (g.1 k).toOrderHom (q.2 k).succ

/-- The factorisation of a cellular morphism from the corolla through the corolla, by the
identity. -/
def ofCellular (ξ : corolla.{u} n ⟶ of I) (h : IsCellular ξ) : ActCell ξ :=
  ⟨⟨corolla n, 𝟙 _, ξ⟩, fun _ => ⟨rfl, rfl⟩, h, Category.id_comp _⟩

/-- For a cellular morphism every cell of the middle object of a factorisation is related to
the cell of the corolla: the factorisation through the corolla is initial. -/
theorem cellRel_ofCellular (h : IsCellular ξ) (p : (a : ActCell ξ) × Cell a.mid.shape) :
    CellRel p ⟨ofCellular.{u} ξ h, fun _ => (0 : Fin 1)⟩ := by
  refine ⟨⟨p.1.act, Category.id_comp _, p.1.fac⟩, fun k => ⟨?_, ?_⟩⟩
  · exact ((p.1.2.1 k).1 : (p.1.act k).toOrderHom 0 = 0).le.trans (Fin.zero_le _)
  · exact (Fin.le_last _).trans ((p.1.2.1 k).2 : (p.1.act k).toOrderHom (Fin.last _) = _).ge

/-- The factorisation through `[2]`, by the identity, of the morphism from `[1]` onto the end
points of `[2]`. -/
def ofEnds (ξ : corolla.{u} 1 ⟶ of two) (h₀ : (ξ 0).toOrderHom 0 = 0)
    (h₁ : (ξ 0).toOrderHom 1 = 2) : ActCell ξ :=
  ⟨⟨of two, ξ, 𝟙 _⟩, fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨h₀, h₁⟩,
    fun _ => isCellularMap_id_two, Category.comp_id _⟩

/-- Every cell of the middle object of a factorisation of the morphism from `[1]` onto the end
points of `[2]` is related to one of the two cells of `[2]`. -/
theorem cellRel_ofEnds (ξ : corolla.{u} 1 ⟶ of two) (h₀ : (ξ 0).toOrderHom 0 = 0)
    (h₁ : (ξ 0).toOrderHom 1 = 2) (p : (a : ActCell ξ) × Cell a.mid.shape) :
    CellRel p ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩ ∨
      CellRel p ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ := by
  obtain ⟨a, c⟩ := p
  have hk : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim k 0
  have hact₀ : ∀ k, (a.act k).toOrderHom 0 = 0 := fun k => (a.2.1 k).1
  have hact₁ : ∀ k, (a.act k).toOrderHom 1 = Fin.last _ := fun k => (a.2.1 k).2
  have hfac : ∀ k i, (a.cell k).toOrderHom ((a.act k).toOrderHom i) = (ξ k).toOrderHom i :=
    fun k i => congrArg (fun f : corolla.{u} 1 ⟶ of two => (f k).toOrderHom i) a.fac
  have hcell₀ : ∀ k, (a.cell k).toOrderHom 0 = 0 := fun k => by
    have h := hfac k 0
    rw [hact₀ k] at h
    obtain rfl := hk k
    exact h.trans h₀
  have hcell₁ : ∀ k, (a.cell k).toOrderHom (Fin.last _) = 2 := fun k => by
    have h := hfac k 1
    rw [hact₁ k] at h
    obtain rfl := hk k
    exact h.trans h₁
  have hex : ∀ k, ∃ j, (a.cell k).toOrderHom j = 1 := fun k =>
    exists_toOrderHom_eq_one (a.cell k) (a.2.2.1 k) (hcell₀ k) (hcell₁ k)
  choose j hj using hex
  let g : of two ⟶ a.mid := fun k =>
    SimplexCategory.Hom.mk ⟨![0, j k, Fin.last _], by
      simp [Fin.le_last]⟩
  have hg₁ : (ofEnds.{u} ξ h₀ h₁).act ≫ g = a.act := by
    funext k
    obtain rfl := hk k
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact (congrArg (g 0).toOrderHom h₀).trans (hact₀ 0).symm
    · exact (congrArg (g 0).toOrderHom h₁).trans (hact₁ 0).symm
  have hg₂ : g ≫ a.cell = (ofEnds.{u} ξ h₀ h₁).cell := by
    funext k
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact hcell₀ k
    · exact hj k
    · exact hcell₁ k
  by_cases hle : ∀ k, j k ≤ (c k).castSucc
  · exact Or.inr ⟨⟨g, hg₁, hg₂⟩, fun k => ⟨hle k, Fin.le_last _⟩⟩
  · refine Or.inl ⟨⟨g, hg₁, hg₂⟩, fun k => ⟨Fin.zero_le _, ?_⟩⟩
    obtain rfl := hk k
    have h : (c 0).castSucc < j 0 := by
      by_contra hlt
      exact hle fun k => by
        obtain rfl := hk k
        exact not_lt.1 hlt
    exact Fin.castSucc_lt_iff_succ_le.1 h

/-- The factorisation through `[3]` of the morphism from `[1]` onto the end points of `[2]`
whose cellular part has the values `(0, 1, 1, 2)`. -/
def ofEndsBar (ξ : corolla.{u} 1 ⟶ of two) (h₀ : (ξ 0).toOrderHom 0 = 0)
    (h₁ : (ξ 0).toOrderHom 1 = 2) : ActCell ξ :=
  ⟨⟨of fun _ => ⦋3⦌, fun _ => SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _),
      fun _ => SimplexCategory.σ (1 : Fin 3)⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ => isCellularMap_σ_one, funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      apply SimplexCategory.Hom.ext
      refine OrderHom.ext _ _ (funext fun i => ?_)
      fin_cases i
      · exact (by decide : (SimplexCategory.σ (1 : Fin 3)).toOrderHom
          ((SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 0) = 0).trans h₀.symm
      · exact (by decide : (SimplexCategory.σ (1 : Fin 3)).toOrderHom
          ((SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 1) = 2).trans h₁.symm⟩

/-- The middle cell of the factorisation through `[3]` is related to the first cell of `[2]`,
by the face map that misses `1`. -/
theorem cellRel_ofEndsBar_zero (ξ : corolla.{u} 1 ⟶ of two) (h₀ : (ξ 0).toOrderHom 0 = 0)
    (h₁ : (ξ 0).toOrderHom 1 = 2) :
    CellRel ⟨ofEndsBar.{u} ξ h₀ h₁, fun _ => (1 : Fin 3)⟩
      ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩ := by
  refine ⟨⟨fun _ => SimplexCategory.δ (1 : Fin 4), ?_, funext fun _ =>
    SimplexCategory.δ_comp_σ_self (i := (1 : Fin 3))⟩, fun _ =>
    ⟨(by decide : (SimplexCategory.δ (1 : Fin 4)).toOrderHom (0 : Fin 2).castSucc ≤
        (1 : Fin 3).castSucc),
      (by decide : (1 : Fin 3).succ ≤
        (SimplexCategory.δ (1 : Fin 4)).toOrderHom (0 : Fin 2).succ)⟩⟩
  funext k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i => ?_)
  fin_cases i
  · exact (congrArg (SimplexCategory.δ (1 : Fin 4)).toOrderHom h₀).trans
      (by decide : (SimplexCategory.δ (1 : Fin 4)).toOrderHom (0 : Fin 3) =
        (SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 0)
  · exact (congrArg (SimplexCategory.δ (1 : Fin 4)).toOrderHom h₁).trans
      (by decide : (SimplexCategory.δ (1 : Fin 4)).toOrderHom (2 : Fin 3) =
        (SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 1)

/-- The middle cell of the factorisation through `[3]` is related to the second cell of
`[2]`, by the face map that misses `2`. -/
theorem cellRel_ofEndsBar_one (ξ : corolla.{u} 1 ⟶ of two) (h₀ : (ξ 0).toOrderHom 0 = 0)
    (h₁ : (ξ 0).toOrderHom 1 = 2) :
    CellRel ⟨ofEndsBar.{u} ξ h₀ h₁, fun _ => (1 : Fin 3)⟩
      ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ := by
  refine ⟨⟨fun _ => SimplexCategory.δ (2 : Fin 4), ?_, funext fun _ =>
    SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 3))⟩, fun _ =>
    ⟨(by decide : (SimplexCategory.δ (2 : Fin 4)).toOrderHom (1 : Fin 2).castSucc ≤
        (1 : Fin 3).castSucc),
      (by decide : (1 : Fin 3).succ ≤
        (SimplexCategory.δ (2 : Fin 4)).toOrderHom (1 : Fin 2).succ)⟩⟩
  funext k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i => ?_)
  fin_cases i
  · exact (congrArg (SimplexCategory.δ (2 : Fin 4)).toOrderHom h₀).trans
      (by decide : (SimplexCategory.δ (2 : Fin 4)).toOrderHom (0 : Fin 3) =
        (SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 0)
  · exact (congrArg (SimplexCategory.δ (2 : Fin 4)).toOrderHom h₁).trans
      (by decide : (SimplexCategory.δ (2 : Fin 4)).toOrderHom (2 : Fin 3) =
        (SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le _)).toOrderHom 1)

/-- A morphism from `[1]` to `[2]` that is not cellular is the morphism onto the end
points. -/
lemma toOrderHom_eq_of_not_isCellular (ξ : corolla.{u} 1 ⟶ of two) (h : ¬ IsCellular ξ) :
    (ξ 0).toOrderHom 0 = 0 ∧ (ξ 0).toOrderHom 1 = 2 := by
  by_contra hne
  have hne' : ¬ ((((ξ 0).toOrderHom 0 : Fin 3) : ℕ) = 0 ∧
      (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) = 2) := fun h => hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  refine h fun k i => ?_
  obtain rfl : k = 0 := Subsingleton.elim k 0
  have h1 : (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) < 3 := ((ξ 0).toOrderHom 1 : Fin 3).isLt
  fin_cases i
  change (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) ≤ (((ξ 0).toOrderHom 0 : Fin 3) : ℕ) + 1
  omega

/-- For `n = 1` and `I = [2]`, the middle objects of the factorisations of a morphism from the
corolla have a cell. -/
theorem nonempty_cell_two (ξ : corolla.{u} 1 ⟶ of two) :
    Nonempty ((a : ActCell ξ) × Cell a.mid.shape) := by
  by_cases hξ : IsCellular ξ
  · exact ⟨⟨ofCellular.{u} ξ hξ, fun _ => (0 : Fin 1)⟩⟩
  · obtain ⟨h₀, h₁⟩ := toOrderHom_eq_of_not_isCellular ξ hξ
    exact ⟨⟨ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩⟩

/-- For `n = 1` and `I = [2]`, any two cells of the middle objects of the factorisations of a
morphism from the corolla are joined by the equivalence relation generated by the relation
between cells.  A cellular morphism has an initial factorisation with one cell; the two cells
of the factorisation of the morphism onto the end points through `[2]` are joined through the
middle cell of the factorisation through `[3]` with cellular part `(0, 1, 1, 2)`. -/
theorem eqvGen_cellRel_two (ξ : corolla.{u} 1 ⟶ of two)
    (p q : (a : ActCell ξ) × Cell a.mid.shape) : Relation.EqvGen CellRel p q := by
  by_cases hξ : IsCellular ξ
  · exact (Relation.EqvGen.rel _ _ (cellRel_ofCellular hξ p)).trans _ _ _
      (Relation.EqvGen.rel _ _ (cellRel_ofCellular hξ q)).symm
  · obtain ⟨h₀, h₁⟩ := toOrderHom_eq_of_not_isCellular ξ hξ
    have h01 : Relation.EqvGen CellRel
        (⟨ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩ : (a : ActCell ξ) × Cell a.mid.shape)
        ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ :=
      (Relation.EqvGen.rel _ _ (cellRel_ofEndsBar_zero ξ h₀ h₁)).symm.trans _ _ _
        (Relation.EqvGen.rel _ _ (cellRel_ofEndsBar_one ξ h₀ h₁))
    have key : ∀ r : (a : ActCell ξ) × Cell a.mid.shape, Relation.EqvGen CellRel r
        ⟨ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩ := fun r =>
      (cellRel_ofEnds ξ h₀ h₁ r).elim (Relation.EqvGen.rel _ _) fun h =>
        (Relation.EqvGen.rel _ _ h).trans _ _ _ h01.symm
    exact (key p).trans _ _ _ (key q).symm

/-- For `n = 1` and `I = [2]`, a function on the cells of the middle objects of the
factorisations of a morphism from the corolla that takes equal values at related cells is
constant. -/
theorem eq_of_cellRel_two {α : Sort*} (ξ : corolla.{u} 1 ⟶ of two)
    (f : ((a : ActCell ξ) × Cell a.mid.shape) → α) (hf : ∀ p q, CellRel p q → f p = f q)
    (p q : (a : ActCell ξ) × Cell a.mid.shape) : f p = f q := by
  have h := eqvGen_cellRel_two ξ p q
  induction h with
  | rel x y hxy => exact hf x y hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ActCell

end DeltaN

end InfinityCat
