import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.CutIndex

/-!
# The cut functor from `Δⁿ` to pointed finite sets: its values

The number of a cell, and the value of the cut functor on a morphism, cell by cell: the
morphisms from the corolla that pick out a cell go to the maps `ρ`, active morphisms to active
pointed maps and inert morphisms to inert ones.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The number of a cell, written with the coordinates in reverse order: the last coordinate
is the least significant one, and the `i`-th coordinate from the end is multiplied by the
product of the numbers of intervals of the coordinates after it. -/
theorem cellEquiv_val (I : Fin n → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = ∑ i : Fin n, (c (Fin.rev i) : ℕ) *
      ∏ j : Fin (i : ℕ), (I (Fin.rev (Fin.castLE i.is_lt.le j))).len := by
  change ((finPiFinEquiv (n := fun b : Fin n => (I (Fin.rev b)).len)
    (fun b : Fin n => c (Fin.rev b)) : Fin _) : ℕ) = _
  rw [finPiFinEquiv_apply]

/-- The cell `d` covers the cell `c` under `f` exactly when `f k (d k) ≤ c k` and
`c k + 1 ≤ f k (d k + 1)` for every coordinate `k`. -/
theorem cutCell_eq_some_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    cutCell f c = some d ↔ ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
      (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  have hk : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ ↔
      (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
    intro k
    rw [HigherCat.cutIndex_eq_succ_iff, Fin.le_castSucc_iff]
  rw [cutCell]
  constructor
  · intro h k
    split_ifs at h with h'
    have := congrFun (Option.some.inj h) k
    exact (hk k).1 (by rw [← this, Fin.succ_pred])
  · intro h
    have h' : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ :=
      fun k => (hk k).2 (h k)
    rw [dif_pos fun k => by rw [h' k]; exact Fin.succ_ne_zero _]
    congr 1
    funext k
    simp only [h' k, Fin.pred_succ]

/-- The value of the cut functor on a morphism `f` from `X` to `Y` of `Δⁿ`: the cell `c` of
`Y` goes to the cell `d` of `X` exactly when `f k (d k) ≤ c k` and `c k + 1 ≤ f k (d k + 1)`
for every coordinate `k`. -/
theorem cut_map_eq_some_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    (cut n).map f.op (cellEquiv Y.shape c) = some (cellEquiv X.shape d) ↔
      ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  change (cutCell f ((cellEquiv Y.shape).symm (cellEquiv Y.shape c))).map (cellEquiv X.shape) =
    some (cellEquiv X.shape d) ↔ _
  rw [Equiv.symm_apply_apply, ← cutCell_eq_some_iff]
  cases cutCell f c with
  | none => simp
  | some d' => simp

/-- The cell `c` goes to the base point exactly when no cell of the source covers it. -/
theorem cut_map_eq_none_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape) :
    (cut n).map f.op (cellEquiv Y.shape c) = none ↔
      ∀ d : Cell X.shape, ¬ ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  constructor
  · intro h d hd
    rw [← cut_map_eq_some_iff, h] at hd
    cases hd
  · intro h
    cases hc : (cut n).map f.op (cellEquiv Y.shape c) with
    | none => rfl
    | some j =>
      refine absurd ((cut_map_eq_some_iff f c ((cellEquiv X.shape).symm j)).1 ?_) (h _)
      rw [hc]
      exact congrArg some ((cellEquiv X.shape).apply_symm_apply j).symm

/-- The corolla has one cell. -/
theorem numCells_corolla (n : ℕ) : numCells (corolla.{u} n).shape = 1 :=
  Finset.prod_eq_one fun _ _ => rfl

/-- For `n = 1` the cell `c` has the number `c`. -/
theorem cellEquiv_one (I : Fin 1 → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = c 0 := by
  rw [cellEquiv_val]
  simp

/-- The cut functor sends the morphism from the corolla that picks out the cell `c` to the
pointed map `ρ` of that cell: the cell `c` goes to the point of `{*, 1}`, and every other
cell to the base point. -/
theorem cut_map_cellHom_eq_some_iff (I : Fin n → SimplexCategory) (c : Cell I)
    (i : Fin (numCells I)) (j : Fin (numCells (corolla.{u} n).shape)) :
    (cut n).map (cellHom.{u} I c).op i = some j ↔ i = cellEquiv I c := by
  obtain ⟨c', rfl⟩ := (cellEquiv I).surjective i
  obtain ⟨d, rfl⟩ := (cellEquiv (corolla.{u} n).shape).surjective j
  rw [cut_map_eq_some_iff (cellHom.{u} I c) c' d, (cellEquiv I).apply_eq_iff_eq]
  have hd : ∀ k, d k = (0 : Fin 1) := fun k => Subsingleton.elim (α := Fin 1) _ _
  constructor
  · intro h
    funext k
    have := h k
    rw [hd k] at this
    change (SimplexCategory.mkOfSucc (c k)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c k)).toOrderHom 1 at this
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one, Fin.le_def, Fin.le_def, Fin.val_castSucc,
      Fin.val_castSucc, Fin.val_succ, Fin.val_succ] at this
    exact Fin.ext (by omega)
  · rintro rfl k
    rw [hd k]
    change (SimplexCategory.mkOfSucc (c' k)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c' k)).toOrderHom 1
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one]
    exact ⟨le_refl _, le_refl _⟩

/-- The cell `c` itself does go to a point other than the base point. -/
theorem cut_map_cellHom_self (I : Fin n → SimplexCategory) (c : Cell I) :
    (cut n).map (cellHom.{u} I c).op (cellEquiv I c) =
      some (cellEquiv (corolla.{u} n).shape fun _ => (0 : Fin 1)) :=
  (cut_map_cellHom_eq_some_iff I c _ _).2 rfl

/-- A cell other than `c` goes to the base point. -/
theorem cut_map_cellHom_of_ne (I : Fin n → SimplexCategory) (c : Cell I)
    {i : Fin (numCells I)} (h : i ≠ cellEquiv I c) : (cut n).map (cellHom.{u} I c).op i = none := by
  cases hi : (cut n).map (cellHom.{u} I c).op i with
  | none => rfl
  | some j => exact absurd ((cut_map_cellHom_eq_some_iff I c i j).1 hi) h

/-- An active morphism of `Δⁿ` goes to an active pointed map: no cell goes to the base
point.  For the active morphism from the corolla to `I` this is the map from the cells of `I`
to `{*, 1}` that sends every cell to `1`, whose functor is the tensor product of all the
cells. -/
theorem cut_map_ne_none_of_isActive {X Y : DeltaN.{u} n} {f : X ⟶ Y} (hf : IsActive f)
    (i : Fin (numCells Y.shape)) : (cut n).map f.op i ≠ none := by
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  rw [Ne, cut_map_eq_none_iff]
  intro h
  have hk : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ ≠ 0 := by
    intro k h0
    rw [HigherCat.cutIndex_eq_zero_iff, (hf k).1, (hf k).2] at h0
    rcases h0 with h0 | h0
    · exact Fin.succ_ne_zero _ (Fin.le_zero_iff.1 h0)
    · exact absurd h0 (not_lt.2 (Fin.le_last _))
  refine h (fun k => (HigherCat.cutIndex (f k).toOrderHom (c k).succ).pred (hk k)) fun k => ?_
  rw [Fin.le_castSucc_iff, ← HigherCat.cutIndex_eq_succ_iff, Fin.succ_pred]

/-- An inert morphism of `Δⁿ` goes to an inert pointed map: every point other than the base
point is the image of exactly one cell. -/
theorem existsUnique_cut_map_eq_some_of_isInert {X Y : DeltaN.{u} n} {f : X ⟶ Y}
    (hf : IsInert f) (j : Fin (numCells X.shape)) :
    ∃! i, (cut n).map f.op i = some j := by
  obtain ⟨d, rfl⟩ := (cellEquiv X.shape).surjective j
  have hlt : ∀ k, ((f k).toOrderHom 0 : ℕ) + (d k : ℕ) < (Y.shape k).len := by
    intro k
    have h1 := hf k (d k).succ
    have h2 : ((f k).toOrderHom (d k).succ : ℕ) < (Y.shape k).len + 1 :=
      ((f k).toOrderHom (d k).succ).isLt
    rw [Fin.val_succ] at h1
    omega
  have key : ∀ c : Cell Y.shape,
      (cut n).map f.op (cellEquiv Y.shape c) = some (cellEquiv X.shape d) ↔
        c = fun k => ⟨((f k).toOrderHom 0 : ℕ) + (d k : ℕ), hlt k⟩ := by
    intro c
    rw [cut_map_eq_some_iff]
    constructor
    · intro h
      funext k
      have h1 := hf k (d k).succ
      have h2 := hf k (d k).castSucc
      have h3 := h k
      rw [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h3
      rw [Fin.val_succ] at h1
      rw [Fin.val_castSucc] at h2
      exact Fin.ext (by simp only; omega)
    · rintro rfl k
      have h1 := hf k (d k).succ
      have h2 := hf k (d k).castSucc
      rw [Fin.val_succ] at h1
      rw [Fin.val_castSucc] at h2
      rw [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      dsimp only
      omega
  refine ⟨cellEquiv Y.shape fun k => ⟨((f k).toOrderHom 0 : ℕ) + (d k : ℕ), hlt k⟩,
    (key _).2 rfl, fun i hi => ?_⟩
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  rw [(key c).1 hi]

end DeltaN

namespace NDelta

open DeltaN

variable {n : ℕ}

/-- The map of nerves sends the vertex `I` to the vertex `{*, 1, …, i₁ ⋯ iₙ}`. -/
theorem cut_pt (I : Fin n → SimplexCategory) :
    (NDelta.cut.{u} n).app _ (NDelta.pt I) = NFin.pt (numCells I) := by
  unfold NDelta.cut NDelta.pt NFin.pt
  erw [nerveMap_app_mk₀]
  rfl

/-- The map of nerves sends the corolla to the vertex `{*, 1}`. -/
theorem cut_corolla (n : ℕ) :
    (NDelta.cut.{u} n).app _ (NDelta.corolla n) = NFin.pt 1 := by
  rw [← numCells_corolla.{u} n]
  exact cut_pt _

/-- The map of nerves sends the edge of the cell `c` of `I` to the edge `ρ` of the number of
`c`: the pullback of a symmetric monoidal infinity-category along it satisfies the Segal
condition over `Δⁿ`. -/
theorem cut_cellEdge_edge (I : Fin n → SimplexCategory) (c : Cell I) :
    (NDelta.cut.{u} n).app _ (NDelta.cellEdge.{u} I c).edge =
      (NFin.rho (numCells I) (cellEquiv I c)).edge := by
  have key : ∀ (m : ℕ) (hm : m = 1) (g : FinPtd.of.{u} (numCells I) ⟶ FinPtd.of m),
      (∀ i, g i = if i = cellEquiv I c then some (Fin.cast hm.symm (0 : Fin 1)) else none) →
        ComposableArrows.mk₁ g =
          ComposableArrows.mk₁ (FinPtd.rho (numCells I) (cellEquiv I c)) := by
    rintro m rfl g hg
    have : g = FinPtd.rho (numCells I) (cellEquiv I c) := funext hg
    rw [this]
  have e1 : (NDelta.cellEdge.{u} I c).edge = ComposableArrows.mk₁ (cellHom.{u} I c).op := rfl
  have e2 : (NFin.rho.{u} (numCells I) (cellEquiv I c)).edge =
      ComposableArrows.mk₁ (FinPtd.rho (numCells I) (cellEquiv I c)) := rfl
  rw [e1, e2]
  refine (nerveMap_app_mk₁ (DeltaN.cut.{u} n) (cellHom.{u} I c).op).trans
    (key _ (numCells_corolla.{u} n) _ fun i => ?_)
  split_ifs with h
  · rw [h, cut_map_cellHom_self]
    exact congrArg some (Fin.ext (by
      have := (cellEquiv (DeltaN.corolla.{u} n).shape fun _ => (0 : Fin 1)).isLt
      have h1 := numCells_corolla.{u} n
      rw [Fin.val_cast, Fin.val_zero]
      omega))
  · exact cut_map_cellHom_of_ne I c h

end NDelta

end InfinityCat
