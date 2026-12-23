import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.SSet.NerveSquare

/-!
# The stages `Q_k` of the grid and their squares

For an integer `k` the stage `Q_k` of `ℤ × ℤ` consists of the points off the diagonal and of the
points `(i, i)` with `k ≤ i`. Passing from `Q_{k+1}` to `Q_k` adds the first corner of the square at
`(k, k)`, and joining a point above `(k, k)` with a point of that square retracts the product of
`Q_k` with the square onto `Q_k`.

## Main definitions and results

* `FoundationalLemmas.Spectrification.belowStage k`: the stage, in the nerve of the grid.
* `FoundationalLemmas.Spectrification.stagePush k`: the retraction.
* `FoundationalLemmas.Spectrification.HasPullbackSquaresBelow n Z`: the squares of `Z` below `n`
  are pullbacks.
* `FoundationalLemmas.Spectrification.belowStageIso n`: the stage `n` is the nerve of `Q_n`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.Spectrification

open SSet

variable {C : SSet.{u}}

/-- Simplices of the nerve of a partial order are determined by their vertices. -/
theorem gridChain_ext {P : Type} [PartialOrder P] {d : SimplexCategoryᵒᵖ}
    {x y : (nerve (ULift.{u} P)).obj d}
    (h : ∀ i, (x.obj i).down = (y.obj i).down) : x = y :=
  CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (h i)) fun _ _ _ => Subsingleton.elim _ _

/-- The stage `Q_k`: the simplices whose vertices are off the diagonal or at level at least `k`. -/
def belowStage (k : ℤ) : (nerve (ULift.{u} (ℤ × ℤ))).Subcomplex where
  obj _ := {x | ∀ i, (x.obj i).down.1 ≠ (x.obj i).down.2 ∨ k ≤ (x.obj i).down.1}
  map φ _ hx i := hx (φ.unop.toOrderHom i)

/-- The stages decrease. -/
theorem belowStage_antitone {k m : ℤ} (h : k ≤ m) :
    (belowStage.{u} m : (nerve (ULift.{u} (ℤ × ℤ))).Subcomplex) ≤ belowStage k :=
  fun _ _ hx i => (hx i).imp id fun h' => h.trans h'

/-- Every simplex of the grid lies in a stage below a given one. -/
theorem exists_mem_belowStage (n : ℤ) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (ULift.{u} (ℤ × ℤ))).obj d) : ∃ j : ℕ, x ∈ (belowStage (n - j)).obj d :=
  ⟨(n - (x.obj 0).down.1).toNat, fun i => Or.inr (by
    have h : (x.obj 0).down.1 ≤ (x.obj i).down.1 :=
      ((x.map (homOfLE (Fin.zero_le i))).le : x.obj 0 ≤ x.obj i).1
    have := Int.self_le_toNat (n - (x.obj 0).down.1)
    omega)⟩

/-- The points of `Q_k` above `(k, k)` are joined with the square at `(k, k)`; the others stay. -/
def pushPoint (k : ℤ) (p : ℤ × ℤ) (a b : Fin 2) : ℤ × ℤ :=
  if (k, k) ≤ p then p ⊔ (k + a, k + b) else p

/-- Joining with the square is monotone. -/
theorem pushPoint_mono (k : ℤ) {p q : ℤ × ℤ} (h : p ≤ q) {a a' b b' : Fin 2} (ha : a ≤ a')
    (hb : b ≤ b') : pushPoint k p a b ≤ pushPoint k q a' b' := by
  have ha' : (a : ℤ) ≤ a' := Int.ofNat_le.2 ha
  have hb' : (b : ℤ) ≤ b' := Int.ofNat_le.2 hb
  unfold pushPoint
  split_ifs with h₁ h₂ h₂
  · exact sup_le_sup h ⟨add_le_add le_rfl ha', add_le_add le_rfl hb'⟩
  · exact absurd (h₁.trans h) h₂
  · exact h.trans le_sup_left
  · exact h

/-- The map of the grid times the square that joins with the square at `(k, k)`. -/
def gridPush (k : ℤ) :
    nerve (ULift.{u} (ℤ × ℤ)) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve (ULift.{u} (ℤ × ℤ)) where
  app _ := ↾fun p => Monotone.functor
    (f := fun i => ULift.up (pushPoint k (p.1.obj i).down (stdSimplex.asOrderHom p.2.1 i)
      (stdSimplex.asOrderHom p.2.2 i)))
    fun _ _ h => ULift.up_le.2 (pushPoint_mono k (p.1.map (homOfLE h)).le
      ((stdSimplex.asOrderHom p.2.1).monotone h) ((stdSimplex.asOrderHom p.2.2).monotone h))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => gridChain_ext fun _ => rfl

/-- Joining with the square stays in the stage. -/
theorem pushPoint_mem {k m : ℤ} {p : ℤ × ℤ} (hp : p.1 ≠ p.2 ∨ k ≤ p.1)
    (hkm : k ≤ m) (hm : m ≤ k + 1) (a b : Fin 2)
    (hab : p.1 ≠ p.2 ∨ m ≤ p.1 ∨ a = 1 ∨ b = 1) :
    (pushPoint k p a b).1 ≠ (pushPoint k p a b).2 ∨ m ≤ (pushPoint k p a b).1 := by
  obtain ⟨i, j⟩ := p
  unfold pushPoint
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  split_ifs with h <;> simp only [Prod.mk_le_mk, Prod.mk_sup_mk] at * <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp_all <;> omega

/-- Joining a point of `Q_k` with the first corner does nothing. -/
theorem pushPoint_zero (k : ℤ) (p : ℤ × ℤ) : pushPoint k p 0 0 = p := by
  unfold pushPoint
  split_ifs with h
  · simpa using h
  · rfl

/-- The retraction of `Q_k` times the square onto `Q_k`. -/
def stagePush (k : ℤ) :
    (belowStage.{u} k : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (belowStage.{u} k : SSet.{u}) :=
  Subcomplex.lift ((belowStage k).ι ▷ _ ≫ gridPush k) (by
    rintro d _ ⟨⟨x, s⟩, rfl⟩ i
    exact pushPoint_mem (x.2 i) le_rfl (by omega) _ _
      ((x.2 i).imp id Or.inl))

/-- The vertices of a simplex moved by the retraction. -/
theorem stagePush_obj (k : ℤ) {d : SimplexCategoryᵒᵖ}
    (p : ((belowStage.{u} k : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) : SSet.{u}).obj d)
    (i : Fin (d.unop.len + 1)) :
    (((stagePush k).app d p).1.obj i).down = pushPoint k (p.1.1.obj i).down
      (stdSimplex.asOrderHom p.2.1 i) (stdSimplex.asOrderHom p.2.2 i) :=
  rfl

/-- The corner `(k, k)` of the grid, as a vertex of the stage `k`. -/
def stageCorner (k : ℤ) : (belowStage.{u} k : SSet.{u}) _⦋0⦌ :=
  ⟨gridVertex (k, k), fun _ => Or.inr le_rfl⟩

/-- The square at `(k, k)` in the stage `k`. -/
def stageSquare (k : ℤ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (belowStage.{u} k : SSet.{u}) :=
  lift (const (stageCorner k)) (𝟙 _) ≫ stagePush k

/-- The square at `(k, k)` of the grid. -/
abbrev squareMap (k : ℤ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (ULift.{u} (ℤ × ℤ)) :=
  stageSquare k ≫ (belowStage k).ι

/-- The vertices of the square at `(k, k)`. -/
theorem stageSquare_obj (k : ℤ) {d : SimplexCategoryᵒᵖ}
    (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) (i : Fin (d.unop.len + 1)) :
    (((stageSquare k).app d s).1.obj i).down =
      (k + ((stdSimplex.asOrderHom s.1 i : Fin 2) : ℤ),
        k + ((stdSimplex.asOrderHom s.2 i : Fin 2) : ℤ)) := by
  refine (stagePush_obj k _ i).trans ?_
  change pushPoint k (k, k) _ _ = _
  rw [pushPoint, if_pos le_rfl]
  exact sup_eq_right.2 ⟨le_add_of_nonneg_right (Int.natCast_nonneg _),
    le_add_of_nonneg_right (Int.natCast_nonneg _)⟩

/-- The squares of a diagram on the grid at the diagonal points below `n` are pullback squares. -/
def HasPullbackSquaresBelow (n : ℤ) (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C) : Prop :=
  ∀ k < n, IsPullbackSquare ((unitSquareTriangle 0 1).map (squareMap k ≫ Z))
    ((unitSquareTriangle 1 0).map (squareMap k ≫ Z))

/-- The condition on the squares below `n`, on the triangles of the grid by which spectrum
objects are defined. -/
theorem hasPullbackSquaresBelow_iff (n : ℤ) (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C) :
    HasPullbackSquaresBelow n Z ↔ ∀ i < n, IsPullbackSquareOf C
      (Z.app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      (Z.app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) := by
  have h₁ : ∀ i, (squareMap i).app _ (unitSquareTriangle.{u} 0 1).simplex =
      gridSimplex (i, i) (i, i + 1) (i + 1, i + 1) := fun i => gridChain_ext fun l => by
    refine (stageSquare_obj i _ l).trans ?_
    fin_cases l <;> refine Prod.ext ?_ ?_ <;> (first | rfl | exact (add_zero i))
  have h₂ : ∀ i, (squareMap i).app _ (unitSquareTriangle.{u} 1 0).simplex =
      gridSimplex (i, i) (i + 1, i) (i + 1, i + 1) := fun i => gridChain_ext fun l => by
    refine (stageSquare_obj i _ l).trans ?_
    fin_cases l <;> refine Prod.ext ?_ ?_ <;> (first | rfl | exact (add_zero i))
  refine forall₂_congr fun i _ => ⟨fun h => ⟨_, _, _, _, _, _, _, _, _,
    (unitSquareTriangle 0 1).map (squareMap i ≫ Z), (unitSquareTriangle 1 0).map (squareMap i ≫ Z),
    congrArg (Z.app _) (h₁ i), congrArg (Z.app _) (h₂ i), h⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, τ₁, τ₂, e₁, e₂, h⟩
  have e₁' : τ₁.simplex = ((unitSquareTriangle 0 1).map (squareMap i ≫ Z)).simplex :=
    e₁.trans (congrArg (Z.app _) (h₁ i)).symm
  have e₂' : τ₂.simplex = ((unitSquareTriangle 1 0).map (squareMap i ≫ Z)).simplex :=
    e₂.trans (congrArg (Z.app _) (h₂ i)).symm
  exact (NerveSquare.isPullbackSquare_congr e₁' e₂').1 h

/-- The stage `n` is the nerve of `Q_n`. -/
def belowStageIso (n : ℤ) :
    nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) ≅ (belowStage.{u} n : SSet.{u}) where
  hom := Subcomplex.lift (belowInclusion n) (by
    rintro d _ ⟨x, rfl⟩ i
    exact (x.obj i).down.2)
  inv :=
    { app := fun _ => ↾fun x => Monotone.functor
        (f := fun i => ULift.up ⟨(x.1.obj i).down, x.2 i⟩)
        fun _ _ h => ULift.up_le.2 (x.1.map (homOfLE h)).le
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
        gridChain_ext (P := {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) fun _ => rfl }
  hom_inv_id := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact gridChain_ext (P := {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) fun _ => rfl
  inv_hom_id := by
    ext d x
    exact Subtype.ext (gridChain_ext fun _ => rfl)

/-- The inclusion of `Q_n` is that of the stage `n`. -/
theorem belowStageIso_hom_ι (n : ℤ) :
    (belowStageIso n).hom ≫ (belowStage n).ι = belowInclusion.{u} n :=
  rfl

end FoundationalLemmas.Spectrification
