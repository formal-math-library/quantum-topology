import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The homotopy fibre of the diagonal: the space of paths

For two points `a`, `b` of a simplicial set `K`, the space of paths from `a` to `b` is the
homotopy fibre product `hoPullback a b` of the two points. A path `γ` from `a` to `b` gives a point
of the homotopy fibre of the diagonal `K ⟶ K × K` over `(a, b)`: the point `a` with the constant
path from `a` to `a` and the path `γ` from `a` to `b`. When `K` is a Kan complex this map is a weak
homotopy equivalence.

The levels of the space of arrows of a constant diagram on `K` are such homotopy fibres of the
diagonal, so for a Kan complex the arrows from `x` to `y` of the constant diagram form the space
of paths from `x` to `y`.

## Main definitions and results

* `HigherCat.pathSpace.pair`: a family of paths in a product from families of paths in the
  factors.
* `HigherCat.pathToDiagonalFibre a b`: the comparison map.
* `HigherCat.isWeakEquivalence_pathToDiagonalFibre`: it is a weak homotopy equivalence for a Kan
  complex.
* `HigherCat.pathToHomSpaceConst n K x y`: the map from the constant diagram on the space of
  paths to the space of arrows of the constant diagram, a weak homotopy equivalence in every
  level when `K` is a Kan complex (`HigherCat.isWeakEquivalence_pathToHomSpaceConst_app`).
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {P Q X Y K : SSet.{u}}

/-! ### Paths in a product -/

/-- The family of paths in a product `X ⊗ Y` with given families of paths in `X` and in `Y` as
components. -/
noncomputable def pathSpace.pair (p₁ : P ⟶ pathSpace X) (p₂ : P ⟶ pathSpace Y) :
    P ⟶ pathSpace (X ⊗ Y) :=
  MonoidalClosed.curry (lift (MonoidalClosed.uncurry p₁) (MonoidalClosed.uncurry p₂))

/-- The end points of a family of paths in a product are the pairs of the end points of its
components. -/
theorem pathSpace.pair_ev (p₁ : P ⟶ pathSpace X) (p₂ : P ⟶ pathSpace Y) (i : Fin 2) :
    pathSpace.pair p₁ p₂ ≫ pathSpace.ev (X ⊗ Y) i =
      lift (p₁ ≫ pathSpace.ev X i) (p₂ ≫ pathSpace.ev Y i) := by
  rw [pathSpace.comp_ev, pathSpace.pair, MonoidalClosed.uncurry_curry, pathSpace.comp_ev,
    pathSpace.comp_ev]
  ext : 1 <;> simp

/-- Pairing of families of paths is compatible with reparametrisation of the family. -/
theorem pathSpace.comp_pair (k : Q ⟶ P) (p₁ : P ⟶ pathSpace X) (p₂ : P ⟶ pathSpace Y) :
    k ≫ pathSpace.pair p₁ p₂ = pathSpace.pair (k ≫ p₁) (k ≫ p₂) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathSpace.pair, pathSpace.pair,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  ext : 1 <;> simp

/-! ### The path space and the mapping path space of the diagonal -/

/-- Evaluation of paths at their start is a weak homotopy equivalence: the constant paths give a
homotopy inverse. -/
theorem isWeakEquivalence_pathSpace_ev_zero (K : SSet.{u}) :
    IsWeakEquivalence (pathSpace.ev K 0) := by
  refine isWeakEquivalence_of_homotopyInverse _ (pathSpace.const K) ?_ ?_
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := pathSpace.contraction K
        h₀ := pathSpace.ι₀_contraction K
        h₁ := pathSpace.ι₁_contraction K
        rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rw [pathSpace.const_ev]

/-- The map from the path space of `K` to the mapping path space of the diagonal of `K`: a path
`γ` goes to its start `γ 0`, the pair `(γ 0, γ 1)` of its end points, and the path in `K × K` from
`(γ 0, γ 0)` to `(γ 0, γ 1)` made of the constant path and of `γ`. -/
noncomputable def pathSpace.toDiagonal (K : SSet.{u}) :
    pathSpace K ⟶ hoPullback (lift (𝟙 K) (𝟙 K)) (𝟙 (K ⊗ K)) :=
  hoPullback.mk (pathSpace.ev K 0) (lift (pathSpace.ev K 0) (pathSpace.ev K 1))
    (pathSpace.pair (pathSpace.ev K 0 ≫ pathSpace.const K) (𝟙 _))
    (by
      rw [pathSpace.pair_ev, Category.assoc, pathSpace.const_ev, Category.comp_id,
        Category.id_comp]
      ext : 1 <;> simp)
    (by
      rw [pathSpace.pair_ev, Category.assoc, pathSpace.const_ev, Category.comp_id,
        Category.id_comp, Category.comp_id])

/-- The map from the path space to the mapping path space of the diagonal is a weak homotopy
equivalence: both retract onto `K` by weak homotopy equivalences. -/
theorem isWeakEquivalence_pathSpace_toDiagonal (K : SSet.{u}) :
    IsWeakEquivalence (pathSpace.toDiagonal K) := by
  have h₁ : IsWeakEquivalence (hoPullback.fst (lift (𝟙 K) (𝟙 K)) (𝟙 (K ⊗ K))) := by
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_hoPullback_lift_id (lift (𝟙 K) (𝟙 K))) ?_
    rw [hoPullback.lift_fst]
    exact isWeakEquivalence_id K
  refine IsWeakEquivalence.of_comp_right h₁ ?_
  rw [pathSpace.toDiagonal, hoPullback.mk_fst]
  exact isWeakEquivalence_pathSpace_ev_zero K

/-! ### Paths between two points and the homotopy fibre of the diagonal -/

section Points

variable (a b : (Δ[0] : SSet.{u}) ⟶ K)

/-- The two projections of the space of paths between two points to the point are equal. -/
theorem hoPullback.snd_eq_fst_of_point : hoPullback.snd a b = hoPullback.fst a b :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The space of paths from `a` to `b` is the fibre over `(a, b)` of the map sending a path to
its two end points. -/
theorem isPullback_hoPullback_path_fst :
    IsPullback (hoPullback.path a b) (hoPullback.fst a b)
      (lift (pathSpace.ev K 0) (pathSpace.ev K 1)) (lift a b) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => hoPullback.mk s.snd s.snd s.fst ?_ ?_) ?_ ?_ ?_⟩⟩
  · ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, hoPullback.condition₀]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← hoPullback.condition₁,
        hoPullback.snd_eq_fst_of_point]
  · have h := congrArg (· ≫ fst K K) s.condition
    simpa using h.symm
  · have h := congrArg (· ≫ snd K K) s.condition
    simpa using h.symm
  · intro s
    exact hoPullback.mk_path _ _ _ _ _
  · intro s
    exact hoPullback.mk_fst _ _ _ _ _
  · intro s m h₁ h₂
    apply hoPullback.hom_ext
    · rw [hoPullback.mk_fst]
      exact h₂
    · rw [hoPullback.mk_snd, hoPullback.snd_eq_fst_of_point]
      exact h₂
    · rw [hoPullback.mk_path]
      exact h₁

/-- The map from the space of paths from `a` to `b` to the homotopy fibre of the diagonal of `K`
over `(a, b)`: a path `γ` goes to the point `a`, with the path in `K × K` from `(a, a)` to
`(a, b)` made of the constant path at `a` and of `γ`. -/
noncomputable def pathToDiagonalFibre :
    hoPullback a b ⟶ hoPullback (lift (𝟙 K) (𝟙 K)) (lift a b) :=
  hoPullback.mk (hoPullback.fst a b ≫ a) (hoPullback.fst a b)
    (pathSpace.pair (hoPullback.fst a b ≫ a ≫ pathSpace.const K) (hoPullback.path a b))
    (by
      have e : (hoPullback.fst a b ≫ a ≫ pathSpace.const K) ≫ pathSpace.ev K 0 =
          hoPullback.fst a b ≫ a := by
        rw [Category.assoc, Category.assoc, pathSpace.const_ev, Category.comp_id]
      rw [pathSpace.pair_ev, e, ← hoPullback.condition₀]
      ext : 1 <;> simp)
    (by
      have e : (hoPullback.fst a b ≫ a ≫ pathSpace.const K) ≫ pathSpace.ev K 1 =
          hoPullback.fst a b ≫ a := by
        rw [Category.assoc, Category.assoc, pathSpace.const_ev, Category.comp_id]
      rw [pathSpace.pair_ev, e, ← hoPullback.condition₁, hoPullback.snd_eq_fst_of_point]
      ext : 1 <;> simp)

/-- The point under the image of a path from `a` to `b` is `a`. -/
theorem pathToDiagonalFibre_fst :
    pathToDiagonalFibre a b ≫ hoPullback.fst _ _ = hoPullback.fst a b ≫ a :=
  hoPullback.mk_fst _ _ _ _ _

/-- The path in `K × K` of the image of a path `γ` from `a` to `b` is made of the constant path
at `a` and of `γ`. -/
theorem pathToDiagonalFibre_path :
    pathToDiagonalFibre a b ≫ hoPullback.path _ _ =
      pathSpace.pair (hoPullback.fst a b ≫ a ≫ pathSpace.const K) (hoPullback.path a b) :=
  hoPullback.mk_path _ _ _ _ _

/-- For a Kan complex `K`, the space of paths from `a` to `b` maps to the homotopy fibre of the
diagonal of `K` over `(a, b)` by a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathToDiagonalFibre [SSet.KanComplex K] :
    IsWeakEquivalence (pathToDiagonalFibre a b) := by
  have : SSet.KanComplex (K ⊗ K) := kanComplex_tensor K K
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : Fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1)) := fibration_lift_pathSpace_ev K
  have : SSet.KanComplex (pathSpace K) :=
    isFibrant_of_fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1))
  have : Fibration (hoPullback.snd (lift (𝟙 K) (𝟙 K)) (𝟙 (K ⊗ K))) :=
    fibration_hoPullback_snd _ _
  have : SSet.KanComplex (hoPullback (lift (𝟙 K) (𝟙 K)) (𝟙 (K ⊗ K))) :=
    kanComplex_hoPullback _ _
  have sq := isPullback_hoPullback_map_snd_of_eq (lift a b) (lift (𝟙 K) (𝟙 K)) (𝟙 (K ⊗ K))
    (g' := lift a b) rfl
  refine isWeakEquivalence_of_isPullback_of_isPullback
    (isWeakEquivalence_pathSpace_toDiagonal K) (hoPullback.mk_snd _ _ _ _ _) sq
    (isPullback_hoPullback_path_fst a b) (ψ := pathToDiagonalFibre a b) ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply hoPullback.hom_ext
  · rw [Category.assoc, hoPullback.map_fst, Category.comp_id, pathToDiagonalFibre_fst,
      Category.assoc, pathSpace.toDiagonal, hoPullback.mk_fst, hoPullback.condition₀]
  · rw [Category.assoc, hoPullback.map_snd, Category.assoc, pathSpace.toDiagonal,
      hoPullback.mk_snd, pathToDiagonalFibre, hoPullback.mk_snd_assoc]
    ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, hoPullback.condition₀]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← hoPullback.condition₁,
        hoPullback.snd_eq_fst_of_point]
  · rw [Category.assoc, hoPullback.map_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
      pathToDiagonalFibre_path, Category.assoc, pathSpace.toDiagonal, hoPullback.mk_path,
      pathSpace.comp_pair, Category.comp_id, hoPullback.condition₀_assoc]

end Points

/-! ### The points of the space of paths -/

/-- The space of paths from `x` to `y` has a point exactly when there is an edge from `x`
to `y`. -/
theorem nonempty_hoPullback_const_const_iff (x y : K _⦋0⦌) :
    Nonempty ((hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) _⦋0⦌) ↔
      Nonempty (SSet.Edge x y) := by
  rw [← pathSpace.exists_hom_iff_nonempty_edge]
  constructor
  · rintro ⟨p⟩
    refine ⟨SSet.yonedaEquiv.symm p ≫ hoPullback.path _ _, ?_, ?_⟩
    · rw [Category.assoc, ← hoPullback.condition₀, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, ← hoPullback.condition₁, SSet.comp_const, SSet.comp_const]
  · rintro ⟨q, h₀, h₁⟩
    exact ⟨SSet.yonedaEquiv (hoPullback.mk (𝟙 Δ[0]) (𝟙 Δ[0]) q
      (by rw [Category.id_comp, h₀]) (by rw [Category.id_comp, h₁]))⟩

/-! ### The arrows of a constant diagram -/

section Const

open NUpleSimplicialSpace

variable (n : ℕ) (K : SSet.{u}) (x y : K _⦋0⦌)

/-- The simplicial operators of the space of arrows of a constant diagram are identities: they
fix every family of points of the homotopy fibre of the diagonal. -/
theorem comp_homSpace_const_map {W : SSet.{u}}
    (ψ : W ⟶ hoPullback (lift (𝟙 K) (𝟙 K))
      (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)))
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (φ : k ⟶ k') :
    (show W ⟶ (homSpace (NUpleSimplicialSpace.const (n + 1) K) x y).obj k from ψ) ≫
      (homSpace (NUpleSimplicialSpace.const (n + 1) K) x y).map φ = ψ := by
  have h : ((NUpleSimplicialSpace.const (n + 1) K).curry _⦋0⦌ ⊗
      (NUpleSimplicialSpace.const (n + 1) K).curry _⦋0⦌).map φ = 𝟙 (K ⊗ K) :=
    MonoidalCategory.id_tensorHom_id K K
  have e₁ : (homSpace (NUpleSimplicialSpace.const (n + 1) K) x y).map φ ≫
      hoPullback.fst (lift (𝟙 K) (𝟙 K))
        (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) =
      hoPullback.fst (lift (𝟙 K) (𝟙 K)) (lift (SSet.const x) (SSet.const y)) :=
    (hoPullback.map_fst _ _ _ (NatTrans.naturality _ φ).symm
      (NatTrans.naturality _ φ).symm).trans (Category.comp_id _)
  have e₂ : (homSpace (NUpleSimplicialSpace.const (n + 1) K) x y).map φ ≫
      hoPullback.snd (lift (𝟙 K) (𝟙 K))
        (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) =
      hoPullback.snd (lift (𝟙 K) (𝟙 K)) (lift (SSet.const x) (SSet.const y)) :=
    (hoPullback.map_snd _ _ _ (NatTrans.naturality _ φ).symm
      (NatTrans.naturality _ φ).symm).trans (Category.comp_id _)
  have e₃ : (homSpace (NUpleSimplicialSpace.const (n + 1) K) x y).map φ ≫
      hoPullback.path (lift (𝟙 K) (𝟙 K))
        (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) =
      hoPullback.path (lift (𝟙 K) (𝟙 K)) (lift (SSet.const x) (SSet.const y)) :=
    (hoPullback.map_path _ _ _ (NatTrans.naturality _ φ).symm
      (NatTrans.naturality _ φ).symm).trans
      ((congrArg (hoPullback.path (lift (𝟙 K) (𝟙 K))
          (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) ≫ ·)
        ((congrArg (ihom (Δ[1] : SSet.{u})).map h).trans
          ((ihom (Δ[1] : SSet.{u})).map_id _))).trans (Category.comp_id _))
  apply hoPullback.hom_ext
  · exact (Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) e₁)
  · exact (Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) e₂)
  · exact (Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) e₃)

/-- The map from the constant diagram on the space of paths from `x` to `y` in `K` to the space
of arrows from `x` to `y` of the constant diagram on `K`: in every level, a path `γ` goes to the
arrow made of the point `x`, the constant path from `x` to `x` and the path `γ` from `x`
to `y`. -/
noncomputable def pathToHomSpaceConst :
    NUpleSimplicialSpace.const n
        (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) ⟶
      homSpace (NUpleSimplicialSpace.const (n + 1) K) x y where
  app _ := pathToDiagonalFibre (SSet.const x) (SSet.const y)
  naturality _ _ φ := (Category.id_comp _).trans
    (comp_homSpace_const_map n K x y (pathToDiagonalFibre (SSet.const x) (SSet.const y)) φ).symm

/-- For a Kan complex `K`, the space of arrows from `x` to `y` of the constant diagram on `K` is
the space of paths from `x` to `y`: the comparison map is a weak homotopy equivalence in every
level. -/
theorem isWeakEquivalence_pathToHomSpaceConst_app [SSet.KanComplex K]
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pathToHomSpaceConst n K x y).app k) :=
  isWeakEquivalence_pathToDiagonalFibre _ _

end Const

end HigherCat
