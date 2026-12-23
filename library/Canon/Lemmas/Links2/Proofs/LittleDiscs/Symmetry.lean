/-
The symmetries of the little discs and of the little cubes.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMove
import Canon.Lemmas.Links2.Proofs.LittleDiscs.Operation
import Canon.Published2.LittleCubes.Symmetry

/-!
# The symmetries of the little discs and of the little cubes

A linear isometry `L` of Euclidean space acts on the category of operators of the little discs, by
`Canon.LittleDiscs.moveFunctor L`, and on its nerve, by `Canon.LittleDiscs.moveMap L`.  A signed
permutation of the coordinates acts in the official version on the category of operators of the
little cubes, by `Published2.LittleCubes.conjFunctor`, and on the ∞-operad of little cubes, by
`Published2.LittleCubes.conjOperad`.

Discs and cubes are embedded by maps of the same form, `x ↦ a x + b`, with one factor `a` for a disc
and one for each coordinate for a cube.  When `L` is the signed permutation the two actions agree:
embeddings of discs and of cubes that are given by the same formulas are carried to embeddings that
are given by the same formulas (`areSame_moveFunctor_iff`, `areSame_moveMap_iff`).

An arbitrary isometry `L` acts on the morphisms of the category of operators of the little discs as
on the official operations, by `Published2.LittleDiscs.Operation.rotate L`
(`operationEquiv_moveFunctor`).
-/

open CategoryTheory Opposite Simplicial Canon InfinityCat

noncomputable section

namespace Published2.Links.LittleDiscs

variable {k : ℕ}

/-- The isometry `x ↦ (ε_i x_{σ i})_i` of Euclidean space. -/
def signedPermutation (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k)) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 fun i => ((ε i : ℤ) : ℝ) * x (σ i)
  invFun y := WithLp.toLp 2 fun j => ((ε (σ.symm j) : ℤ) : ℝ) * y (σ.symm j)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by
    ext j
    have h : ((ε (σ.symm j) : ℤ) : ℝ) * ((ε (σ.symm j) : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self _
    simp [← mul_assoc, h]
  right_inv y := by
    ext i
    have h : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self _
    simp [← mul_assoc, h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans
      (Equiv.sum_comp σ fun i => ‖x i‖ ^ 2))
    obtain h | h := Int.units_eq_one_or (ε i) <;> simp [h]

/-- The formula by which a morphism of families of cubes embeds one cube: the number of the target
cube, the factors and the translation; `none` if the cube is sent to the base point. -/
def cubeFormula {n : ℕ} (s : CubeFam.Slot k n) : Option (ℕ × (Fin k → ℝ) × (Fin k → ℝ)) :=
  Sum.elim (fun _ => none) (fun s => some (s.1, s.2.scale, s.2.shift)) s

/-- The formula by which a family of embeddings of discs embeds the disc `i` at the parameter
`s`. -/
def discFormula {X Y : Canon.SegalGamma} {l : ℕ} (φ : RectilinearFamily k X Y l)
    (s : TopologicalSimplex l) (i : Fin X.card) : Option (ℕ × (Fin k → ℝ) × (Fin k → ℝ)) :=
  (φ.map.toFun i).map fun j => (j, fun _ => φ.radius i s, φ.centre i s)

/-- A family of embeddings of discs and a family of embeddings of cubes, with the same numbers of
discs and of cubes, are given by the same formulas. -/
def AreSame {X Y : Canon.SegalGamma} {m n : CubeFam k} {l : SimplexCategoryᵒᵖ}
    (φ : (Canon.LittleDiscs.homSpace k X Y).obj l)
    (ψ : (TopCat.toSSet.obj (TopCat.of (m ⟶ n))).obj l) : Prop :=
  X.card = m ∧ Y.card = n ∧ ∀ (s) (i : Fin X.card) (i' : Fin m), i.val = i'.val →
    discFormula φ s i = cubeFormula ((TopCat.toSSetObjEquiv _ _ ψ s).1 i')

variable (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k))

/-- The formula of an embedding after conjugation with a signed permutation. -/
private def move (f : ℕ × (Fin k → ℝ) × (Fin k → ℝ)) : ℕ × (Fin k → ℝ) × (Fin k → ℝ) :=
  (f.1, fun i => f.2.1 (σ i), fun i => ((ε i : ℤ) : ℝ) * f.2.2 (σ i))

private theorem move_injective : Function.Injective (move ε σ) := by
  rintro ⟨j, a, b⟩ ⟨j', a', b'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simpa using congrFun ha (σ.symm i)
  · have := congrFun hb (σ.symm i)
    obtain e | e := Int.units_eq_one_or (ε (σ.symm i)) <;> simpa [e] using this

private theorem cubeFormula_conj {n : ℕ} (s : CubeFam.Slot k n) :
    cubeFormula (s.map id fun s => ⟨s.1, LittleCubes.conj ε σ s.2⟩) =
      (cubeFormula s).map (move ε σ) := by
  obtain _ | s := s <;> rfl

private theorem discFormula_moveCentre {X Y : Canon.SegalGamma} {l : ℕ}
    (φ : RectilinearFamily k X Y l) (s : TopologicalSimplex l) (i : Fin X.card) :
    discFormula (φ.moveCentre (signedPermutation ε σ)) s i =
      (discFormula φ s i).map (move ε σ) := by
  simp only [discFormula, Option.map_map]
  rfl

/-- **On embeddings that are given by the same formulas the two actions agree.** -/
theorem areSame_moveFunctor_iff {X Y : Canon.SegalGamma}
    {m n : CubeFam k} {l : SimplexCategoryᵒᵖ} (φ : (Canon.LittleDiscs.homSpace k X Y).obj l)
    (ψ : (TopCat.toSSet.obj (TopCat.of (m ⟶ n))).obj l) :
    AreSame (X := X) (Y := Y) (((Canon.LittleDiscs.moveFunctor (signedPermutation ε σ)).map
        (ForgetEnrichment.of SSet.{0} (Canon.LittleDiscs.of X))
        (ForgetEnrichment.of SSet.{0} (Canon.LittleDiscs.of Y))).app l φ)
        (((LittleCubes.conjFunctor ε σ).map m n).app l ψ) ↔ AreSame φ ψ := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s =>
    forall_congr' fun i => forall_congr' fun i' => imp_congr_right fun _ => ?_
  have h₁ := discFormula_moveCentre ε σ φ s i
  have h₂ := cubeFormula_conj ε σ ((TopCat.toSSetObjEquiv _ _ ψ s).1 i')
  exact (Eq.congr h₁ h₂).trans (Option.map_injective (move_injective ε σ)).eq_iff

/-- A simplex of the nerve of the little discs and a simplex of the ∞-operad of little cubes are
given by the same formulas: all families of embeddings in them are. -/
def AreSameSimplex {m : SimplexCategoryᵒᵖ} (x : (Canon.LittleDiscs.nerve k).obj m)
    (y : (LittleCubesOperad k).obj m) : Prop :=
  ∀ (v w : SimplicialThickening (ULift (Fin (m.unop.len + 1)))) (l : SimplexCategoryᵒᵖ)
    (p : (v ⟶[SSet.{0}] w).obj l),
    AreSame ((EnrichedFunctor.map x v w).app l p) ((EnrichedFunctor.map y v w).app l p)

/-- **On simplices that are given by the same formulas the two actions on the nerves agree.** -/
theorem areSame_moveMap_iff {m : SimplexCategoryᵒᵖ} (x : (Canon.LittleDiscs.nerve k).obj m)
    (y : (LittleCubesOperad k).obj m) :
    AreSameSimplex ((Canon.LittleDiscs.moveMap (signedPermutation ε σ)).app m x)
      ((LittleCubes.conjOperad ε σ).app m y) ↔ AreSameSimplex x y :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    areSame_moveFunctor_iff ε σ _ _

/-- **Every isometry acts on the category of operators as on the official operations.** -/
theorem operationEquiv_moveFunctor (L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {X Y : Canon.SegalGamma} {l : SimplexCategoryᵒᵖ}
    (φ : (Canon.LittleDiscs.homSpace k X Y).obj l) (s : TopologicalSimplex l.unop.len) :
    operationEquiv (X := X) (Y := Y) (((Canon.LittleDiscs.moveFunctor L).map
        (ForgetEnrichment.of SSet.{0} (Canon.LittleDiscs.of X))
        (ForgetEnrichment.of SSet.{0} (Canon.LittleDiscs.of Y))).app l φ) s =
      (operationEquiv φ s).rotate L :=
  operationEquiv_moveCentre L φ s

end Published2.Links.LittleDiscs
