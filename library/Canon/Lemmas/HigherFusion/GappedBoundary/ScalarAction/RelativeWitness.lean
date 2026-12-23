/-
Composition witnesses with vertices in a source space, and arrows with ends in a contractible
source.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Witnesses with vertices in a source

For a map `u : U ⟶ X` the composition witnesses of `X` with all three vertices in `U`, up to
paths, form a space over which the three sides of a triangle are arrows with ends in `U`. When
the levels of `U` are weakly contractible, the witnesses over three given objects of `U`, like
the arrows between two of them, map to those with vertices in `U` by levelwise weak equivalences,
so no base point is lost.

* `HigherFusion.relWitness u`, its three sides and its degeneracies `relWitnessDegen`,
  `relWitnessDegenLeft`;
* `HigherFusion.isWeakEquivalence_compSpaceToRelWitness`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + 1)}

/-- Products of weakly contractible Kan complexes are weakly contractible. -/
theorem isWeakEquivalence_toUnit_tensor {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    (hA : IsWeakEquivalence (toUnit A)) (hB : IsWeakEquivalence (toUnit B)) :
    IsWeakEquivalence (toUnit (A ⊗ B)) := by
  rw [toUnit_unique (toUnit (A ⊗ B)) ((toUnit A ⊗ₘ toUnit B) ≫ (λ_ (𝟙_ SSet.{u})).hom)]
  exact (isWeakEquivalence_tensorHom_of_kanComplex hA hB).comp (isWeakEquivalence_of_isIso _)

/-- Homotopy pullbacks of weakly contractible Kan complexes are weakly contractible. -/
theorem isWeakEquivalence_toUnit_hoPullback {A B C : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] (hA : IsWeakEquivalence (toUnit A))
    (hB : IsWeakEquivalence (toUnit B)) (hC : IsWeakEquivalence (toUnit C)) (f : A ⟶ C)
    (g : B ⟶ C) : IsWeakEquivalence (toUnit (hoPullback f g)) := by
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f) (g := g)
    (f' := 𝟙 (𝟙_ SSet.{u})) (g' := 𝟙 _) hA hB hC (toUnit_unique _ _) (toUnit_unique _ _)
  refine (isWeakEquivalence_toUnit_iff hm).2 ?_
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_lift_id
    (𝟙 (𝟙_ SSet.{u})))).1 ?_
  rw [toUnit_unique (toUnit (𝟙_ SSet.{u})) (𝟙 _)]
  exact isWeakEquivalence_id _

variable (X) in
/-- The three vertices of a triangle. -/
def triangleVertices :
    X.curry _⦋2⦌ ⟶ X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌) :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- The composition witnesses of `X` with vertices in `U`, up to paths. -/
def relWitness (u : U ⟶ X) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (triangleVertices X)
    ((curryMap u).app (op ⦋0⦌) ⊗ₘ ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)))

/-- The map of witnesses with vertices in the sources induced by a commuting square. -/
def relWitnessMap {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relWitness u ⟶ relWitness u' :=
  hoPullbackFunctor.map ((curryMap b).app (op ⦋2⦌))
    ((curryMap a).app (op ⦋0⦌) ⊗ₘ ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)))
    ((curryMap b).app (op ⦋0⦌) ⊗ₘ ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)))
    (by
      unfold triangleVertices
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, ← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp,
        ← curryMap_comp, h])

/-- The first arrow of a witness with vertices in `U`, an arrow with ends in `U`. -/
def relWitnessFirst (u : U ⟶ X) : relWitness u ⟶ relHom u :=
  hoPullbackFunctor.map (X.curry.δ 2) (lift (fst _ _) (snd _ _ ≫ fst _ _))
      (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (by
      unfold triangleVertices NUpleSimplicialSpace.ends
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The second arrow of a witness with vertices in `U`, an arrow with ends in `U`. -/
def relWitnessSecond (u : U ⟶ X) : relWitness u ⟶ relHom u :=
  hoPullbackFunctor.map (X.curry.δ 0) (snd _ _) (snd _ _)
    (by
      unfold triangleVertices NUpleSimplicialSpace.ends
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The composite arrow of a witness with vertices in `U`, an arrow with ends in `U`. -/
def relWitnessComposite (u : U ⟶ X) : relWitness u ⟶ relHom u :=
  hoPullbackFunctor.map (X.curry.δ 1) (lift (fst _ _) (snd _ _ ≫ snd _ _))
      (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by
      unfold triangleVertices NUpleSimplicialSpace.ends
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The degenerate witness of an arrow and the identity after it. -/
def relWitnessDegen (u : U ⟶ X) : relHom u ⟶ relWitness u :=
  hoPullbackFunctor.map (X.curry.σ 1) (lift (fst _ _) (lift (snd _ _) (snd _ _)))
    (lift (fst _ _) (lift (snd _ _) (snd _ _)))
    (by
      unfold triangleVertices NUpleSimplicialSpace.ends
      ext : 1
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
        rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The first arrow of a degenerate witness is the arrow. -/
theorem relWitnessDegen_first (u : U ⟶ X) :
    relWitnessDegen u ≫ relWitnessFirst u = 𝟙 (relHom u) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_succ (i := 1)
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id (X.ends.app k)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k))

/-- The composite arrow of a degenerate witness is the arrow. -/
theorem relWitnessDegen_composite (u : U ⟶ X) :
    relWitnessDegen u ≫ relWitnessComposite u = 𝟙 (relHom u) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_self (i := 1)
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id (X.ends.app k)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k))

/-- The degenerate witness of an arrow and the identity before it. -/
def relWitnessDegenLeft (u : U ⟶ X) : relHom u ⟶ relWitness u :=
  hoPullbackFunctor.map (X.curry.σ 0) (lift (fst _ _) (lift (fst _ _) (snd _ _)))
    (lift (fst _ _) (lift (fst _ _) (snd _ _)))
    (by
      unfold triangleVertices NUpleSimplicialSpace.ends
      ext : 1
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
        rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The second arrow of a degenerate witness on the left is the arrow. -/
theorem relWitnessDegenLeft_second (u : U ⟶ X) :
    relWitnessDegenLeft u ≫ relWitnessSecond u = 𝟙 (relHom u) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_self (i := 0)
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id (X.ends.app k)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k))

/-- The composite arrow of a degenerate witness on the left is the arrow. -/
theorem relWitnessDegenLeft_composite (u : U ⟶ X) :
    relWitnessDegenLeft u ≫ relWitnessComposite u = 𝟙 (relHom u) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_succ (i := 0)
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id (X.ends.app k)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k))

/-- The first arrows commute with the maps induced by commuting squares. -/
theorem relWitnessMap_comp_first {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relWitnessMap a b h ≫ relWitnessFirst u' = relWitnessFirst u ≫ relHomMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The second arrows commute with the maps induced by commuting squares. -/
theorem relWitnessMap_comp_second {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relWitnessMap a b h ≫ relWitnessSecond u' = relWitnessSecond u ≫ relHomMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The composite arrows commute with the maps induced by commuting squares. -/
theorem relWitnessMap_comp_composite {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relWitnessMap a b h ≫ relWitnessComposite u' = relWitnessComposite u ≫ relHomMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The vertices of `X` lying in `U` up to paths. -/
def relVertex (u : U ⟶ X) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (𝟙 (X.curry _⦋0⦌)) ((curryMap u).app (op ⦋0⦌))

/-- The map of vertices in the sources induced by a commuting square. -/
def relVertexMap {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relVertex u ⟶ relVertex u' :=
  hoPullbackFunctor.map ((curryMap b).app (op ⦋0⦌)) ((curryMap a).app (op ⦋0⦌))
    ((curryMap b).app (op ⦋0⦌)) (by rw [Category.id_comp, Category.comp_id])
    (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, h])

/-- The second end of an arrow with ends in `U`. -/
def relSecondEnd (u : U ⟶ X) : relHom u ⟶ relVertex u :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (snd _ _) (snd _ _)
    (by simp [NUpleSimplicialSpace.ends]) (by simp)

/-- The first end of an arrow with ends in `U`. -/
def relFirstEnd (u : U ⟶ X) : relHom u ⟶ relVertex u :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (fst _ _) (fst _ _)
    (by simp [NUpleSimplicialSpace.ends]) (by simp)

/-- The degenerate arrow on a vertex in `U`. -/
def relVertexDegen (u : U ⟶ X) : relVertex u ⟶ relHom u :=
  hoPullbackFunctor.map (X.curry.σ 0) (lift (𝟙 _) (𝟙 _)) (lift (𝟙 _) (𝟙 _))
    (by
      unfold NUpleSimplicialSpace.ends
      have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
        fun j => Subsingleton.elim _ _
      ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h])
    (by ext : 1 <;> simp)

/-- The second arrow of a degenerate witness is the degenerate arrow on the second end. -/
theorem relWitnessDegen_second (u : U ⟶ X) :
    relWitnessDegen u ≫ relWitnessSecond u = relSecondEnd u ≫ relVertexDegen u := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun t => X.curry.map (Quiver.Hom.op t)) (by ext i; fin_cases i <;> rfl)
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The degenerate witnesses commute with the maps induced by commuting squares. -/
theorem relWitnessMap_comp_degen {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relHomMap a b h ≫ relWitnessDegen u' = relWitnessDegen u ≫ relWitnessMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp
  · ext : 1
    · simp
    · ext : 1 <;> simp

/-- The first arrow of a degenerate witness on the left is the degenerate arrow on the first
end. -/
theorem relWitnessDegenLeft_first (u : U ⟶ X) :
    relWitnessDegenLeft u ≫ relWitnessFirst u = relFirstEnd u ≫ relVertexDegen u := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun t => X.curry.map (Quiver.Hom.op t)) (by ext i; fin_cases i <;> rfl)
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The degenerate witnesses on the left commute with the maps induced by commuting squares. -/
theorem relWitnessMap_comp_degenLeft {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relHomMap a b h ≫ relWitnessDegenLeft u' = relWitnessDegenLeft u ≫ relWitnessMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp
  · ext : 1
    · simp
    · ext : 1 <;> simp

/-- The second ends commute with the maps induced by commuting squares. -/
theorem relHomMap_comp_secondEnd {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relHomMap a b h ≫ relSecondEnd u' = relSecondEnd u ≫ relVertexMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · simp
  · simp

/-- The first ends commute with the maps induced by commuting squares. -/
theorem relHomMap_comp_firstEnd {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relHomMap a b h ≫ relFirstEnd u' = relFirstEnd u ≫ relVertexMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · simp
  · simp

/-- The degenerate arrows commute with the maps induced by commuting squares. -/
theorem relVertexMap_comp_degen {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relVertexMap a b h ≫ relVertexDegen u' = relVertexDegen u ≫ relHomMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact ((curryMap b).naturality _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The witnesses over three objects of `U`, as witnesses with vertices in `U`. -/
def compSpaceToRelWitness (u : U ⟶ X) (e e' e'' : U.Obj) :
    X.compSpace (objMap u e) (objMap u e') (objMap u e'') ⟶ relWitness u :=
  hoPullbackFunctor.map (𝟙 _) (lift (U.objPoint e) (lift (U.objPoint e') (U.objPoint e''))) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]; rfl)
    (by
      rw [Category.comp_id]
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1 <;> simp [objPoint_comp_curryMap])

/-- The sides of a witness over three objects of `U` are its sides. -/
theorem compSpaceToRelWitness_comp_side (u : U ⟶ X) (e e' e'' : U.Obj) :
    compSpaceToRelWitness u e e' e'' ≫ relWitnessFirst u =
        X.compFirst _ _ _ ≫ homSpaceToRelHom u e e' ∧
      compSpaceToRelWitness u e e' e'' ≫ relWitnessSecond u =
        X.compSecond _ _ _ ≫ homSpaceToRelHom u e' e'' ∧
      compSpaceToRelWitness u e e' e'' ≫ relWitnessComposite u =
        X.compComposite _ _ _ ≫ homSpaceToRelHom u e e'' := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
    · simp
    · ext : 1 <;> simp
    · ext : 1 <;> simp

section Contractible

variable (u : U ⟶ X) (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
  (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))

include hU kU kX

/-- Over a weakly contractible source the witnesses over three objects are all the witnesses with
vertices in the source. -/
theorem isWeakEquivalence_compSpaceToRelWitness (e e' e'' : U.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((compSpaceToRelWitness u e e' e'').app K) := by
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋2⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor _ _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor _ _
  have := kanComplex_stdSimplex_zero.{u}
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isWeakEquivalence_toUnit _ ?_) (isWeakEquivalence_id _)
    ?_ ?_
  · exact isWeakEquivalence_toUnit_tensor (hU _) (isWeakEquivalence_toUnit_tensor (hU _) (hU _))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : lift (X.objPoint (objMap u e)) (lift (X.objPoint (objMap u e'))
        (X.objPoint (objMap u e''))) = lift (U.objPoint e) (lift (U.objPoint e') (U.objPoint e'')) ≫
          ((curryMap u).app (op ⦋0⦌) ⊗ₘ
            ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))) := by
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1 <;> simp [objPoint_comp_curryMap]
    exact (Category.comp_id _).trans (congrFun (congrArg NatTrans.app h) K)

/-- The vertices in a weakly contractible source are weakly contractible. -/
theorem isWeakEquivalence_toUnit_relVertex (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((relVertex u).obj K)) := by
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_lift_id_left
    (((curryMap u).app (op ⦋0⦌)).app K))).1 (hU _)

omit hU in
/-- The arrows with ends in the source have Kan levels, and so have the witnesses and the
vertices. -/
theorem kanComplex_relWitness_obj (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((relWitness u).obj K) ∧ SSet.KanComplex ((relVertex u).obj K) := by
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋2⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor _ _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor _ _
  exact ⟨kanComplex_hoPullback _ _, kanComplex_hoPullback _ _⟩

/-- The arrows with ends in a weakly contractible source are weakly contractible when the target
is. -/
theorem isWeakEquivalence_toUnit_relHom (hX : ∀ M, IsWeakEquivalence (toUnit (X.obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (toUnit ((relHom u).obj K)) := by
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  exact isWeakEquivalence_toUnit_hoPullback
    (A := (X.curry _⦋1⦌).obj K) (B := (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K)
    (C := (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) (hX _)
    (isWeakEquivalence_toUnit_tensor (A := (U.curry _⦋0⦌).obj K) (B := (U.curry _⦋0⦌).obj K)
      (hU _) (hU _))
    (isWeakEquivalence_toUnit_tensor (A := (X.curry _⦋0⦌).obj K) (B := (X.curry _⦋0⦌).obj K)
      (hX _) (hX _)) _ _

end Contractible

/-- The witnesses of a contractible space are weakly contractible. -/
theorem isWeakEquivalence_toUnit_relWitness_id (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((relWitness (𝟙 U)).obj K)) := by
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((U.curry _⦋2⦌).obj K) := kU _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor _ _
  have h₂ := isWeakEquivalence_toUnit_tensor (A := (U.curry _⦋0⦌).obj K)
    (B := (U.curry _⦋0⦌).obj K) (hU _) (hU _)
  have h₃ := isWeakEquivalence_toUnit_tensor (A := (U.curry _⦋0⦌).obj K)
    (B := (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) (hU _) h₂
  exact isWeakEquivalence_toUnit_hoPullback (A := (U.curry _⦋2⦌).obj K)
    (B := (U.curry _⦋0⦌ ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌)).obj K)
    (C := (U.curry _⦋0⦌ ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌)).obj K) (hU _) h₃ h₃ _ _

end HigherFusion
