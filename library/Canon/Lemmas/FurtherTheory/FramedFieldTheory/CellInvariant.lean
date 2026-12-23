/-
A property of framed bordisms that is constant along families is constant on the isomorphism
classes of closed cells.
-/
import Canon.Lemmas.PrTensor.ClosedCellEmptiness

/-!
# Invariants of closed cells of framed bordisms

In the homotopy category of the closed cells of the framed bordisms a morphism is a string of
arrows, each joined by paths to its two ends, and the two faces of an arrow have the same points
and framings. So a property of the graph of a framed bordism that is constant along families is
the same for the source and the target of every morphism.

## Main results

* `FurtherTheory.FramedMarking.exists_π₀_mk_face_eq`: the faces of an arrow are joined by paths to
  its source and its target.
* `FurtherTheory.FramedMarking.iff_of_hom`: the invariance.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace FurtherTheory.FramedMarking

/-- The index of the objects of a simplicial space, as an index of a 1-uple simplicial space. -/
abbrev objectIndex : Fin 1 → SimplexCategory :=
  (consFunctor 0).obj (⦋0⦌, zeroIndex 0)

/-- The index of the arrows of a simplicial space. -/
abbrev arrowIndex : Fin 1 → SimplexCategory :=
  (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

/-- The inclusions of the two ends in the index of the arrows. -/
abbrev endInclusion (i : Fin 2) : objectIndex ⟶ arrowIndex :=
  (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
    ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))

/-- The two faces of an arrow from `x` to `y` lie in the path components of `x` and of `y`. -/
theorem exists_π₀_mk_face_eq {X : NUpleSimplicialSpace.{w} 1} {x y : X.Obj}
    (t : (X.homSpace x y).Obj) :
    ∃ a : (X.obj (op arrowIndex)) _⦋0⦌,
      SSet.π₀.mk ((X.map (endInclusion 0).op).app (op ⦋0⦌) a) =
          SSet.π₀.mk ((X.map (toZero objectIndex).op).app (op ⦋0⦌) x) ∧
        SSet.π₀.mk ((X.map (endInclusion 1).op).app (op ⦋0⦌) a) =
          SSet.π₀.mk ((X.map (toZero objectIndex).op).app (op ⦋0⦌) y) := by
  have key := hoPullback.π₀_mk_app_fst_eq _ _ t
  have econst : ∀ {A Y : SSet.{w}} (y : Y _⦋0⦌) (a : A _⦋0⦌),
      (SSet.const y : A ⟶ Y).app (op ⦋0⦌) a = y := fun {A Y} y a => by
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    show Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [h]
    simp
  have efst : ∀ {W : NUpleSimplicialSpace.{w} 0} (a b : W ⟶ X.curry _⦋0⦌)
      (z : (W.obj (op (zeroIndex 0))) _⦋0⦌),
      (fst (X.obj (op objectIndex)) (X.obj (op objectIndex))).app (op ⦋0⦌)
        (((lift a b).app (op (zeroIndex 0))).app (op ⦋0⦌) z) =
          (a.app (op (zeroIndex 0))).app (op ⦋0⦌) z := fun a b z =>
    congrArg (fun s => (s.app (op (zeroIndex 0))).app (op ⦋0⦌) z) (lift_fst a b)
  have esnd : ∀ {W : NUpleSimplicialSpace.{w} 0} (a b : W ⟶ X.curry _⦋0⦌)
      (z : (W.obj (op (zeroIndex 0))) _⦋0⦌),
      (snd (X.obj (op objectIndex)) (X.obj (op objectIndex))).app (op ⦋0⦌)
        (((lift a b).app (op (zeroIndex 0))).app (op ⦋0⦌) z) =
          (b.app (op (zeroIndex 0))).app (op ⦋0⦌) z := fun a b z =>
    congrArg (fun s => (s.app (op (zeroIndex 0))).app (op ⦋0⦌) z) (lift_snd a b)
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) t, ?_, ?_⟩
  · have h := congrArg (SSet.mapπ₀ (fst (X.obj (op objectIndex)) (X.obj (op objectIndex)))) key
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact (congrArg SSet.π₀.mk (efst _ _ _)).symm.trans
      (h.trans ((congrArg SSet.π₀.mk (efst _ _ _)).trans (congrArg SSet.π₀.mk (econst _ _))))
  · have h := congrArg (SSet.mapπ₀ (snd (X.obj (op objectIndex)) (X.obj (op objectIndex)))) key
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact (congrArg SSet.π₀.mk (esnd _ _ _)).symm.trans
      (h.trans ((congrArg SSet.π₀.mk (esnd _ _ _)).trans (congrArg SSet.π₀.mk (econst _ _))))

variable {n : ℕ}

/-- The graph of the framed bordism under a closed cell, read at an index. -/
def cellGraph (K : Fin 1 → SimplexCategory)
    (a : ((closedCells n (n := 1) (extendedFrGamma.{w} n)).obj (op K)) _⦋0⦌) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :=
  (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K).app (op ⦋0⦌) a).down).1.2 (0 : Fin 1)

/-- Structure maps in the constant direction leave the graph as it is. -/
theorem cellGraph_map {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K')
    (a : ((closedCells n (n := 1) (extendedFrGamma.{w} n)).obj (op K')) _⦋0⦌) :
    cellGraph K (((closedCells n (n := 1) (extendedFrGamma.{w} n)).map f.op).app (op ⦋0⦌) a) =
      cellGraph K' a :=
  (congrArg (fun q => (ULift.down q).1.2 (0 : Fin 1)) (congrArg (fun t => t.app (op ⦋0⦌) a)
    (BraidedDualizability.FFT.relLooping_toCell_naturality n
      ((extendedFrGamma.{w} n).map (SegalGamma.unitHom (1 : ℕ))) f))).trans
    (extendedFrGamma.graph_map_loopIndexMap f _ 0)

/-- A property of the graphs of framed bordisms that is constant on path components is the same
for the source and the target of a morphism of closed cells. -/
theorem iff_of_hom {Q : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) → Prop}
    (hQ : ∀ (M : (Fin (1 + n) → SimplexCategory)ᵒᵖ)
      (p q : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj M) _⦋0⦌), SSet.π₀.mk p = SSet.π₀.mk q →
        Q (p.down.1.2 (0 : Fin 1)) → Q (q.down.1.2 (0 : Fin 1)))
    {x y : (closedCells n (n := 1) (extendedFrGamma.{w} n)).Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) :
    Q (cellGraph (zeroIndex 1) x) ↔ Q (cellGraph (zeroIndex 1) y) := by
  have hpath : ∀ {K : Fin 1 → SimplexCategory}
      {a b : ((closedCells n (n := 1) (extendedFrGamma.{w} n)).obj (op K)) _⦋0⦌},
      SSet.π₀.mk a = SSet.π₀.mk b → (Q (cellGraph K a) ↔ Q (cellGraph K b)) := fun {K a b} h => by
    have h' := congrArg (SSet.mapπ₀ (closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact ⟨hQ _ _ _ h', hQ _ _ _ h'.symm⟩
  refine hoCat.hom_induction (P := fun {x y} _ =>
    Q (cellGraph (zeroIndex 1) x) ↔ Q (cellGraph (zeroIndex 1) y)) (fun _ => Iff.rfl)
    (fun {x y z} _ t h => h.trans ?_) f
  obtain ⟨a, h₀, h₁⟩ := exists_π₀_mk_face_eq t
  have e₀ := hpath h₀
  have e₁ := hpath h₁
  rw [cellGraph_map, cellGraph_map] at e₀ e₁
  exact e₀.symm.trans e₁

end FurtherTheory.FramedMarking
