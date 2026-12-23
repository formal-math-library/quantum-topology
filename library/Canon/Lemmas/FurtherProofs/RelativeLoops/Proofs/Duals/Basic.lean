import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SegalSnake

/-!
# Staircases in a diagram of pinned planes over Segal's category

Let `W` be a diagram of pinned bisimplicial spaces over Segal's category, such as the planes of
1-morphisms and 2-morphisms of the values of a symmetric monoidal `(∞, n)`-category. Its edges
compose in the first direction and multiply along the maps of labels. A staircase is a 3-simplex
over three labels whose components move one after the other; its fold is a chain of three edges,
and its long edge is a family of three objects of the monoidal category of edges. It turns an
adjunction for the composition into an exact pairing for the tensor product.

## Main definitions

* `FurtherProofs.RelativeLoops.IsSnake`: a unit and a counit on a 3-simplex.
* `FurtherProofs.RelativeLoops.HasInverse`: objects with an inverse for the tensor product.
* `FurtherProofs.RelativeLoops.simplexDiagram`: the homotopy categories of `l`-simplices.
* `FurtherProofs.RelativeLoops.IsStaircase`: staircases.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram

/-- A unit and a counit on a 3-simplex with edges `f`, `l`, `f'`: the zigzag from `f` to `f'` is
invertible, and cells on `l` are determined by their composites with the counit. -/
structure IsSnake {V : SimplicialObject (SimplicialObject SSet.{u})} (hV : IsPinned V)
    {Ω : levelPoint V 3} (η : hV.Cell (edgeOf V Ω 1 1) (edgeOf V Ω 1 3))
    (ε : hV.Cell (edgeOf V Ω 0 2) (edgeOf V Ω 2 2)) : Prop where
  isIso : IsIso
    (hV.hcomp (ω := Ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) η ≫
      hV.hcomp (ω := Ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) ε (𝟙 _))
  injective : Function.Injective fun k : hV.Cell (edgeOf V Ω 1 2) (edgeOf V Ω 1 2) =>
    hV.hcomp (ω := Ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) k ≫ ε

/-- An object with an inverse for the tensor product of a diagram of categories over `Γ`. -/
def HasInverse {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P) (x : gammaLevel P 1) : Prop :=
  ∃ y, Nonempty (hP.tensorFunctor.obj (x, y) ≅ hP.unitObj)

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m))

/-- The homotopy categories of the `l`-simplices of a diagram of pinned planes over `Γ`. -/
noncomputable def simplexDiagram (l : ℕ) : SegalGamma ⥤ Cat.{u, u} where
  obj m := Cat.of (HoPoint ((hW m).segal l))
  map f := (HoPoint.map ((W.map f).app (op ⦋l⦌))).toCatHom
  map_id m := by
    rw [W.map_id]
    exact Cat.Hom.ext HoPoint.map_id
  map_comp f g := by
    rw [W.map_comp]
    refine Cat.Hom.ext ?_
    exact HoPoint.map_comp (hZ' := (hW _).segal l) ((W.map f).app (op ⦋l⦌))
      ((W.map g).app (op ⦋l⦌))

/-- The operators between the homotopy categories of simplices. -/
noncomputable def simplexMap {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    simplexDiagram hW l ⟶ simplexDiagram hW l' where
  app m := (HoPoint.map ((W.obj m).map θ.op)).toCatHom
  naturality m m' f := by
    refine Cat.Hom.ext ?_
    refine (HoPoint.map_comp (hZ' := (hW m').segal l) ((W.map f).app (op ⦋l⦌))
      ((W.obj m').map θ.op)).symm.trans (Eq.trans ?_
        (HoPoint.map_comp (hZ' := (hW m).segal l') ((W.obj m).map θ.op)
          ((W.map f).app (op ⦋l'⦌))))
    exact congrArg (fun t => HoPoint.map t) ((W.map f).naturality θ.op).symm

/-- The map from the 3-simplex to the edge which moves at the step `i`. -/
def stepMap (i : Fin 3) : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun v => if v ≤ i.castSucc then 0 else 1, fun v w h => by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (h.trans h₂) h₁
    · exact le_rfl⟩

/-- A 3-simplex over three labels whose `i`-th component moves at the `i`-th step only, along the
edge `x i`. -/
def IsStaircase (Z : levelPoint (W.obj (3 : ℕ)) 3) (x : Fin 3 → levelPoint (W.obj (1 : ℕ)) 1) :
    Prop :=
  ∀ i, Nonempty ((⟨mapPoint (W.map (SegalGamma.segalMorphism 3 i)) Z⟩ :
    HoPoint ((hW (1 : ℕ)).segal 3)) ≅ ⟨levelMap (stepMap i) (x i)⟩)

/-- The fold of three labels. -/
abbrev foldThree : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1]

/-- The ends of the edge `y` are inverse to those of the edge `f`. -/
def HasInverseEnds (hP : SegalDiagram (simplexDiagram hW 0))
    (f y : levelPoint (W.obj (1 : ℕ)) 1) : Prop :=
  Nonempty (hP.tensorFunctor.obj ((⟨startOf f⟩ : HoPoint ((hW (1 : ℕ)).segal 0)),
      (⟨startOf y⟩ : HoPoint ((hW (1 : ℕ)).segal 0))) ≅ hP.unitObj) ∧
    Nonempty (hP.tensorFunctor.obj ((⟨endOf f⟩ : HoPoint ((hW (1 : ℕ)).segal 0)),
      (⟨endOf y⟩ : HoPoint ((hW (1 : ℕ)).segal 0))) ≅ hP.unitObj)

variable (Z : levelPoint (W.obj (3 : ℕ)) 3)

/-- The first two components of a staircase, before the last step. -/
abbrev headEdge : gammaLevel (simplexDiagram hW 1) 2 :=
  ⟨edgeOf _ (mapPoint (W.map FusionFieldTheory.SegalSnake.headPairMap) Z) 0 2⟩

/-- The degenerate edge at the vertex of the first two components of a staircase before the last
step, folded. -/
abbrev headVertex : gammaLevel (simplexDiagram hW 1) 1 :=
  ⟨edgeOf _ (mapPoint (W.map (SegalGamma.segalMorphism 2 0))
    (mapPoint (W.map FusionFieldTheory.SegalSnake.foldHeadMap) Z)) 2 2⟩

end FurtherProofs.RelativeLoops
