import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# Two decompositions of the strands of a web into lines

Let a web have one more vertex at every edge, and one more edge on the right of this vertex. If all
strands have the colour one, the matrices of the new vertices relate two decompositions of the
vector bundles of the strands into lines. So the quotient stack has two maps to the one of the
original web where all strands have the colour one.

## Main definitions

* `WebsterWilliamson.Web.framed W`: the web with the new vertices and edges.
* `WebsterWilliamson.Web.firstLines W`, `WebsterWilliamson.Web.secondLines W k`: the maps that the
  two decompositions give.
* `WebsterWilliamson.Web.linesTranslation W k`: the maps agree after the strands are merged.

## Main results

* `WebsterWilliamson.Web.isSmooth_firstLines`, `WebsterWilliamson.Web.isSmooth_secondLines`
-/

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ} (W : Web N)

/-- The web with one more vertex at every edge, and one more edge on its right. -/
def framed : Web N where
  Vertex := W.Vertex ⊕ W.Edge
  Edge := W.Edge ⊕ W.Edge
  left := Sum.elim (.inl ∘ W.left) .inl
  right := Sum.elim (.inl ∘ W.right) .inr
  vertex := Sum.elim W.vertex W.edge
  edge := Sum.elim W.edge W.edge
  vertex_eq_of_left := Sum.rec W.vertex_eq_of_left fun _ _ _ ↦ id
  vertex_eq_of_right := Sum.rec W.vertex_eq_of_right fun _ _ _ ↦ id

/-- The first decomposition into lines. -/
def firstLines : W.framed.flags.Hom W.flags where
  vertex := .inl
  edge := .inl
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq _ _ _ := id

theorem isSmooth_firstLines (k : Type) [CommRing k] : (W.firstLines.map k).IsSmooth :=
  W.firstLines.isSmooth_map k Sum.inl_injective fun _ _ _ ↦ id

variable {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]

variable {W} in
/-- The matrices of the new vertices. -/
def frame (z : (W.framed.flags.stack k).Points A) : (W.stack k).Group A :=
  (W.group A).symm fun x ↦ W.framed.flags.points A z (.inr x)

theorem frame_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (z : (W.framed.flags.stack k).Points A) : frame (mapPoint f z) = mapGroup f (frame z) := rfl

variable (k) in
/-- The elements of the group of the second decomposition. -/
def secondGroup (A : Type) [CommRing A] [Algebra k A] :
    (W.framed.flags.stack k).Group A →* (W.flags.stack k).Group A :=
  (W.flags.group A).symm.toMonoidHom.comp ((MonoidHom.pi fun x ↦
    Pi.evalMonoidHom _ (Sum.inr x)).comp (W.framed.flags.group A).toMonoidHom)

theorem frame_smul (t : (W.framed.flags.stack k).Group A)
    (z : (W.framed.flags.stack k).Points A) : frame (t • z) =
      (W.fromFlags.map k).onGroup A ((W.firstLines.map k).onGroup A t) * frame z *
        ((W.fromFlags.map k).onGroup A (W.secondGroup k A t))⁻¹ := rfl

variable {W} in
/-- The point of the web that belongs to the second decomposition. -/
def secondPoint (z : (W.framed.flags.stack k).Points A) : (W.stack k).Points A :=
  (frame z)⁻¹ • (W.fromFlags.map k).onPoints ((W.firstLines.map k).onPoints z)

theorem secondPoint_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (z : (W.framed.flags.stack k).Points A) :
    secondPoint (mapPoint f z) = mapPoint f (secondPoint z) := by
  rw [secondPoint, frame_mapPoint, ← map_inv, Map.onPoints_mapPoint, Map.onPoints_mapPoint,
    ← mapPoint_smul, secondPoint]

theorem secondPoint_smul (t : (W.framed.flags.stack k).Group A)
    (z : (W.framed.flags.stack k).Points A) : secondPoint (t • z) =
      (W.fromFlags.map k).onGroup A (W.secondGroup k A t) • secondPoint z := by
  rw [secondPoint, frame_smul, Map.onPoints_smul, Map.onPoints_smul, mul_inv_rev, mul_inv_rev,
    inv_inv, mul_smul, mul_smul, inv_smul_smul, secondPoint]

variable (k A) in
/-- The stacks have the same points. -/
def toFlagsPoint (x : (W.stack k).Points A) : (W.flags.stack k).Points A :=
  (W.flags.points A).symm (W.points A x)

theorem toFlagsPoint_fromFlags (y : (W.flags.stack k).Points A) :
    W.toFlagsPoint k A ((W.fromFlags.map k).onPoints y) = y := rfl

theorem toFlagsPoint_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : (W.stack k).Points A) :
    W.toFlagsPoint k B (mapPoint f x) = mapPoint f (W.toFlagsPoint k A x) := rfl

theorem toFlagsPoint_smul (t : (W.flags.stack k).Group A) (x : (W.stack k).Points A) :
    W.toFlagsPoint k A ((W.fromFlags.map k).onGroup A t • x) = t • W.toFlagsPoint k A x := rfl

variable (k) in
/-- The second decomposition into lines. -/
def secondLines : QuotientStack.Map (W.framed.flags.stack k) (W.flags.stack k) where
  onGroup A _ _ := W.secondGroup k A
  onPoints {A} _ _ z := W.toFlagsPoint k A (secondPoint z)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {_ B} _ _ _ _ f z := by rw [secondPoint_mapPoint, toFlagsPoint_mapPoint]
  onPoints_smul {A} _ _ t z := by rw [secondPoint_smul, toFlagsPoint_smul]

variable {W} in
/-- The point of the web with the new vertices that consists of a point and matrices. -/
def framedPoint (x : (W.stack k).Points A) (g : (W.stack k).Group A) :
    (W.framed.flags.stack k).Points A :=
  (W.framed.flags.points A).symm (Sum.rec (W.points A (g • x)) (W.group A g))

theorem secondPoint_framedPoint (x : (W.stack k).Points A) (g : (W.stack k).Group A) :
    secondPoint (framedPoint x g) = x :=
  inv_smul_smul g x

theorem framedPoint_secondPoint (z : (W.framed.flags.stack k).Points A) :
    framedPoint (secondPoint z) (frame z) = z := by
  refine (W.framed.flags.points A).injective (funext ?_)
  rintro (a | x)
  · exact congrFun (congrArg (W.points A) (smul_inv_smul (frame z) _)) a
  · rfl

theorem framedPoint_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : (W.stack k).Points A) (g : (W.stack k).Group A) :
    framedPoint (mapPoint f x) (mapGroup f g) = mapPoint f (framedPoint x g) := by
  refine (W.framed.flags.points B).injective (funext ?_)
  rintro (a | x')
  · exact congrFun (congrArg (W.points B) (mapPoint_smul f g x).symm) a
  · rfl

theorem isSmooth_secondLines : (W.secondLines k).IsSmooth := by
  refine Map.IsSmooth.of_exists_lift (fun A _ _ I hI x y h ↦ ?_)
    fun _ _ _ _ ↦ W.flags.surjective_mapGroup
  obtain ⟨g, hg⟩ := W.surjective_mapGroup hI (frame x)
  refine ⟨framedPoint ((W.fromFlags.map k).onPoints y) g, ?_, ?_⟩
  · rw [← framedPoint_mapPoint, hg, ← Map.onPoints_mapPoint, ← h]
    exact W.framedPoint_secondPoint x
  · exact (congrArg _ (W.secondPoint_framedPoint _ g)).trans (W.toFlagsPoint_fromFlags y)

variable (k) in
/-- The two decompositions belong to the same vector bundles. -/
def linesTranslation : ((W.fromFlags.map k).comp (W.firstLines.map k)).Translation
    ((W.fromFlags.map k).comp (W.secondLines k)) where
  elem z := (frame z)⁻¹
  elem_mapPoint f z := by rw [frame_mapPoint, map_inv]
  elem_smul_onPoints _ := rfl
  elem_smul t z := by
    rw [frame_smul, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact inv_mul_cancel_right _ _

end WebsterWilliamson.Web
