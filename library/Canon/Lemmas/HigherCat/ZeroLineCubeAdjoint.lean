import Canon.HigherCat.DualizableObject
import Canon.Lemmas.HigherCat.ZeroLineCube
import Canon.Lemmas.HigherCat.ZeroLineSquareDual

/-!
# Adjoints of 2-morphisms in the 3-category of the zero space and the line

In the 3-category of `Canon.Lemmas.HigherCat.ZeroLineCube`, the 2-category of the unit `1` and
the object `Z` with one 3-morphism between parallel 2-morphisms whose truth values increase,
the 2-morphisms between single 1-morphisms and the 3-morphisms between them form a bisimplicial
space `HigherCat.zeroCubeArrows`, which is the bisimplicial space of 3-morphisms and
4-morphisms of the bar construction.

A 2-morphism whose truth value is that of its source has a right adjoint: the 2-morphism with
the same truth value in the other direction. The 2-morphism from the idempotent of `1` that is
not the identity to the identity of `1` is of this kind, and it has no left adjoint, because
there is no 3-morphism from the identity 2-morphism of the identity of `1` to the other
2-endomorphism of that identity.

For the object `Z`, the unit and the counit of every adjunction between an evaluation and a
right adjoint of it are determined: the unit is an identity, and the counit is the 2-morphism
above. So both have right adjoints, and the counit has no left adjoint.

## Main definitions

* `HigherCat.zeroCubeArrows`: the 2-morphisms between single 1-morphisms, with the 3-morphisms.
* `HigherCat.zeroCubeCellsThreeIso`: it is the bisimplicial space of 3-morphisms and
  4-morphisms of the bar construction.
* `HigherCat.zeroCubeCellsOneMap`, `HigherCat.zeroCubeCellsTwoMap`: the lower morphisms of the
  bar construction are those of the 2-category.
* `HigherCat.zeroCubeGamma.object x`: the object with truth value `x`.

## Main results

* `HigherCat.zeroCubeArrows.isAdjointPair_leftSquare`: the adjunctions between 2-morphisms.
* `HigherCat.zeroCubeArrows.not_isAdjointPair_leftSquare_true`: the counit has no left adjoint.
* `HigherCat.zeroCubeGamma.unit_counit_eq`: the unit and the counit of an adjunction between an
  evaluation of `Z` and a right adjoint of it.
* `HigherCat.zeroCubeGamma.exists_right_adjoints`,
  `HigherCat.zeroCubeGamma.not_exists_counit_left_adjoint`: both have right adjoints, and the
  counit has no left adjoint.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace (extensionFunctor)

section Cells

/-- The 2-morphisms between single 1-morphisms of the 3-category of the unit and the object
`Z`, with the 3-morphisms between them, as a bisimplicial space: its level `(a, b)` is the
discrete space of chains of `b` composable 3-morphisms between chains of `a` composable
2-morphisms, that is, the nerve of the order of the 3-morphisms on the pasting diagrams of `a`
composable 2-morphisms between two 1-morphisms. Its first direction composes 2-morphisms and
its second direction composes 3-morphisms. -/
def zeroCubeArrows : SimplicialObject (SimplicialObject SSet.{0}) where
  obj a := orderSpace (MonoidChain (ZeroLineSquare.Glob 1 a.unop.len) 1)
  map θ := orderSpace.map (MonoidChain.mapHom
    (ZeroLineSquare.Glob.reindex OrderHom.id θ.unop.toOrderHom)
    (ZeroLineSquare.Glob.reindex_monotone _ _) 1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 3-morphisms and the 4-morphisms of the bar construction of the 3-category of the unit
and the object `Z` are its 2-morphisms and its 3-morphisms: their bisimplicial space is
`HigherCat.zeroCubeArrows`. -/
noncomputable def zeroCubeCellsThreeIso :
    (deloopingSpace zeroCubeGamma).cells 3 ≅ zeroCubeArrows :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    have key : ∀ c : Fin (b.unop.len + 1) →o MonoidChain (ZeroLineSquare.Glob 1 a.unop.len) 1,
        (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex OrderHom.id OrderHom.id)
          (ZeroLineSquare.Glob.reindex_monotone _ _) 1).comp
          (((MonoidChain.pushHom (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom)).comp c).comp
            g.unop.toOrderHom) = c.comp g.unop.toOrderHom := by
      intro c
      refine OrderHom.ext _ _ (funext fun p => ?_)
      change MonoidChain.mapHom _ (ZeroLineSquare.Glob.reindex_monotone _ _) _
        (MonoidChain.push _ (c (g.unop.toOrderHom p))) = c (g.unop.toOrderHom p)
      rw [MonoidChain.push_cutIndex]
      rfl
    ext l c
    exact key c)) (by
    intro a a' f
    have key : ∀ (b : SimplexCategoryᵒᵖ)
        (c : Fin (b.unop.len + 1) →o MonoidChain (ZeroLineSquare.Glob 1 a.unop.len) 1),
        (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex OrderHom.id f.unop.toOrderHom)
          (ZeroLineSquare.Glob.reindex_monotone _ _) 1).comp
          (((MonoidChain.pushHom (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom)).comp c).comp
            OrderHom.id) =
        (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex OrderHom.id f.unop.toOrderHom)
          (ZeroLineSquare.Glob.reindex_monotone _ _) 1).comp c := by
      intro b c
      refine OrderHom.ext _ _ (funext fun p => ?_)
      change MonoidChain.mapHom _ (ZeroLineSquare.Glob.reindex_monotone _ _) _
        (MonoidChain.push _ (c p)) =
          MonoidChain.mapHom _ (ZeroLineSquare.Glob.reindex_monotone _ _) _ (c p)
      rw [MonoidChain.push_cutIndex]
      rfl
    apply NatTrans.ext
    funext b
    ext l c
    exact key b c)

/-- The 1-morphisms and the 2-morphisms of the bar construction of the 3-category of the unit
and the object `Z` are those of the bar construction of the 2-category: a chain of length zero
of 3-morphisms is a single tuple of pasting diagrams. -/
def zeroCubeCellsOneMap :
    (deloopingSpace zeroCubeGamma).cells 1 ⟶
      (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 where
  app a :=
    { app := fun b => discrete.map (↾fun
        (c : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob b.unop.len 0) a.unop.len) =>
        (show MonoidChain (ZeroLineSquare b.unop.len 0) a.unop.len from c 0))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The 2-morphisms and the 3-morphisms of the bar construction of the 3-category of the unit
and the object `Z` are those of the bar construction of the 2-category: a chain of length zero
of 3-morphisms is a single pasting diagram. -/
def zeroCubeCellsTwoMap :
    (deloopingSpace zeroCubeGamma).cells 2 ⟶
      (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2 where
  app a :=
    { app := fun b => discrete.map (↾fun
        (c : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob a.unop.len b.unop.len) 1) =>
        (show MonoidChain (ZeroLineSquare a.unop.len b.unop.len) 1 from c 0))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The object of the 3-category with truth value `x`, as an object of the functor from
Segal's category: `true` is the unit and `false` is the object `Z`. -/
def zeroCubeGamma.object (x : Bool) : (zeroCubeGamma.obj (1 : ℕ)).Obj :=
  OrderHom.const (Fin (0 + 1))
    (MonoidChain.ofList [ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 0 x x x)] 1 :
      MonoidChain (ZeroLineSquare.Glob 0 0) 1)

/-- The inclusion of the 2-category sends the object with truth value `x` to the object with
truth value `x`. -/
theorem zeroCubeGamma.ofSquare_object (x : Bool) :
    NUpleSimplicialSpace.objMap (zeroCubeGamma.ofSquare.app (1 : ℕ)) (zeroSquareGamma.object x) =
      zeroCubeGamma.object x :=
  rfl

/-- The object `Z`, as a 1-morphism of the bar construction, is the 1-morphism of the double
nerve of the category of the line and the zero space given by the zero space. -/
theorem zeroCubeCellsOneMap_hom_deloopingArrow :
    (((zeroCubeCellsOneMap ≫ zeroSquareCellsOneIso.hom).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow zeroCubeGamma (zeroCubeGamma.object false)) = zeroLineNerve.zeroPoint 1 :=
  MonoidChain.ext_val (by decide)

end Cells

section Arrows

/-- The point of the row `k` given by a pasting diagram of `k` composable 2-morphisms between
two 1-morphisms. -/
def zeroCubeArrows.point {k : ℕ} (s : ZeroLineSquare 1 k) :
    ((zeroCubeArrows _⦋k⦌) _⦋0⦌) _⦋0⦌ :=
  orderNerve.vertex (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) (MonoidChain.ofList [s] 1)

/-- The pasting diagram number `p` of a chain of 3-morphisms between pasting diagrams of `k`
composable 2-morphisms. -/
def zeroCubeArrows.square {k l : ℕ} (c : ((zeroCubeArrows _⦋k⦌) _⦋l⦌) _⦋0⦌) (p : Fin (l + 1)) :
    ZeroLineSquare 1 k :=
  ((show Fin (l + 1) →o MonoidChain (ZeroLineSquare.Glob 1 k) 1 from c) p).1 0 1

/-- A chain of 3-morphisms is determined by the entries of its pasting diagrams. -/
theorem zeroCubeArrows.ext_val {k l : ℕ} {c c' : ((zeroCubeArrows _⦋k⦌) _⦋l⦌) _⦋0⦌}
    (h : ∀ p a b u v, (zeroCubeArrows.square c p).val a b u v =
      (zeroCubeArrows.square c' p).val a b u v) : c = c' :=
  OrderHom.ext _ _ (funext fun p => MonoidChain.ext_one (ZeroLineSquare.ext (funext fun a =>
    funext fun b => funext fun u => funext fun v => h p a b u v)))

/-- The order of two points of a row, in terms of their pasting diagrams: there is a
3-morphism from the first to the second when they have the same objects and 1-morphisms and
the 2-morphisms of the first are below those of the second. -/
theorem zeroCubeArrows.pt_le_pt_iff {k : ℕ} (s t : ((zeroCubeArrows _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) s ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) t ↔
    (∀ a b u, (zeroCubeArrows.square s 0).val a b u u =
        (zeroCubeArrows.square t 0).val a b u u) ∧
      ∀ a b u v, (zeroCubeArrows.square s 0).val a b u v ≤
        (zeroCubeArrows.square t 0).val a b u v :=
  MonoidChain.le_iff_one _ _

/-- The 3-morphism between two points of a row of which the first is below the second. -/
def zeroCubeArrows.edge {k : ℕ} (s t : ((zeroCubeArrows _⦋k⦌) _⦋0⦌) _⦋0⦌)
    (h : orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) s ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) t) :
    ((zeroCubeArrows _⦋k⦌) _⦋1⦌) _⦋0⦌ :=
  orderNerve.edge (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) _ _ h

/-- The chain of two 3-morphisms through three points of a row in increasing order. -/
def zeroCubeArrows.triangle {k : ℕ} (r s t : ((zeroCubeArrows _⦋k⦌) _⦋0⦌) _⦋0⦌)
    (h : orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) r ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) s)
    (h' : orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) s ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) t) :
    ((zeroCubeArrows _⦋k⦌) _⦋2⦌) _⦋0⦌ :=
  orderNerve.triangle (P := MonoidChain (ZeroLineSquare.Glob 1 k) 1) _ _ _ h h'

/-- The pasting diagram of four composable 2-morphisms between 1-morphisms from the object
with truth value `b` to itself that alternate between the identity, with truth value `b`, and
the 1-morphism with truth value `false`, starting with the identity; the 2-morphisms are the
largest ones. -/
def zeroCubeArrows.cellSquare (b : Bool) : ZeroLineSquare 1 4 :=
  ZeroLineSquare.ofChains
    (fun u : Fin 5 => ZeroLineChain.alternating 1 b b (decide ((u : ℕ) % 2 = 0)))
    (fun _ _ => by simp [ZeroLineChain.alternating])

/-- The 2-morphism from the 1-morphism with truth value `false` to the identity, between
1-morphisms from the object with truth value `b` to itself. Its truth value is `false`. -/
def zeroCubeArrows.leftSquare (b : Bool) : ZeroLineSquare 1 1 :=
  ZeroLineSquare.ofChains (fun u : Fin 2 => ZeroLineChain.alternating 1 b b (decide (u = 1)))
    (fun _ _ => by simp [ZeroLineChain.alternating])

/-- The 2-morphism from the identity to the 1-morphism with truth value `false`, between
1-morphisms from the object with truth value `b` to itself. Its truth value is `false`. -/
def zeroCubeArrows.rightSquare (b : Bool) : ZeroLineSquare 1 1 :=
  ZeroLineSquare.ofChains (fun u : Fin 2 => ZeroLineChain.alternating 1 b b (decide (u = 0)))
    (fun _ _ => by simp [ZeroLineChain.alternating])

/-- The second of the four alternating 2-morphisms goes to the identity. -/
theorem zeroCubeArrows.edgeOf_cellSquare_one_two (b : Bool) :
    edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2 =
      zeroCubeArrows.point (zeroCubeArrows.leftSquare b) := by
  cases b <;> exact zeroCubeArrows.ext_val (by decide)

/-- The third of the four alternating 2-morphisms goes from the identity. -/
theorem zeroCubeArrows.edgeOf_cellSquare_two_three (b : Bool) :
    edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 3 =
      zeroCubeArrows.point (zeroCubeArrows.rightSquare b) := by
  cases b <;> exact zeroCubeArrows.ext_val (by decide)

/-- The chain of four alternating 2-morphisms presents an adjunction: the 2-morphism from the
1-morphism with truth value `false` to the identity is left adjoint to the 2-morphism in the
other direction. The unit is an identity 3-morphism, and the counit is the 3-morphism to the
identity 2-morphism of the identity from the 2-morphism with truth value `false`. -/
theorem zeroCubeArrows.adjunctionArrows_cellSquare (b : Bool) :
    AdjunctionArrows zeroCubeArrows
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 3 3 4)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 3 4)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2 4)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2 2)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 1)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 3)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 2 3)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 2 3)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 2)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 3 4)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 3 4)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 3)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1) := by
  have hT : triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 3 4 =
      triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 2 := by
    cases b <;> exact zeroCubeArrows.ext_val (by decide)
  rw [hT]
  clear hT
  refine adjunctionArrows_of_edges zeroCubeArrows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (zeroCubeArrows.edge
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 3 3 4)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 3 4)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    (zeroCubeArrows.edge
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2 4)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2 2)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    (zeroCubeArrows.edge
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 1)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1 3)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    (zeroCubeArrows.edge
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 2 3)
      (triangleOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 2 3)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    (zeroCubeArrows.triangle
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 3 4)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 4)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 1 2)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide))
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    (zeroCubeArrows.triangle
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 1)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 0 3)
      (edgeOf zeroCubeArrows (zeroCubeArrows.point (zeroCubeArrows.cellSquare b)) 2 3)
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide))
      ((zeroCubeArrows.pt_le_pt_iff _ _).2 (by cases b <;> decide)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  cases b <;> exact zeroCubeArrows.ext_val (by decide)

/-- The 2-morphism from the 1-morphism with truth value `false` to the identity has the
2-morphism in the other direction as a right adjoint. -/
theorem zeroCubeArrows.isAdjointPair_leftSquare (b : Bool) :
    AdmitsAdjoints.IsAdjointPair zeroCubeArrows
      (zeroCubeArrows.point (zeroCubeArrows.leftSquare b))
      (zeroCubeArrows.point (zeroCubeArrows.rightSquare b)) :=
  ⟨zeroCubeArrows.point (zeroCubeArrows.cellSquare b),
    (unitCounitCell_iff_adjunctionArrows _).2 (zeroCubeArrows.adjunctionArrows_cellSquare b),
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (zeroCubeArrows.edgeOf_cellSquare_one_two b).symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl,
      (zeroCubeArrows.edgeOf_cellSquare_two_three b).symm⟩⟩

/-- The 2-morphism from the 1-morphism of the unit with truth value `false` to the identity of
the unit has no left adjoint: the unit of such an adjunction would be a 3-morphism from the
identity 2-morphism of the identity, with truth value `true`, to a composite through the
1-morphism with truth value `false`, which has truth value `false`. -/
theorem zeroCubeArrows.not_isAdjointPair_leftSquare_true
    (l : ((zeroCubeArrows _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ¬ AdmitsAdjoints.IsAdjointPair zeroCubeArrows l
      (zeroCubeArrows.point (zeroCubeArrows.leftSquare true)) := by
  rintro ⟨ω, hω, -, ⟨e, -, hes, het⟩⟩
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, -, -, -, -, hηs, hηt, -⟩ := hω
  have h1 : orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)
        (edgeOf zeroCubeArrows ω 1 1) ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)
        (edgeOf zeroCubeArrows ω 1 3) :=
    (congrArg (orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)) hηs).symm.le.trans
      ((HoArrow.lo_le_hi (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1) η).trans
        (congrArg (orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)) hηt).le)
  have h2 : orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)
        (zeroCubeArrows.point (zeroCubeArrows.leftSquare true)) ≤
      orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)
        (edgeOf zeroCubeArrows ω 2 3) :=
    (congrArg (orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)) hes).symm.le.trans
      ((HoArrow.lo_le_hi (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1) e).trans
        (congrArg (orderNerve.pt (P := MonoidChain (ZeroLineSquare.Glob 1 1) 1)) het).le)
  rw [zeroCubeArrows.pt_le_pt_iff] at h1 h2
  obtain ⟨hd, hle⟩ := h1
  have f2 : (zeroCubeArrows.square ω 0).val 0 1 2 2 = false := (h2.1 0 1 0).symm.trans (by decide)
  have f3 : (zeroCubeArrows.square ω 0).val 0 1 3 3 = true := (h2.1 0 1 1).symm.trans (by decide)
  have f1 : (zeroCubeArrows.square ω 0).val 0 1 1 1 = (zeroCubeArrows.square ω 0).val 0 1 3 3 :=
    hd 0 1 1
  have g : (zeroCubeArrows.square ω 0).val 0 1 1 1 ≤ (zeroCubeArrows.square ω 0).val 0 1 1 3 :=
    hle 0 1 0 1
  have k1 := (zeroCubeArrows.square ω 0).and₂ 0 1 1 2 3 (by decide) (by decide)
  have k2 := (zeroCubeArrows.square ω 0).and₂ 0 1 1 2 2 (by decide) (by decide)
  rw [f2, Bool.and_false] at k2
  rw [← k2, Bool.false_and] at k1
  rw [f1, f3, ← k1] at g
  exact absurd g (by decide)

end Arrows

section Squares

/-- The entries of a pasting diagram of one 2-morphism between single 1-morphisms: the two
objects, the two 1-morphisms and the 2-morphism. -/
theorem ZeroLineSquare.val_one_one (s : ZeroLineSquare 1 1) (a b u v : Fin 2) :
    s.val a b u v =
      if a = b then (if a = 0 then s.val 0 0 0 0 else s.val 1 1 0 0)
      else if u = v then (if u = 0 then s.val 0 1 0 0 else s.val 0 1 1 1) else s.val 0 1 0 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    first
      | rfl
      | exact s.glob _ _ _
      | exact s.symm₁ _ _ _ _
      | exact s.symm₂ _ _ _ _
      | exact (s.symm₁ _ _ _ _).trans (s.symm₂ _ _ _ _)

/-- A pasting diagram of one 2-morphism between single 1-morphisms is determined by its two
objects, its two 1-morphisms and its 2-morphism. -/
theorem ZeroLineSquare.ext_one_one {s t : ZeroLineSquare 1 1}
    (h1 : s.val 0 0 0 0 = t.val 0 0 0 0) (h2 : s.val 1 1 0 0 = t.val 1 1 0 0)
    (h3 : s.val 0 1 0 0 = t.val 0 1 0 0) (h4 : s.val 0 1 1 1 = t.val 0 1 1 1)
    (h5 : s.val 0 1 0 1 = t.val 0 1 0 1) : s = t := by
  apply ZeroLineSquare.ext
  funext a b u v
  rw [ZeroLineSquare.val_one_one s, ZeroLineSquare.val_one_one t, h1, h2, h3, h4, h5]

/-- A 2-morphism from a 1-morphism with truth value `false` to a 1-morphism with truth value
`true` is the 2-morphism to the identity of the unit. -/
theorem ZeroLineSquare.eq_leftSquare_true {s : ZeroLineSquare 1 1} (h0 : s.val 0 1 0 0 = false)
    (h1 : s.val 0 1 1 1 = true) : s = zeroCubeArrows.leftSquare true := by
  have k1 := s.and₁ 0 0 1 1 1 (by decide) (by decide)
  have k2 := s.and₁ 0 1 1 1 1 (by decide) (by decide)
  have k3 := s.and₂ 0 1 0 0 1 (by decide) (by decide)
  rw [h1, Bool.and_true] at k1
  rw [h1, Bool.true_and] at k2
  rw [h0, Bool.false_and] at k3
  exact ZeroLineSquare.ext_one_one ((s.glob 0 1 1).symm.trans k1) ((s.glob 1 1 1).symm.trans k2)
    h0 h1 k3.symm

/-- A 2-morphism between 1-morphisms of the object `Z` is the identity 2-morphism of its
identity. -/
theorem ZeroLineSquare.eq_leftSquare_false {s : ZeroLineSquare 1 1} (h0 : s.val 0 0 0 0 = false)
    (h1 : s.val 1 1 0 0 = false) : s = zeroCubeArrows.leftSquare false := by
  have k : ∀ u v, s.val 0 1 u v = false := by
    intro u v
    have k1 := s.and₁ 0 0 1 u v (by decide) (by decide)
    rw [s.glob 0 u v, h0, Bool.false_and] at k1
    exact k1.symm
  exact ZeroLineSquare.ext_one_one h0 h1 (k 0 0) (k 1 1) (k 0 1)

end Squares

section Dual

/-- In the 3-category of the unit and the object `Z`, the unit and the counit of an adjunction
between an evaluation of `Z` and a right adjoint of it are determined. Whatever the dual, the
evaluation goes from `Z` to the unit. So the unit of the adjunction is a 2-morphism between
1-morphisms of `Z`, the identity 2-morphism of the identity of `Z`, and the counit goes from a
1-morphism of the unit with truth value `false` to the identity of the unit. -/
theorem zeroCubeGamma.unit_counit_eq
    {x' : ((((deloopingSpace zeroCubeGamma).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {ev coev evR : ((((deloopingSpace zeroCubeGamma).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {u v : ((((deloopingSpace zeroCubeGamma).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h1 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 1) x'
      (deloopingArrow zeroCubeGamma (zeroCubeGamma.object false))
      ((deloopingSpace zeroCubeGamma).cellArrow 1 coev)
      ((deloopingSpace zeroCubeGamma).cellArrow 1 ev))
    (h4 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 2) ev evR
      ((deloopingSpace zeroCubeGamma).cellArrow 2 u)
      ((deloopingSpace zeroCubeGamma).cellArrow 2 v)) :
    ((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) u =
        zeroCubeArrows.point (zeroCubeArrows.leftSquare false) ∧
      ((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v =
        zeroCubeArrows.point (zeroCubeArrows.leftSquare true) := by
  obtain ⟨η₁, ε₁, ⟨ω, hω, -, ⟨e', he', hes', het'⟩⟩, -, hε₁⟩ := h1
  obtain ⟨η₂, ε₂, ⟨ω₂, hω₂, ⟨e, he, hes, het⟩, -⟩, hη₂, hε₂⟩ := h4
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT1, hT2, -, -, hs, ht, -⟩ := hω
  obtain ⟨⟨pe, hpe, hpes, hpet⟩, qe, hqe, hqes, hqet⟩ := hε₁.exists_isIso_ends
  obtain ⟨⟨pu, hpu, hpus, hput⟩, -⟩ := hη₂.exists_isIso_ends
  obtain ⟨⟨pv, hpv, hpvs, hpvt⟩, qv, hqv, hqvs, hqvt⟩ := hε₂.exists_isIso_ends
  let B := deloopingSpace zeroCubeGamma
  let Ψ : B.cells 1 ⟶ zeroLineNerve := zeroCubeCellsOneMap ≫ zeroSquareCellsOneIso.hom
  let Φ : B.cells 2 ⟶ zeroSquareNerve := zeroCubeCellsTwoMap ≫ zeroSquareCellsTwoIso.hom
  have hheq : ∀ {k k' : Fin 4 → SimplexCategory} (p : k = k') (z : (B.obj (op k')).obj (op ⦋0⦌)),
      HEq ((B.map (eqToHom p).op).app (op ⦋0⦌) z) z := by
    intro k k' p z
    subst p
    rw [eqToHom_refl, op_id, B.map_id]
    rfl
  have h23 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 =
      false := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (he'.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hes', het', ← edgeOf_map,
      zeroLineNerve.isLine_edgeOf _ (by decide)] at h9
    exact h9.symm.trans ((congrArg (fun p => zeroLineNerve.isLine p 0 1)
      zeroCubeCellsOneMap_hom_deloopingArrow).trans rfl)
  have h01 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 0 1 =
      zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 := by
    have hT : T.IsIso := ⟨⟨T', hT1⟩, ⟨T', hT2⟩⟩
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hT.map (Ψ.app (op ⦋2⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, ← triangleOf_map, ← triangleOf_map,
      zeroLineNerve.isLine_triangleOf_zero_one _ 2 (by decide),
      zeroLineNerve.isLine_triangleOf_zero_one _ 4 (by decide)] at h9
    exact h9
  have h02 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 0 2 =
      false := by
    rw [← zeroLineNerve.isLine_and_isLine _ (p := 0) (q := 1) (r := 2) (by decide) (by decide),
      h01, h23, Bool.false_and]
  let c : (((B.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌) ev
  have hs' : zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeSource ((B.cells 1) _⦋1⦌) c)) 0 1 = zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (B.cells 1) ω 0 2)) 0 1 := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hpe.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hpes, hpet, hs] at h9
    exact h9.symm
  have ht' : zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeTarget ((B.cells 1) _⦋1⦌) c)) 0 1 = zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (B.cells 1) ω 2 2)) 0 1 := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hqe.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hqes, hqet, ht] at h9
    exact h9.symm
  have hc0 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 0 0 = false :=
    ((congrArg (fun p => zeroLineNerve.isLine p 0 1) (edgeSource_map (Ψ.app (op ⦋1⦌)) c)).trans
      (hs'.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        (edgeOf_map Ψ ω 0 2).symm))).trans
      ((zeroLineNerve.isLine_edgeOf _ (by decide)).trans h02)
  have hc1 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 1 1 = true :=
    ((congrArg (fun p => zeroLineNerve.isLine p 0 1) (edgeTarget_map (Ψ.app (op ⦋1⦌)) c)).trans
      (ht'.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        (edgeOf_map Ψ ω 2 2).symm))).trans
      ((zeroLineNerve.isLine_edgeOf _ le_rfl).trans (zeroLineNerve.isLine_of_le _ le_rfl))
  have hcev : (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 0) 1 from c) =
      (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 0) 1 from ev) :=
    eq_of_heq (hheq (cellIndexFunctor_obj_succ 1 4) ev)
  have hev0 : (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val 0 0 0 0 = false :=
    (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 0) 1 =>
      (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 0 0 0 0) hcev).symm.trans hc0
  have hiso : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 1 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (he.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hes, het, ← edgeOf_map] at h9
    exact h9
  have hev1 : (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val 1 1 0 0 = true :=
    (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 0) 1 =>
      (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 1 1 0 0) hcev).symm.trans hc1
  have hq11 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 1 1 0 0 = false :=
    (hiso 0 0).symm.trans hev0
  have hq22 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 2 2 0 0 = true :=
    (hiso 1 1).symm.trans hev1
  have hq12 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 1 2 0 0 = false := by
    have k1 := (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).and₁ 0 0 1 0 0 (by decide) (by decide)
    rw [hev0, Bool.false_and] at k1
    exact (hiso 0 1).symm.trans k1.symm
  have hq02 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 0 2 0 0 = false := by
    rw [← (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).and₁ 0 1 2 0 0 (by decide) (by decide),
      hq12, Bool.and_false]
  obtain ⟨hs₁, -, hs₂, ht₂⟩ := (UnitCounitCellOf.map Φ hω₂).ends
  let c₁ : (((B.cells 2) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 2 4)).op).app (op ⦋0⦌) u
  let c₂ : (((B.cells 2) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 2 4)).op).app (op ⦋0⦌) v
  have hs₁' : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (edgeSource (zeroSquareNerve _⦋1⦌)
        (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₁))).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 1 1)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (hpu.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hpus, hput, ← HoArrow.src_map, hs₁] at h9
    exact (congrArg (fun z => (zeroSquareNerve.square (i := 1) (j := 0) z).val a b 0 0)
      (edgeSource_map (Φ.app (op ⦋1⦌)) c₁)).trans h9.symm
  have hs₂' : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (edgeSource (zeroSquareNerve _⦋1⦌)
        (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂))).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 0 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (hpv.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hpvs, hpvt, ← HoArrow.src_map, hs₂] at h9
    exact (congrArg (fun z => (zeroSquareNerve.square (i := 1) (j := 0) z).val a b 0 0)
      (edgeSource_map (Φ.app (op ⦋1⦌)) c₂)).trans h9.symm
  have ht₂' : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (edgeTarget (zeroSquareNerve _⦋1⦌)
        (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂))).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 2 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (hqv.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hqvs, hqvt, ← HoArrow.tgt_map, ht₂] at h9
    exact (congrArg (fun z => (zeroSquareNerve.square (i := 1) (j := 0) z).val a b 0 0)
      (edgeTarget_map (Φ.app (op ⦋1⦌)) c₂)).trans h9.symm
  have hu0 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₁)).val 0 0 0 0 = false :=
    (hs₁' 0 0).trans
      hq11
  have hu1 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₁)).val 1 1 0 0 = false :=
    (hs₁' 1 1).trans
      hq11
  have hv0 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂)).val 0 1 0 0 = false :=
    (hs₂' 0 1).trans
      hq02
  have hv1 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂)).val 0 1 1 1 = true :=
    (ht₂' 0 1).trans
      hq22
  have hcu : (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 from c₁) =
      (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 from u) :=
    eq_of_heq (hheq (cellIndexFunctor_obj_succ 2 4) u)
  have hcv : (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 from c₂) =
      (show Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 from v) :=
    eq_of_heq (hheq (cellIndexFunctor_obj_succ 2 4) v)
  constructor
  · refine zeroCubeArrows.ext_val fun p a b s t => ?_
    obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    refine congrFun (congrFun (congrFun (congrFun (congrArg ZeroLineSquare.val
      (ZeroLineSquare.eq_leftSquare_false
        (s := zeroCubeArrows.square
          (((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) u) 0) ?_ ?_))
      a) b) s) t |>.trans ?_
    · exact (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 =>
        (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 0 0 0 0) hcu).symm.trans hu0
    · exact (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 =>
        (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 1 1 0 0) hcu).symm.trans hu1
    · exact (congrArg (fun z : ZeroLineSquare 1 1 => z.val a b s t)
        (MonoidChain.ofList_one_entry _)).symm
  · refine zeroCubeArrows.ext_val fun p a b s t => ?_
    obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    refine congrFun (congrFun (congrFun (congrFun (congrArg ZeroLineSquare.val
      (ZeroLineSquare.eq_leftSquare_true
        (s := zeroCubeArrows.square
          (((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v) 0) ?_ ?_))
      a) b) s) t |>.trans ?_
    · exact (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 =>
        (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 0 1 0 0) hcv).symm.trans hv0
    · exact (congrArg (fun z : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 1 1) 1 =>
        (ZeroLineSquare.Glob.square ((z 0).1 0 1)).val 0 1 1 1) hcv).symm.trans hv1
    · exact (congrArg (fun z : ZeroLineSquare 1 1 => z.val a b s t)
        (MonoidChain.ofList_one_entry _)).symm

/-- A 3-morphism of the bar construction that is a 2-morphism from the 1-morphism with truth
value `false` to the identity has a right adjoint. -/
theorem zeroCubeGamma.exists_isAdjointPair_of_hom_eq (b : Bool)
    {w : ((((deloopingSpace zeroCubeGamma).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hw : ((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w =
      zeroCubeArrows.point (zeroCubeArrows.leftSquare b)) :
    ∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) w r := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ :=
    zeroCubeArrows.isAdjointPair_leftSquare b
  have hw' : ((zeroCubeCellsThreeIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (zeroCubeArrows.point (zeroCubeArrows.leftSquare b)) = w := by
    rw [← hw]
    exact congrArg (fun t : (deloopingSpace zeroCubeGamma).cells 3 ⟶
        (deloopingSpace zeroCubeGamma).cells 3 => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w)
      zeroCubeCellsThreeIso.hom_inv_id
  refine ⟨((zeroCubeCellsThreeIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (zeroCubeArrows.point (zeroCubeArrows.rightSquare b)),
    ((zeroCubeCellsThreeIso.inv.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω,
    UnitCounitCell.map zeroCubeCellsThreeIso.inv hω,
    ⟨e.map (zeroCubeCellsThreeIso.inv.app (op ⦋1⦌)), he.map _, ?_, ?_⟩,
    ⟨e'.map (zeroCubeCellsThreeIso.inv.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [HoArrow.src_map, hes, hw']
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes']
  · rw [HoArrow.tgt_map, het', edgeOf_map]

/-- In the 3-category of the unit and the object `Z`, the unit and the counit of every
adjunction between an evaluation of `Z` and a right adjoint of it have right adjoints. -/
theorem zeroCubeGamma.exists_right_adjoints
    {x' : ((((deloopingSpace zeroCubeGamma).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {ev coev evR : ((((deloopingSpace zeroCubeGamma).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {u v : ((((deloopingSpace zeroCubeGamma).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h1 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 1) x'
      (deloopingArrow zeroCubeGamma (zeroCubeGamma.object false))
      ((deloopingSpace zeroCubeGamma).cellArrow 1 coev)
      ((deloopingSpace zeroCubeGamma).cellArrow 1 ev))
    (h4 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 2) ev evR
      ((deloopingSpace zeroCubeGamma).cellArrow 2 u)
      ((deloopingSpace zeroCubeGamma).cellArrow 2 v)) :
    (∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) u r) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) v r :=
  ⟨zeroCubeGamma.exists_isAdjointPair_of_hom_eq false (zeroCubeGamma.unit_counit_eq h1 h4).1,
    zeroCubeGamma.exists_isAdjointPair_of_hom_eq true (zeroCubeGamma.unit_counit_eq h1 h4).2⟩

/-- In the 3-category of the unit and the object `Z`, the counit of an adjunction between an
evaluation of `Z` and a right adjoint of it has no left adjoint. -/
theorem zeroCubeGamma.not_exists_counit_left_adjoint
    {x' : ((((deloopingSpace zeroCubeGamma).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {ev coev evR : ((((deloopingSpace zeroCubeGamma).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {u v : ((((deloopingSpace zeroCubeGamma).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h1 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 1) x'
      (deloopingArrow zeroCubeGamma (zeroCubeGamma.object false))
      ((deloopingSpace zeroCubeGamma).cellArrow 1 coev)
      ((deloopingSpace zeroCubeGamma).cellArrow 1 ev))
    (h4 : IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 2) ev evR
      ((deloopingSpace zeroCubeGamma).cellArrow 2 u)
      ((deloopingSpace zeroCubeGamma).cellArrow 2 v)) :
    ¬ ∃ l, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) l v := by
  rintro ⟨l, ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩
  refine zeroCubeArrows.not_isAdjointPair_leftSquare_true
    (((zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
    ⟨((zeroCubeCellsThreeIso.hom.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω,
      UnitCounitCell.map zeroCubeCellsThreeIso.hom hω,
      ⟨e.map (zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)), he.map _, ?_, ?_⟩,
      ⟨e'.map (zeroCubeCellsThreeIso.hom.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [HoArrow.src_map, hes]
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes', (zeroCubeGamma.unit_counit_eq h1 h4).2]
  · rw [HoArrow.tgt_map, het', edgeOf_map]

end Dual

end HigherCat
