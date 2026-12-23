import Canon.Lemmas.InfinityCat.AdjointLifting.Proofs.Lifting

/-!
# Lifting adjoints in commutative squares

Let `G : D ⟶ C` be a conservative functor with a left adjoint which preserves colimits of
simplicial objects, and let `U : X ⟶ D` be a functor.  If `U` followed by `G` has universal arrows,
so has `U`.  We show that these are natural: a functor from this situation to another one keeps the
universal arrows to `U` if it keeps those to `G` and some of those to `U` followed by `G`.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16.

## Main result

* `InfinityCat.Adjunction.exists_isUniversalArrow_of_squares`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Universal arrows may be followed by an identity. -/
theorem IsUniversalArrow.of_compStruct_id {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {x y : C _⦋0⦌} {d : D _⦋0⦌} {a : Edge x y} {i : Edge y (G.app _ d)}
    {e b : Edge x (G.app _ d)} (he : IsUniversalArrow G e) (h : e.edge = a.edge)
    (hi : i.edge = (Edge.id y).edge) (s : Edge.CompStruct a i b) : IsUniversalArrow G b := by
  have hy : y = G.app _ d := by
    have := i.tgt_eq
    rw [hi] at this
    exact (Edge.id y).tgt_eq.symm.trans this
  subst hy
  obtain rfl : i = Edge.id _ := Edge.ext hi
  obtain rfl : e = a := Edge.ext h
  have : IsIso (Truncated.HomotopyCategory.homMk (Edge.id d).toTruncated) :=
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) d) ▸ inferInstance
  refine he.of_homMk_eq (Edge.id d) ?_
  rw [Edge.map_id]
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {X X' C' D' : SSet.{u}} [Quasicategory X]
  [Quasicategory X'] [Quasicategory C'] [Quasicategory D'] {U : X ⟶ D.obj} {U' : X' ⟶ D'}
  {G' : D' ⟶ C'} {v : X ⟶ X'} {w : D.obj ⟶ D'} {c : C.obj ⟶ C'}

/-- **Adjoint lifting is natural.** -/
theorem exists_isUniversalArrow_of_squares (adj : InfinityCat.Adjunction F G)
    (hcons : IsConservative G.hom) (hD : HasColimitsOfShape (NDelta.{u} 1) D.obj)
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) G.hom)
    (hX : HasColimitsOfShape (NDelta.{u} 1) X) (hw : PreservesColimitsOfShape (NDelta.{u} 1) w)
    (hv : PreservesColimitsOfShape (NDelta.{u} 1) v) (hU : U ≫ w = v ≫ U') (hc : G.hom ≫ c = w ≫ G')
    (h₁ : ∀ {x y} (e : Edge x (G.hom.app _ y)) (e' : Edge (c.app _ x) (G'.app _ (w.app _ y))),
      e'.edge = c.app _ e.edge → IsUniversalArrow G.hom e → IsUniversalArrow G' e')
    (h₂ : ∀ x, ∃ (m : X _⦋0⦌) (e : Edge x ((U ≫ G.hom).app _ m)), IsUniversalArrow (U ≫ G.hom) e ∧
      ∀ e' : Edge (c.app _ x) ((U' ≫ G').app _ (v.app _ m)), e'.edge = c.app _ e.edge →
        IsUniversalArrow (U' ≫ G') e') (y : D.obj _⦋0⦌) :
    ∃ (m : X _⦋0⦌) (e : Edge y (U.app _ m)), IsUniversalArrow U e ∧
      ∀ e' : Edge (w.app _ y) (U'.app _ (v.app _ m)), e'.edge = w.app _ e.edge →
        IsUniversalArrow U' e' := by
  have := C.property
  have := D.property
  have α₀ : ι₀ ≫ fst X Δ[1] ≫ U ≫ w = U ≫ w := by simp
  have α₁ : ι₁ ≫ fst X Δ[1] ≫ U ≫ w = v ≫ U' := by simp [hU]
  have hα (m : X _⦋0⦌) : (MapEdge.component _ α₀ α₁ m).edge =
      (Edge.id ((U ≫ w).app _ m)).edge := component_fst_comp _ m
  have hwU (m : X _⦋0⦌) : w.app _ (U.app _ m) = U'.app _ (v.app _ m) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hU (Opposite.op ⦋0⦌)) m
  have hcG {n : SimplexCategoryᵒᵖ} (m : D.obj.obj n) :
      c.app _ (G.hom.app _ m) = G'.app _ (w.app _ m) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hc n) m
  obtain ⟨m, e, he, he'⟩ := adj.hasUniversalImage (α₀ := α₀) (α₁ := α₁) hcons hD hG hX hw hv
    (fun x => by
      obtain ⟨m, a, ha, ha'⟩ := h₂ x
      obtain ⟨u, -, -, hu⟩ := adj.isLeftAdjoint
      obtain ⟨η, -, hη⟩ := hu x
      obtain ⟨e, ⟨s⟩⟩ := hη.exists_compStruct a
      refine ⟨m, e, hη.of_comp_of_compStruct ha s, fun e' s' => ?_⟩
      refine IsUniversalArrow.of_compStruct_id (a := e.map w) (e := (e.map w).ofEq rfl (hwU m)) ?_
        rfl (hα m) s'
      refine (h₁ η ((η.map c).ofEq rfl (hcG _)) rfl hη).of_comp_of_compStruct
        (ha' ((a.map c).ofEq rfl ((hcG _).trans (congrArg _ (hwU m)))) rfl) ?_
      exact (s.map c).ofEq rfl (hcG _) rfl) y
  exact ⟨m, e, he, fun e' h => he' e'
    ((Edge.CompStruct.compId (e.map w)).ofEq rfl (hα m).symm h.symm)⟩

end Adjunction

end InfinityCat
